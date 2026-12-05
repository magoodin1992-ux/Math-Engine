"""Open pinned proof resources on first use within one engine session."""
from contextlib import ExitStack
from hashlib import file_digest, sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from .parent_runtime import ParentKernels, ParentPinError, _load_module


LOGIC_SOURCE_SHA256 = "b89414e759e4b753b21b0e09c808d71b0dfed2adad199e11851f6785198fd20f"


class NativeResources:
    def __init__(self, directory, pins_path):
        self.directory = Path(directory)
        self.pins = Path(pins_path).read_bytes()
        self.pins_hash = sha256(self.pins).hexdigest()
        self.stack = ExitStack()
        self.parents = None
        self.parser = None

    def _full(self):
        if self.parents is None:
            with ExitStack() as opened:
                temp = Path(opened.enter_context(TemporaryDirectory(prefix="math_engine_source_pins_")))
                pins_path = temp / "SOURCE_PINS.json"
                pins_path.write_bytes(self.pins)
                parents = opened.enter_context(ParentKernels(self.directory, pins_path))
                self.stack.enter_context(opened.pop_all())
                self.parents = parents
        return self.parents

    @property
    def calc(self):
        return self._full().calc

    @property
    def logic(self):
        return self._full().logic

    @property
    def logic_kernel(self):
        return self._full().logic_kernel

    def logic_syntax(self):
        """The native resolution kernel uses the parent's typed syntax only."""
        if self.parents is not None:
            return self.parents.logic
        if self.parser is not None:
            return self.parser
        pin = json.loads(self.pins)["sources"]["logic"]
        if (self.directory / "COMPACT_PARENT_PINS.json").is_file():
            compact = json.loads((self.directory / "COMPACT_PARENT_PINS.json").read_text())
            details = compact.get("files", {}).get("logic_cipher_fol.py", {})
            source = (self.directory / "logic_cipher_fol.py").read_bytes()
            if (compact.get("schema") != "MATH_ENGINE_COMPACT_PARENT_PIN_V1"
                    or sha256(self.pins).hexdigest() != compact.get("source_pins_sha256")
                    or details.get("sha256") != sha256(source).hexdigest()
                    or details.get("size_bytes") != len(source)):
                raise ParentPinError("COMPACT_LOGIC_SYNTAX_PIN_MISMATCH")
        else:
            with (self.directory / pin["archive_filename"]).open("rb") as stream:
                if file_digest(stream, "sha256").hexdigest() != pin["archive_sha256"]:
                    raise ParentPinError("PARENT_ARCHIVE_PIN_MISMATCH:logic")
                stream.seek(0)
                with ZipFile(stream) as archive:
                    source = archive.read("logic_cipher_fol.py")
        if sha256(source).hexdigest() != LOGIC_SOURCE_SHA256:
            raise ParentPinError("FOL_CHECKER_SOURCE_CHANGED")
        with ExitStack() as opened:
            temp = Path(opened.enter_context(TemporaryDirectory(prefix="math_engine_logic_syntax_")))
            target = temp / "logic_cipher_fol.py"
            target.write_bytes(source)
            name = f"math_engine_logic_syntax_{id(self)}"
            opened.callback(sys.modules.pop, name, None)
            self.parser = _load_module(name, target)
            self.stack.enter_context(opened.pop_all())
        return self.parser

    def close(self):
        self.stack.close()
        self.parents = None
        self.parser = None
