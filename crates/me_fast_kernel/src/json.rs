//! Minimal strict JSON parser & canonical serializer with exact BigInt numbers.
//! Zero floats: any decimal point or exponent in JSON is rejected fail-closed.

use std::collections::BTreeMap;
use crate::bigint::{BigInt, BigRat};

#[derive(Clone, Debug)]
pub enum Json {
    Null,
    Bool(bool),
    Int(BigInt),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    pub fn as_obj(&self) -> Result<&BTreeMap<String, Json>, String> {
        match self {
            Json::Obj(m) => Ok(m),
            _ => Err("JSON_EXPECTED_OBJECT".to_string()),
        }
    }

    pub fn as_arr(&self) -> Result<&Vec<Json>, String> {
        match self {
            Json::Arr(v) => Ok(v),
            _ => Err("JSON_EXPECTED_ARRAY".to_string()),
        }
    }

    pub fn as_str(&self) -> Result<&str, String> {
        match self {
            Json::Str(s) => Ok(s),
            _ => Err("JSON_EXPECTED_STRING".to_string()),
        }
    }

    pub fn as_int(&self) -> Result<&BigInt, String> {
        match self {
            Json::Int(n) => Ok(n),
            _ => Err("JSON_EXPECTED_INT".to_string()),
        }
    }

    pub fn as_usize(&self) -> Result<usize, String> {
        let i = self.as_int()?.to_i64().ok_or("JSON_USIZE_OVERFLOW")?;
        if i < 0 {
            return Err("JSON_EXPECTED_NONNEGATIVE".to_string());
        }
        Ok(i as usize)
    }

    pub fn as_rat(&self) -> Result<BigRat, String> {
        let arr = self.as_arr()?;
        if arr.len() != 2 {
            return Err("JSON_RATIONAL_PAIR_LEN".to_string());
        }
        let n = arr[0].as_int()?.clone();
        let d = arr[1].as_int()?.clone();
        if d <= BigInt::zero() {
            return Err("JSON_RATIONAL_NONPOSITIVE_DEN".to_string());
        }
        Ok(BigRat::new(n, d))
    }

    pub fn rat(r: &BigRat) -> Json {
        Json::Arr(vec![Json::Int(r.num.clone()), Json::Int(r.den.clone())])
    }

    pub fn to_canonical_string(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out);
        out
    }

    fn write_to(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => out.push_str(&n.to_decimal()),
            Json::Str(s) => {
                out.push('"');
                for ch in s.chars() {
                    match ch {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
                        c => out.push(c),
                    }
                }
                out.push('"');
            }
            Json::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_to(out);
                }
                out.push(']');
            }
            Json::Obj(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    Json::Str(k.clone()).write_to(out);
                    out.push(':');
                    v.write_to(out);
                }
                out.push('}');
            }
        }
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn parse_val(&mut self, depth: usize) -> Result<Json, String> {
        if depth > 128 {
            return Err("JSON_MAX_DEPTH".to_string());
        }
        self.skip_ws();
        if self.pos >= self.bytes.len() {
            return Err("JSON_UNEXPECTED_EOF".to_string());
        }
        match self.bytes[self.pos] {
            b'{' => self.parse_obj(depth + 1),
            b'[' => self.parse_arr(depth + 1),
            b'"' => Ok(Json::Str(self.parse_str()?)),
            b't' => self.expect_kw(b"true", Json::Bool(true)),
            b'f' => self.expect_kw(b"false", Json::Bool(false)),
            b'n' => self.expect_kw(b"null", Json::Null),
            b'-' | b'0'..=b'9' => self.parse_int(),
            _ => Err(format!("JSON_UNEXPECTED_CHAR:{}", self.bytes[self.pos] as char)),
        }
    }

    fn expect_kw(&mut self, kw: &[u8], val: Json) -> Result<Json, String> {
        if self.bytes[self.pos..].starts_with(kw) {
            self.pos += kw.len();
            Ok(val)
        } else {
            Err("JSON_BAD_KEYWORD".to_string())
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.pos += 1; // skip '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return Err("JSON_BAD_ESCAPE".to_string());
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    _ => return Err("JSON_UNSUPPORTED_ESCAPE".to_string()),
                }
            } else {
                out.push(b as char);
            }
        }
        Err("JSON_UNTERMINATED_STRING".to_string())
    }

    fn parse_int(&mut self) -> Result<Json, String> {
        let start = self.pos;
        if self.bytes[self.pos] == b'-' {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'.' | b'e' | b'E') {
            return Err("JSON_FLOATS_FORBIDDEN".to_string());
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| "JSON_UTF8")?;
        Ok(Json::Int(BigInt::from_decimal(s)?))
    }

    fn parse_arr(&mut self, depth: usize) -> Result<Json, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Ok(Json::Arr(items));
        }
        loop {
            items.push(self.parse_val(depth)?);
            self.skip_ws();
            if self.pos >= self.bytes.len() {
                return Err("JSON_UNTERMINATED_ARRAY".to_string());
            }
            match self.bytes[self.pos] {
                b',' => self.pos += 1,
                b']' => {
                    self.pos += 1;
                    return Ok(Json::Arr(items));
                }
                _ => return Err("JSON_ARRAY_EXPECTED_COMMA_OR_END".to_string()),
            }
        }
    }

    fn parse_obj(&mut self, depth: usize) -> Result<Json, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
            self.pos += 1;
            return Ok(Json::Obj(map));
        }
        loop {
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
                return Err("JSON_EXPECTED_KEY".to_string());
            }
            let key = self.parse_str()?;
            if map.contains_key(&key) {
                return Err("JSON_DUPLICATE_KEY".to_string());
            }
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b':' {
                return Err("JSON_EXPECTED_COLON".to_string());
            }
            self.pos += 1;
            let val = self.parse_val(depth)?;
            map.insert(key, val);
            self.skip_ws();
            if self.pos >= self.bytes.len() {
                return Err("JSON_UNTERMINATED_OBJECT".to_string());
            }
            match self.bytes[self.pos] {
                b',' => self.pos += 1,
                b'}' => {
                    self.pos += 1;
                    return Ok(Json::Obj(map));
                }
                _ => return Err("JSON_OBJECT_EXPECTED_COMMA_OR_END".to_string()),
            }
        }
    }
}

pub fn parse(input: &str) -> Result<Json, String> {
    let mut p = Parser { bytes: input.as_bytes(), pos: 0 };
    let v = p.parse_val(0)?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err("JSON_TRAILING_DATA".to_string());
    }
    Ok(v)
}
