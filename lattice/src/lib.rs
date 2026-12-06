// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Ergentics
//
// Morpheus CI Information-Flow Security Lattice, Immutable SHA-256 Content-Addressed Store,
// and Clean-Environment Sandboxed Execution Substrate (`lattice/`).
// Zero external crates, `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const LATTICE_SEED: u64 = 0x4D4F_5250_4C41_5431;
pub const EXPECTED_LATTICE_XOR: u64 = 0xF034_7F82_0963_301C;
pub const EXPECTED_LATTICE_FNV: u64 = 0x79DA_1EC0_63E2_DE76;

/// Five-level Information-Flow Security Lattice matching `tests/safety_lean/MorpheusSafety.lean`
/// and `tests/safety_cpp/safety_oracle.cpp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Level {
    L0Untrusted = 0,
    L1Sanitized = 1,
    L2Deterministic = 2,
    L3FormalKernel = 3,
    L4Sealed = 4,
}

impl Level {
    pub const ALL: [Level; 5] = [
        Level::L0Untrusted,
        Level::L1Sanitized,
        Level::L2Deterministic,
        Level::L3FormalKernel,
        Level::L4Sealed,
    ];

    pub const fn rank(self) -> u8 {
        self as u8
    }

    pub const fn le(self, other: Level) -> bool {
        self.rank() <= other.rank()
    }

    pub const fn join(self, other: Level) -> Level {
        if self.rank() >= other.rank() {
            self
        } else {
            other
        }
    }

    pub const fn meet(self, other: Level) -> Level {
        if self.rank() <= other.rank() {
            self
        } else {
            other
        }
    }

    /// Strict single-step monotonic promotion gate (`dst.rank == src.rank` or `src.rank + 1`).
    pub const fn can_promote(self, dst: Level) -> bool {
        let s = self.rank();
        let d = dst.rank();
        d == s || d == s + 1
    }

    /// Raw pointer / C-ABI FFI shims are strictly quarantined to `L1Sanitized`.
    pub const fn pointer_allowed(self) -> bool {
        matches!(self, Level::L1Sanitized)
    }

    pub const fn name(self) -> &'static str {
        match self {
            Level::L0Untrusted => "L0_Untrusted",
            Level::L1Sanitized => "L1_Sanitized",
            Level::L2Deterministic => "L2_Deterministic",
            Level::L3FormalKernel => "L3_FormalKernel",
            Level::L4Sealed => "L4_Sealed",
        }
    }
}

/// Pure-Rust FIPS 180-4 SHA-256 (zero external crates).
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        let vals = [a, b, c, d, e, f, g, hh];
        for i in 0..8 {
            h[i] = h[i].wrapping_add(vals[i]);
        }
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

pub fn sha256_hex(data: &[u8]) -> String {
    let digest = sha256_bytes(data);
    let mut s = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

pub const fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub const fn fnv1a64_mix_u64(mut fnv: u64, val: u64) -> u64 {
    let mut shift = 0u32;
    while shift < 64 {
        fnv ^= (val >> shift) & 0xFF;
        fnv = fnv.wrapping_mul(0x0100_0000_01B3);
        shift += 8;
    }
    fnv
}

pub const fn lattice_word(a: Level, b: Level) -> u64 {
    let prom = if a.can_promote(b) { 1u64 } else { 0u64 };
    let le_v = if a.le(b) { 1u64 } else { 0u64 };
    (prom << 20)
        | ((a.rank() as u64) << 16)
        | ((b.rank() as u64) << 12)
        | (le_v << 8)
        | ((a.join(b).rank() as u64) << 4)
        | (a.meet(b).rank() as u64)
}

/// Computes the exact 36-record (`25` lattice pairs + `11` traps) `SplitMix64` + `FNV-1a64`
/// seam digest matching Lean 4.36.0 (`MorpheusSafety.s17_lattice_seam_digest_exact`),
/// Dual-Compiler C++20 (`tests/safety_cpp/safety_oracle.cpp`), `tests/safety_rust/`, & Python.
pub fn compute_lattice_seam_digest() -> (u64, u64) {
    let mut state = LATTICE_SEED;
    let mut fnv = 0xCBF2_9CE4_8422_2325u64;
    let mut xor_acc = 0u64;
    for a in Level::ALL {
        for b in Level::ALL {
            let w = lattice_word(a, b);
            let mix = splitmix64_next(&mut state) ^ w;
            xor_acc ^= mix;
            fnv = fnv1a64_mix_u64(fnv, mix);
        }
    }
    for t in 0u64..11u64 {
        let w = 0x5452_4150_0000_0000u64 | (t << 8) | 1u64;
        let mix = splitmix64_next(&mut state) ^ w;
        xor_acc ^= mix;
        fnv = fnv1a64_mix_u64(fnv, mix);
    }
    (xor_acc, fnv)
}

/// Immutable content-addressed artifact sealed with a monotonic security label.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SealedArtifact {
    pub label: String,
    pub level: Level,
    pub sha256: String,
    pub byte_len: usize,
    pub evidence: Vec<String>,
}

/// Immutable SHA-256 Content-Addressed Store enforcing non-interference & anti-tamper sealing.
#[derive(Debug, Default)]
pub struct CasStore {
    blobs: BTreeMap<String, Vec<u8>>,
}

impl CasStore {
    pub fn new() -> Self {
        Self::default()
    }

    /// Ingest untrusted bytes into the immutable CAS at `L0_Untrusted`.
    pub fn ingest_untrusted(&mut self, label: &str, bytes: &[u8]) -> SealedArtifact {
        let digest = sha256_hex(bytes);
        self.blobs.entry(digest.clone()).or_insert_with(|| bytes.to_vec());
        SealedArtifact {
            label: label.to_string(),
            level: Level::L0Untrusted,
            sha256: digest,
            byte_len: bytes.len(),
            evidence: vec!["ingested@L0_Untrusted".to_string()],
        }
    }

    /// Ingest an on-disk file into the immutable CAS at `L0_Untrusted`.
    pub fn ingest_file(&mut self, repo_root: &Path, rel_path: &str) -> Result<SealedArtifact, String> {
        let full = repo_root.join(rel_path);
        let bytes = fs::read(&full).map_err(|e| format!("failed to read {rel_path}: {e}"))?;
        Ok(self.ingest_untrusted(rel_path, &bytes))
    }

    /// Verify that a sealed artifact's underlying CAS bytes still hash identically (zero tampering).
    pub fn verify_integrity(&self, art: &SealedArtifact) -> Result<(), String> {
        let Some(bytes) = self.blobs.get(&art.sha256) else {
            return Err(format!("CAS missing blob {} for {}", art.sha256, art.label));
        };
        let actual = sha256_hex(bytes);
        if actual != art.sha256 || bytes.len() != art.byte_len {
            return Err(format!(
                "CAS tampering detected for {}: expected {}, got {}",
                art.label, art.sha256, actual
            ));
        }
        Ok(())
    }

    /// Monotonically promote an artifact by at most +1 security level with audit evidence.
    pub fn promote(
        &self,
        art: &SealedArtifact,
        target: Level,
        gate_evidence: &str,
    ) -> Result<SealedArtifact, String> {
        self.verify_integrity(art)?;
        if !art.level.can_promote(target) {
            return Err(format!(
                "Lattice non-interference violation on {}: forbidden transition {} -> {}",
                art.label,
                art.level.name(),
                target.name()
            ));
        }
        if art.level == Level::L4Sealed && target != Level::L4Sealed {
            return Err(format!(
                "Immutability violation on {}: sealed artifact cannot downgrade to {}",
                art.label,
                target.name()
            ));
        }
        let mut ev = art.evidence.clone();
        ev.push(format!("{gate_evidence}@{}", target.name()));
        Ok(SealedArtifact {
            label: art.label.clone(),
            level: target,
            sha256: art.sha256.clone(),
            byte_len: art.byte_len,
            evidence: ev,
        })
    }

    /// Deterministic Merkle root over a set of sealed artifacts.
    pub fn merkle_receipt(&self, artifacts: &[SealedArtifact]) -> Result<String, String> {
        let mut sorted: Vec<&SealedArtifact> = artifacts.iter().collect();
        sorted.sort_by(|a, b| a.label.cmp(&b.label));
        let mut manifest = String::new();
        for art in sorted {
            self.verify_integrity(art)?;
            if art.level != Level::L4Sealed {
                return Err(format!(
                    "Cannot seal Merkle receipt: {} is at {} (requires L4_Sealed)",
                    art.label,
                    art.level.name()
                ));
            }
            manifest.push_str(&format!(
                "{}|{}|{}|{}\n",
                art.label,
                art.level.name(),
                art.byte_len,
                art.sha256
            ));
        }
        Ok(sha256_hex(manifest.as_bytes()))
    }
}

/// Execute a command in a clean, credential-stripped environment (`env_clear()` + minimal PATH/HOME/TMPDIR).
pub fn run_clean_env_command(
    program: &str,
    args: &[&str],
    cwd: &Path,
) -> Result<(i32, String, String), String> {
    let path_env = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string());
    let home_env = std::env::var("HOME").unwrap_or_else(|_| "/tmp".to_string());
    let tmp_env = std::env::var("TMPDIR").unwrap_or_else(|_| "/tmp".to_string());

    let output = Command::new(program)
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .env("PATH", path_env)
        .env("HOME", home_env)
        .env("TMPDIR", tmp_env)
        .env("LC_ALL", "C.UTF-8")
        .output()
        .map_err(|e| format!("spawn `{program}` failed: {e}"))?;

    let code = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((code, stdout, stderr))
}

/// Locate Morpheus repository root starting from cwd or CARGO_MANIFEST_DIR.
pub fn find_repo_root(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if p.join("data/safety/unsafe_policy.json").is_file() {
            return Ok(p.to_path_buf());
        }
        return Err(format!("{} is not a Morpheus repository root", p.display()));
    }
    let mut cur = std::env::current_dir().map_err(|e| e.to_string())?;
    loop {
        if cur.join("data/safety/unsafe_policy.json").is_file() {
            return Ok(cur);
        }
        if !cur.pop() {
            break;
        }
    }
    let manifest_parent = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .map(Path::to_path_buf);
    if let Some(mp) = manifest_parent {
        if mp.join("data/safety/unsafe_policy.json").is_file() {
            return Ok(mp);
        }
    }
    Err("Unable to locate Morpheus repository root".to_string())
}

/// Verify all bounded distributive lattice laws, non-interference, pointer quarantine,
/// bit-exact 4-plane SplitMix64+FNV digest, CAS tamper-resistance, and stripped-env isolation.
pub fn run_self_test(repo_root: &Path) -> Result<String, String> {
    // 1. Algebraic lattice laws + non-interference + pointer quarantine
    for a in Level::ALL {
        if !a.le(a) || a.join(a) != a || a.meet(a) != a {
            return Err(format!("Reflexivity/idempotence failed at {:?}", a));
        }
        if !Level::L0Untrusted.le(a) || !a.le(Level::L4Sealed) {
            return Err(format!("Bounds failed at {:?}", a));
        }
        if Level::L2Deterministic.le(a) && a.pointer_allowed() {
            return Err(format!("Pointer quarantine violated at {:?}", a));
        }
        for b in Level::ALL {
            if a.le(b) && b.le(a) && a != b {
                return Err("Antisymmetry failed".to_string());
            }
            if a.join(b) != b.join(a) || a.meet(b) != b.meet(a) {
                return Err("Commutativity failed".to_string());
            }
            if a.join(a.meet(b)) != a || a.meet(a.join(b)) != a {
                return Err("Absorption failed".to_string());
            }
            for c in Level::ALL {
                if a.le(b) && b.le(c) && !a.le(c) {
                    return Err("Transitivity failed".to_string());
                }
                if a.meet(b.join(c)) != a.meet(b).join(a.meet(c)) {
                    return Err("Distributivity (meet/join) failed".to_string());
                }
                if a.join(b.meet(c)) != a.join(b).meet(a.join(c)) {
                    return Err("Distributivity (join/meet) failed".to_string());
                }
            }
        }
    }

    // 2. Bit-exact 4-plane SplitMix64 + FNV-1a64 lattice digest parity
    let (xor_acc, fnv_acc) = compute_lattice_seam_digest();
    if xor_acc != EXPECTED_LATTICE_XOR || fnv_acc != EXPECTED_LATTICE_FNV {
        return Err(format!(
            "Lattice seam digest mismatch: got xor=0x{xor_acc:016x} fnv=0x{fnv_acc:016x}"
        ));
    }

    // 3. Immutable CAS + monotonic promotion over core safety anchors + adversarial rejection traps
    let mut cas = CasStore::new();
    let core_files = [
        "data/safety/unsafe_policy.json",
        "tests/safety_lean/MorpheusSafety.lean",
        "tests/safety_cpp/safety_oracle.cpp",
        "LICENSE-APACHE",
    ];
    let mut sealed = Vec::new();
    for rel in core_files {
        let a0 = cas.ingest_file(repo_root, rel)?;
        // Adversarial trap 1: reject skip-promotion L0 -> L3 and L0 -> L4
        if cas.promote(&a0, Level::L3FormalKernel, "bypass").is_ok() {
            return Err("Trap FAIL: allowed L0 -> L3 skip-promotion".to_string());
        }
        if cas.promote(&a0, Level::L4Sealed, "bypass").is_ok() {
            return Err("Trap FAIL: allowed L0 -> L4 skip-promotion".to_string());
        }
        let a1 = cas.promote(&a0, Level::L1Sanitized, "utf8_token_clean")?;
        let a2 = cas.promote(&a1, Level::L2Deterministic, "dual_compiler_parity")?;
        let a3 = cas.promote(&a2, Level::L3FormalKernel, "lean4_kernel_axioms")?;
        let a4 = cas.promote(&a3, Level::L4Sealed, "sha256_cas_sealed")?;
        // Adversarial trap 2: reject downgrade from L4 -> L1
        if cas.promote(&a4, Level::L1Sanitized, "downgrade").is_ok() {
            return Err("Trap FAIL: allowed L4 -> L1 downgrade".to_string());
        }
        sealed.push(a4);
    }

    // Adversarial trap 3: reject tampered CAS artifact digest
    let mut tampered = sealed[0].clone();
    tampered.sha256 = "0".repeat(64);
    if cas.verify_integrity(&tampered).is_ok() {
        return Err("Trap FAIL: failed to detect tampered CAS digest".to_string());
    }

    let merkle_root = cas.merkle_receipt(&sealed)?;

    // 4. Clean-env isolation check: child process sees ZERO leaked secret/token env vars
    let (code, stdout, stderr) = run_clean_env_command("env", &[], repo_root)?;
    if code != 0 {
        return Err(format!("clean-env probe failed ({code}): {stderr}"));
    }
    for line in stdout.lines() {
        let key = line.split('=').next().unwrap_or("");
        if !matches!(key, "PATH" | "HOME" | "TMPDIR" | "LC_ALL" | "PWD" | "SHLVL" | "_") {
            return Err(format!("Clean-env isolation leak detected: env key `{key}`"));
        }
    }

    Ok(format!(
        "Apache-2.0 CI Lattice PASS: 5-level distributive lattice + non-interference + 3/3 traps + {} CAS-sealed anchors (merkle={}..., clean-env isolated, xor=0x{:016x} fnv=0x{:016x})",
        sealed.len(),
        &merkle_root[..16],
        xor_acc,
        fnv_acc
    ))
}
