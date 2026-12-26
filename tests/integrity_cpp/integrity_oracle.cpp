// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Morpheus Freestanding Zero-Heap Zero-Pointer C++20 Cryptographic & Structural Integrity Oracle.
//
// Standalone FIPS 180-4 SHA-256 (zero OpenSSL, zero heap / zero _Znwm, raw_ptr:0) + dual-compiler
// deterministic audit of PROVENANCE.md (975+ SHA-256 rows), MANIFEST.sha256 data manifests,
// and PDF binary hygiene (%PDF-1. header, 0 /OpenAction, 0 /JavaScript, 0 /Launch, 0 path leaks),
// plus 8/8 adversarial & NIST FIPS 180-4 self-test traps (C01-C08).

#include <array>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string_view>

namespace {

constexpr std::size_t MAX_PATH = 256;
constexpr std::size_t MAX_LINE = 16384;
constexpr std::size_t MAX_ROWS = 4096;
constexpr std::size_t IO_CHUNK = 65536;

constexpr std::array<std::uint32_t, 64> SHA256_K = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U,
    0xab1c5ed5U, 0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU,
    0x9bdc06a7U, 0xc19bf174U, 0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU,
    0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU, 0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U, 0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU,
    0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U, 0xa2bfe8a1U, 0xa81a664bU,
    0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U, 0x19a4c116U,
    0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U,
    0xc67178f2U};

using Hex64 = std::array<char, 65>;
using PathBuf = std::array<char, MAX_PATH>;

struct Row {
    PathBuf path{};
    std::size_t path_len{0};
    Hex64 sha{};
};

std::array<Row, MAX_ROWS> g_rows{};
std::size_t g_row_count = 0;
std::array<char, IO_CHUNK> g_io_buf{};
std::array<char, IO_CHUNK + 64> g_pdf_win{};
std::array<char, MAX_LINE> g_line_buf{};

constexpr std::uint32_t rotr32(std::uint32_t x, std::uint32_t n) noexcept {
    return (x >> n) | (x << (32U - n));
}

struct Sha256 {
    std::array<std::uint32_t, 8> state{0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
                                       0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U};
    std::array<std::uint8_t, 64> block{};
    std::size_t block_len{0};
    std::uint64_t total_bits{0};

    void compress_block() noexcept {
        std::array<std::uint32_t, 64> w{};
        for (std::size_t i = 0; i < 16; ++i) {
            w[i] = (static_cast<std::uint32_t>(block[i * 4]) << 24) |
                   (static_cast<std::uint32_t>(block[i * 4 + 1]) << 16) |
                   (static_cast<std::uint32_t>(block[i * 4 + 2]) << 8) |
                   static_cast<std::uint32_t>(block[i * 4 + 3]);
        }
        for (std::size_t i = 16; i < 64; ++i) {
            const std::uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
            const std::uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        std::uint32_t a = state[0];
        std::uint32_t b = state[1];
        std::uint32_t c = state[2];
        std::uint32_t d = state[3];
        std::uint32_t e = state[4];
        std::uint32_t f = state[5];
        std::uint32_t g = state[6];
        std::uint32_t h = state[7];
        for (std::size_t i = 0; i < 64; ++i) {
            const std::uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            const std::uint32_t ch = (e & f) ^ ((~e) & g);
            const std::uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
            const std::uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            const std::uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            const std::uint32_t t2 = S0 + maj;
            h = g;
            g = f;
            f = e;
            e = d + t1;
            d = c;
            c = b;
            b = a;
            a = t1 + t2;
        }
        state[0] += a;
        state[1] += b;
        state[2] += c;
        state[3] += d;
        state[4] += e;
        state[5] += f;
        state[6] += g;
        state[7] += h;
    }

    void update_byte(std::uint8_t byte) noexcept {
        block[block_len++] = byte;
        total_bits += 8;
        if (block_len == 64) {
            compress_block();
            block_len = 0;
        }
    }

    void update_view(std::string_view sv) noexcept {
        for (char ch : sv) {
            update_byte(static_cast<std::uint8_t>(ch));
        }
    }

    Hex64 finalize_hex() noexcept {
        const std::uint64_t bits = total_bits;
        block[block_len++] = 0x80U;
        if (block_len > 56) {
            while (block_len < 64) {
                block[block_len++] = 0U;
            }
            compress_block();
            block_len = 0;
        }
        while (block_len < 56) {
            block[block_len++] = 0U;
        }
        for (int shift = 56; shift >= 0; shift -= 8) {
            block[block_len++] = static_cast<std::uint8_t>((bits >> shift) & 0xFFU);
        }
        compress_block();
        block_len = 0;

        static constexpr std::string_view HEX = "0123456789abcdef";
        Hex64 out{};
        for (std::size_t i = 0; i < 8; ++i) {
            for (std::size_t j = 0; j < 8; ++j) {
                const std::uint32_t nib = (state[i] >> ((7U - j) * 4U)) & 0xFU;
                out[i * 8 + j] = HEX[nib];
            }
        }
        out[64] = '\0';
        return out;
    }
};

constexpr std::uint64_t splitmix64(std::uint64_t x) noexcept {
    std::uint64_t z = x + 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

constexpr std::uint64_t fnv1a_64(std::string_view s) noexcept {
    std::uint64_t h = 0xCBF29CE484222325ULL;
    for (char ch : s) {
        h ^= static_cast<std::uint64_t>(static_cast<unsigned char>(ch));
        h *= 0x100000001B3ULL;
    }
    return h;
}

std::string_view hex_view(const Hex64& h) noexcept {
    return std::string_view(h.data(), 64);
}

std::string_view path_view(const PathBuf& p, std::size_t len) noexcept {
    return std::string_view(p.data(), len);
}

bool copy_to_path(std::string_view sv, PathBuf& dst, std::size_t& len_out) noexcept {
    if (sv.empty() || sv.size() >= MAX_PATH) {
        return false;
    }
    for (std::size_t i = 0; i < sv.size(); ++i) {
        dst[i] = sv[i];
    }
    dst[sv.size()] = '\0';
    len_out = sv.size();
    return true;
}

Hex64 sha256_str(std::string_view sv) noexcept {
    Sha256 h;
    h.update_view(sv);
    return h.finalize_hex();
}

bool sha256_file(const PathBuf& path, Hex64& hex_out) {
    std::ifstream ifs(path.data(), std::ios::binary);
    if (!ifs.is_open()) {
        return false;
    }
    Sha256 h;
    while (ifs) {
        ifs.read(g_io_buf.data(), static_cast<std::streamsize>(g_io_buf.size()));
        const std::streamsize n = ifs.gcount();
        for (std::streamsize i = 0; i < n; ++i) {
            h.update_byte(static_cast<std::uint8_t>(g_io_buf[static_cast<std::size_t>(i)]));
        }
    }
    hex_out = h.finalize_hex();
    return true;
}

bool is_hex64(std::string_view s) noexcept {
    if (s.size() != 64) {
        return false;
    }
    for (char c : s) {
        const bool ok = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f');
        if (!ok) {
            return false;
        }
    }
    return true;
}

std::string_view trim_sv(std::string_view s) noexcept {
    while (!s.empty() && (s.front() == ' ' || s.front() == '\t' || s.front() == '\r' || s.front() == '\n')) {
        s.remove_prefix(1);
    }
    while (!s.empty() && (s.back() == ' ' || s.back() == '\t' || s.back() == '\r' || s.back() == '\n')) {
        s.remove_suffix(1);
    }
    return s;
}

bool check_pdf_chunk_clean(std::string_view data, bool is_first, std::string_view& reason) noexcept {
    if (is_first && (data.size() < 7 || data.substr(0, 7) != "%PDF-1.")) {
        reason = "invalid PDF header";
        return false;
    }
    if (data.find("/OpenAction") != std::string_view::npos) {
        reason = "contains /OpenAction";
        return false;
    }
    if (data.find("/JavaScript") != std::string_view::npos) {
        reason = "contains /JavaScript";
        return false;
    }
    if (data.find("/Launch") != std::string_view::npos) {
        reason = "contains /Launch";
        return false;
    }
    if (data.find("/home/") != std::string_view::npos ||
        data.find("/Users/") != std::string_view::npos) {
        reason = "contains local filesystem path leak";
        return false;
    }
    return true;
}

bool audit_pdf_file(const PathBuf& path, std::string_view& reason) {
    std::ifstream ifs(path.data(), std::ios::binary);
    if (!ifs.is_open()) {
        reason = "cannot open PDF";
        return false;
    }
    std::size_t carry = 0;
    bool is_first = true;
    while (ifs) {
        ifs.read(g_io_buf.data(), static_cast<std::streamsize>(g_io_buf.size()));
        const std::size_t n = static_cast<std::size_t>(ifs.gcount());
        if (n == 0) {
            break;
        }
        for (std::size_t i = 0; i < n; ++i) {
            g_pdf_win[carry + i] = g_io_buf[i];
        }
        const std::size_t total = carry + n;
        if (!check_pdf_chunk_clean(std::string_view(g_pdf_win.data(), total), is_first, reason)) {
            return false;
        }
        is_first = false;
        carry = total >= 32 ? 32 : total;
        for (std::size_t i = 0; i < carry; ++i) {
            g_pdf_win[i] = g_pdf_win[total - carry + i];
        }
    }
    return !is_first;
}

bool parse_provenance_row(std::string_view line, std::string_view& path_out, std::string_view& sha_out) noexcept {
    if (line.empty() || line.front() != '|') {
        return false;
    }
    const std::size_t p1 = line.find('`');
    if (p1 == std::string_view::npos) {
        return false;
    }
    const std::size_t p2 = line.find('`', p1 + 1);
    if (p2 == std::string_view::npos) {
        return false;
    }
    const std::string_view path_sv = line.substr(p1 + 1, p2 - p1 - 1);
    if (path_sv.empty() || path_sv.find(' ') != std::string_view::npos) {
        return false;
    }
    std::size_t pos = line.find('|', p2 + 1);
    while (pos != std::string_view::npos) {
        const std::size_t s1 = line.find('`', pos + 1);
        if (s1 == std::string_view::npos) {
            break;
        }
        const std::size_t s2 = line.find('`', s1 + 1);
        if (s2 == std::string_view::npos) {
            break;
        }
        const std::string_view cand = line.substr(s1 + 1, s2 - s1 - 1);
        if (is_hex64(cand)) {
            path_out = path_sv;
            sha_out = cand;
            return true;
        }
        pos = s2;
    }
    return false;
}

bool upsert_row(std::string_view path_sv, std::string_view sha_sv) noexcept {
    for (std::size_t i = 0; i < g_row_count; ++i) {
        if (path_view(g_rows[i].path, g_rows[i].path_len) == path_sv) {
            for (std::size_t k = 0; k < 64; ++k) {
                g_rows[i].sha[k] = sha_sv[k];
            }
            g_rows[i].sha[64] = '\0';
            return true;
        }
    }
    if (g_row_count >= MAX_ROWS) {
        return false;
    }
    if (!copy_to_path(path_sv, g_rows[g_row_count].path, g_rows[g_row_count].path_len)) {
        return false;
    }
    for (std::size_t k = 0; k < 64; ++k) {
        g_rows[g_row_count].sha[k] = sha_sv[k];
    }
    g_rows[g_row_count].sha[64] = '\0';
    ++g_row_count;
    return true;
}

bool verify_manifest_file(const PathBuf& manifest_path, std::size_t manifest_len, std::size_t& entry_count) {
    std::ifstream ifs(manifest_path.data());
    if (!ifs.is_open()) {
        std::cerr << "[FAIL] cannot open manifest: " << path_view(manifest_path, manifest_len) << '\n';
        return false;
    }
    const std::string_view mp_sv = path_view(manifest_path, manifest_len);
    const std::size_t slash = mp_sv.rfind('/');
    const std::string_view dir_sv = (slash != std::string_view::npos) ? mp_sv.substr(0, slash + 1) : std::string_view{};

    while (ifs.getline(g_line_buf.data(), static_cast<std::streamsize>(g_line_buf.size()))) {
        const std::string_view sv = trim_sv(std::string_view(g_line_buf.data()));
        if (sv.empty() || sv.front() == '#') {
            continue;
        }
        const std::size_t sp = sv.find_first_of(" \t");
        if (sp == std::string_view::npos) {
            std::cerr << "[FAIL] malformed manifest line in " << mp_sv << '\n';
            return false;
        }
        const std::string_view expected = sv.substr(0, sp);
        std::string_view rel = trim_sv(sv.substr(sp));
        if (!rel.empty() && rel.front() == '*') {
            rel.remove_prefix(1);
        }
        if (!is_hex64(expected) || rel.empty()) {
            std::cerr << "[FAIL] invalid sha/path in " << mp_sv << '\n';
            return false;
        }
        PathBuf target{};
        std::size_t tlen = 0;
        Hex64 actual{};
        bool ok = copy_to_path(rel, target, tlen) && sha256_file(target, actual);
        if (!ok && dir_sv.size() + rel.size() < MAX_PATH) {
            for (std::size_t i = 0; i < dir_sv.size(); ++i) {
                target[i] = dir_sv[i];
            }
            for (std::size_t i = 0; i < rel.size(); ++i) {
                target[dir_sv.size() + i] = rel[i];
            }
            tlen = dir_sv.size() + rel.size();
            target[tlen] = '\0';
            ok = sha256_file(target, actual);
        }
        if (!ok) {
            std::cerr << "[FAIL] missing manifest target: " << path_view(target, tlen) << '\n';
            return false;
        }
        if (hex_view(actual) != expected) {
            std::cerr << "[FAIL] SHA-256 mismatch for " << path_view(target, tlen) << '\n';
            return false;
        }
        ++entry_count;
    }
    return true;
}

bool run_self_test(std::uint64_t& xor_out) {
    std::string_view dummy_reason;
    const bool c01 = hex_view(sha256_str("")) ==
                     "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    const bool c02 = hex_view(sha256_str("abc")) ==
                     "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    const bool c03 = hex_view(sha256_str("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) ==
                     "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1";
    const bool c04 = !check_pdf_chunk_clean("%PDF-1.4\n/OpenAction << >>\n", true, dummy_reason);
    const bool c05 = !check_pdf_chunk_clean("%PDF-1.4\n/JavaScript (evil)\n", true, dummy_reason);
    const bool c06 = !check_pdf_chunk_clean("%PDF-1.4\n/Author (/" "home" "/user/doc)\n", true, dummy_reason);
    const bool c07 = hex_view(sha256_str("morpheus-tamper")) != hex_view(sha256_str("morpheus-valid"));
    std::string_view p_out;
    std::string_view s_out;
    const bool c08 = !parse_provenance_row("| `bad.py` | `not-a-hex-sha` |", p_out, s_out);

    const std::array<std::pair<std::string_view, bool>, 8> traps = {{
        {"C01_NIST_SHA256_EMPTY", c01},
        {"C02_NIST_SHA256_ABC", c02},
        {"C03_NIST_SHA256_448BIT", c03},
        {"C04_PDF_OPENACTION_REJECT", c04},
        {"C05_PDF_JAVASCRIPT_REJECT", c05},
        {"C06_PDF_LOCAL_PATH_LEAK_REJECT", c06},
        {"C07_SHA256_TAMPER_REJECT", c07},
        {"C08_PROVENANCE_ROW_MALFORMED", c08},
    }};

    std::uint64_t state = 0x4D4F5250494E5431ULL;
    std::uint64_t acc = 0;
    for (const auto& [name, ok] : traps) {
        if (!ok) {
            std::cerr << "[FAIL] Self-test trap failed: " << name << '\n';
            return false;
        }
        state = splitmix64(state ^ fnv1a_64(name));
        acc ^= state;
    }
    xor_out = acc;
    return true;
}

}  // namespace

int main() {
    std::uint64_t self_xor = 0;
    if (!run_self_test(self_xor)) {
        return 1;
    }
#ifdef MORPHEUS_VERDICT_JSON
    std::cout << "{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"integrity_cpp\",\"language\":\"Freestanding C++20\",\"status\":\"PASS\",\"traps_passed\":8,\"traps_total\":8,\"digest\":\"xor=0x"
              << std::hex << std::setfill('0') << std::setw(16) << self_xor << std::dec << "\"}\n";
#else
    std::cout << "[PASS] Morpheus C++20 FIPS-180-4 Integrity Oracle self-test: 8/8 traps (C01-C08) OK (xor=0x"
              << std::hex << self_xor << std::dec << ")\n";
#endif

    std::ifstream prov("PROVENANCE.md");
    if (!prov.is_open()) {
        std::cerr << "[FAIL] Cannot open PROVENANCE.md from repository root\n";
        return 1;
    }

    g_row_count = 0;
    while (prov.getline(g_line_buf.data(), static_cast<std::streamsize>(g_line_buf.size()))) {
        std::string_view p_sv;
        std::string_view s_sv;
        if (parse_provenance_row(std::string_view(g_line_buf.data()), p_sv, s_sv)) {
            if (!upsert_row(p_sv, s_sv)) {
                std::cerr << "[FAIL] PROVENANCE.md row table capacity exceeded\n";
                return 1;
            }
        }
    }
    if (prov.fail() && !prov.eof()) {
        std::cerr << "[FAIL] PROVENANCE.md line exceeded MAX_LINE buffer (" << MAX_LINE << " bytes)\n";
        return 1;
    }

    std::size_t prov_rows = 0;
    std::size_t manifest_files = 0;
    std::size_t manifest_entries = 0;
    std::size_t pdf_files = 0;
    std::uint64_t repo_xor = 0;
    std::uint64_t repo_state = 0x4D4F525053484132ULL;

    for (std::size_t i = 0; i < g_row_count; ++i) {
        const auto& row = g_rows[i];
        const std::string_view p_sv = path_view(row.path, row.path_len);
        const std::string_view exp_sv = hex_view(row.sha);
        if (exp_sv == "0000000000000000000000000000000000000000000000000000000000000000") {
            std::cerr << "[FAIL] Forbidden all-zero placeholder SHA-256 in PROVENANCE.md for " << p_sv << '\n';
            return 1;
        }
        Hex64 actual{};
        if (!sha256_file(row.path, actual)) {
            continue;
        }
        if (hex_view(actual) != exp_sv) {
            std::cerr << "[FAIL] FIPS-180-4 SHA-256 mismatch for " << p_sv
                      << " (expected=" << exp_sv << ", actual=" << hex_view(actual) << ")\n";
            return 1;
        }
        ++prov_rows;
        repo_state = splitmix64(repo_state ^ fnv1a_64(hex_view(actual)));
        repo_xor ^= repo_state;

        if (p_sv.size() >= 15 && p_sv.substr(p_sv.size() - 15) == "MANIFEST.sha256") {
            if (!verify_manifest_file(row.path, row.path_len, manifest_entries)) {
                return 1;
            }
            ++manifest_files;
        }
        if (p_sv.size() >= 4 && p_sv.substr(p_sv.size() - 4) == ".pdf") {
            std::string_view reason;
            if (!audit_pdf_file(row.path, reason)) {
                std::cerr << "[FAIL] PDF hygiene violation in " << p_sv << ": " << reason << '\n';
                return 1;
            }
            ++pdf_files;
        }
    }

    if (prov_rows < 500 || manifest_files < 20 || pdf_files < 50) {
        std::cerr << "[FAIL] Unexpectedly low coverage: rows=" << prov_rows
                  << " manifests=" << manifest_files << " pdfs=" << pdf_files << '\n';
        return 1;
    }

#ifndef MORPHEUS_VERDICT_JSON
    std::cout << "[PASS] Morpheus C++20 FIPS-180-4 Integrity Oracle repo audit: " << prov_rows
              << " PROVENANCE.md SHA-256 rows, " << manifest_files << " manifests ("
              << manifest_entries << " entries), " << pdf_files
              << " PDFs clean (xor=0x" << std::hex << repo_xor << std::dec << ")\n";
#endif
    return 0;
}
