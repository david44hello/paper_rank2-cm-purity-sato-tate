# Cryptographic Timestamp Proof — paper_rank2-cm-purity-sato-tate (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rank2-cm-purity-sato-tate (v2)`
- **Proof Package Generated:** `2026-12-23 02:21:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0ad0c5747cd12dd3a44f0a07670bf3b1adf19ab60f666c0ce4d86cf91e1b8a37`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:21:12 UTC** (signed by DigiCert, serial `0x86C1A42079AB6A9CEEF0FBD7AD692948`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rank2_cm_purity_sato_tate_v2.pdf` | 585,460 | `d6718fd8113c6d310ea11ecb51c161110b37ba07a8e66a757a3d27648fb6d99e` |
| `rank2_cm_purity_sato_tate_v2_source.zip` | 40,551 | `6679cef1b92d026e89443ada78bdaaa3a1106f858b03efd516a41b5905e92209` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0ad0c5747cd12dd3a44f0a07670bf3b1adf19ab60f666c0ce4d86cf91e1b8a37`) at **`2026-12-23 02:21:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rank2_cm_purity_sato_tate_v2.pdf.tsr` certifies `rank2_cm_purity_sato_tate_v2.pdf` (SHA-256 `d6718fd8113c6d310ea11ecb51c161110b37ba07a8e66a757a3d27648fb6d99e`) at **`2026-12-23 02:21:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0ad0c5747cd12dd3a44f0a07670bf3b1adf19ab60f666c0ce4d86cf91e1b8a37`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rank2_cm_purity_sato_tate_v2.pdf.ots` certifies `rank2_cm_purity_sato_tate_v2.pdf` (SHA-256 `d6718fd8113c6d310ea11ecb51c161110b37ba07a8e66a757a3d27648fb6d99e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548883
- **GitHub:** https://github.com/david44hello/paper_rank2-cm-purity-sato-tate/releases/tag/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548883`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_rank2-cm-purity-sato-tate/releases/tag/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_rank2-cm-purity-sato-tate`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rank2_cm_purity_sato_tate_v2.pdf` and `rank2_cm_purity_sato_tate_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
