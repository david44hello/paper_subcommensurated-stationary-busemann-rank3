# Cryptographic Timestamp Proof — paper_subcommensurated-stationary-busemann-rank3 (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_subcommensurated-stationary-busemann-rank3 (v2)`
- **Proof Package Generated:** `2026-12-26 00:25:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `328027969a3d582000a515e56838f3dd4c51fa0f03339a282183bf2d4accf7f7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 00:25:24 UTC** (signed by DigiCert, serial `0xD37D78CB1BFBBAD5A85B3FE5DC5DB550`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 00:25 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `subcommensurated_stationary_busemann_rank3.pdf` | 634,379 | `46d7ff354cb6ecf21c867531d98fc8fa5373e75d46d437077a8875298c837505` |
| `subcommensurated_stationary_busemann_rank3.tex` | 124,060 | `83357ba063c28dac25dc93d15e485a6259db8a9b13df4af35397c6c933f314db` |
| `subcommensurated_stationary_busemann_rank3_source.zip` | 37,370 | `c0d3c0135600883fe2a73aa153d4e53565454f60a72c74c884fd9ff22d6997ed` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `328027969a3d582000a515e56838f3dd4c51fa0f03339a282183bf2d4accf7f7`) at **`2026-12-26 00:25:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `subcommensurated_stationary_busemann_rank3.pdf.tsr` certifies `subcommensurated_stationary_busemann_rank3.pdf` (SHA-256 `46d7ff354cb6ecf21c867531d98fc8fa5373e75d46d437077a8875298c837505`) at **`2026-12-26 00:25:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `328027969a3d582000a515e56838f3dd4c51fa0f03339a282183bf2d4accf7f7`) — **Pending Bitcoin confirmation — submitted 2026-12-26 00:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `subcommensurated_stationary_busemann_rank3.pdf.ots` certifies `subcommensurated_stationary_busemann_rank3.pdf` (SHA-256 `46d7ff354cb6ecf21c867531d98fc8fa5373e75d46d437077a8875298c837505`) — **Pending Bitcoin confirmation — submitted 2026-12-26 00:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25643327
- **GitHub:** https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25643327`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_subcommensurated-stationary-busemann-rank3 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `subcommensurated_stationary_busemann_rank3.pdf` and `subcommensurated_stationary_busemann_rank3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
