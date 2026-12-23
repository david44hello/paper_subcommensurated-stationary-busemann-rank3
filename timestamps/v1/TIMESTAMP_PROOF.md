# Cryptographic Timestamp Proof — paper_subcommensurated-stationary-busemann-rank3 (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_subcommensurated-stationary-busemann-rank3 (v1)`
- **Proof Package Generated:** `2026-12-23 10:29:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `70738816b9157c985cf7d5c5ec1c9945658b727bb592772d76858279acd54fa1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 10:29:17 UTC** (signed by DigiCert, serial `0x40CD393413370EAB9D7DFF8DD9ED6B34`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 10:29 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `subcommensurated_stationary_busemann_rank3_v1.pdf` | 634,369 | `61881459ed591a9ef4a561a29a0df72f82fdb8e9976339781527f73c91b9a2af` |
| `subcommensurated_stationary_busemann_rank3.tex` | 123,541 | `479878c1823fa5aaa038d1b5bfce1603935f1f8a1d00395fc440b430bc498447` |
| `subcommensurated_stationary_busemann_rank3_v1_source.zip` | 37,242 | `b72a90e120fd4088f8987e011526cb71e88e2904d486ad01b38d7ba3c0150725` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `70738816b9157c985cf7d5c5ec1c9945658b727bb592772d76858279acd54fa1`) at **`2026-12-23 10:29:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `subcommensurated_stationary_busemann_rank3_v1.pdf.tsr` certifies `subcommensurated_stationary_busemann_rank3_v1.pdf` (SHA-256 `61881459ed591a9ef4a561a29a0df72f82fdb8e9976339781527f73c91b9a2af`) at **`2026-12-23 10:29:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `70738816b9157c985cf7d5c5ec1c9945658b727bb592772d76858279acd54fa1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:29 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `subcommensurated_stationary_busemann_rank3_v1.pdf.ots` certifies `subcommensurated_stationary_busemann_rank3_v1.pdf` (SHA-256 `61881459ed591a9ef4a561a29a0df72f82fdb8e9976339781527f73c91b9a2af`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:29 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25561546
- **GitHub:** https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25561546`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `subcommensurated_stationary_busemann_rank3_v1.pdf` and `subcommensurated_stationary_busemann_rank3_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
