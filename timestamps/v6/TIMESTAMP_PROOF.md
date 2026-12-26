# Cryptographic Timestamp Proof — paper_serre-uniformity-abelian-surfaces (v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_serre-uniformity-abelian-surfaces (v6)`
- **Proof Package Generated:** `2026-12-26 23:40:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cdd575b4f22f6e89c1468f05ccbbd828310d86376d3143bd9b82c1c968dac040`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 23:40:22 UTC** (signed by DigiCert, serial `0x6D4F7E210012808FBAF89336663EFFD6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `serre_uniformity_abelian_surfaces_v6.pdf` | 717,610 | `a1a1f3e27485b82fb984986f376905224836a86c5eebad0dca7ffc8daf094403` |
| `serre_uniformity_abelian_surfaces_v6.tex` | 91,066 | `63f9495019672d882bae3654d84167304dd030f014614febca4d63eed449721e` |
| `serre_uniformity_abelian_surfaces_v6_source.zip` | 187,293 | `f1b35d90413b2d0188f77740928000328d7d83ad7f87eb44c6694ecae00e7cdf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cdd575b4f22f6e89c1468f05ccbbd828310d86376d3143bd9b82c1c968dac040`) at **`2026-12-26 23:40:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `serre_uniformity_abelian_surfaces_v6.pdf.tsr` certifies `serre_uniformity_abelian_surfaces_v6.pdf` (SHA-256 `a1a1f3e27485b82fb984986f376905224836a86c5eebad0dca7ffc8daf094403`) at **`2026-12-26 23:40:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cdd575b4f22f6e89c1468f05ccbbd828310d86376d3143bd9b82c1c968dac040`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `serre_uniformity_abelian_surfaces_v6.pdf.ots` certifies `serre_uniformity_abelian_surfaces_v6.pdf` (SHA-256 `a1a1f3e27485b82fb984986f376905224836a86c5eebad0dca7ffc8daf094403`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25670523
- **GitHub:** https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25670523`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/v6`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `serre_uniformity_abelian_surfaces_v6.pdf` and `serre_uniformity_abelian_surfaces_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
