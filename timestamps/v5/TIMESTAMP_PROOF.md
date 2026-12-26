# Cryptographic Timestamp Proof — paper_serre-uniformity-abelian-surfaces (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_serre-uniformity-abelian-surfaces (v5)`
- **Proof Package Generated:** `2026-12-26 01:12:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c64fa69447f416af2e368edc49f6baee6daecc9b4e2ee66cb55355c333e87022`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 01:12:22 UTC** (signed by DigiCert, serial `0x816D099F27A9315CAB2A367FD01CF060`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 01:12 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `serre_uniformity_abelian_surfaces.pdf` | 716,904 | `3d87e05d710f2b3d7fa5e79b0b4b0cdfebc54484c3277c062309ec8ebf8bb822` |
| `serre_uniformity_abelian_surfaces.tex` | 90,736 | `229ed1b7f26dbcf533f906d5a5c4a047ee1bfba8de7e90a601dec446326235ce` |
| `serre_uniformity_abelian_surfaces_source.zip` | 187,285 | `58ee4e9238020b67e47d9c275c2df4ce0b44d3c865fc1fd08d83f2ddea8cf29d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c64fa69447f416af2e368edc49f6baee6daecc9b4e2ee66cb55355c333e87022`) at **`2026-12-26 01:12:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `serre_uniformity_abelian_surfaces.pdf.tsr` certifies `serre_uniformity_abelian_surfaces.pdf` (SHA-256 `3d87e05d710f2b3d7fa5e79b0b4b0cdfebc54484c3277c062309ec8ebf8bb822`) at **`2026-12-26 01:12:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c64fa69447f416af2e368edc49f6baee6daecc9b4e2ee66cb55355c333e87022`) — **Pending Bitcoin confirmation — submitted 2026-12-26 01:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `serre_uniformity_abelian_surfaces.pdf.ots` certifies `serre_uniformity_abelian_surfaces.pdf` (SHA-256 `3d87e05d710f2b3d7fa5e79b0b4b0cdfebc54484c3277c062309ec8ebf8bb822`) — **Pending Bitcoin confirmation — submitted 2026-12-26 01:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25643917
- **GitHub:** https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25643917`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_serre-uniformity-abelian-surfaces`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_serre-uniformity-abelian-surfaces (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `serre_uniformity_abelian_surfaces.pdf` and `serre_uniformity_abelian_surfaces.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
