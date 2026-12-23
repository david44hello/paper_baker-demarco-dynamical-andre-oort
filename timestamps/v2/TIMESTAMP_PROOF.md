# Cryptographic Timestamp Proof — paper_baker-demarco-dynamical-andre-oort (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_baker-demarco-dynamical-andre-oort (v2)`
- **Proof Package Generated:** `2026-12-23 09:11:14 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `29f6a402fc507797ed8a204ddadea43c66c4bb697dfb7d330ef4d2e632f2e26c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:11:12 UTC** (signed by DigiCert, serial `0xD9ED62BBC03CB248254C3956A17CC0EB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:11 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `baker_demarco_dao_v2_frozen.pdf` | 831,612 | `dd40aaf5a9ca70571f24ecf07f916b7de7b9d3c98371ff1a3a7762168c78eb87` |
| `baker_demarco_dao_v2.tex` | 100,081 | `8be529b8c9fbba70b40e2931d486651cc48d040dac1ffd50b0464a79d1e7d70e` |
| `baker_demarco_dao_v2_source.zip` | 156,750 | `4be36f904175a880e6b1f222c5c959d614c8654fd11883c2f1cacfaa8a70d8d3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `29f6a402fc507797ed8a204ddadea43c66c4bb697dfb7d330ef4d2e632f2e26c`) at **`2026-12-23 09:11:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `baker_demarco_dao_v2_frozen.pdf.tsr` certifies `baker_demarco_dao_v2_frozen.pdf` (SHA-256 `dd40aaf5a9ca70571f24ecf07f916b7de7b9d3c98371ff1a3a7762168c78eb87`) at **`2026-12-23 09:11:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `29f6a402fc507797ed8a204ddadea43c66c4bb697dfb7d330ef4d2e632f2e26c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `baker_demarco_dao_v2_frozen.pdf.ots` certifies `baker_demarco_dao_v2_frozen.pdf` (SHA-256 `dd40aaf5a9ca70571f24ecf07f916b7de7b9d3c98371ff1a3a7762168c78eb87`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25558852
- **GitHub:** https://github.com/david44hello/paper_baker-demarco-dynamical-andre-oort/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25558852`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_baker-demarco-dynamical-andre-oort/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_baker-demarco-dynamical-andre-oort`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_baker-demarco-dynamical-andre-oort (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `baker_demarco_dao_v2_frozen.pdf` and `baker_demarco_dao_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
