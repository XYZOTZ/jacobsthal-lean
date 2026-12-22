# Original private timestamp receipt (digest only)

The FreeTSA RFC 3161 response establishes that the SHA-256 digest below was timestamped on **2026-12-16 10:22:17.295 UTC** (serial 0x0AD7F95F). The corresponding original private signed manifest covers the archived research snapshot. The private manifest itself is withheld because it also contains unrelated research.

    82ad83cd02f44c8c56a29358605c0c5ed3e2534fc78f737eea634852fd6912fc

To verify the timestamp without disclosing the manifest:

    openssl ts -verify -digest 82ad83cd02f44c8c56a29358605c0c5ed3e2534fc78f737eea634852fd6912fc -in manifest.tsr -CAfile freetsa-root.pem

This proves the timestamp of the digest, not a public inclusion proof that these edited excerpts were present in the undisclosed original manifest. Relevant original sections were compared locally to the archived snapshot. No public publication on December 16 is claimed; the first public release of this supplement is December 22, 2026. The receipt does not timestamp subsequent Lean code or any later validation. Earlier public work, including the December 18 preprint cited in the main README, retains its public disclosure priority.

