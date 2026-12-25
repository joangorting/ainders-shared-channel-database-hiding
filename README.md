# One shared channel can hide a whole database: exact delay, sharp rates, and rigidity — v1.0.0 Verification Package (Alpha5)

- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen)
- **Version:** `v1.0.0` (17 December 2026)
- **Zenodo DOI:** `https://doi.org/10.5281/zenodo.25334428`
- **GitHub Repository:** `https://github.com/joangorting/ainders-shared-channel-database-hiding`
- **Licensing:** Manuscript text (`main.pdf`, `main.tex`, `references.bib`) is licensed under CC BY 4.0; code and Lean 4.34.1 formalization (`check_alpha5_paper.py`, `lean_bundle/`) are licensed under MIT (`LICENSE`).

## Contents

- `main.pdf` (32 pages, deterministic Tectonic 0.17.0 on macOS arm64, 0 diagnostics, `SOURCE_DATE_EPOCH=1797379200`, `TZ=UTC`)
- `main.tex`, `references.bib` (17 cited references, DOIs checked against Crossref where available—including `BocciRapallo2019` `10.18409/jas.v10i1.65`; 0 missing, 0 uncited)
- `check_alpha5_paper.py` (standalone Python 3 standard-library verifier: recomputes the entries of Tables 1, 3, 4, and 5 and the formula values in Table 2; checks the Pasch contraction `120` / support `2560`, the fixed-channel counterexample `6/625`, the orientation/sign convention of `eq:alt-det` directly against its definition, the `(e+1)`-design Lagrange interpolation identity in Theorem 5(5), the generic recovery degrees in Proposition `prop:dichotomy`, the Section 7 counterexamples and regression witnesses—budget splitting, `(3,2,2)` boundary TV, fixed-`N` `kappa`, and positive boundary-stratum `c_2` at `(4,3,2)`—two finite-`h` Walsh variance comparisons for the specified slot assignment, the 56 cited Lean identifiers across all 15 modules, BibTeX hygiene, and deterministic Tectonic double-build. It does not verify the paper-only proofs or exploratory enumerations.)
- `lean_bundle/` (15 Lean 4.34.1 modules, 100% byte-identical to RC1–RC4: 274 theorems, 397 audited declarations, 0 `sorry`, 0 warnings, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, verified with `lake --wfail build Alpha5` and `lake env leanchecker -v --fresh Alpha5`; the paper-only proofs explicitly listed in Section 8 of `main.pdf` are outside this Lean bundle)
- `LICENSE`: MIT license for code and Lean formalization (manuscript text is licensed under CC BY 4.0).
- `SHA256SUMS.txt`: Manifest covering every shipped file in this archive.

## Verification

Verify file integrity:

    shasum -a 256 -c SHA256SUMS.txt

On the release platform (macOS arm64, Tectonic 0.17.0), run the full checker with strict byte-for-byte PDF comparison:

    python3 -I -S -B check_alpha5_paper.py --build

### Cross-platform PDF policy

One release platform (macOS arm64, Tectonic 0.17.0) is used for strict byte-for-byte comparison against the shipped `main.pdf`. On other platforms (such as Linux x86_64, where HarfBuzz/FreeType glyph positioning can differ slightly in horizontal `Td` coordinates), verify local two-build byte-identity, identical ordered `pdftotext -raw` tokens per page, and exact `pdftotext -layout` equivalence against the shipped `main.pdf`:

    python3 -I -S -B check_alpha5_paper.py --build --cross-platform

Do not raise tolerances or replace hashes automatically. Any `pdftotext -layout` difference on another platform requires visual inspection before acceptance.

### Lean 4.34.1 replay

Inside `lean_bundle/`:

    lake --wfail build Alpha5
    lake env leanchecker -v --fresh Alpha5

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
