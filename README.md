# Inverse scans and periodic collisions in left-permutive elementary cellular automata

**Supplement · v1.0.0**

How far along a row must we look to recover two neighbouring input cells after one update? The paper compares that question with the number of different inputs that produce the same output on a ring. The files here cover all sixteen left-permutive elementary rules.

[Download the exact release ZIP](https://github.com/Kvitorm/inverse-scans/releases/download/v1.0.0/inverse-scans-v1.0.0.zip) · [Release notes and SHA-256](https://github.com/Kvitorm/inverse-scans/releases/tag/v1.0.0)

## Reproduce the results

1. Check the ZIP’s SHA-256 against the release notes, then extract the files. The commands below use the root of the extracted tree unless a subdirectory is specified.
2. For finite examples follow the [data instructions](data/README.md). For instance, the six-cell ring has 8 missing outputs under Rule 45 and 12 under Rule 30.
3. To check the formal statements, follow the [Lean instructions](lean/README.md) with the locked dependencies. The [theorem index](theorems.json) points to declarations in the proof modules.

The 18 proof modules and the final import check compiled in a clean project using Lean 4.24.0 and the pinned, precompiled dependencies. No third-party software, dependency caches or precompiled objects are bundled.

With GNU coreutils, run `sha256sum -c MANIFEST.sha256` before building. Preserve the original line endings.

## Results and declarations

| Result | Main declarations in namespace PAP01 | Meaning |
|---|---|---|
| Theorem 1 | scanLaw, exactTail, expectedK, scanRateA, scanRateB | Four rational series, pair coalescence for fair independent output bits, means and nonlinear rates |
| Theorem 2 | fiberEquiv, walkEquiv, traceLaw, sizes, spectraA, spectraB | Ordered distinct tuples for each labelled ring, dimensions and characteristic polynomials |
| Theorem 3 | momentsA, momentsB, outsideHist, oddA, evenA, allB | Unnormalized factorial counts and the five histogram entries in increasing multiplicity |
| Theorem 4 | lossFormula, oddZero, ratesA, ratesB | Uniform input, base-two conditional entropy and root limits. Even widths use exponent 1/n with n the full width |
| Proposition 5 | affineHist, affineKernel, affineEntropy | Affine background including both constant masks |

The file theorems.json indexes 70 named theorems and two equivalence definitions by result, module and first source line. The proof sources and finite checks were developed using OpenAI systems, with project direction and methodology by Eirik Strøm. The formal scope excludes attribution and prose.

## Attribution and licences

Suggested citation for the supplement — Eirik Strøm (project direction and methodology), *Inverse scans and periodic collisions in left-permutive elementary cellular automata*, reproducibility supplement, v1.0.0. https://github.com/Kvitorm/inverse-scans/releases/tag/v1.0.0

The following terms apply to the original material to the extent rights can be granted.

| Material | Terms |
| --- | --- |
| Documentation, including the README files, and the theorem index | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |
| Lean and Python code and original project configuration | [Apache License 2.0](LICENSES/Apache-2.0.txt) |
| Generated finite outputs in `data/finite.json` and `data/certificates.json` | [CC0 1.0](LICENSES/CC0-1.0.txt) |

Please retain attribution to Eirik Strøm for the documentation and indicate changes when adapting it. Citation of the CC0 data is appreciated. Third-party software, dependency metadata and licence texts retain their own terms. The licence selected for the accompanying paper is CC BY 4.0.
