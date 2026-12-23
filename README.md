# A partial result on the strong Eshelby conjecture

[![Verify Lean proof](https://github.com/ssong26/Eshelby_Conjecture/actions/workflows/verify.yml/badge.svg)](https://github.com/ssong26/Eshelby_Conjecture/actions/workflows/verify.yml)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25554554-blue)](https://doi.org/10.5281/zenodo.25554554)

**Lean source preparation date** — 20261221 (21 December 2026)

This repository contains a Lean formalization of Theorem 1 of *A partial result on the strong Eshelby conjecture for eigenstresses with two equal principal values*. The manuscript is included as [PDF](Eshelby_Conjecture.pdf) and [LaTeX source](Eshelby_Conjecture.tex).

## Result

Let Ω be a nonempty, bounded, connected open subset of three-dimensional space. Consider an isotropic elastic medium with shear modulus μ > 0, Poisson ratio −1 < ν < 1/2, and uniform eigenstress diag(k₁, k₁, k₃) with k₁ ≠ k₃. Set

$$
c = \frac{k_1(1-2\nu)}{k_3-k_1}.
$$

If the whole-space weak solution has square-integrable gradient and constant strain almost everywhere in Ω, and **c ≥ 1/2 or c ≤ −1**, then an open ellipsoid E contains Ω and E ∖ Ω has volume zero. If Ω is the interior of its closure, then Ω = E. This includes Lipschitz domains.

## Where to start

Read [WholeV4.paper](Rigidity.lean) for the statement in terms of weak derivatives and the equilibrium equation. The proof establishes uniqueness of the gradient and works directly with the difference between the fields of the enclosing ellipsoid and the inclusion. Some analytical steps therefore differ from the manuscript.

| Files | Role |
| --- | --- |
| [Rigidity](Rigidity.lean), [Uniqueness](Uniqueness.lean), [Harmonic](Harmonic.lean) | Weak formulation, gradient uniqueness, material parameters and final rigidity theorem |
| [MainTheorem](MainTheorem.lean), [WeakConstantStrain](WeakConstantStrain.lean), [RotatedEllipsoid](RotatedEllipsoid.lean) | Fourier solution, affine displacement and ellipsoids of arbitrary orientation |
| [EndToEnd](EndToEnd.lean), [InteriorAffine](InteriorAffine.lean), [KernelBridge](KernelBridge.lean) | Kelvin representation and the affine difference field |
| [Derivatives](Derivatives.lean), [PoleFix](PoleFix.lean), [Kernels](Kernels.lean), [Lines](Lines.lean), [Convolve](Convolve.lean) | Singular kernels, absolute convergence, differentiation and continuity |
| [Integrated](Integrated.lean), [Contact](Contact.lean), [John](John.lean), [Volume](Volume.lean), [Pull](Pull.lean), [Sep](Sep.lean), [Exist](Exist.lean), [Base](Base.lean) | Minimum-volume enclosing ellipsoid, contact decomposition and rigidity |

## Verification and environment

All 22 local modules passed Lean compilation with warnings treated as errors. The 43 declarations inspected with `#print axioms`, including `WholeV4.paper`, reported only `propext`, `Classical.choice` and `Quot.sound`. A GitHub Actions workflow repeats the compilation on a clean Linux machine, building LeanSolid from source at the pinned commit and using the official prebuilt Mathlib cache.

- Lean 4.36.0 and Mathlib v4.36.0
- [LeanSolid at commit 004f152d90463b6fc9932b7edadf3b8eefdae588](https://github.com/AI4Solid/LeanSolid/tree/004f152d90463b6fc9932b7edadf3b8eefdae588)

### Reproduce the check

With Git and elan installed, run the following Bash commands from the repository root on Linux or macOS. Use a fresh checkout with no local compiled modules. The commands build LeanSolid in a separate temporary directory and put all local compiled modules there as well.

```bash
set -eu
src="$PWD"
work="$(mktemp -d)"
git clone https://github.com/AI4Solid/LeanSolid.git "$work/LeanSolid"
cd "$work/LeanSolid"
git checkout --detach 004f152d90463b6fc9932b7edadf3b8eefdae588
lake exe cache get
lake build LeanSolid
export LEAN_PATH="$work/out:$(lake env printenv LEAN_PATH)"
export LEAN_BIN="$(elan which lean)"
mkdir "$work/out"
cd "$src"
for m in Base Exist Sep Pull Volume John Contact Integrated Convolve Lines \
  Kernels PoleFix KernelBridge InteriorAffine EndToEnd RotatedEllipsoid \
  WeakConstantStrain MainTheorem Harmonic Uniqueness Rigidity Derivatives
do
  "$LEAN_BIN" -DwarningAsError=true -o "$work/out/$m.olean" "$m.lean"
done
```

### Algebra check

`python check_paper_algebra.py` (requires SymPy) checks 22 algebraic identities used in the manuscript exactly. The final line, marked FAIL, is a control with a deliberately wrong sign. It is separate from the Lean proof.

## AI disclosure

GPT-6.3 Astra Light and Gemini Neon (medium) jointly produced the Lean formalization under the supervision of Siyuan Song. Siyuan Song checked that the formal statement `WholeV4.paper` and its definitions correspond to Theorem 1 of the manuscript, but did not review the proof scripts by hand. The verification results above refer to machine checking of the formal statements.

## Use and contact

The Lean source files and this README are licensed under the Apache License 2.0; see [LICENSE](LICENSE). The manuscript (PDF and LaTeX source) is licensed under the [Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0). If you use this work, please cite the archived version, which contains the manuscript and the Lean source:

> Song, S. (2026). *A partial result on the strong Eshelby conjecture for eigenstresses with two equal principal values* (Version 1.0.2). Zenodo. https://doi.org/10.5281/zenodo.25554554

Contact: [songsiyuanxjtu@gmail.com](mailto:songsiyuanxjtu@gmail.com)
