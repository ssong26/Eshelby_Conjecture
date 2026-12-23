import EndToEnd
import RotatedEllipsoid
import WeakConstantStrain

/-! # Complete V4 Strong Eshelby Rigidity Theorem (under LeanSolid's Fourier/Kelvin weak solution)

Assembles:
- Codex's Stage 1 & 2 (`Contact.lean`, `John.lean`, `Integrated.lean`: John ellipsoid + contact rigidity)
- `PoleFix.lean` (Stage 3: Pole derivatives, continuous `BField` & `vField`, `V4.kernel` bridge)
- `KernelBridge.lean` (`LeanSolid.kelvinRegionField` = `Cstar * vField` pointwise on `ℝ³`)
- `InteriorAffine.lean` (`FieldData` constructed from affine `vField` on connected open `Ω`)
- `EndToEnd.lean` (rigidity directly in terms of `kelvinRegionField`)
- `RotatedEllipsoid.lean` (Puzzle 1: `O(3)`-equivariance + forward Eshelby for general `openQuad c H`)
- `WeakConstantStrain.lean` (Puzzle 2: a.e. constant weak strain of `fourierRegionEigenstrainDisplacement`
  on connected open `Ω` implies `kelvinRegionField Ω` is affine on `Ω`).

Scope note:
This closes V4 Theorem 1 completely for `LeanSolid`'s standard whole-space weak solution
`fourierRegionEigenstrainDisplacement` (which is uniquely represented continuously by
`kelvinRegionField`). Uniqueness among arbitrary `L⁶` tempered-distribution solutions
(eshelby_contact_v4.tex, line 56) is outside this module and documented separately in
`DELIVERY.md`.
-/

open MeasureTheory Filter Set Matrix
open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open scoped Topology
noncomputable section
namespace GeminiEshelbyV4

/-- **Strong Eshelby Rigidity (V4 Theorem 1, LeanSolid Fourier/Kelvin weak solution formulation).**

Let `Ω ⊂ ℝ³` be a nonempty bounded connected open set, `(lam, mu)` isotropic Lamé parameters
(`mu ≠ 0`, `lam + mu ≠ 0`, `lam + 2 * mu ≠ 0`), and `ε` a uniform eigenstrain whose isotropic
eigenstress is axisymmetric `diag(k₁, k₁, k₃)` with `k₁ ≠ 0`, `k₃ ≠ k₁`, and load ratio
`r = k₃ / k₁` in `[2ν, 3 - 4ν]` (where `ν = lam / (2 * (lam + mu))`).

If the weak strain of `LeanSolid`'s whole-space eigenstrain solution
`fourierRegionEigenstrainDisplacement` is almost everywhere equal to a constant matrix `E0`
on `Ω`, then there exists an open ellipsoid `openQuad c H` (`H.PosDef`) such that
`Ω ⊆ openQuad c H` and `volume (openQuad c H \ Ω) = 0`. In particular, if `Ω` is a regular
open set (`Ω = interior (closure Ω)`), then `Ω = openQuad c H`. -/
theorem eshelby_v4_strong_rigidity {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (lam mu k₁ k₃ : ℝ) (ε : M)
    (hstress : LeanSolid.LinearElasticity.stress lam mu ε = axisymStress k₁ k₃)
    (hμ : mu ≠ 0) (hlm : lam + mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (hk₁ : k₁ ≠ 0) (hk : k₃ - k₁ ≠ 0)
    (hl : 2 * (lam / (2 * (lam + mu))) ≤ k₃ / k₁)
    (hu : k₃ / k₁ ≤ 3 - 4 * (lam / (2 * (lam + mu))))
    (E0 : M)
    (hstrain :
      let hf : volume Ω ≠ ⊤ :=
        ne_top_of_le_ne_top hb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
      let U := fourierRegionEigenstrainDisplacement ho.measurableSet hf lam mu ε hμ hLong
      ∀ i j : Fin 3, (Sobolev.strain (U : Sobolev.G 3) i j : V → ℝ) =ᵐ[volume.restrict Ω]
        fun _ => E0 i j) :
    ∃ (c : V) (H : M), H.PosDef ∧ Ω ⊆ JohnV4.openQuad c H ∧
      volume (JohnV4.openQuad c H \ Ω) = 0 ∧
      (Ω = interior (closure Ω) → Ω = JohnV4.openQuad c H) :=
  eshelby_v4_rigidity_of_kelvin ho hb hconn hne lam mu k₁ k₃ ε hstress hμ hlm hLong hk₁ hk hl hu
    (kelvinRegionField_affine_of_weak_const_strain ho hb hconn hne lam mu ε hμ hLong E0 hstrain)
    (fun c0 H hp => kelvinRegionField_openQuad_affine c0 H hp lam mu ε hμ hLong)

#print axioms eshelby_v4_strong_rigidity

end GeminiEshelbyV4
