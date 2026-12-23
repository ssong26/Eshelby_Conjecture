import PoleFix
import LeanSolid.Elastostatics.Eshelby.KelvinContinuity

/-! # Exact bridge from `LeanSolid.Elastostatics.Eshelby.kelvinRegionField` to `Pole.vField`

Proves that for an axisymmetric eigenstress `τ = diag(k₁, k₁, k₃)` (`k₃ ≠ k₁`) and
isotropic Lamé parameters `(lam, mu)` (`mu ≠ 0`, `lam + mu ≠ 0`, `lam + 2 * mu ≠ 0`),
the existing `LeanSolid` Kelvin volume displacement `kelvinRegionField s lam mu ε`
is pointwise identical on all of `ℝ³` to `Cstar * vField ν c (s.indicator 1)`.
-/

open MeasureTheory Filter Set Matrix
open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open scoped Topology
noncomputable section
namespace GeminiEshelbyV4

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Axisymmetric diagonal polarization stress `diag(k₁, k₁, k₃)` (axis = coordinate 2). -/
def axisymStress (k₁ k₃ : ℝ) : M :=
  Matrix.of fun k l => if k = l then (if k = 2 then k₃ else k₁) else 0

theorem norm_toLp_eq_R (z : V) : ‖(WithLp.toLp 2 z : E)‖ = Pole.R z := by
  rw [PiLp.norm_eq_of_L2]
  simp only [Pole.R, Real.norm_eq_abs, sq_abs]

theorem norm_ofLp_eq_R (z : E) : ‖z‖ = Pole.R z.ofLp := by
  simpa using norm_toLp_eq_R z.ofLp

/-- Pointwise algebraic identity linking `LeanSolid`'s `kelvinPartial` contracted with
    an axisymmetric polarization stress `diag(k₁, k₁, k₃)` to the V4 kernels `Pole.b` and `Pole.f`. -/
theorem axisym_kelvinPartial_eq_vKernel (lam mu k₁ k₃ : ℝ)
    (hμ : mu ≠ 0) (hlm : lam + mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (hk : k₃ - k₁ ≠ 0)
    (z : E) (hz : z ≠ 0) (j : J) :
    let ν := lam / (2 * (lam + mu));
    let c := k₁ * (1 - 2 * ν) / (k₃ - k₁);
    let Cstar := -(k₃ - k₁) / (2 * mu * (1 - ν));
    -(∑ k : J, ∑ l : J, axisymStress k₁ k₃ k l * kelvinPartial lam mu z j k l) =
      Cstar * (Pole.b c j z.ofLp - (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.f z.ofLp) := by
  intro ν c Cstar
  have hR : 0 < Pole.R z.ofLp := Pole.rpos (by
    intro h0
    apply hz
    exact WithLp.ofLp_injective 2 h0)
  have hnorm : ‖z‖ = Pole.R z.ofLp := norm_ofLp_eq_R z
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1mν : 1 - ν ≠ 0 := by
    have he : 1 - ν = (lam + 2 * mu) / (2 * (lam + mu)) := by
      dsimp only [ν]; field_simp; ring
    rw [he]
    exact div_ne_zero hLong (mul_ne_zero (by norm_num) hlm)
  have hsum :
      (∑ k : J, ∑ l : J, axisymStress k₁ k₃ k l * kelvinPartial lam mu z j k l) =
        k₁ * kelvinPartial lam mu z j 0 0 +
        k₁ * kelvinPartial lam mu z j 1 1 +
        k₃ * kelvinPartial lam mu z j 2 2 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, axisymStress, Matrix.of_apply]
    fin_cases j <;> simp
  rw [hsum]
  rw [kelvinPartial_eq lam mu hz j 0 0, kelvinPartial_eq lam mu hz j 1 1,
    kelvinPartial_eq lam mu hz j 2 2, hnorm]
  have hRsq : (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 + (z.ofLp 2) ^ 2 = Pole.R z.ofLp ^ 2 := by
    have hnn : 0 ≤ ∑ i : J, (z.ofLp i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Pole.R, Real.sq_sqrt hnn, Fin.sum_univ_three]
  have hLong' : lam + mu * 2 ≠ 0 := by rwa [mul_comm mu 2]
  have hden : (lam + mu) * 2 - lam ≠ 0 := by
    have : (lam + mu) * 2 - lam = lam + 2 * mu := by ring
    rw [this]; exact hLong
  dsimp only [Cstar, c, ν, Pole.b, Pole.f]
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
       Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, sub_zero, mul_zero];
     field_simp [hμ, hlm, hLong, hLong', hk, hR.ne', hpi, hden];
     rw [← hRsq]; ring)

/-- Pointwise identity on all of `ℝ³`: `LeanSolid`'s `kelvinRegionField` for an
    axisymmetric eigenstress equals `Cstar * vField ν c (s.indicator 1)`. -/
theorem kelvinRegionField_eq_vField {s : Set V} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (lam mu k₁ k₃ : ℝ) (ε : M)
    (hstress : LeanSolid.LinearElasticity.stress lam mu ε = axisymStress k₁ k₃)
    (hμ : mu ≠ 0) (hlm : lam + mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (hk : k₃ - k₁ ≠ 0)
    (x : V) (j : J) :
    let ν := lam / (2 * (lam + mu))
    let c := k₁ * (1 - 2 * ν) / (k₃ - k₁)
    let Cstar := -(k₃ - k₁) / (2 * mu * (1 - ν))
    kelvinRegionField s lam mu ε x j =
      Cstar * vField ν c (s.indicator (1 : V → ℝ)) x j := by
  intro ν c Cstar
  have hρ := indicator_density hm hb
  unfold kelvinRegionField kelvinVolumeDisplacement
  rw [hstress]
  -- Move from `E` (`EuclideanSpace`) to `V` (`Vector 3`) via `coordinates`
  have ht := Sobolev.Domain.coordinates_measurePreservingOn (Sobolev.Domain.coordinates ⁻¹' s)
  rw [Set.image_preimage_eq _ Sobolev.Domain.coordinates.surjective] at ht
  have hmeas_int :
      (∫ y in Sobolev.Domain.coordinates ⁻¹' s,
        ∑ k, ∑ l, axisymStress k₁ k₃ k l *
          kelvinPartial lam mu (Sobolev.Domain.coordinates.symm x - y) j k l) =
      ∫ y in s,
        ∑ k, ∑ l, axisymStress k₁ k₃ k l *
          kelvinPartial lam mu
            (Sobolev.Domain.coordinates.symm x - Sobolev.Domain.coordinates.symm y) j k l := by
    have hc := ht.integral_comp Sobolev.Domain.coordinates.toHomeomorph.measurableEmbedding
      (fun y : V => ∑ k, ∑ l, axisymStress k₁ k₃ k l *
        kelvinPartial lam mu
          (Sobolev.Domain.coordinates.symm x - Sobolev.Domain.coordinates.symm y) j k l)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hc
  rw [hmeas_int, ← integral_neg]
  -- Rewrite the RHS `Cstar * vField` as a set integral over `s`
  have h1 : IntegrableOn (fun y => Pole.b c j (x - y)) s := by
    refine (Pole.absolute hρ (Pole.bLI c j) x).integrableOn.congr_fun (fun y hy => ?_) hm
    simp [Set.indicator_of_mem hy]
  have h2 : IntegrableOn (fun y => (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.f (x - y)) s := by
    refine ((Pole.absolute hρ Pole.fLI x).const_mul
      ((1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0))).integrableOn.congr_fun (fun y hy => ?_) hm
    simp [Set.indicator_of_mem hy]
  have hrhs :
      Cstar * vField ν c (s.indicator (1 : V → ℝ)) x j =
        ∫ y in s, Cstar * (Pole.b c j (x - y) -
          (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.f (x - y)) := by
    unfold vField BField Pole.conv
    rw [integral_const_mul, integral_sub h1 h2, integral_const_mul]
    congr 1
    congr 1
    · rw [← integral_indicator hm]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ s <;> simp [Set.indicator, hy]
    · congr 1
      rw [← integral_indicator hm]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ s <;> simp [Set.indicator, hy]
  rw [hrhs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((volume : Measure V).ae_ne x)] with y hy
  have hz : Sobolev.Domain.coordinates.symm x - Sobolev.Domain.coordinates.symm y ≠ 0 := by
    intro h0
    apply hy
    have hxy := sub_eq_zero.mp h0
    exact (Sobolev.Domain.coordinates.symm.injective hxy).symm
  have hof : (Sobolev.Domain.coordinates.symm x - Sobolev.Domain.coordinates.symm y).ofLp = x - y := by
    rfl
  have hid := axisym_kelvinPartial_eq_vKernel lam mu k₁ k₃ hμ hlm hLong hk _ hz j
  simpa only [hof] using hid

#print axioms axisym_kelvinPartial_eq_vKernel
#print axioms kelvinRegionField_eq_vField

end GeminiEshelbyV4
