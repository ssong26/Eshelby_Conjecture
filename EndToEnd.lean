import KernelBridge
import InteriorAffine

/-! # End-to-end V4 rigidity directly from `LeanSolid.Elastostatics.Eshelby.kelvinRegionField`

Connects `KernelBridge.kelvinRegionField_eq_vField` and `InteriorAffine.rigidity_of_vField_affine`
to state the V4 Eshelby rigidity theorem directly in terms of `LeanSolid`'s existing
`kelvinRegionField` and Lamé parameters `(lam, mu)` with axisymmetric eigenstress
`diag(k₁, k₁, k₃)`.

Only two elasticity inputs remain at the boundary of this theorem:
1. `hΩ_aff`: the inclusion's own `kelvinRegionField Ω lam mu ε` is affine on `Ω`
   (the uniform-strain hypothesis of the Eshelby conjecture, integrated on connected `Ω`).
2. `hE_aff`: for any enclosing open ellipsoid `openQuad c H`, `kelvinRegionField (openQuad c H) lam mu ε`
   is affine on `openQuad c H` (the forward Eshelby theorem for general rotated ellipsoids;
   `LeanSolid` already proves this for axis-aligned `Ellipsoid` in `InteriorStress.lean` /
   `KelvinContinuity.lean`, so lifting via `O(3)`-equivariance of `kelvinVolumeDisplacement`
   will close it completely).
-/

open MeasureTheory Filter Set Matrix
open LeanSolid.Elastostatics.Eshelby
open scoped Topology
noncomputable section
namespace GeminiEshelbyV4

/-- Translation invariance of `Pole.conv`: shifting the set by `c0` shifts the convolution. -/
theorem conv_indicator_shift (s : Set V) (f : V → ℝ) (c0 x : V) :
    Pole.conv ((JohnV4.shift s c0).indicator (1 : V → ℝ)) f x =
      Pole.conv (s.indicator (1 : V → ℝ)) f (x + c0) := by
  unfold Pole.conv
  have h1 : ∀ y, f (x - y) * (JohnV4.shift s c0).indicator (1 : V → ℝ) y =
      f ((x + c0) - (y + c0)) * s.indicator (1 : V → ℝ) (y + c0) := by
    intro y
    have hsub : x - y = (x + c0) - (y + c0) := by abel
    rw [hsub]
    by_cases hy : y + c0 ∈ s
    · have hy' : y ∈ JohnV4.shift s c0 := hy
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y ∉ JohnV4.shift s c0 := hy
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  simp_rw [h1]
  exact integral_add_right_eq_self (μ := (volume : Measure V))
    (fun z => f ((x + c0) - z) * s.indicator (1 : V → ℝ) z) c0

/-- Difference of `vField` for `s ⊆ t` equals `vField` of the gap `t \ s`. -/
theorem vField_sdiff {s t : Set V} (hs_m : MeasurableSet s) (hs_b : Bornology.IsBounded s)
    (ht_m : MeasurableSet t) (ht_b : Bornology.IsBounded t) (hsub : s ⊆ t)
    (ν c : ℝ) (x : V) (j : J) :
    vField ν c ((t \ s).indicator (1 : V → ℝ)) x j =
      vField ν c (t.indicator (1 : V → ℝ)) x j - vField ν c (s.indicator (1 : V → ℝ)) x j := by
  have hρs := indicator_density hs_m hs_b
  have hρt := indicator_density ht_m ht_b
  have hind (y : V) : (t \ s).indicator (1 : V → ℝ) y =
      t.indicator (1 : V → ℝ) y - s.indicator (1 : V → ℝ) y := by
    by_cases hys : y ∈ s
    · have hyt : y ∈ t := hsub hys
      simp [Set.indicator_of_mem hys, Set.indicator_of_mem hyt,
        Set.indicator_of_notMem (show y ∉ t \ s from fun h => h.2 hys)]
    · by_cases hyt : y ∈ t
      · simp [Set.indicator_of_notMem hys, Set.indicator_of_mem hyt,
          Set.indicator_of_mem (show y ∈ t \ s from ⟨hyt, hys⟩)]
      · simp [Set.indicator_of_notMem hys, Set.indicator_of_notMem hyt,
          Set.indicator_of_notMem (show y ∉ t \ s from fun h => hyt h.1)]
  have hconv_diff {g : V → ℝ} (hg : LocallyIntegrable g volume) :
      Pole.conv ((t \ s).indicator (1 : V → ℝ)) g x =
        Pole.conv (t.indicator (1 : V → ℝ)) g x - Pole.conv (s.indicator (1 : V → ℝ)) g x := by
    unfold Pole.conv
    rw [← integral_sub (Pole.absolute hρt hg x) (Pole.absolute hρs hg x)]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [hind y, mul_sub]
  unfold vField BField
  rw [hconv_diff (Pole.bLI c j), hconv_diff Pole.fLI]
  ring

/-- End-to-end Eshelby rigidity theorem stated directly in terms of `LeanSolid`'s
    `kelvinRegionField`, Lamé parameters `(lam, mu)`, and axisymmetric eigenstress
    `diag(k₁, k₁, k₃)`. -/
theorem eshelby_v4_rigidity_of_kelvin {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (lam mu k₁ k₃ : ℝ) (ε : M)
    (hstress : LeanSolid.LinearElasticity.stress lam mu ε = axisymStress k₁ k₃)
    (hμ : mu ≠ 0) (hlm : lam + mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (hk₁ : k₁ ≠ 0) (hk : k₃ - k₁ ≠ 0)
    (hl : 2 * (lam / (2 * (lam + mu))) ≤ k₃ / k₁)
    (hu : k₃ / k₁ ≤ 3 - 4 * (lam / (2 * (lam + mu))))
    (hΩ_aff : ∃ (MΩ : M) (mΩ : V), ∀ x ∈ Ω, kelvinRegionField Ω lam mu ε x = MΩ *ᵥ x + mΩ)
    (hE_aff : ∀ (c0 : V) (H : M), H.PosDef →
      ∃ (ME : M) (mE : V), ∀ x ∈ JohnV4.openQuad c0 H,
        kelvinRegionField (JohnV4.openQuad c0 H) lam mu ε x = ME *ᵥ x + mE) :
    ∃ (c : V) (H : M), H.PosDef ∧ Ω ⊆ JohnV4.openQuad c H ∧
      volume (JohnV4.openQuad c H \ Ω) = 0 ∧
      (Ω = interior (closure Ω) → Ω = JohnV4.openQuad c H) := by
  let ν := lam / (2 * (lam + mu))
  let r := k₃ / k₁
  have hr : r ≠ 1 := by
    intro h1
    apply hk
    have : k₃ = k₁ := (div_eq_one_iff_eq hk₁).mp h1
    linarith
  have h1ν : 1 - ν ≠ 0 := by
    have he : 1 - ν = (lam + 2 * mu) / (2 * (lam + mu)) := by
      dsimp only [ν]; field_simp; ring
    rw [he]
    exact div_ne_zero hLong (mul_ne_zero (by norm_num) hlm)
  have h12ν : 1 - 2 * ν ≠ 0 := by
    have he : 1 - 2 * ν = mu / (lam + mu) := by
      dsimp only [ν]; field_simp; ring
    rw [he]
    exact div_ne_zero hμ hlm
  let Cstar := -(k₃ - k₁) / (2 * mu * (1 - ν))
  have hCstar : Cstar ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hk) (mul_ne_zero (mul_ne_zero (by norm_num) hμ) h1ν)
  have hc_eq : k₁ * (1 - 2 * ν) / (k₃ - k₁) = (1 - 2 * ν) / (r - 1) :=
    V4.material k₁ k₃ ν hk₁
  refine rigidity_of_vField_affine ho hb hconn hne ν r hr hl hu h1ν h12ν ?_
  intro D
  obtain ⟨MΩ, mΩ, hΩ⟩ := hΩ_aff
  obtain ⟨ME, mE, hE⟩ := hE_aff D.c D.H D.pd
  have hE_open : IsOpen (JohnV4.openQuad D.c D.H) := JohnV4.openQ D.c D.H
  have hE_bdd : Bornology.IsBounded (JohnV4.openQuad D.c D.H) := by
    have hcomp : IsCompact (JohnV4.closedQuad D.c D.H) := by
      have heq : JohnV4.closedQuad D.c D.H = (fun z => z + D.c) '' JohnV4.closedQuad 0 D.H := by
        ext x
        simp only [JohnV4.closedQuad, sub_zero, mem_ofPred_eq, mem_image]
        constructor
        · intro hx; exact ⟨x - D.c, hx, sub_add_cancel x D.c⟩
        · rintro ⟨z, hz, rfl⟩; simpa using hz
      rw [heq]
      have h0 : IsCompact (JohnV4.closedQuad 0 D.H) := by
        open scoped MatrixOrder in
        obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp D.pd.posSemidef.nonneg
        have hEq : D.H = Aᵀ * A := by simpa [Matrix.star_eq_conjTranspose] using hA
        have hdet : A.det ≠ 0 := by
          intro h0
          have hp := D.pd.det_pos
          rw [hEq, det_mul, h0, mul_zero] at hp
          exact lt_irrefl _ hp
        have hu' := isUnit_iff_ne_zero.mpr hdet
        have himg : JohnV4.closedQuad 0 D.H =
            (fun z => A⁻¹ *ᵥ z) '' {z : V | JohnV4.normSq z ≤ 1} := by
          ext x
          simp only [JohnV4.closedQuad, sub_zero, mem_ofPred_eq, mem_image, hEq, JohnV4.gram]
          constructor
          · intro hx
            exact ⟨A *ᵥ x, hx, by rw [mulVec_mulVec, nonsing_inv_mul A hu', one_mulVec]⟩
          · rintro ⟨z, hz, rfl⟩
            rwa [mulVec_mulVec, mul_nonsing_inv A hu', one_mulVec]
        rw [himg]
        have hballC : IsCompact {z : V | JohnV4.normSq z ≤ 1} :=
          (isCompact_Icc (a := (-1 : V)) (b := 1)).of_isClosed_subset
            (isClosed_le JohnV4.contSq continuous_const) (fun z hz => JohnV4.coordBound z hz)
        exact hballC.image (JohnV4.mvCont A⁻¹)
      exact h0.image (continuous_id.add continuous_const)
    exact hcomp.isBounded.subset fun x hx => (show (x - D.c) ⬝ᵥ (D.H *ᵥ (x - D.c)) < 1 from hx).le
  have hshift_ell : JohnV4.shift (JohnV4.openQuad D.c D.H) D.c = V4.ell D.H := by
    ext x
    simp [JohnV4.shift, JohnV4.openQuad, V4.ell]
  have hshift_sub : JohnV4.shift Ω D.c ⊆ V4.ell D.H := fun x hx => D.inside x hx
  have hshift_Ω_open : IsOpen (JohnV4.shift Ω D.c) := ho.preimage (continuous_id.add continuous_const)
  have hshift_Ω_bdd : Bornology.IsBounded (JohnV4.shift Ω D.c) := by
    have heq : JohnV4.shift Ω D.c = (fun x => x - D.c) '' Ω := by
      ext x
      simp only [JohnV4.shift, mem_ofPred_eq, mem_image]
      constructor
      · intro hx; exact ⟨x + D.c, hx, add_sub_cancel_right x D.c⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [heq]
    exact (hb.isCompact_closure.image (continuous_id.sub continuous_const)).isBounded.subset
      (Set.image_mono subset_closure)
  have hell_bdd : Bornology.IsBounded (V4.ell D.H) := by
    rw [← hshift_ell]
    have heq : JohnV4.shift (JohnV4.openQuad D.c D.H) D.c =
        (fun x => x - D.c) '' JohnV4.openQuad D.c D.H := by
      ext x
      simp only [JohnV4.shift, mem_ofPred_eq, mem_image]
      constructor
      · intro hx; exact ⟨x + D.c, hx, add_sub_cancel_right x D.c⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [heq]
    exact (hE_bdd.isCompact_closure.image (continuous_id.sub continuous_const)).isBounded.subset
      (Set.image_mono subset_closure)
  let M0 : M := Cstar⁻¹ • (ME - MΩ)
  let m0 : V := Cstar⁻¹ • ((ME - MΩ) *ᵥ D.c + (mE - mΩ))
  refine ⟨M0, m0, fun x hx => ?_⟩
  funext j
  have hdiff := vField_sdiff hshift_Ω_open.measurableSet hshift_Ω_bdd
    (V4.openEll D.H).measurableSet hell_bdd hshift_sub ν ((1 - 2 * ν) / (r - 1)) x j
  rw [hdiff]
  have hshift_v (s : Set V) :
      vField ν ((1 - 2 * ν) / (r - 1)) ((JohnV4.shift s D.c).indicator (1 : V → ℝ)) x j =
        vField ν ((1 - 2 * ν) / (r - 1)) (s.indicator (1 : V → ℝ)) (x + D.c) j := by
    unfold vField BField
    rw [conv_indicator_shift s (Pole.b _ j) D.c x,
      conv_indicator_shift s Pole.f D.c x]
  rw [← hshift_ell, hshift_v (JohnV4.openQuad D.c D.H), hshift_v Ω]
  have hKE := kelvinRegionField_eq_vField hE_open.measurableSet hE_bdd lam mu k₁ k₃ ε hstress
    hμ hlm hLong hk (x + D.c) j
  have hKΩ := kelvinRegionField_eq_vField ho.measurableSet hb lam mu k₁ k₃ ε hstress
    hμ hlm hLong hk (x + D.c) j
  dsimp only at hKE hKΩ
  change kelvinRegionField (JohnV4.openQuad D.c D.H) lam mu ε (x + D.c) j =
    Cstar * vField ν (k₁ * (1 - 2 * ν) / (k₃ - k₁)) ((JohnV4.openQuad D.c D.H).indicator 1) (x + D.c) j at hKE
  change kelvinRegionField Ω lam mu ε (x + D.c) j =
    Cstar * vField ν (k₁ * (1 - 2 * ν) / (k₃ - k₁)) (Ω.indicator 1) (x + D.c) j at hKΩ
  rw [hc_eq] at hKE hKΩ
  have hxΩ : x + D.c ∈ Ω := hx
  have hxE : x + D.c ∈ JohnV4.openQuad D.c D.H := D.sub hxΩ
  have h1 := congrFun (hE (x + D.c) hxE) j
  have h2 := congrFun (hΩ (x + D.c) hxΩ) j
  rw [h1] at hKE
  rw [h2] at hKΩ
  have hsub_val :
      Cstar * (vField ν ((1 - 2 * ν) / (r - 1)) ((JohnV4.openQuad D.c D.H).indicator 1) (x + D.c) j -
        vField ν ((1 - 2 * ν) / (r - 1)) (Ω.indicator 1) (x + D.c) j) =
      (ME *ᵥ (x + D.c) + mE) j - (MΩ *ᵥ (x + D.c) + mΩ) j := by
    rw [mul_sub, ← hKE, ← hKΩ]
  have hrhs_val :
      ((ME *ᵥ (x + D.c) + mE) j - (MΩ *ᵥ (x + D.c) + mΩ) j) =
        Cstar * (M0 *ᵥ x + m0) j := by
    dsimp only [M0, m0]
    rw [smul_mulVec, sub_mulVec, sub_mulVec, mulVec_add, mulVec_add]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hCstar]
    ring
  rw [hrhs_val] at hsub_val
  exact mul_left_cancel₀ hCstar hsub_val

#print axioms conv_indicator_shift
#print axioms vField_sdiff
#print axioms eshelby_v4_rigidity_of_kelvin

end GeminiEshelbyV4
