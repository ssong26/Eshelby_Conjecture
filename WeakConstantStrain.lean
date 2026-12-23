import LeanSolid.Elastostatics.Eshelby.KelvinContinuity
import LeanSolid.Elastostatics.Sobolev.SchwartzGraph
import LeanSolid.LinearElasticity.Cartesian
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convex.Topology

/-! # Puzzle 2: From a.e. constant weak strain on connected open `Ω` to affine `kelvinRegionField`

Proves that if `U ∈ Sobolev.H10 univ` has a continuous representative `u : V → V`
(`u · i =ᵐ[volume] disp U i`) and its weak strain `Sobolev.strain U` is almost everywhere
equal to a constant matrix `E0` on a connected open set `Ω`, then `u` is affine on `Ω`.

Applied to `fourierRegionEigenstrainDisplacement` and `kelvinRegionField` (via
`fourierRegion_unique_continuous`), this eliminates the `hΩ_aff` hypothesis in
`EndToEnd.eshelby_v4_rigidity_of_kelvin`.
-/

open MeasureTheory Filter Set Metric Matrix ContinuousLinearMap
open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open scoped Topology ContDiff Convolution SchwartzMap LineDeriv
noncomputable section
namespace GeminiEshelbyV4

local notation "E" => EuclideanSpace ℝ (Fin 3)
abbrev V3' := LeanSolid.Math.Vector 3
abbrev M3' := LeanSolid.Math.Tensor 3

/-! ## 1. Affine interpolation identity and gluing locally affine fields on connected open sets -/

/-- Any affine function `f x = a + W x` satisfies the finite-difference interpolation
    identity from `x0` and `x0 + t e_j`. -/
theorem affine_interp (a : V3') (W : V3' →L[ℝ] V3') (x0 x : V3') {t : ℝ} (ht : t ≠ 0) :
    (a + W x) = (a + W x0) +
      ∑ j : Fin 3, ((x j - x0 j) / t) • ((a + W (x0 + t • Pi.single j 1)) - (a + W x0)) := by
  have hx : x - x0 = ∑ j : Fin 3, (x j - x0 j) • (Pi.single j (1 : ℝ) : V3') := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hterm (j : Fin 3) :
      ((x j - x0 j) / t) • ((a + W (x0 + t • Pi.single j 1)) - (a + W x0)) =
        (x j - x0 j) • W (Pi.single j 1) := by
    rw [map_add, map_smul, add_sub_add_left_eq_sub, add_sub_cancel_left, smul_smul,
      div_mul_cancel₀ _ ht]
  simp_rw [hterm, ← map_smul, ← map_sum, ← hx, map_sub]
  abel

/-- A locally affine function on a connected open set is globally affine. -/
theorem affine_of_locally_affine {Ω : Set V3'} (hconn : IsPreconnected Ω)
    (hne : Ω.Nonempty) {u : V3' → V3'}
    (hloc : ∀ x ∈ Ω, ∃ (r : ℝ) (_ : 0 < r) (M0 : M3') (m0 : V3'),
      ball x r ⊆ Ω ∧ ∀ y ∈ ball x r, u y = M0 *ᵥ y + m0) :
    ∃ (M0 : M3') (m0 : V3'), ∀ x ∈ Ω, u x = M0 *ᵥ x + m0 := by
  -- Uniqueness of `(M, m)` on any nonempty open ball
  have huniq {z : V3'} {r : ℝ} (hr : 0 < r) {M1 M2 : M3'} {m1 m2 : V3'}
      (h1 : ∀ y ∈ ball z r, u y = M1 *ᵥ y + m1)
      (h2 : ∀ y ∈ ball z r, u y = M2 *ᵥ y + m2) : M1 = M2 ∧ m1 = m2 := by
    have hz : z ∈ ball z r := mem_ball_self hr
    have h0 : M1 *ᵥ z + m1 = M2 *ᵥ z + m2 := (h1 z hz).symm.trans (h2 z hz)
    have hM : M1 = M2 := by
      ext i j
      let t := r / 2
      have ht : 0 < t := half_pos hr
      have hzt : z + t • Pi.single j (1 : ℝ) ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht]
        have h1s : ‖(Pi.single j (1 : ℝ) : V3')‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro k
          by_cases hkj : k = j <;> simp [hkj]
        calc t * ‖(Pi.single j (1 : ℝ) : V3')‖ ≤ t * 1 := mul_le_mul_of_nonneg_left h1s ht.le
          _ < r := by dsimp only [t]; linarith
      have he := (h1 _ hzt).symm.trans (h2 _ hzt)
      have he_i := congrFun he i
      have h0_i := congrFun h0 i
      rw [mulVec_add, mulVec_smul, mulVec_single_one, mulVec_add, mulVec_smul,
        mulVec_single_one] at he_i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at he_i h0_i
      have hmul : t * M1 i j = t * M2 i j := by linarith
      exact mul_left_cancel₀ ht.ne' hmul
    refine ⟨hM, ?_⟩
    rw [hM] at h0
    exact add_left_cancel h0
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨r0, hr0, M0, m0, hsub0, hball0⟩ := hloc x0 hx0
  refine ⟨M0, m0, ?_⟩
  let S1 := {x ∈ Ω | ∃ r > 0, ball x r ⊆ Ω ∧ ∀ y ∈ ball x r, u y = M0 *ᵥ y + m0}
  let S2 := {x ∈ Ω | ∃ r > 0, ∃ M1 m1, (M1 ≠ M0 ∨ m1 ≠ m0) ∧
    ball x r ⊆ Ω ∧ ∀ y ∈ ball x r, u y = M1 *ᵥ y + m1}
  have hO1 : IsOpen S1 := isOpen_iff_mem_nhds.mpr fun x ⟨_, r, hr, hsub, haff⟩ =>
    Filter.mem_of_superset (ball_mem_nhds x hr) fun y hy => by
      obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
      exact ⟨hsub hy, δ, hδ, hδsub.trans hsub, fun z hz => haff z (hδsub hz)⟩
  have hO2 : IsOpen S2 := isOpen_iff_mem_nhds.mpr fun x ⟨_, r, hr, M1, m1, hneM, hsub, haff⟩ =>
    Filter.mem_of_superset (ball_mem_nhds x hr) fun y hy => by
      obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
      exact ⟨hsub hy, δ, hδ, M1, m1, hneM, hδsub.trans hsub, fun z hz => haff z (hδsub hz)⟩
  have hcov : Ω ⊆ S1 ∪ S2 := fun x hx => by
    obtain ⟨r, hr, M1, m1, hsub, haff⟩ := hloc x hx
    by_cases hEq : M1 = M0 ∧ m1 = m0
    · exact Or.inl ⟨hx, r, hr, hsub, fun y hy => by rw [haff y hy, hEq.1, hEq.2]⟩
    · rw [not_and_or] at hEq
      exact Or.inr ⟨hx, r, hr, M1, m1, hEq, hsub, haff⟩
  have hdisj : Disjoint (Ω ∩ S1) (Ω ∩ S2) := Set.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨_, _, r1, hr1, _, haff1⟩ := h1
    obtain ⟨_, _, r2, hr2, M1, m1, hneM, _, haff2⟩ := h2
    let r := min r1 r2
    have hr : 0 < r := lt_min hr1 hr2
    have hEq := huniq hr (fun y hy => haff1 y (ball_subset_ball (min_le_left _ _) hy))
      (fun y hy => haff2 y (ball_subset_ball (min_le_right _ _) hy))
    rcases hneM with hM | hm
    · exact hM hEq.1.symm
    · exact hm hEq.2.symm
  have hne1 : (Ω ∩ S1).Nonempty := ⟨x0, hx0, hx0, r0, hr0, hsub0, hball0⟩
  intro x hx
  by_cases hx1 : x ∈ S1
  · obtain ⟨_, r, hr, _, haff⟩ := hx1
    exact haff x (mem_ball_self hr)
  · exfalso
    have hx2 : x ∈ S2 := (hcov hx).resolve_left hx1
    obtain ⟨z, hzΩ, hz1, hz2⟩ := hconn S1 S2 hO1 hO2 hcov hne1 ⟨x, hx, hx2⟩
    exact Set.disjoint_left.mp hdisj ⟨hzΩ, hz1⟩ ⟨hzΩ, hz2⟩

/-! ## 2. Smooth mollifier on `V3` lifted from `ContDiffBump (0 : E)` -/

private def bumpV (φ : ContDiffBump (0 : E)) (z : V3') : ℝ :=
  φ.normed volume (WithLp.toLp 2 z)

private theorem contDiff_bumpV (φ : ContDiffBump (0 : E)) : ContDiff ℝ ∞ (bumpV φ) :=
  φ.contDiff_normed.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff

private theorem hasCompactSupport_bumpV (φ : ContDiffBump (0 : E)) :
    HasCompactSupport (bumpV φ) := by
  have hcomp : IsCompact (closedBall (0 : V3') φ.rOut) := isCompact_closedBall 0 φ.rOut
  refine HasCompactSupport.intro hcomp fun z hz => ?_
  have hgt : φ.rOut < ‖(WithLp.toLp 2 z : E)‖ := by
    have h1 : φ.rOut < ‖z‖ := by
      simpa [mem_closedBall, dist_zero_right] using hz
    have h2 : ‖z‖ ≤ ‖(WithLp.toLp 2 z : E)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      exact PiLp.norm_apply_le (WithLp.toLp 2 z : E) i
    exact h1.trans_le h2
  have hnot : (WithLp.toLp 2 z : E) ∉ Function.support (φ.normed volume) := by
    rw [φ.support_normed_eq, mem_ball, dist_zero_right]
    exact not_lt.mpr hgt.le
  exact Function.notMem_support.mp hnot

private theorem integral_bumpV (φ : ContDiffBump (0 : E)) : ∫ z : V3', bumpV φ z = 1 := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : V3' → E) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hme : MeasurableEmbedding (WithLp.toLp 2 : V3' → E) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.measurableEmbedding
  have h := hmp.integral_comp hme (φ.normed volume)
  unfold bumpV
  rw [h, φ.integral_normed]

private theorem bumpV_eq_zero_of_norm_ge (φ : ContDiffBump (0 : E)) {z : V3'}
    (hz : φ.rOut ≤ ‖z‖) : bumpV φ z = 0 := by
  have h2 : ‖z‖ ≤ ‖(WithLp.toLp 2 z : E)‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact PiLp.norm_apply_le (WithLp.toLp 2 z : E) i
  have hnot : (WithLp.toLp 2 z : E) ∉ Function.support (φ.normed volume) := by
    rw [φ.support_normed_eq, mem_ball, dist_zero_right]
    exact not_lt.mpr (hz.trans h2)
  exact Function.notMem_support.mp hnot

/-- Mollification of a scalar field `f : V3' → ℝ` by `bumpV φ`. -/
private def mollS (φ : ContDiffBump (0 : E)) (f : V3' → ℝ) (x : V3') : ℝ :=
  (bumpV φ ⋆[lsmul ℝ ℝ, volume] f) x

private theorem contDiff_mollS (φ : ContDiffBump (0 : E)) {f : V3' → ℝ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (mollS φ f) :=
  (hasCompactSupport_bumpV φ).contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_bumpV φ) hf

private theorem partialDeriv_conv_eq_weak {U : Sobolev.G 3}
    (hU : U ∈ Sobolev.H10 (Set.univ : Set V3'))
    {ψ : V3' → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (i j : Fin 3) (x : V3') :
    LeanSolid.Math.partialDeriv (ψ ⋆[lsmul ℝ ℝ, volume] (Sobolev.disp U i : V3' → ℝ)) j x =
      ∫ y : V3', ψ (x - y) * (Sobolev.grad U i j : V3' → ℝ) y := by
  let f : V3' → ℝ := (Sobolev.disp U i : V3' → ℝ)
  have hloc : LocallyIntegrable f volume :=
    (Lp.memLp (Sobolev.disp U i)).locallyIntegrable fact_one_le_two_ennreal.elim
  let v : V3' := Pi.single j 1
  -- Step 1: `partialDeriv (ψ ⋆ f) j x` is the directional derivative at `t = 0` along `x + t • v`
  have hdiff_conv : DifferentiableAt ℝ (ψ ⋆[lsmul ℝ ℝ, volume] f) x :=
    (hsupp.contDiff_convolution_left (lsmul ℝ ℝ) hψ hloc).differentiable (by simp) x
  have hd_lhs : HasDerivAt (fun t : ℝ => (ψ ⋆[lsmul ℝ ℝ, volume] f) (x + t • v))
      (LeanSolid.Math.partialDeriv (ψ ⋆[lsmul ℝ ℝ, volume] f) j x) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hdiff0 : HasFDerivAt (ψ ⋆[lsmul ℝ ℝ, volume] f)
        (fderiv ℝ (ψ ⋆[lsmul ℝ ℝ, volume] f) x) (x + (0 : ℝ) • v) := by
      simpa using hdiff_conv.hasFDerivAt
    have hcomp := hdiff0.comp_hasDerivAt 0 hline
    simpa [Function.comp_def, LeanSolid.Math.partialDeriv, v] using hcomp
  -- Step 2: Rewrite `(ψ ⋆ f) (x + t • v) = ∫ y, ψ (x + t • v - y) * f y` and differentiate under the integral
  have hconv_eq (t : ℝ) : (ψ ⋆[lsmul ℝ ℝ, volume] f) (x + t • v) =
      ∫ y : V3', ψ (x + t • v - y) * f y := by
    have hswap := integral_sub_left_eq_self
      (fun y : V3' => ψ (x + t • v - y) * f y) volume (x + t • v)
    rw [← hswap]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp [lsmul_apply, smul_eq_mul, sub_sub_cancel]
  -- Compact set covering all `y` where `ψ (x + t • v - y)` or its derivative is nonzero for `|t| ≤ 1`
  let K : Set V3' := (fun p : ℝ × V3' => x + p.1 • v - p.2) '' (closedBall (0 : ℝ) 1 ×ˢ tsupport ψ)
  have hK : IsCompact K := ((isCompact_closedBall (0 : ℝ) 1).prod hsupp.isCompact).image
    (((continuous_const.add (continuous_fst.smul continuous_const))).sub continuous_snd)
  have hcont_dψ : Continuous (fun z : V3' => fderiv ℝ ψ z v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont_dψ.continuousOn
  let M' := max M 0
  have hM' : ∀ z, ‖fderiv ℝ ψ z v‖ ≤ M' := fun z => by
    by_cases hz : z ∈ tsupport ψ
    · exact (hM z hz).trans (le_max_left _ _)
    · have h0 : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hz (tsupport_fderiv_subset ℝ h))
      simp [h0, M']
  have hbound_int : Integrable (K.indicator (fun y => M' * ‖f y‖)) :=
    (integrable_indicator_iff hK.measurableSet).mpr
      ((hloc.integrableOn_isCompact hK).norm.const_mul M')
  have hd_rhs : HasDerivAt (fun t : ℝ => ∫ y : V3', ψ (x + t • v - y) * f y)
      (∫ y : V3', (fderiv ℝ ψ (x - y) v) * f y) 0 := by
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t y => ψ (x + t • v - y) * f y)
      (F' := fun t y => (fderiv ℝ ψ (x + t • v - y) v) * f y)
      (bound := K.indicator (fun y => M' * ‖f y‖))
      (s := ball (0 : ℝ) 1) (ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t =>
        ((show Continuous (fun y : V3' => ψ (x + t • v - y)) by fun_prop).aestronglyMeasurable.mul
          hloc.aestronglyMeasurable))
      (by
        have hc := hsupp.convolutionExists_left (lsmul ℝ ℝ) hψ.continuous hloc x
        have hc' : Integrable (fun y : V3' => ψ y * f (x - y)) := hc
        simpa [sub_sub_cancel] using hc'.comp_sub_left x)
      ((show Continuous (fun y : V3' => fderiv ℝ ψ (x + (0 : ℝ) • v - y) v) from
        hcont_dψ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hloc.aestronglyMeasurable)
      (Eventually.of_forall fun y t ht => by
        have ht1 : t ∈ closedBall (0 : ℝ) 1 := ball_subset_closedBall ht
        by_cases hmem : x + t • v - y ∈ tsupport ψ
        · have hyK : y ∈ K := ⟨(t, x + t • v - y), ⟨ht1, hmem⟩, sub_sub_cancel (x + t • v) y⟩
          rw [Set.indicator_of_mem hyK, norm_mul]
          exact mul_le_mul_of_nonneg_right (hM' _) (norm_nonneg _)
        · have h0 : fderiv ℝ ψ (x + t • v - y) = 0 := image_eq_zero_of_notMem_tsupport
            (fun h => hmem (tsupport_fderiv_subset ℝ h))
          rw [h0, zero_apply, zero_mul, norm_zero]
          by_cases hyK : y ∈ K
          · rw [Set.indicator_of_mem hyK]; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
          · rw [Set.indicator_of_notMem hyK])
      hbound_int
      (Eventually.of_forall fun y t _ => by
        have hline : HasDerivAt (fun s : ℝ => x + s • v - y) v t := by
          simpa using (((hasDerivAt_id t).smul_const v).const_add x).sub_const y
        exact ((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline).mul_const (f y))
    simpa using hmain.2
  have hdir_eq : LeanSolid.Math.partialDeriv (ψ ⋆[lsmul ℝ ℝ, volume] f) j x =
      ∫ y : V3', (fderiv ℝ ψ (x - y) v) * f y := by
    rw [funext hconv_eq] at hd_lhs
    exact hd_lhs.unique hd_rhs
  rw [hdir_eq]
  -- Step 3: Apply `Sobolev.grad_weakDerivative` to the Schwartz function `η y = ψ (x - y)`
  let g (y : V3') : ℝ := ψ (x - y)
  have hg_smooth : ContDiff ℝ ∞ g := hψ.comp (contDiff_const.sub contDiff_id)
  have hg_supp : HasCompactSupport g := by
    have hKg : IsCompact ((fun z => x - z) '' tsupport ψ) :=
      hsupp.isCompact.image (continuous_const.sub continuous_id)
    refine HasCompactSupport.intro hKg fun y hy => ?_
    have hnot : x - y ∉ tsupport ψ := fun h => hy ⟨x - y, h, sub_sub_cancel x y⟩
    exact image_eq_zero_of_notMem_tsupport (f := ψ) hnot
  let η : 𝓢(V3', ℝ) := hg_supp.toSchwartzMap hg_smooth
  have hη_deriv (y : V3') : (∂_{v} η) y = -fderiv ℝ ψ (x - y) v := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have h1 : HasFDerivAt g
        ((fderiv ℝ ψ (x - y)).comp (-ContinuousLinearMap.id ℝ V3')) y := by
      have hsub : HasFDerivAt (fun z : V3' => x - z) (-ContinuousLinearMap.id ℝ V3') y := by
        simpa only [zero_sub, id_eq] using (hasFDerivAt_const (𝕜 := ℝ) x y).fun_sub (hasFDerivAt_id (𝕜 := ℝ) y)
      exact (hψ.differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub
    change fderiv ℝ g y v = _
    rw [h1.fderiv]
    simp
  have hweak := Sobolev.grad_weakDerivative hU i j η
  have h1 : (∫ y : V3', f y * (∂_{v} η) y) =
      -(∫ y : V3', (fderiv ℝ ψ (x - y) v) * f y) := by
    rw [← integral_neg]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [hη_deriv y]
    ring
  rw [h1] at hweak
  have h2 := neg_inj.mp hweak
  rw [h2]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (Sobolev.grad U i j : V3' → ℝ) y * g y = ψ (x - y) * (Sobolev.grad U i j : V3' → ℝ) y
  ring

private theorem partialDeriv_mollS_eq_weak {U : Sobolev.G 3}
    (hU : U ∈ Sobolev.H10 (Set.univ : Set V3'))
    (φ : ContDiffBump (0 : E)) (i j : Fin 3) (x : V3') :
    LeanSolid.Math.partialDeriv (mollS φ (Sobolev.disp U i : V3' → ℝ)) j x =
      ∫ y : V3', bumpV φ (x - y) * (Sobolev.grad U i j : V3' → ℝ) y :=
  partialDeriv_conv_eq_weak hU (contDiff_bumpV φ) (hasCompactSupport_bumpV φ) i j x

/-- Pointwise convergence `mollS φ_n f x → f x` for a continuous function `f` as `rOut → 0`. -/
private theorem tendsto_mollS_of_continuous {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : E)} (hr : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    {f : V3' → ℝ} (hf : Continuous f) (x : V3') :
    Tendsto (fun n => mollS (φ n) f x) l (𝓝 (f x)) := by
  let fE : E → ℝ := fun z => f z.ofLp
  have hfE : Continuous fE := hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have ht := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure E))
    hr hfE (WithLp.toLp 2 x)
  refine ht.congr fun n => ?_
  unfold mollS bumpV
  change (∫ y : E, (φ n).normed volume y * f (WithLp.toLp 2 x - y).ofLp) =
    ∫ y : V3', (φ n).normed volume (WithLp.toLp 2 y) * f (x - y)
  have hmp : MeasurePreserving (WithLp.toLp 2 : V3' → E) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hme : MeasurableEmbedding (WithLp.toLp 2 : V3' → E) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.measurableEmbedding
  exact (hmp.integral_comp hme (fun y : E => (φ n).normed volume y * f (WithLp.toLp 2 x - y).ofLp)).symm

/-! ## 3. Main theorem: a.e. constant weak strain on connected open `Ω` implies affine `u` -/

set_option maxHeartbeats 600000 in
theorem affine_of_weak_const_strain {Ω : Set V3'} (ho : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hne : Ω.Nonempty) {U : Sobolev.G 3} (hU : U ∈ Sobolev.H10 (Set.univ : Set V3'))
    {u : V3' → V3'} (hcont : Continuous u)
    (hae_u : ∀ i : Fin 3, (fun x => u x i) =ᵐ[volume] (Sobolev.disp U i : V3' → ℝ))
    (E0 : M3')
    (hstrain : ∀ i j : Fin 3,
      (Sobolev.strain U i j : V3' → ℝ) =ᵐ[volume.restrict Ω] fun _ => E0 i j) :
    ∃ (M0 : M3') (m0 : V3'), ∀ x ∈ Ω, u x = M0 *ᵥ x + m0 := by
  -- First note that `E0` is symmetric since `Sobolev.strain U` is symmetric and `volume Ω > 0`
  have hE0_sym : E0ᵀ = E0 := by
    ext i j
    have hpos : volume Ω ≠ 0 := (ho.measure_pos volume hne).ne'
    have : (ae (volume.restrict Ω)).NeBot := ae_neBot.mpr (by
      intro h0
      exact hpos (Measure.restrict_eq_zero.mp h0))
    have hsym_ae : (Sobolev.strain U i j : V3' → ℝ) =ᵐ[volume] (Sobolev.strain U j i : V3' → ℝ) := by
      have h1 := Sobolev.strain_apply U i j
      have h2 := Sobolev.strain_apply U j i
      rw [h1, h2]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (Sobolev.grad U i j + Sobolev.grad U j i),
        Lp.coeFn_smul (1 / 2 : ℝ) (Sobolev.grad U j i + Sobolev.grad U i j),
        Lp.coeFn_add (Sobolev.grad U i j) (Sobolev.grad U j i),
        Lp.coeFn_add (Sobolev.grad U j i) (Sobolev.grad U i j)] with x hs1 hs2 ha1 ha2
      change ((1 / 2 : ℝ) • (Sobolev.grad U i j + Sobolev.grad U j i)) x =
        ((1 / 2 : ℝ) • (Sobolev.grad U j i + Sobolev.grad U i j)) x
      rw [hs1, hs2]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [ha1, ha2]
      simp only [Pi.add_apply]
      ring
    have hev : ∀ᵐ x ∂(volume.restrict Ω), E0 j i = E0 i j := by
      filter_upwards [hstrain j i, hstrain i j, ae_restrict_of_ae hsym_ae] with x hji hij hs
      rw [← hji, ← hij, hs]
    obtain ⟨_, hEq⟩ := hev.exists
    exact hEq
  -- Prove `u` is locally affine on every small ball `ball x0 r` with `ball x0 (2 * r) ⊆ Ω`
  refine affine_of_locally_affine hconn hne fun x0 hx0 => ?_
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp ho x0 hx0
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have h2r : ball x0 (2 * r) ⊆ Ω := by
    have : 2 * r = R := by dsimp only [r]; ring
    rw [this]; exact hRsub
  have hrsub : ball x0 r ⊆ Ω := (ball_subset_ball (by linarith : r ≤ 2 * r)).trans h2r
  -- Construct shrinking sequence of bumps `φ n` with `rOut = r / (n + 2) < r`
  let φ (n : ℕ) : ContDiffBump (0 : E) :=
    { rIn := r / (2 * ((n : ℝ) + 2))
      rOut := r / ((n : ℝ) + 2)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        apply div_lt_div_of_pos_left hr (by positivity)
        linarith }
  have hφ_lt (n : ℕ) : (φ n).rOut < r := by
    change r / ((n : ℝ) + 2) < r
    exact div_lt_self hr (by linarith)
  have hφ_tendsto : Tendsto (fun n : ℕ => (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0)
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using h1.const_mul r
  -- For each `n`, the mollified vector field `u_n x i = mollS (φ n) (u · i) x` is affine on `ball x0 r`
  let u_moll (n : ℕ) (x : V3') : V3' := fun i => mollS (φ n) (fun y => u y i) x
  have hu_moll_eq_disp (n : ℕ) (i : Fin 3) (x : V3') :
      u_moll n x i = mollS (φ n) (Sobolev.disp U i : V3' → ℝ) x := by
    unfold u_moll mollS
    apply integral_congr_ae
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae (hae_u i)]
      with y hy
    simp only [lsmul_apply, smul_eq_mul]
    exact congrArg (bumpV (φ n) y * ·) hy
  have hu_moll_affine (n : ℕ) : ∃ (a : V3') (W : V3' →L[ℝ] V3'),
      ∀ x ∈ ball x0 r, u_moll n x = a + W x := by
    let w (x : V3') : V3' := u_moll n x - E0 *ᵥ x
    have hw_smooth : ContDiffOn ℝ 2 w (ball x0 r) := by
      have h1 : ContDiff ℝ ∞ (u_moll n) := contDiff_pi.mpr fun i =>
        contDiff_mollS (φ n) ((continuous_apply i).comp hcont).locallyIntegrable
      have h2 : ContDiff ℝ ∞ (fun x : V3' => E0 *ᵥ x) :=
        E0.toLin'.toContinuousLinearMap.contDiff
      exact ((h1.sub h2).of_le (by simp)).contDiffOn
    have hw_strain : ∀ x ∈ ball x0 r, LeanSolid.LinearElasticity.strainField w x = 0 := by
      intro x hx
      ext i j
      rw [LeanSolid.LinearElasticity.strainField_apply]
      have hpart (p q : Fin 3) :
          LeanSolid.Math.partialDeriv (fun y => w y p) q x =
            (∫ y : V3', bumpV (φ n) (x - y) * (Sobolev.grad U p q : V3' → ℝ) y) - E0 p q := by
        have hEq_fn : (fun y => w y p) =
            fun y => mollS (φ n) (Sobolev.disp U p : V3' → ℝ) y - (E0 *ᵥ y) p := by
          funext y
          simp only [w, Pi.sub_apply, hu_moll_eq_disp]
        rw [hEq_fn]
        have hloc : LocallyIntegrable (Sobolev.disp U p : V3' → ℝ) volume :=
          (Lp.memLp (Sobolev.disp U p)).locallyIntegrable fact_one_le_two_ennreal.elim
        have hd1 : DifferentiableAt ℝ (mollS (φ n) (Sobolev.disp U p : V3' → ℝ)) x :=
          ((contDiff_mollS (φ n) hloc).differentiable (by simp)) x
        let L : V3' →L[ℝ] ℝ := (ContinuousLinearMap.proj p).comp E0.toLin'.toContinuousLinearMap
        have hd2 : HasFDerivAt (fun y : V3' => (E0 *ᵥ y) p) L x := L.hasFDerivAt
        rw [LeanSolid.Math.partialDeriv, fderiv_fun_sub hd1 hd2.differentiableAt,
          sub_apply, hd2.fderiv]
        have hL : L (Pi.single q 1) = E0 p q := by
          change (E0 *ᵥ Pi.single q 1) p = E0 p q
          rw [mulVec_single_one]
          rfl
        rw [hL]
        exact congrArg (· - E0 p q) (partialDeriv_mollS_eq_weak hU (φ n) p q x)
      rw [hpart i j, hpart j i]
      have hint_g (p q : Fin 3) :
          Integrable (fun y : V3' => bumpV (φ n) (x - y) * (Sobolev.grad U p q : V3' → ℝ) y) := by
        have hloc : LocallyIntegrable (Sobolev.grad U p q : V3' → ℝ) volume :=
          (Lp.memLp (Sobolev.grad U p q)).locallyIntegrable fact_one_le_two_ennreal.elim
        have hc := (hasCompactSupport_bumpV (φ n)).convolutionExists_left (lsmul ℝ ℝ)
          (contDiff_bumpV (φ n)).continuous hloc x
        have hc' : Integrable (fun y : V3' => bumpV (φ n) y * (Sobolev.grad U p q : V3' → ℝ) (x - y)) :=
          hc
        simpa [sub_sub_cancel] using hc'.comp_sub_left x
      have hsum_int :
          (1 / 2 : ℝ) * ((∫ y : V3', bumpV (φ n) (x - y) * (Sobolev.grad U i j : V3' → ℝ) y) +
            (∫ y : V3', bumpV (φ n) (x - y) * (Sobolev.grad U j i : V3' → ℝ) y)) =
          ∫ y : V3', bumpV (φ n) (x - y) * (Sobolev.strain U i j : V3' → ℝ) y := by
        rw [← integral_add (hint_g i j) (hint_g j i), ← integral_const_mul]
        apply integral_congr_ae
        have hs := Sobolev.strain_apply U i j
        rw [hs]
        filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (Sobolev.grad U i j + Sobolev.grad U j i),
          Lp.coeFn_add (Sobolev.grad U i j) (Sobolev.grad U j i)] with y hsm had
        change (1 / 2 : ℝ) * (bumpV (φ n) (x - y) * (Sobolev.grad U i j : V3' → ℝ) y +
            bumpV (φ n) (x - y) * (Sobolev.grad U j i : V3' → ℝ) y) =
          bumpV (φ n) (x - y) * ((1 / 2 : ℝ) • (Sobolev.grad U i j + Sobolev.grad U j i)) y
        rw [hsm]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [had]
        simp only [Pi.add_apply]
        ring
      have hconst_int :
          (∫ y : V3', bumpV (φ n) (x - y) * (Sobolev.strain U i j : V3' → ℝ) y) = E0 i j := by
        have hEq_ae : (fun y : V3' => bumpV (φ n) (x - y) * (Sobolev.strain U i j : V3' → ℝ) y) =ᵐ[volume]
            fun y : V3' => bumpV (φ n) (x - y) * E0 i j := by
          have hae_Ω : ∀ᵐ y ∂volume, y ∈ Ω → (Sobolev.strain U i j : V3' → ℝ) y = E0 i j :=
            (ae_restrict_iff' ho.measurableSet).mp (hstrain i j)
          filter_upwards [hae_Ω] with y hy
          by_cases hball_y : ‖x - y‖ < (φ n).rOut
          · have hyΩ : y ∈ Ω := by
              apply h2r
              rw [mem_ball] at hx ⊢
              calc dist y x0 ≤ dist y x + dist x x0 := dist_triangle y x x0
                _ = ‖x - y‖ + dist x x0 := by rw [dist_comm, dist_eq_norm]
                _ < (φ n).rOut + r := add_lt_add hball_y hx
                _ < r + r := by linarith [hφ_lt n]
                _ = 2 * r := by ring
            rw [hy hyΩ]
          · rw [bumpV_eq_zero_of_norm_ge (φ n) (not_lt.mp hball_y), zero_mul, zero_mul]
        rw [integral_congr_ae hEq_ae, integral_mul_const]
        have hshift : (∫ y : V3', bumpV (φ n) (x - y)) = ∫ z : V3', bumpV (φ n) z :=
          integral_sub_left_eq_self (bumpV (φ n)) volume x
        rw [hshift, integral_bumpV (φ n), one_mul]
      have hE0_ji : E0 j i = E0 i j := congrFun (congrFun hE0_sym i) j
      change (1 / 2 : ℝ) * (((∫ y : V3', bumpV (φ n) (x - y) * (Sobolev.grad U i j : V3' → ℝ) y) - E0 i j) +
        ((∫ y : V3', bumpV (φ n) (x - y) * (Sobolev.grad U j i : V3' → ℝ) y) - E0 j i)) = 0
      rw [hE0_ji]
      linarith [hsum_int, hconst_int]
    obtain ⟨a, W, _, hW⟩ := LeanSolid.LinearElasticity.eq_rigid_of_strainField_eq_zero
      isOpen_ball (convex_ball x0 r).isPreconnected hw_smooth hw_strain
    refine ⟨a, W + E0.toLin'.toContinuousLinearMap, fun x hx => ?_⟩
    have hwx := hW x hx
    change u_moll n x - E0 *ᵥ x = a + W x at hwx
    simp only [add_apply]
    change u_moll n x = a + (W x + E0 *ᵥ x)
    rw [← add_assoc, ← hwx, sub_add_cancel]
  -- Pass to the pointwise limit `n → ∞` using the finite-difference interpolation identity
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have hx0_mem : x0 ∈ ball x0 r := mem_ball_self hr
  have hx0t_mem (j : Fin 3) : x0 + t • Pi.single j (1 : ℝ) ∈ ball x0 r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have h1s : ‖(Pi.single j (1 : ℝ) : V3')‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      by_cases hkj : k = j <;> simp [hkj]
    calc t * ‖(Pi.single j (1 : ℝ) : V3')‖ ≤ t * 1 := mul_le_mul_of_nonneg_left h1s ht.le
      _ < r := by dsimp only [t]; linarith
  let M0 : M3' := Matrix.of fun i j => (u (x0 + t • Pi.single j 1) i - u x0 i) / t
  let m0 : V3' := u x0 - M0 *ᵥ x0
  refine ⟨r, hr, M0, m0, hrsub, fun x hx => ?_⟩
  funext i
  have hlim_lhs : Tendsto (fun n => u_moll n x i) atTop (𝓝 (u x i)) :=
    tendsto_mollS_of_continuous hφ_tendsto ((continuous_apply i).comp hcont) x
  have hlim_x0 : Tendsto (fun n => u_moll n x0 i) atTop (𝓝 (u x0 i)) :=
    tendsto_mollS_of_continuous hφ_tendsto ((continuous_apply i).comp hcont) x0
  have hlim_xj (j : Fin 3) :
      Tendsto (fun n => u_moll n (x0 + t • Pi.single j 1) i) atTop
        (𝓝 (u (x0 + t • Pi.single j 1) i)) :=
    tendsto_mollS_of_continuous hφ_tendsto ((continuous_apply i).comp hcont)
      (x0 + t • Pi.single j 1)
  have hlim_rhs :
      Tendsto (fun n => u_moll n x0 i +
        ∑ j : Fin 3, ((x j - x0 j) / t) * (u_moll n (x0 + t • Pi.single j 1) i - u_moll n x0 i))
        atTop (𝓝 (u x0 i +
          ∑ j : Fin 3, ((x j - x0 j) / t) * (u (x0 + t • Pi.single j 1) i - u x0 i))) :=
    hlim_x0.add (tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul ((hlim_xj j).sub hlim_x0))
  have hEq_n (n : ℕ) : u_moll n x i = u_moll n x0 i +
      ∑ j : Fin 3, ((x j - x0 j) / t) * (u_moll n (x0 + t • Pi.single j 1) i - u_moll n x0 i) := by
    obtain ⟨a, W, hW⟩ := hu_moll_affine n
    have h1 := affine_interp a W x0 x ht.ne'
    rw [← hW x hx, ← hW x0 hx0_mem] at h1
    have h1i := congrFun h1 i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1i
    rw [h1i]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hj := congrFun (hW _ (hx0t_mem j)) i
    simp only [Pi.add_apply] at hj
    rw [← hj]
  have hlim_eq : u x i = u x0 i +
      ∑ j : Fin 3, ((x j - x0 j) / t) * (u (x0 + t • Pi.single j 1) i - u x0 i) :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (hEq_n n).symm)
  rw [hlim_eq]
  change u x0 i + ∑ j : Fin 3, ((x j - x0 j) / t) * (u (x0 + t • Pi.single j 1) i - u x0 i) =
    (∑ j : Fin 3, M0 i j * x j) + (u x0 i - ∑ j : Fin 3, M0 i j * x0 j)
  simp only [M0, Matrix.of_apply]
  have hsum : (∑ j : Fin 3, ((x j - x0 j) / t) * (u (x0 + t • Pi.single j 1) i - u x0 i)) =
      (∑ j : Fin 3, (u (x0 + t • Pi.single j 1) i - u x0 i) / t * x j) -
        ∑ j : Fin 3, (u (x0 + t • Pi.single j 1) i - u x0 i) / t * x0 j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring

/-- Specialization to `LeanSolid`'s `fourierRegionEigenstrainDisplacement` and
    `kelvinRegionField`: a.e. constant weak strain on a connected bounded open inclusion `Ω`
    implies `kelvinRegionField Ω lam mu ε` is affine on `Ω`. -/
theorem kelvinRegionField_affine_of_weak_const_strain {Ω : Set V3'} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (lam mu : ℝ) (ε : M3') (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (E0 : M3')
    (hstrain :
      let hf : volume Ω ≠ ⊤ :=
        ne_top_of_le_ne_top hb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
      let U := fourierRegionEigenstrainDisplacement ho.measurableSet hf lam mu ε hμ hLong
      ∀ i j : Fin 3, (Sobolev.strain (U : Sobolev.G 3) i j : V3' → ℝ) =ᵐ[volume.restrict Ω]
        fun _ => E0 i j) :
    ∃ (MΩ : M3') (mΩ : V3'), ∀ x ∈ Ω, kelvinRegionField Ω lam mu ε x = MΩ *ᵥ x + mΩ := by
  have hf : volume Ω ≠ ⊤ :=
    ne_top_of_le_ne_top hb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
  let U := fourierRegionEigenstrainDisplacement ho.measurableSet hf lam mu ε hμ hLong
  have hrep := (fourierRegion_unique_continuous ho.measurableSet hb hf lam mu ε hμ hLong
    (kelvinRegionField Ω lam mu ε)).mpr rfl
  exact affine_of_weak_const_strain ho hconn hne U.property hrep.1 hrep.2 E0 hstrain

#print axioms affine_of_locally_affine
#print axioms affine_of_weak_const_strain
#print axioms kelvinRegionField_affine_of_weak_const_strain

end GeminiEshelbyV4
