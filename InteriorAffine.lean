import PoleFix
import Integrated
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-! # From affine interior displacement difference `vField` to `JohnV4.FieldData`

Proves that away from the support of a compactly supported bounded measurable density `ρ`,
the convolution fields `BField c ρ` and `conv ρ Pole.f` can be differentiated under the
integral sign, with:
- `div (BField c ρ) = 0` on any open set `U` where `ρ = 0`
- `∂_j (BField c ρ · 2) - ∂_2 (BField c ρ · j) = -∂_j (conv ρ Pole.f)` for `j ≠ 2` on `U`.

Consequently, if `U` is open and connected (`IsPreconnected U`), `1 - ν ≠ 0`, `1 - 2 * ν ≠ 0`,
and `vField ν c ρ` is affine on `U`, then `conv ρ Pole.f` is affine on `U`, hence
`BField c ρ` is affine on `U` with zero trace (`A.trace = 0`).

Combining this with `PoleFix.BField_continuous`, `PoleFix.integrable_V4_kernel`, and
`PoleFix.dot_BField_eq_integral_V4_kernel` constructs `JohnV4.FieldData` and yields
an end-to-end rigidity theorem via `JohnV4.rigidity`.
-/

open MeasureTheory Filter Set Metric Matrix
open scoped Topology MatrixOrder
noncomputable section
namespace GeminiEshelbyV4

private theorem integrable_const_indicator_compact {K : Set V} (hK : IsCompact K) (C : ℝ) :
    Integrable (K.indicator (fun _ => C)) :=
  (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)

/-! ## 1. Differentiation under the integral sign away from `tsupport ρ` -/

set_option maxHeartbeats 400000 in
theorem conv_hasDerivAt_off_support {ρ f g : V → ℝ}
    (hρ : Pole.Density ρ) (hf : Pole.Off f) (hg : Pole.Off g)
    {U : Set V} (hU : IsOpen U) (hzero : ∀ y ∈ U, ρ y = 0)
    (j : J) (hd : ∀ z t, Pole.line j z t ≠ 0 →
      HasDerivAt (fun s => f (Pole.line j z s)) (g (Pole.line j z t)) t)
    {x : V} (hx : x ∈ U) :
    HasDerivAt (fun t => Pole.conv ρ f (Pole.line j x t)) (Pole.conv ρ g x) 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let δ := r / 3
  have hδ : 0 < δ := by positivity
  have hne : ∀ t ∈ closedBall (0 : ℝ) δ, ∀ y ∈ tsupport ρ, Pole.line j x t - y ≠ 0 := by
    intro t ht y hy h0
    have hnotU : y ∉ U := by
      intro hyU
      have hopen : U ⊆ (tsupport ρ)ᶜ := by
        intro z hz
        rw [mem_compl_iff, notMem_tsupport_iff_eventuallyEq]
        exact Filter.eventually_of_mem (hU.mem_nhds hz) hzero
      exact hopen hyU hy
    have hge : r ≤ dist y x := by
      by_contra hlt
      exact hnotU (hball (mem_ball.mpr (not_le.mp hlt)))
    have hxy : y = Pole.line j x t := (sub_eq_zero.mp h0).symm
    have hdist : dist (Pole.line j x t) x ≤ δ := by
      rw [Pole.line, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : ‖(Pi.single j (1 : ℝ) : V)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k
        by_cases hkj : k = j <;> simp [hkj]
      have ht' : |t| ≤ δ := by simpa [Real.dist_eq] using mem_closedBall.mp ht
      calc |t| * ‖(Pi.single j (1 : ℝ) : V)‖ ≤ |t| * 1 :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
        _ = |t| := mul_one _
        _ ≤ δ := ht'
    rw [hxy] at hge
    dsimp only [δ] at hdist
    linarith
  let K := closedBall (0 : ℝ) δ ×ˢ tsupport ρ
  have hK : IsCompact K := (isCompact_closedBall (0 : ℝ) δ).prod hρ.supp.isCompact
  have hcontK : ContinuousOn (fun p : ℝ × V => g (Pole.line j x p.1 - p.2)) K := by
    intro p hp
    have hsub : ContinuousAt (fun q : ℝ × V => Pole.line j x q.1 - q.2) p :=
      ((Pole.lineCont j x).continuousAt.comp continuousAt_fst).sub continuousAt_snd
    exact ((hg _ (hne p.1 hp.1 p.2 hp.2)).comp (f := fun q : ℝ × V => Pole.line j x q.1 - q.2)
      hsub).continuousWithinAt
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hcontK
  have hcontF : ContinuousOn (fun p : ℝ × V => f (Pole.line j x p.1 - p.2)) K := by
    intro p hp
    have hsub : ContinuousAt (fun q : ℝ × V => Pole.line j x q.1 - q.2) p :=
      ((Pole.lineCont j x).continuousAt.comp continuousAt_fst).sub continuousAt_snd
    exact ((hf _ (hne p.1 hp.1 p.2 hp.2)).comp (f := fun q : ℝ × V => Pole.line j x q.1 - q.2)
      hsub).continuousWithinAt
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hcontF
  obtain ⟨Cρ, hCρ⟩ := hρ.bound
  let Mg' := max Mg 0
  let Mf' := max Mf 0
  have hMg' : ∀ p ∈ K, ‖g (Pole.line j x p.1 - p.2)‖ ≤ Mg' :=
    fun p hp => (hMg p hp).trans (le_max_left _ _)
  have hMf' : ∀ p ∈ K, ‖f (Pole.line j x p.1 - p.2)‖ ≤ Mf' :=
    fun p hp => (hMf p hp).trans (le_max_left _ _)
  have hMg'0 : 0 ≤ Mg' := le_max_right _ _
  have hMf'0 : 0 ≤ Mf' := le_max_right _ _
  have hm_g : Measurable g := measurable_of_measurable_on_compl_singleton 0
    (continuousOn_iff_continuous_domRestrict.mp
      (fun z hz => (hg z hz).continuousWithinAt)).measurable
  have hm_f : Measurable f := measurable_of_measurable_on_compl_singleton 0
    (continuousOn_iff_continuous_domRestrict.mp
      (fun z hz => (hf z hz).continuousWithinAt)).measurable
  have hint_f (t : ℝ) (ht : t ∈ closedBall (0 : ℝ) δ) :
      Integrable (fun y => f (Pole.line j x t - y) * ρ y) := by
    refine (integrable_const_indicator_compact hρ.supp.isCompact (Mf' * Cρ)).mono'
      (((hm_f.comp (measurable_const.sub measurable_id)).mul hρ.meas).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ tsupport ρ
    · rw [Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul (hMf' (t, y) ⟨ht, hy⟩) (hCρ y) (norm_nonneg _) hMf'0
    · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]
  have hint_g (t : ℝ) (ht : t ∈ closedBall (0 : ℝ) δ) :
      Integrable (fun y => g (Pole.line j x t - y) * ρ y) := by
    refine (integrable_const_indicator_compact hρ.supp.isCompact (Mg' * Cρ)).mono'
      (((hm_g.comp (measurable_const.sub measurable_id)).mul hρ.meas).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ tsupport ρ
    · rw [Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul (hMg' (t, y) ⟨ht, hy⟩) (hCρ y) (norm_nonneg _) hMg'0
    · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]
  have hcont_conv_g : ContinuousOn (fun t => Pole.conv ρ g (Pole.line j x t)) (closedBall 0 δ) := by
    intro t ht
    refine continuousWithinAt_of_dominated
      (bound := (tsupport ρ).indicator (fun _ => Mg' * Cρ)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s =>
        ((hm_g.comp (measurable_const.sub measurable_id)).mul hρ.meas).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun s hs => Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ tsupport ρ
      · rw [Set.indicator_of_mem hy, norm_mul]
        exact mul_le_mul (hMg' (s, y) ⟨hs, hy⟩) (hCρ y) (norm_nonneg _) hMg'0
      · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]
    · exact integrable_const_indicator_compact hρ.supp.isCompact (Mg' * Cρ)
    · refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ tsupport ρ
      · have hsub : ContinuousAt (fun s => Pole.line j x s - y) t :=
          (Pole.lineCont j x).continuousAt.sub continuousAt_const
        exact (((hg _ (hne t ht y hy)).comp (f := fun s => Pole.line j x s - y) hsub).mul
          continuousAt_const).continuousWithinAt
      · simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]
        exact continuousWithinAt_const
  have hftc (u : ℝ) (hu : u ∈ closedBall (0 : ℝ) δ) :
      Pole.conv ρ f (Pole.line j x u) =
        (∫ t in (0 : ℝ)..u, Pole.conv ρ g (Pole.line j x t)) + Pole.conv ρ f x := by
    have hsubI : uIcc (0 : ℝ) u ⊆ closedBall (0 : ℝ) δ := by
      intro t ht
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      have hu' : |u| ≤ δ := by simpa [Real.dist_eq] using mem_closedBall.mp hu
      rcases le_total 0 u with h0u | hu0
      · rw [uIcc_of_le h0u] at ht
        rw [abs_of_nonneg ht.1]
        exact ht.2.trans ((le_abs_self u).trans hu')
      · rw [uIcc_of_ge hu0] at ht
        rw [abs_of_nonpos ht.2]
        exact (neg_le_neg ht.1).trans ((neg_le_abs u).trans hu')
    let F (t : ℝ) (y : V) := g (Pole.line j x t - y) * ρ y
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc 0 u)).prod volume) := by
      have hmF : Measurable (Function.uncurry F) :=
        (hm_g.comp (((Pole.lineCont j x).measurable.comp measurable_fst).sub measurable_snd)).mul
          (hρ.meas.comp measurable_snd)
      refine (integrable_prod_iff hmF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · refine eventually_of_mem (ae_restrict_mem measurableSet_uIoc) fun t ht =>
          hint_g t (hsubI (uIoc_subset_uIcc ht))
      · refine (integrableOn_const (C := Mg' * Cρ * volume.real (tsupport ρ))
          (hs := ne_top_of_le_ne_top (isCompact_uIcc (a := (0 : ℝ)) (b := u)).measure_lt_top.ne
            (measure_mono uIoc_subset_uIcc))).mono'
          (hmF.norm.aestronglyMeasurable.integral_prod_right') ?_
        refine eventually_of_mem (ae_restrict_mem measurableSet_uIoc) fun t ht => ?_
        have htb : t ∈ closedBall (0 : ℝ) δ := hsubI (uIoc_subset_uIcc ht)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        calc (∫ y, ‖F t y‖)
            ≤ ∫ y, (tsupport ρ).indicator (fun _ => Mg' * Cρ) y := by
              refine integral_mono (hint_g t htb).norm
                (integrable_const_indicator_compact hρ.supp.isCompact (Mg' * Cρ)) fun y => ?_
              by_cases hy : y ∈ tsupport ρ
              · rw [Set.indicator_of_mem hy, norm_mul]
                exact mul_le_mul (hMg' (t, y) ⟨htb, hy⟩) (hCρ y) (norm_nonneg _) hMg'0
              · dsimp only [F]
                rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero,
                  norm_zero]
          _ = Mg' * Cρ * volume.real (tsupport ρ) := by
              rw [integral_indicator hρ.supp.isCompact.measurableSet, setIntegral_const,
                smul_eq_mul, mul_comm]
    apply sub_eq_iff_eq_add.mp
    have h0mem : (0 : ℝ) ∈ closedBall (0 : ℝ) δ := mem_closedBall_self hδ.le
    have hline0 : Pole.line j x 0 = x := by simp [Pole.line]
    change (∫ y, f (Pole.line j x u - y) * ρ y) - (∫ y, f (x - y) * ρ y) =
      ∫ t in (0 : ℝ)..u, ∫ y, F t y
    rw [← integral_sub (hint_f u hu) (by simpa [hline0] using hint_f 0 h0mem),
      intervalIntegral_integral_swap hF_int]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ tsupport ρ
    · have heq (t : ℝ) : Pole.line j x t - y = Pole.line j (x - y) t := add_sub_right_comm _ _ _
      have hdy (t : ℝ) (ht : t ∈ uIcc 0 u) :
          HasDerivAt (fun s => f (Pole.line j (x - y) s) * ρ y) (F t y) t := by
        unfold F
        rw [heq]
        exact (hd (x - y) t (by rw [← heq]; exact hne t (hsubI ht) y hy)).mul_const _
      have hcy : ContinuousOn (fun t => F t y) (uIcc 0 u) := by
        intro t ht
        have hsub : ContinuousAt (fun s => Pole.line j x s - y) t :=
          (Pole.lineCont j x).continuousAt.sub continuousAt_const
        exact (((hg _ (hne t (hsubI ht) y hy)).comp (f := fun s => Pole.line j x s - y) hsub).mul
          continuousAt_const).continuousWithinAt
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hdy (hcy.intervalIntegrable)
      dsimp only
      rw [hsub, heq]
      simp [Pole.line]
    · simp [F, image_eq_zero_of_notMem_tsupport hy]
  have hmem : closedBall (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := closedBall_mem_nhds 0 hδ
  have hcont0 : ContinuousAt (fun t => Pole.conv ρ g (Pole.line j x t)) 0 :=
    hcont_conv_g.continuousAt hmem
  have hint0 : IntervalIntegrable (fun t => Pole.conv ρ g (Pole.line j x t)) volume 0 0 :=
    (hcont_conv_g.mono (by simp [hδ.le])).intervalIntegrable
  have hsm0 : StronglyMeasurableAtFilter (fun t => Pole.conv ρ g (Pole.line j x t)) (𝓝 0) volume :=
    (hcont_conv_g.mono ball_subset_closedBall).stronglyMeasurableAtFilter isOpen_ball 0
      (mem_ball_self hδ)
  have hh := (intervalIntegral.integral_hasDerivAt_right hint0 hsm0 hcont0).add_const (Pole.conv ρ f x)
  have hev : (fun u => Pole.conv ρ f (Pole.line j x u)) =ᶠ[𝓝 0]
      (fun u => (∫ t in (0 : ℝ)..u, Pole.conv ρ g (Pole.line j x t)) + Pole.conv ρ f x) :=
    Filter.eventually_of_mem hmem hftc
  simpa [Pole.line] using hh.congr_of_eventuallyEq hev

/-! ## 2. Pointwise second-level kernel derivatives off `0` (`df`, `db`) -/

def df (j : J) (z : V) : ℝ :=
  ((if 2 = j then (1 : ℝ) else 0) / Pole.R z ^ 3 - 3 * z 2 * z j / Pole.R z ^ 5) / (4 * Real.pi)

def db (c : ℝ) (j k : J) (z : V) : ℝ :=
  ((1 - 2 * c) * ((if j = k then (1 : ℝ) else 0) / Pole.R z ^ 3 -
      3 * z j * z k / Pole.R z ^ 5) -
    3 * (((if j = k then (1 : ℝ) else 0) * z 2 ^ 2 +
      2 * (if 2 = k then (1 : ℝ) else 0) * z j * z 2) / Pole.R z ^ 5 -
      5 * z j * z 2 ^ 2 * z k / Pole.R z ^ 7)) / (8 * Real.pi)

theorem dfOff (j : J) : Pole.Off (df j) := by
  intro z hz
  have hr := Pole.rpos hz
  unfold df
  fun_prop (disch := positivity)

set_option maxHeartbeats 600000 in
theorem dbOff (c : ℝ) (j k : J) : Pole.Off (db c j k) := by
  intro z hz
  have hr := Pole.rpos hz
  unfold db
  fun_prop (disch := positivity)

theorem hasDerivAt_f (j : J) (z : V) (t : ℝ) (hz : Pole.line j z t ≠ 0) :
    HasDerivAt (fun s => Pole.f (Pole.line j z s)) (df j (Pole.line j z t)) t := by
  have hr := Pole.rpos hz
  have hp := Real.pi_pos
  have hnum := coord j 2 z t
  have hden := ((dr j z t hz).fun_pow 3).const_mul (4 * Real.pi)
  convert hnum.fun_div hden (by positivity) using 1
  · rfl
  unfold df
  field_simp [hr.ne', hp.ne']
  ring

set_option maxHeartbeats 800000 in
theorem hasDerivAt_b (c : ℝ) (j k : J) (z : V) (t : ℝ) (hz : Pole.line k z t ≠ 0) :
    HasDerivAt (fun s => Pole.b c j (Pole.line k z s)) (db c j k (Pole.line k z t)) t := by
  have hr := Pole.rpos hz
  have hp := Real.pi_pos
  have hR := dr k z t hz
  have h1 := ((coord k j z t).fun_div (hR.fun_pow 3) (by positivity)).const_mul (1 - 2 * c)
  have h2 := (((coord k j z t).fun_mul ((coord k 2 z t).fun_pow 2)).fun_div
    (hR.fun_pow 5) (by positivity)).const_mul 3
  convert (h1.fun_sub h2).div_const (8 * Real.pi) using 1
  · funext s
    unfold Pole.b
    by_cases h0 : Pole.R (Pole.line k z s) = 0
    · simp [h0]
    · field_simp [h0, hp.ne']
  · unfold db
    field_simp [hr.ne', hp.ne']
    ring

/-- The V4 vector kernel `Pole.b c` is divergence-free away from the origin. -/
theorem sum_db_diag_eq_zero (c : ℝ) {z : V} (hz : z ≠ 0) :
    (∑ j : J, db c j j z) = 0 := by
  have hr := Pole.rpos hz
  have hp := Real.pi_pos
  have hRsq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = Pole.R z ^ 2 := by
    have hnn : 0 ≤ ∑ i : J, (z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Pole.R, Real.sq_sqrt hnn, Fin.sum_univ_three]
  rw [Fin.sum_univ_three]
  unfold db
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, mul_zero, add_zero]
  field_simp [hr.ne', hp.ne']
  rw [← hRsq]
  ring

/-- Curl relation off the origin: for `j ≠ 2`, `∂_j b_2 - ∂_2 b_j = -∂_j f`. -/
theorem db_curl_eq_neg_df (c : ℝ) {j : J} (hj : j ≠ 2) {z : V} (hz : z ≠ 0) :
    db c 2 j z - db c j 2 z = -df j z := by
  have hr := Pole.rpos hz
  have hp := Real.pi_pos
  have hj' : (2 : J) ≠ j := hj.symm
  unfold db df
  simp only [hj, hj', ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, zero_div]
  field_simp [hr.ne', hp.ne']
  ring

/-! ## 3. Constant partial derivatives on a connected open set imply affine -/

theorem const_of_partial_deriv_zero {U : Set V} (hU : IsOpen U) (hconn : IsPreconnected U)
    {ψ : V → ℝ} (hd : ∀ x ∈ U, ∀ j : J, HasDerivAt (fun t => ψ (Pole.line j x t)) 0 0) :
    ∀ x ∈ U, ∀ y ∈ U, ψ x = ψ y := by
  have haxis (j : J) {a : V} {s : ℝ}
      (hseg : ∀ t ∈ Set.Icc (min 0 s) (max 0 s), Pole.line j a t ∈ U) :
      ψ (Pole.line j a s) = ψ a := by
    by_cases hs : s = 0
    · subst hs; simp [Pole.line]
    have hderiv : ∀ t ∈ Set.Icc (min 0 s) (max 0 s),
        HasDerivAt (fun u => ψ (Pole.line j a u)) 0 t := by
      intro t ht
      have h0 := hd (Pole.line j a t) (hseg t ht) j
      have hshift : (fun u => ψ (Pole.line j (Pole.line j a t) u)) =
          (fun u => ψ (Pole.line j a (t + u))) := by
        funext u
        congr 1
        simp [Pole.line, add_smul, add_assoc]
      rw [hshift] at h0
      have hsub : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id' t).sub_const t
      have h0' : HasDerivAt (fun u => ψ (Pole.line j a (t + u))) 0 (t - t) := by
        simpa [sub_self] using h0
      have hcomp := HasDerivAt.comp (h := fun u : ℝ => u - t) t h0' hsub
      simpa [Function.comp_def, add_sub_cancel] using hcomp
    have hlt : min 0 s < max 0 s := min_lt_max.mpr (Ne.symm hs)
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (min 0 s) (max 0 s))
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc hlt t ht)
          (hderiv t ht).differentiableAt, (hderiv t ht).hasFDerivAt.fderiv]
        simp)
      (⟨min_le_right 0 s, le_max_right 0 s⟩ : s ∈ Set.Icc (min 0 s) (max 0 s))
      (⟨min_le_left 0 s, le_max_left 0 s⟩ : (0 : ℝ) ∈ Set.Icc (min 0 s) (max 0 s))
    simpa [Pole.line] using hconst
  have hloc (x : V) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, ψ y = ψ x := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    refine Filter.eventually_of_mem (ball_mem_nhds x hr) fun y hy => ?_
    have hyr : ∀ j : J, |y j - x j| < r := by
      intro j
      have hdist : dist y x < r := mem_ball.mp hy
      rw [dist_eq_norm] at hdist
      exact lt_of_le_of_lt (norm_le_pi_norm (y - x) j) hdist
    have hseg_abs {d : ℝ} (hd : |d| < r) {t : ℝ} (ht : t ∈ Set.Icc (min 0 d) (max 0 d)) :
        |t| < r := by
      rw [abs_lt] at hd ⊢
      rcases le_total 0 d with h0d | hd0
      · rw [min_eq_left h0d, max_eq_right h0d] at ht
        exact ⟨by linarith [ht.1, hr], by linarith [ht.2, hd.2]⟩
      · rw [min_eq_right hd0, max_eq_left hd0] at ht
        exact ⟨by linarith [ht.1, hd.1], by linarith [ht.2, hr]⟩
    let p1 := Pole.line 0 x (y 0 - x 0)
    let p2 := Pole.line 1 p1 (y 1 - x 1)
    let p3 := Pole.line 2 p2 (y 2 - x 2)
    have hp3 : p3 = y := by
      funext k
      fin_cases k <;> simp [p3, p2, p1, Pole.line]
    have hmem_ball (w : V) (hw : ∀ k : J, |w k - x k| < r) : w ∈ U := by
      apply hball
      rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
      intro k
      exact hw k
    have h01 : ψ p1 = ψ x := haxis 0 fun t ht => hmem_ball _ fun k => by
      fin_cases k
      · simpa [Pole.line, Pi.single_apply] using hseg_abs (hyr 0) ht
      · simpa [Pole.line, Pi.single_apply] using hr
      · simpa [Pole.line, Pi.single_apply] using hr
    have h12 : ψ p2 = ψ p1 := haxis 1 fun t ht => hmem_ball _ fun k => by
      fin_cases k
      · simpa [p1, Pole.line, Pi.single_apply] using hyr 0
      · simpa [p1, Pole.line, Pi.single_apply] using hseg_abs (hyr 1) ht
      · simpa [p1, Pole.line, Pi.single_apply] using hr
    have h23 : ψ p3 = ψ p2 := haxis 2 fun t ht => hmem_ball _ fun k => by
      fin_cases k
      · simpa [p2, p1, Pole.line, Pi.single_apply] using hyr 0
      · simpa [p2, p1, Pole.line, Pi.single_apply] using hyr 1
      · simpa [p2, p1, Pole.line, Pi.single_apply] using hseg_abs (hyr 2) ht
    rw [← hp3, h23, h12, h01]
  intro x hx y hy
  let S1 := {z ∈ U | ψ z = ψ x}
  let S2 := {z ∈ U | ψ z ≠ ψ x}
  have hO1 : IsOpen S1 := isOpen_iff_mem_nhds.mpr fun z hz =>
    Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds hz.1) (hloc z hz.1))
      fun w hw => ⟨hw.1, hw.2.trans hz.2⟩
  have hO2 : IsOpen S2 := isOpen_iff_mem_nhds.mpr fun z hz =>
    Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds hz.1) (hloc z hz.1))
      fun w hw => ⟨hw.1, fun hwx => hz.2 (hw.2.symm.trans hwx)⟩
  by_contra hne
  have hcov : U ⊆ S1 ∪ S2 := fun z hz => by
    by_cases h : ψ z = ψ x
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hne1 : (U ∩ S1).Nonempty := ⟨x, hx, hx, rfl⟩
  have hne2 : (U ∩ S2).Nonempty := ⟨y, hy, hy, fun h => hne h.symm⟩
  obtain ⟨z, _, hz1, hz2⟩ := hconn S1 S2 hO1 hO2 hcov hne1 hne2
  exact hz2.2 hz1.2

theorem affine_of_const_partial_deriv {U : Set V} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hne : U.Nonempty) {φ : V → ℝ} (c_vec : V)
    (hd : ∀ x ∈ U, ∀ j : J, HasDerivAt (fun t => φ (Pole.line j x t)) (c_vec j) 0) :
    ∃ d : ℝ, ∀ x ∈ U, φ x = c_vec ⬝ᵥ x + d := by
  let ψ (x : V) := φ x - c_vec ⬝ᵥ x
  have hψ : ∀ x ∈ U, ∀ j : J, HasDerivAt (fun t => ψ (Pole.line j x t)) 0 0 := by
    intro x hx j
    have hl : HasDerivAt (fun t => c_vec ⬝ᵥ Pole.line j x t) (c_vec j) 0 := by
      have heq : (fun t => c_vec ⬝ᵥ Pole.line j x t) = fun t => c_vec ⬝ᵥ x + t * c_vec j := by
        funext t
        simp [Pole.line, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c_vec j)).const_add (c_vec ⬝ᵥ x)
    simpa [ψ] using (hd x hx j).fun_sub hl
  obtain ⟨x0, hx0⟩ := hne
  refine ⟨ψ x0, fun x hx => ?_⟩
  have h := const_of_partial_deriv_zero hU hconn hψ x hx x0 hx0
  change φ x - c_vec ⬝ᵥ x = ψ x0 at h
  linarith

/-! ## 4. From affine `vField` on connected open `U` to `JohnV4.FieldData` & `JohnV4.rigidity` -/

theorem fieldData_of_vField_affine {Ω : Set V} (ho : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hne : Ω.Nonempty) (D : JohnV4.Certificate Ω) (ν c : ℝ)
    (h1ν : 1 - ν ≠ 0) (h12ν : 1 - 2 * ν ≠ 0)
    (M0 : M) (m0 : V)
    (hv : ∀ x ∈ JohnV4.shift Ω D.c,
      vField ν c ((V4.ell D.H \ JohnV4.shift Ω D.c).indicator (1 : V → ℝ)) x = M0 *ᵥ x + m0) :
    JohnV4.FieldData D c := by
  let U := JohnV4.shift Ω D.c
  let G := V4.ell D.H \ U
  let ρ : V → ℝ := G.indicator (1 : V → ℝ)
  have hU_open : IsOpen U := ho.preimage (continuous_id.add continuous_const)
  have hU_conn : IsPreconnected U := by
    have heq : U = (fun x => x - D.c) '' Ω := by
      ext x
      simp only [U, JohnV4.shift, mem_ofPred_eq, mem_image]
      constructor
      · intro hx; exact ⟨x + D.c, hx, add_sub_cancel_right x D.c⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [heq]
    exact hconn.image _ (continuous_id.sub continuous_const).continuousOn
  have hU_ne : U.Nonempty := by
    obtain ⟨x0, hx0⟩ := hne
    exact ⟨x0 - D.c, by simp [U, JohnV4.shift, hx0]⟩
  have hG_meas : MeasurableSet G := (V4.openEll D.H).measurableSet.diff hU_open.measurableSet
  have hG_bdd : Bornology.IsBounded G := by
    have hell_bdd : Bornology.IsBounded (V4.ell D.H) := by
      have hcomp : IsCompact (JohnV4.closedQuad 0 D.H) := by
        obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp D.pd.posSemidef.nonneg
        have hEq : D.H = Aᵀ * A := by simpa [Matrix.star_eq_conjTranspose] using hA
        have hdet : A.det ≠ 0 := by
          intro h0
          have hp := D.pd.det_pos
          rw [hEq, det_mul, h0, mul_zero] at hp
          exact lt_irrefl _ hp
        have hu := isUnit_iff_ne_zero.mpr hdet
        have himg : JohnV4.closedQuad 0 D.H = (fun z => A⁻¹ *ᵥ z) '' {z : V | JohnV4.normSq z ≤ 1} := by
          ext x
          simp only [JohnV4.closedQuad, sub_zero, mem_ofPred_eq, mem_image, hEq, JohnV4.gram]
          constructor
          · intro hx
            exact ⟨A *ᵥ x, hx, by rw [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec]⟩
          · rintro ⟨z, hz, rfl⟩
            rwa [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec]
        rw [himg]
        have hballC : IsCompact {z : V | JohnV4.normSq z ≤ 1} :=
          (isCompact_Icc (a := (-1 : V)) (b := 1)).of_isClosed_subset
            (isClosed_le JohnV4.contSq continuous_const) (fun z hz => JohnV4.coordBound z hz)
        exact hballC.image (JohnV4.mvCont A⁻¹)
      exact hcomp.isBounded.subset fun x hx => by
        change (x - 0) ⬝ᵥ (D.H *ᵥ (x - 0)) ≤ 1
        simpa [V4.ell] using (show x ⬝ᵥ (D.H *ᵥ x) < 1 from hx).le
    exact hell_bdd.subset Set.sdiff_subset
  have hρ : Pole.Density ρ := indicator_density hG_meas hG_bdd
  have hzero : ∀ y ∈ U, ρ y = 0 := fun y hy =>
    Set.indicator_of_notMem (show y ∉ G from fun h => h.2 hy) _
  have hdB (x : V) (hx : x ∈ U) (j k : J) :
      HasDerivAt (fun t => BField c ρ (Pole.line k x t) j)
        (Pole.conv ρ (db c j k) x) 0 :=
    conv_hasDerivAt_off_support hρ (Pole.bOff c j) (dbOff c j k) hU_open hzero k
      (hasDerivAt_b c j k) hx
  have hdF (x : V) (hx : x ∈ U) (k : J) :
      HasDerivAt (fun t => Pole.conv ρ Pole.f (Pole.line k x t))
        (Pole.conv ρ (df k) x) 0 :=
    conv_hasDerivAt_off_support hρ Pole.fOff (dfOff k) hU_open hzero k
      (hasDerivAt_f k) hx
  have hdv_aff (x : V) (hx : x ∈ U) (j k : J) :
      HasDerivAt (fun t => vField ν c ρ (Pole.line k x t) j) (M0 j k) 0 := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, Pole.line k x t ∈ U :=
      (Pole.lineCont k x).continuousAt.preimage_mem_nhds (by simpa [Pole.line] using hU_open.mem_nhds hx)
    have hlin : HasDerivAt (fun t => (M0 *ᵥ Pole.line k x t + m0) j) (M0 j k) 0 := by
      have heq : (fun t => (M0 *ᵥ Pole.line k x t + m0) j) =
          fun t => (M0 *ᵥ x + m0) j + t * M0 j k := by
        funext t
        rw [Pole.line, mulVec_add, mulVec_smul, mulVec_single_one]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
        ring
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M0 j k)).const_add ((M0 *ᵥ x + m0) j)
    refine hlin.congr_of_eventuallyEq (hmem.mono fun t ht => ?_)
    exact congrFun (hv _ ht) j
  have hdv_conv (x : V) (hx : x ∈ U) (j k : J) :
      HasDerivAt (fun t => vField ν c ρ (Pole.line k x t) j)
        (Pole.conv ρ (db c j k) x -
          (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ (df k) x) 0 := by
    exact (hdB x hx j k).sub ((hdF x hx k).const_mul ((1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0)))
  have hM_eq (x : V) (hx : x ∈ U) (j k : J) :
      M0 j k = Pole.conv ρ (db c j k) x -
        (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ (df k) x :=
    (hdv_aff x hx j k).unique (hdv_conv x hx j k)
  have hint_off (x : V) (hx : x ∈ U) {g : V → ℝ} (hg : Pole.Off g) :
      Integrable (fun y => g (x - y) * ρ y) := by
    have hne_y (y : V) (hy : y ∈ tsupport ρ) : x - y ≠ 0 := by
      intro h0
      have hxy : y = x := (sub_eq_zero.mp h0).symm
      rw [hxy] at hy
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem (hU_open.mem_nhds hx) hzero)) hy
    have hcont : ContinuousOn (fun y => g (x - y)) (tsupport ρ) := fun y hy =>
      ((hg _ (hne_y y hy)).comp (f := fun y => x - y) (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    obtain ⟨M1, hM1⟩ := hρ.supp.isCompact.exists_bound_of_continuousOn hcont
    obtain ⟨Cρ, hCρ⟩ := hρ.bound
    have hmg : Measurable g := measurable_of_measurable_on_compl_singleton 0
      (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hg z hz).continuousWithinAt)).measurable
    refine (integrable_const_indicator_compact hρ.supp.isCompact (max M1 0 * Cρ)).mono'
      (((hmg.comp (measurable_const.sub measurable_id)).mul hρ.meas).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ tsupport ρ
    · rw [Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul ((hM1 y hy).trans (le_max_left _ _)) (hCρ y) (norm_nonneg _) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]
  have hdivB (x : V) (hx : x ∈ U) : (∑ j : J, Pole.conv ρ (db c j j) x) = 0 := by
    have hne_y (y : V) (hy : y ∈ tsupport ρ) : x - y ≠ 0 := by
      intro h0
      have hxy : y = x := (sub_eq_zero.mp h0).symm
      rw [hxy] at hy
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem (hU_open.mem_nhds hx) hzero)) hy
    unfold Pole.conv
    rw [← integral_finsetSum _ (fun j _ => hint_off x hx (dbOff c j j))]
    have hzero_int : (fun y => ∑ j : J, db c j j (x - y) * ρ y) = fun _ => 0 := by
      funext y
      by_cases hy : y ∈ tsupport ρ
      · rw [← Finset.sum_mul, sum_db_diag_eq_zero c (hne_y y hy), zero_mul]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    rw [hzero_int, integral_zero]
  have hcurlB (x : V) (hx : x ∈ U) {k : J} (hk : k ≠ 2) :
      Pole.conv ρ (db c 2 k) x - Pole.conv ρ (db c k 2) x = -Pole.conv ρ (df k) x := by
    have hne_y (y : V) (hy : y ∈ tsupport ρ) : x - y ≠ 0 := by
      intro h0
      have hxy : y = x := (sub_eq_zero.mp h0).symm
      rw [hxy] at hy
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventually_of_mem (hU_open.mem_nhds hx) hzero)) hy
    unfold Pole.conv
    rw [← integral_sub (hint_off x hx (dbOff c 2 k)) (hint_off x hx (dbOff c k 2)), ← integral_neg]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    dsimp only
    by_cases hy : y ∈ tsupport ρ
    · rw [← sub_mul, db_curl_eq_neg_df c hk (hne_y y hy), neg_mul]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  let cF : V := fun k =>
    if k = 2 then -M0.trace / (1 - 2 * ν)
    else -(M0 2 k - M0 k 2) / (2 * (1 - ν))
  have hdF_const (x : V) (hx : x ∈ U) (k : J) :
      HasDerivAt (fun t => Pole.conv ρ Pole.f (Pole.line k x t)) (cF k) 0 := by
    have h1 := hdF x hx k
    have heq : Pole.conv ρ (df k) x = cF k := by
      by_cases hk : k = 2
      · subst hk
        have htr : M0.trace = -(1 - 2 * ν) * Pole.conv ρ (df 2) x := by
          rw [Matrix.trace, Fin.sum_univ_three]
          have h0 := hM_eq x hx 0 0
          have h1' := hM_eq x hx 1 1
          have h2' := hM_eq x hx 2 2
          have hd0 := hdivB x hx
          rw [Fin.sum_univ_three] at hd0
          simp only [Matrix.diag_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            zero_mul, mul_zero, sub_zero] at h0 h1' h2' ⊢
          linarith
        simp only [cF, ↓reduceIte, htr]
        field_simp [h12ν]
      · have h2k := hM_eq x hx 2 k
        have hk2 := hM_eq x hx k 2
        have hcurl := hcurlB x hx hk
        have hk' : (2 : J) ≠ k := Ne.symm hk
        simp only [hk', ↓reduceIte, zero_mul, mul_zero, sub_zero] at h2k hk2 ⊢
        simp only [cF, hk, ↓reduceIte]
        have hdiff : M0 2 k - M0 k 2 = -(2 * (1 - ν)) * Pole.conv ρ (df k) x := by linarith
        rw [hdiff]
        field_simp [h1ν]
    rwa [heq] at h1
  obtain ⟨dF, hF_aff⟩ := affine_of_const_partial_deriv hU_open hU_conn hU_ne cF hdF_const
  let A : M := Matrix.of fun j k =>
    M0 j k + (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * cF k
  let a : V := fun j =>
    m0 j + (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * dF
  have hB_aff (x : V) (hx : x ∈ U) : BField c ρ x = A *ᵥ x + a := by
    funext j
    have hvx := congrFun (hv x hx) j
    have hfx := hF_aff x hx
    unfold vField at hvx
    change BField c ρ x j = (∑ k, A j k * x k) + a j
    simp only [A, a, Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    have hM0x : (∑ k : J, M0 j k * x k) = (M0 *ᵥ x) j := rfl
    have hcFx : (∑ k : J, cF k * x k) = cF ⬝ᵥ x := rfl
    rw [hM0x, hcFx]
    have hve : BField c ρ x j - (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ Pole.f x =
        (M0 *ᵥ x) j + m0 j := hvx
    rw [hfx] at hve
    linarith [hve]
  have hA_trace : A.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [A, Matrix.diag_apply, Matrix.of_apply, cF, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, zero_mul, mul_zero, add_zero, mul_one]
    have htr : M0 0 0 + M0 1 1 + M0 2 2 = M0.trace := by
      rw [Matrix.trace, Fin.sum_univ_three]; rfl
    field_simp [h12ν]
    linarith [htr]
  exact ⟨BField c ρ, A, a, BField_continuous hρ c, hB_aff, hA_trace,
    fun i => integrable_V4_kernel hG_meas hG_bdd D.H c (D.p i),
    fun i => dot_BField_eq_integral_V4_kernel hG_meas hG_bdd D.H c (D.p i)⟩

/-- End-to-end rigidity theorem combining `JohnV4.rigidity` with `fieldData_of_vField_affine`:
    no `FieldData`, no `BField`, no contact kernel integrability or trace condition is assumed.
    Only affine difference of the normalized displacement `vField` on the connected open set `Ω`
    is required. -/
theorem rigidity_of_vField_affine {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (ν r : ℝ) (hr : r ≠ 1) (hl : 2 * ν ≤ r) (hu : r ≤ 3 - 4 * ν)
    (h1ν : 1 - ν ≠ 0) (h12ν : 1 - 2 * ν ≠ 0)
    (hv : ∀ D : JohnV4.Certificate Ω, ∃ (M0 : M) (m0 : V),
      ∀ x ∈ JohnV4.shift Ω D.c,
        vField ν ((1 - 2 * ν) / (r - 1))
          ((V4.ell D.H \ JohnV4.shift Ω D.c).indicator (1 : V → ℝ)) x = M0 *ᵥ x + m0) :
    ∃ (c : V) (H : M), H.PosDef ∧ Ω ⊆ JohnV4.openQuad c H ∧
      volume (JohnV4.openQuad c H \ Ω) = 0 ∧
      (Ω = interior (closure Ω) → Ω = JohnV4.openQuad c H) := by
  refine JohnV4.rigidity ho hb hne ν r hr hl hu ?_
  intro D
  obtain ⟨M0, m0, hM⟩ := hv D
  exact fieldData_of_vField_affine ho hconn hne D ν _ h1ν h12ν M0 m0 hM

#print axioms conv_hasDerivAt_off_support
#print axioms sum_db_diag_eq_zero
#print axioms db_curl_eq_neg_df
#print axioms fieldData_of_vField_affine
#print axioms rigidity_of_vField_affine

end GeminiEshelbyV4
