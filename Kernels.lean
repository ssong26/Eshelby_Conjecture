import Lines
open MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
namespace Pole

def R (x : V) := Real.sqrt (∑ j, (x j)^2)
def h (x : V) := -R x / (8*Real.pi)
def n (x : V) := -1 / (4*Real.pi*R x)
def h1 (x : V) := -x 2 / (8*Real.pi*R x)
def h2 (x : V) := -(1/R x - (x 2)^2/(R x)^3)/(8*Real.pi)
def k (c : ℝ) (x : V) := h2 x - c*n x
def f (x : V) := x 2 / (4*Real.pi*(R x)^3)
def b (c : ℝ) (j : J) (x : V) :=
  x j / (8*Real.pi*(R x)^3) * (1-2*c-3*((x 2)^2/(R x)^2))
def grad (c : ℝ) (j : J) (x : V) := b c j x + (if 2 = j then 1 else 0 : ℝ) * f x

theorem rpos {x : V} (hx : x ≠ 0) : 0 < R x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩)

theorem rs (x : V) (a : ℝ) (ha : 0 < a) : R (a • x) = a * R x := by
  simp only [R,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

theorem homogeneous {g : V → ℝ} (d : ℕ) (hd : d < 3) (ho : Off g)
    (hs : ∀ x : V, x ≠ 0 → ∀ a : ℝ, 0 < a → g (a • x) = (a^d)⁻¹*g x) :
    LocallyIntegrable g volume := by
  have hc : ContinuousOn g {x | x ≠ 0} := fun x hx => (ho x hx).continuousWithinAt
  have hm : Measurable g := measurable_of_measurable_on_compl_singleton 0
    (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  have hsub : sphere (0 : V) 1 ⊆ {x | x ≠ 0} := fun x hx =>
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn (hc.mono hsub)
  refine locallyIntegrable_of_norm_le_rpow (C := C) (α := d) (by simp [V,LeanSolid.Math.Vector])
    (by simp [V,LeanSolid.Math.Vector,hd]) ?_ hm.aestronglyMeasurable
  filter_upwards [(volume : Measure V).ae_ne 0] with x hx
  have hp := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  have he := hs _ (hsub hu) ‖x‖ hp
  rw [smul_inv_smul₀ hp.ne'] at he
  rw [he, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖^d)⁻¹),
    Real.rpow_neg hp.le,Real.rpow_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ hu) (by positivity)

@[fun_prop] theorem Rc : Continuous R := by unfold R; fun_prop

theorem hLI : LocallyIntegrable h volume :=
  (show Continuous h by unfold h; fun_prop).locallyIntegrable

theorem nOff : Off (n) := by
  intro x hx
  have hr := rpos hx
  unfold n
  fun_prop (disch := positivity)

theorem nLI : LocallyIntegrable (n) volume := by
  apply homogeneous 1 (by decide) (nOff)
  intro x hx a ha
  have hr := rpos hx
  have hp := Real.pi_pos
  simp only [n, rs x a ha]
  field_simp

theorem h1Off : Off (h1) := by
  intro x hx
  have hr := rpos hx
  unfold h1
  fun_prop (disch := positivity)

theorem h1LI : LocallyIntegrable (h1) volume := by
  apply homogeneous 0 (by decide) (h1Off)
  intro x hx a ha
  have hr := rpos hx
  have hp := Real.pi_pos
  simp only [h1, rs x a ha, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem h2Off : Off (h2) := by
  intro x hx
  have hr := rpos hx
  unfold h2
  fun_prop (disch := positivity)

theorem h2LI : LocallyIntegrable (h2) volume := by
  apply homogeneous 1 (by decide) (h2Off)
  intro x hx a ha
  have hr := rpos hx
  have hp := Real.pi_pos
  simp only [h2, rs x a ha, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem kOff (c : ℝ) : Off (k c) := by
  intro x hx
  have hr := rpos hx
  unfold k h2 n
  fun_prop (disch := positivity)

theorem kLI (c : ℝ) : LocallyIntegrable (k c) volume := by
  apply homogeneous 1 (by decide) (kOff c)
  intro x hx a ha
  have hr := rpos hx
  have hp := Real.pi_pos
  simp only [k, h2, n, rs x a ha, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem fOff : Off (f) := by
  intro x hx
  have hr := rpos hx
  unfold f
  fun_prop (disch := positivity)

theorem fLI : LocallyIntegrable (f) volume := by
  apply homogeneous 2 (by decide) (fOff)
  intro x hx a ha
  have hr := rpos hx
  have hp := Real.pi_pos
  simp only [f, rs x a ha, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem bOff (c : ℝ) (j : J) : Off (b c j) := by
  intro x hx
  have hr := rpos hx
  unfold b
  fun_prop (disch := positivity)

theorem bLI (c : ℝ) (j : J) : LocallyIntegrable (b c j) volume := by
  apply homogeneous 2 (by decide) (bOff c j)
  intro x hx a ha
  have hr := rpos hx
  have hp := Real.pi_pos
  simp only [b, rs x a ha, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem gradOff (c : ℝ) (j : J) : Off (grad c j) := by
  intro x hx
  have hr := rpos hx
  unfold grad b f
  fun_prop (disch := positivity)

theorem gradLI (c : ℝ) (j : J) : LocallyIntegrable (grad c j) volume := by
  apply homogeneous 2 (by decide) (gradOff c j)
  intro x hx a ha
  have hr := rpos hx
  have hp := Real.pi_pos
  simp only [grad, b, f, rs x a ha, Pi.smul_apply, smul_eq_mul]
  field_simp


