import Convolve
open MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
namespace Pole

def line (j : J) (x : V) (t : ℝ) : V := x + t • Pi.single j (1 : ℝ)
@[fun_prop] theorem lineCont (j : J) (x : V) : Continuous (line j x) := by unfold line; fun_prop

def D (j : J) (f : V → ℝ) (x : V) := deriv (fun t => f (line j x t)) 0

def Off (g : V → ℝ) := ∀ x, x ≠ 0 → ContinuousAt g x

theorem avoid (j : J) (x : V) :
    ∀ᵐ y : V ∂volume, ∀ t, line j (x-y) t ≠ 0 := by
  obtain ⟨k,hk⟩ := exists_ne j
  have h : ∀ᵐ y : V ∂volume, y k ≠ x k :=
    Measure.ae_eval_ne (fun _ : J => (volume : Measure ℝ)) k (x k)
  filter_upwards [h] with y hy t ht
  have hh := congrFun ht k
  simp [line, Pi.single_eq_of_ne hk] at hh
  exact hy (sub_eq_zero.mp hh).symm

variable {ρ f g : V → ℝ}
theorem differentiate (h : Density ρ) (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (ho : Off g)
    (j : J) (hd : ∀ x t, line j x t ≠ 0 →
      HasDerivAt (fun s => f (line j x s)) (g (line j x t)) t)
    (x : V) : HasDerivAt (fun t => conv ρ f (line j x t)) (conv ρ g x) 0 := by
  have mg : Measurable g := measurable_of_measurable_on_compl_singleton 0
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn g {x | x ≠ 0} from fun x hx => (ho x hx).continuousWithinAt)).measurable
  let F (t : ℝ) (y : V) := g (line j x t - y) * ρ y
  have eq (t : ℝ) (y : V) : line j x t - y = line j (x-y) t := add_sub_right_comm _ _ _
  have he (u : ℝ) : conv ρ f (line j x u) =
      (∫ t in (0:ℝ)..u, conv ρ g (line j x t)) + conv ρ f x := by
    have hi : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc 0 u)).prod volume) := by
      have hm : Measurable (Function.uncurry F) :=
        (mg.comp (((lineCont j x).measurable.comp measurable_fst).sub measurable_snd)).mul
          (h.meas.comp measurable_snd)
      exact (integrable_prod_iff hm.aestronglyMeasurable).mpr
        ⟨Eventually.of_forall fun t => absolute h hg (line j x t),
          (((convNorm h hg).comp (lineCont j x)).integrableOn_uIcc).mono_set uIoc_subset_uIcc⟩
    apply sub_eq_iff_eq_add.mp
    change (∫ y, f (line j x u - y) * ρ y) - (∫ y, f (x-y) * ρ y) =
      ∫ t in (0:ℝ)..u, ∫ y, F t y
    rw [← integral_sub (absolute h hf _) (absolute h hf _), intervalIntegral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [avoid j x] with y hy
    have hc : Continuous (fun t => F t y) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ((ho (line j x t - y) (by rw [eq]; exact hy t)).comp (f := fun u => line j x u - y) (x := t)
        ((lineCont j x).continuousAt.sub continuousAt_const)).mul continuousAt_const
    have ha (t : ℝ) : HasDerivAt (fun s => f (line j (x-y) s) * ρ y) (F t y) t := by
      unfold F
      rw [eq]
      exact (hd _ _ (hy t)).mul_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ha t)
      (hc.intervalIntegrable _ _),eq]
    simp [line]
  have hc := (contConv h hg).comp (lineCont j x)
  have hh := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (conv ρ f x)
  rw [funext he]
  simpa [Function.comp_def, line] using hh

