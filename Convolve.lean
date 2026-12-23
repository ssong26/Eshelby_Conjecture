import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import LeanSolid.Math.Definitions
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
namespace Pole

abbrev J := Fin 3
abbrev V := LeanSolid.Math.Vector 3

structure Density (ρ : V → ℝ) : Prop where
  meas : Measurable ρ
  bound : ∃ C : ℝ, ∀ y, ‖ρ y‖ ≤ C
  supp : HasCompactSupport ρ

def conv (ρ f : V → ℝ) (x : V) := ∫ y, f (x-y) * ρ y
variable {ρ f : V → ℝ}

theorem pairContinuous (h : Density ρ) :
    Continuous (fun g : Lp ℝ 1 (volume : Measure V) => ∫ y, g y * ρ y) := by
  obtain ⟨C,hC⟩ := h.bound
  have h0 := (norm_nonneg _).trans (hC 0)
  refine ((lipschitzWith_iff_dist_le_mul (K := C.toNNReal)).mpr ?_).continuous
  intro g k
  have hg := (L1.integrable_coeFn g).mul_bdd h.meas.aestronglyMeasurable (Eventually.of_forall hC)
  have hk := (L1.integrable_coeFn k).mul_bdd h.meas.aestronglyMeasurable (Eventually.of_forall hC)
  rw [Real.coe_toNNReal _ h0, dist_eq_norm, ← integral_sub hg hk, L1.dist_eq_integral_dist, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (((L1.integrable_coeFn g).sub (L1.integrable_coeFn k)).norm.const_mul C)
  exact Eventually.of_forall fun y => by
    simp only [Pi.sub_apply, ← sub_mul, norm_mul]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

theorem globalConv (h : Density ρ) (hf : Integrable f) : Continuous (conv ρ f) := by
  let g : C(V, C(V, V)) :=
    ContinuousMap.curry (⟨fun p : V × V => p.1 - p.2, by fun_prop⟩ : C(V × V, V))
  have hg (x : V) : MeasurePreserving (g x) volume volume :=
    volume.measurePreserving_sub_left x
  have hc := (continuous_const (X := V) (y := hf.toL1 f)).compMeasurePreservingLp
    g.continuous hg (by simp)
  refine ((pairContinuous h).comp hc).congr fun x => integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_compMeasurePreserving (hf.toL1 f) (hg x)).trans
    ((hg x).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1)] with y hy
  exact congrArg (fun z => z * ρ y) hy

theorem cutoff (h : Density ρ) (hf : LocallyIntegrable f volume) (x : V) :
    ∃ k : V → ℝ, Integrable k ∧
      ∀ᶠ z in 𝓝 x, ∀ y, k (z-y) * ρ y = f (z-y) * ρ y := by
  let K := (fun p : V × V => p.1 - p.2) '' (closedBall x 1 ×ˢ tsupport ρ)
  have hk : IsCompact K := ((isCompact_closedBall x 1).prod h.supp.isCompact).image
    (continuous_fst.sub continuous_snd)
  refine ⟨K.indicator f,(integrable_indicator_iff hk.measurableSet).mpr
    (hf.integrableOn_isCompact hk),?_⟩
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with z hz y
  by_cases hy : ρ y = 0
  · simp [hy]
  rw [Set.indicator_of_mem (show z - y ∈ K from ⟨(z,y),⟨hz,subset_tsupport ρ hy⟩,rfl⟩)]

theorem absolute (h : Density ρ) (hf : LocallyIntegrable f volume) (x : V) :
    Integrable (fun y => f (x-y) * ρ y) := by
  obtain ⟨k,hk,he⟩ := cutoff h hf x
  obtain ⟨C,hC⟩ := h.bound
  exact ((hk.comp_sub_left x).mul_bdd h.meas.aestronglyMeasurable
    (Eventually.of_forall hC)).congr (Eventually.of_forall he.self_of_nhds)

theorem contConv (h : Density ρ) (hf : LocallyIntegrable f volume) : Continuous (conv ρ f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨k,hk,he⟩ := cutoff h hf x
  apply (globalConv h hk).continuousAt.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  exact integral_congr_ae (Eventually.of_forall fun y => (hz y).symm)

theorem normDensity (h : Density ρ) : Density (fun y => ‖ρ y‖) := by
  obtain ⟨C,hc⟩ := h.bound
  exact ⟨h.meas.norm, ⟨C, fun y => by simpa using hc y⟩,
    HasCompactSupport.intro h.supp.isCompact fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]⟩

theorem convNorm (h : Density ρ) (hf : LocallyIntegrable f volume) :
    Continuous (fun x : V => ∫ y, ‖f (x-y) * ρ y‖) := by
  simp only [norm_mul]
  exact contConv (f := fun z => ‖f z‖) (normDensity h) (locallyIntegrableOn_univ.mp
    (locallyIntegrableOn_univ.mpr hf).norm)

