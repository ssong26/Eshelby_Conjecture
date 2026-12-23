import Mathlib.Algebra.Order.Star.Real
import Base
open MeasureTheory Filter Matrix Set
open scoped Topology
noncomputable section
namespace JohnV4

/-- Closed ellipsoid as inverse affine image of the Euclidean unit ball.
    The determinant nonzero requirement is explicit in the comparison theorem. -/
def body (A : M) (b : V) := {x : V | normSq (A *ᵥ x + b) ≤ 1}

theorem bodyVol (A : M) (b : V) (ha : A.det ≠ 0) :
    volume (body A b) =
    ENNReal.ofReal |A.det⁻¹| * volume {x : V | normSq x ≤ 1} := by
  let D := {x : V | normSq x ≤ 1}
  have hd : MeasurableSet D := (isClosed_le contSq continuous_const).measurableSet
  have ht : Measurable (fun x : V => x + b) := (continuous_id.add continuous_const).measurable
  have hl : Measurable (toLin' A) := (mvCont A).measurable
  change volume ((toLin' A) ⁻¹' ((fun x => x + b) ⁻¹' D)) = _
  rw [← Measure.map_apply hl (ht hd), Real.map_matrix_volume_pi_eq_smul_volume_pi ha,
    smul_apply, measure_preimage_add_right]
  rfl

theorem minimum {X : Set V} {A : M} {b : V} (h : Best X A b)
    (C : M) (d : V) (hd : C.det ≠ 0) (hs : X ⊆ body C d) :
    volume (body A b) ≤ volume (body C d) := by
  rw [bodyVol A b (abs_pos.mp h.2.1), bodyVol C d hd, abs_inv, abs_inv]
  gcongr ?_ * _
  apply ENNReal.ofReal_le_ofReal
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (abs_pos.mpr hd) (h.2.2 C d (fun _ hx => hs hx))

theorem gram (A : M) (x : V) : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = normSq (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem gramPD (A : M) (h : A.det ≠ 0) : (Aᵀ * A).PosDef := by
  have he : (Aᵀ * A).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self A
  exact he.posDef_iff_det_ne_zero.mpr (by rw [det_mul, det_transpose]; exact mul_ne_zero h h)

theorem strictInterior (A : M) (b : V) (x : V) (hx : normSq (A *ᵥ x + b) = 1)
    (c : V) (hc : A *ᵥ c + b = 0) : x ∉ interior (body A b) := by
  intro hin
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • (x-c) ∈ body A b :=
    (show Continuous (fun t : ℝ => x + t • (x-c)) by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hin)
  obtain ⟨t,ht,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  change normSq (A *ᵥ (x + t • (x-c)) + b) ≤ 1 at h
  rw [mulVec_add, mulVec_smul, mulVec_sub, eq_neg_of_add_eq_zero_left hc,
    sub_neg_eq_add, add_right_comm, sqExpand, hx] at h
  change 1 + t * (2 * normSq (A *ᵥ x + b) + t * 1) ≤ 1 at h
  rw [hx] at h
  nlinarith

