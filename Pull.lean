import Sep
open MeasureTheory Filter Matrix Set
open scoped Topology
noncomputable section
namespace JohnV4

theorem rawData {Y : Set V} (hc : IsCompact Y) (hb : ∀ x ∈ Y, normSq x ≤ 1)
    (hm : ∀ C d, Fits Y C d → |C.det| ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → V) (w : I → ℝ),
      (∀ i, p i ∈ Y ∧ normSq (p i) = 1) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ (∀ j, ∑ i, w i * p i j = 0) ∧
      ∀ j k, ∑ i, w i * (p i j * p i k) = (if j = k then 1 else 0 : ℝ)/3 := by
  obtain ⟨I,fi,z,w,hz,_,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull
    (contactsHull hc hb hm)
  have hi : Nonempty I := by
    by_contra! h
    simp at hs
  choose p hp hpt using fun i => hz (mem_range_self i)
  refine ⟨I,fi,hi,p,w,hp,hw,hs,?_,?_⟩
  · intro j
    have h := congrFun he (j,none)
    simpa [Finset.sum_apply, ← hpt, liftPt, target] using h
  · intro j k
    have h := congrFun he (j,some k)
    simpa [Finset.sum_apply, ← hpt, liftPt, target] using h

theorem transform {I : Type} [Fintype I] (B : M) (p : I → V) (w : I → ℝ)
    (h0 : ∀ j, ∑ i, w i * p i j = 0)
    (h2 : ∀ j k, ∑ i, w i * (p i j * p i k) = (if j = k then 1 else 0 : ℝ)/3) :
    (∀ j, ∑ i, w i * (B *ᵥ p i) j = 0) ∧
    ∀ j k, ∑ i, w i * ((B *ᵥ p i) j * (B *ᵥ p i) k) = (B * Bᵀ) j k / 3 := by
  have aux (j l : J) : ∑ i, w i * (p i l * (B *ᵥ p i) j) = B j l / 3 := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    have eq (b d x y : ℝ) : b*(x*(d*y)) = d*(b*(x*y)) := by ring
    simp only [eq (w _) (B _ _) (p _ _) (p _ _), ← Finset.mul_sum, h2]
    simp [mul_ite, div_eq_mul_inv]
  constructor
  · intro j
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (w _) (B _ _), ← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]
  · intro j k
    have step (i : I) : w i * ((B *ᵥ p i) j * (B *ᵥ p i) k) =
        ∑ l, B j l * (w i * (p i l * (B *ᵥ p i) k)) := by
      change w i * ((∑ l, B j l * p i l) * _) = _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    simp_rw [step]
    rw [Finset.sum_comm, Matrix.mul_apply, Finset.sum_div]
    simp only [← Finset.mul_sum, aux, transpose_apply, mul_div_assoc]

def aff (A : M) (b x : V) := A *ᵥ x + b

theorem normalized {X : Set V} {A : M} {b : V} (h : Best X A b)
    (C : M) (d : V) (hf : Fits (aff A b '' X) C d) : |C.det| ≤ 1 := by
  have he : Fits X (C*A) (C *ᵥ b + d) := by
    intro x hx
    have hh := hf (aff A b x) (mem_image_of_mem _ hx)
    rwa [aff, mulVec_add, mulVec_mulVec, add_assoc] at hh
  have hh := h.2.2 _ _ he
  rw [det_mul, abs_mul] at hh
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hh :
      |C.det| * |A.det| ≤ 1 * |A.det|) h.2.1

theorem invImage (A : M) (ha : IsUnit A.det) (b x : V) :
    A⁻¹ *ᵥ (aff A b x) + -(A⁻¹ *ᵥ b) = x := by
  rw [aff, mulVec_add, mulVec_mulVec, nonsing_inv_mul A ha, one_mulVec, add_neg_cancel_right]

theorem shape (A : M) (ha : IsUnit A.det) :
    (Aᵀ * A) * (A⁻¹ * (A⁻¹)ᵀ) = 1 := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ, mul_nonsing_inv A ha, Matrix.mul_one,
    ← transpose_mul, nonsing_inv_mul A ha, transpose_one]

