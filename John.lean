import Mathlib.Analysis.Matrix.Order
import Exist
import Volume
import Pull
open MeasureTheory Filter Matrix Set
open scoped Topology
noncomputable section
namespace JohnV4

def shift (Ω : Set V) (c : V) := {x | x + c ∈ Ω}
def closedQuad (c : V) (H : M) := {x | (x-c) ⬝ᵥ (H *ᵥ (x-c)) ≤ 1}

structure Certificate (Ω : Set V) where
  c : V
  H : M
  G : M
  pd : H.PosDef
  gpd : G.PosDef
  inverse : H * G = 1
  cover : closure Ω ⊆ closedQuad c H
  least : ∀ (C : M) d, C.det ≠ 0 → closure Ω ⊆ body C d →
    volume (closedQuad c H) ≤ volume (body C d)
  inside : ∀ x ∈ shift Ω c, x ⬝ᵥ (H *ᵥ x) < 1
  I : Type
  fi : Fintype I
  ne : Nonempty I
  p : I → V
  w : I → ℝ
  positive : ∀ i, 0 < w i
  boundary : ∀ i, p i + c ∈ frontier Ω
  contact : ∀ i, p i ⬝ᵥ (H *ᵥ p i) = 1
  total : ∑ i, w i = 1
  first : ∀ j, ∑ i, w i * p i j = 0
  second : ∀ j k, ∑ i, w i * (p i j * p i k) = G j k / 3

theorem quadEq (A : M) (b c : V) (hc : A *ᵥ c + b = 0) :
    closedQuad c (Aᵀ * A) = body A b := by
  ext x
  simp only [closedQuad, body, mem_ofPred_eq]
  rw [gram, mulVec_sub,
    eq_neg_of_add_eq_zero_left hc, sub_neg_eq_add]

set_option maxHeartbeats 900000 in
theorem john {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) : Nonempty (Certificate Ω) := by
  have hk := hb.isCompact_closure
  have hsub : Ω ⊆ interior (closure Ω) := interior_maximal subset_closure ho
  obtain ⟨A,b,h⟩ := optimum hk (hne.mono hsub)
  have ha := abs_pos.mp h.2.1
  have hu := isUnit_iff_ne_zero.mpr ha
  let c := -(A⁻¹ *ᵥ b)
  have hc : A *ᵥ c + b = 0 := by
    unfold c
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec, neg_add_cancel]
  have he := quadEq A b c hc
  have hs : closure Ω ⊆ body A b := fun _ hx => h.1 _ hx
  have hi (x : V) (hx : x ∈ Ω) : normSq (aff A b x) < 1 := by
    refine lt_of_le_of_ne (h.1 x (subset_closure hx)) ?_
    exact fun eq => strictInterior A b x eq c hc (interior_mono hs (hsub hx))
  let Y := aff A b '' closure Ω
  have hy : IsCompact Y := hk.image ((mvCont A).add continuous_const)
  have hball : ∀ x ∈ Y, normSq x ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.1 x hx
  obtain ⟨I,fi,ne,z,w,hz,hw,ht,h0,h2⟩ := rawData hy hball (normalized h)
  let p := fun i => A⁻¹ *ᵥ z i
  have hq (i : I) : A *ᵥ p i = z i := by
    unfold p
    rw [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec]
  have hg : (A⁻¹ * (A⁻¹)ᵀ).PosDef := by
    simpa using gramPD (A⁻¹)ᵀ (by rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero ha)
  obtain ⟨hf,hd⟩ := transform A⁻¹ z w h0 h2
  refine ⟨⟨c,Aᵀ*A,A⁻¹*(A⁻¹)ᵀ,gramPD A ha,hg,shape A hu,he.symm ▸ hs,?_,?_,
    I,fi,ne,p,w,hw,?_,?_,ht,hf,hd⟩⟩
  · intro C d hn hh
    rw [he]
    exact minimum h C d hn hh
  · intro x hx
    have hx' := hi (x+c) hx
    rwa [aff, mulVec_add, add_assoc, hc, add_zero, ← gram] at hx'
  · intro i
    obtain ⟨x,hx,eq⟩ := (hz i).1
    have hi' : p i + c = x := by
      change A⁻¹ *ᵥ z i + -(A⁻¹ *ᵥ b) = x
      rw [← eq, invImage A hu]
    rw [hi', frontier, ho.interior_eq]
    exact ⟨hx, fun hh => (hi x hh).ne (eq.symm ▸ (hz i).2)⟩
  · intro i
    rw [gram,hq]
    exact (hz i).2
#print axioms john

open scoped MatrixOrder in
theorem Certificate.minimal {Ω : Set V} (D : Certificate Ω)
    (d : V) (P : M) (hp : P.PosDef) (hh : closure Ω ⊆ closedQuad d P) :
    volume (closedQuad D.c D.H) ≤ volume (closedQuad d P) := by
  obtain ⟨A,he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  have eq : P = Aᵀ * A := by simpa [Matrix.star_eq_conjTranspose] using he
  have ha : A.det ≠ 0 := by
    intro hn
    have hz := hp.det_pos
    rw [eq,det_mul,hn,mul_zero] at hz
    exact lt_irrefl _ hz
  have ht : closedQuad d P = body A (-(A *ᵥ d)) := by
    rw [eq]
    exact quadEq A _ _ (add_neg_cancel _)
  rw [ht] at hh ⊢
  exact D.least _ _ ha hh

#print axioms Certificate.minimal

