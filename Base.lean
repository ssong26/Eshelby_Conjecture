import LeanSolid.Math.Definitions
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
open MeasureTheory Filter Matrix Set
open scoped Topology
noncomputable section
namespace JohnV4
abbrev J := Fin 3
abbrev V := LeanSolid.Math.Vector 3
abbrev M := LeanSolid.Math.Tensor 3

theorem compactHull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let D (m : ℕ) := {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ (Set.univ.pi (fun _ : Fin m => S))
  let f (m : ℕ) (x : (Fin m → ℝ) × (Fin m → E)) := ∑ i, x.1 i • x.2 i
  have h : convexHull ℝ S =
      ⋃ m ∈ Set.Iic (Module.finrank ℝ E + 1), f m '' D m := by
    ext x
    simp only [mem_iUnion, mem_image, mem_Iic]
    constructor
    · intro hx
      obtain ⟨ι, fi, z, w, hz, ha, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1), (w ∘ e, z ∘ e), ?_, ?_⟩
      · exact ⟨⟨fun i => (hw _).le, (Equiv.sum_comp e w).trans hs⟩,
          fun i _ => hz (mem_range_self _)⟩
      · exact (Equiv.sum_comp e (fun i => w i • z i)).trans he
    · rintro ⟨m, _, ⟨w,z⟩, ⟨⟨hw, hs⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw i) hs
        (fun i _ => subset_convexHull ℝ S (hz i (mem_univ _)))
  rw [h]
  have cs (m : ℕ) : IsCompact {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    refine (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · intro w hw
      exact ⟨hw.1, fun i => (Finset.single_le_sum (f := w) (fun j _ => hw.1 j)
        (Finset.mem_univ i)).trans_eq hw.2⟩
  exact (Set.finite_Iic _).isCompact_biUnion fun m _ =>
    ((cs m).prod (isCompact_univ_pi fun _ => hS)).image
      (by unfold f; fun_prop)


def normSq (x : V) : ℝ := x ⬝ᵥ x

@[fun_prop] theorem contSq : Continuous normSq := by
  unfold normSq dotProduct
  fun_prop

def Fits (X : Set V) (A : M) (b : V) : Prop :=
  ∀ x ∈ X, normSq (A *ᵥ x + b) ≤ 1

def Best (X : Set V) (A : M) (b : V) : Prop :=
  Fits X A b ∧ 0 < |A.det| ∧ ∀ C d, Fits X C d → |C.det| ≤ |A.det|

theorem sqCoord (x : V) (j : J) : (x j)^2 ≤ normSq x := by
  unfold normSq dotProduct
  rw [sq]
  exact Finset.single_le_sum (f := fun i => x i * x i)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)

theorem sqExpand (x v : V) (t : ℝ) :
    normSq (x + t • v) = normSq x + t * (2 * (x ⬝ᵥ v) + t * normSq v) := by
  simp only [normSq, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm v x]
  ring

theorem mvCont (A : M) : Continuous (fun x : V => A *ᵥ x) := by
  apply continuous_pi
  intro j
  change Continuous (fun x : V => ∑ k, A j k * x k)
  fun_prop

