import Base
open MeasureTheory Filter Matrix Set
open scoped Topology
noncomputable section
namespace JohnV4

abbrev Index := J × Option J
abbrev Space := Index → ℝ
def liftPt (x : V) (k : Index) : ℝ :=
  x k.1 * (match k.2 with | none => 1 | some j => x j)
def target (k : Index) : ℝ :=
  match k.2 with | none => 0 | some j => (if k.1 = j then 1 else 0 : ℝ)/3

theorem rep (f : Space →L[ℝ] ℝ) :
    ∃ (S : M) (b : V), (∀ x, f (liftPt x) = x ⬝ᵥ (S *ᵥ x + b)) ∧
      f target = S.trace / 3 := by
  let c := fun i : Index => f (Pi.single i 1)
  have hf (z : Space) : f z = ∑ i : J, (z (i,none)*c (i,none) +
      ∑ j : J, z (i,some j)*c (i,some j)) := by
    calc
      f z = f (∑ i, z i • (Pi.single i 1 : Space)) := by
        congr 1
        simp [← Pi.single_smul', Finset.univ_sum_single]
      _ = _ := by simp [map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type,
        Fintype.sum_option, c]
  refine ⟨Matrix.of fun i j => c (i,some j), fun i => c (i,none), ?_, ?_⟩
  · intro x
    rw [hf]
    simp only [liftPt, dotProduct, mulVec, Pi.add_apply, of_apply, mul_one, mul_add,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  · rw [hf]
    simp [target, Matrix.trace, ite_mul, Finset.mul_sum, div_eq_mul_inv, mul_comm]

theorem separation {U : Set V} (hu : IsCompact U) (h1 : ∀ x ∈ U, normSq x = 1)
    (h : target ∉ convexHull ℝ (liftPt '' U)) :
    ∃ (S : M) (b : V), 0 < S.trace ∧ ∀ x ∈ U, x ⬝ᵥ (S *ᵥ x + b) < 0 := by
  have cl : Continuous liftPt := by
    apply continuous_pi
    rintro ⟨i, _ | j⟩ <;> simp [liftPt] <;> fun_prop
  obtain ⟨f,u,hf,ht⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (compactHull (hu.image cl)).isClosed h
  obtain ⟨S,b,he,ha⟩ := rep f
  refine ⟨S - u • (1 : M), b, ?_, ?_⟩
  · rw [ha] at ht
    simp [trace_sub, trace_smul, trace_one]
    linarith
  · intro x hx
    have hh := hf _ (subset_convexHull ℝ _ (mem_image_of_mem liftPt hx))
    rw [he] at hh
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, show x ⬝ᵥ x = 1 from h1 x hx]
    rw [dotProduct_add] at hh
    linarith

theorem detRise (S : M) (hs : 0 < S.trace) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < (1 + t • S).det := by
  let r := S 0 0*S 1 1 + S 0 0*S 2 2 + S 1 1*S 2 2 -
    S 0 1*S 1 0 - S 0 2*S 2 0 - S 1 2*S 2 1
  have e (t : ℝ) : (1 + t • S).det =
      1 + t * (S.trace + t * (r + t * S.det)) := by
    simp [det_fin_three, Matrix.trace, Fin.sum_univ_succ, r]
    ring
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < S.trace + t * (r + t * S.det) :=
    (show Continuous (fun t : ℝ => S.trace + t * (r + t * S.det)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hs : 0 < S.trace + 0 * (r + 0 * S.det)))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h ht
  rw [e]
  exact lt_add_of_pos_right _ (mul_pos ht h)

theorem shrink {Y : Set V} (hc : IsCompact Y) (hb : ∀ x ∈ Y, normSq x ≤ 1)
    (S : M) (s : V) (hneg : ∀ x ∈ Y, normSq x = 1 → x ⬝ᵥ (S *ᵥ x + s) < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Fits Y (1 + t • S) (t • s) := by
  let v (x : V) := S *ᵥ x + s
  let D (t : ℝ) (x : V) := 2 * (x ⬝ᵥ v x) + t * normSq (v x)
  have cv : Continuous v := (mvCont S).add continuous_const
  have cd : Continuous (fun z : ℝ × V => D z.1 z.2) := by
    unfold D dotProduct
    fun_prop
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ Y, D t x < 0 ∨ normSq x + t * D t x < 1 := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    rcases (hb x hx).eq_or_lt with h | h
    · have hd : D 0 x < 0 := by
        simpa [D, v] using mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) (hneg x hx h)
      have ev : ∀ᶠ z : ℝ × V in 𝓝 (0,x), D z.1 z.2 < 0 :=
        (cd.tendsto (0,x)).eventually (gt_mem_nhds hd)
      exact ev.mono fun _ hz => Or.inl hz
    · have ce : Continuous (fun z : ℝ × V => normSq z.2 + z.1 * D z.1 z.2) :=
        (contSq.comp continuous_snd).add (continuous_fst.mul cd)
      have he : normSq x + 0 * D 0 x < 1 := by simpa using h
      have ev : ∀ᶠ z : ℝ × V in 𝓝 (0,x), normSq z.2 + z.1 * D z.1 z.2 < 1 :=
        (ce.tendsto (0,x)).eventually (gt_mem_nhds he)
      exact ev.mono fun _ hz => Or.inr hz
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  intro x hx
  rw [add_mulVec, one_mulVec, smul_mulVec, add_assoc, ← smul_add, sqExpand]
  change normSq x + t * D t x ≤ 1
  rcases ht x hx with hd|hd
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt (show 0 < t from ht0)) hd.le)).trans (hb x hx)
  exact hd.le

theorem contactsHull {Y : Set V} (hc : IsCompact Y) (hb : ∀ x ∈ Y, normSq x ≤ 1)
    (hm : ∀ C d, Fits Y C d → |C.det| ≤ 1) :
    target ∈ convexHull ℝ (liftPt '' (Y ∩ {x | normSq x = 1})) := by
  by_contra h
  obtain ⟨S,s,hs,hneg⟩ := separation
    (hc.inter_right (isClosed_eq contSq continuous_const)) (fun _ hx => hx.2) h
  obtain ⟨t,ht,hf⟩ := ((detRise S hs).and
    (shrink hc hb S s (fun x hx hq => hneg x ⟨hx,hq⟩))).exists
  exact (ht.trans_le (le_abs_self _)).not_ge (hm _ _ hf)

