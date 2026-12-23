import Base
open MeasureTheory Filter Matrix Set
open scoped Topology
noncomputable section
namespace JohnV4

theorem step {X : Set V} {o : V} (ho : o ∈ interior X) :
    ∃ t : ℝ, 0 < t ∧ ∀ j : J, o + t • Pi.single j (1 : ℝ) ∈ X := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : J, o + t • Pi.single j (1 : ℝ) ∈ X := by
    rw [Filter.eventually_all]
    intro j
    have h : Continuous (fun t : ℝ => o + t • Pi.single j (1 : ℝ)) := by fun_prop
    exact h.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp ho)
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists


theorem coordBound (x : V) (h : normSq x ≤ 1) : x ∈ Icc (-1 : V) 1 := by
  have he (i : J) : (x i)^2 ≤ 1 := (sqCoord x i).trans h
  constructor <;> intro i
  · change -1 ≤ x i
    nlinarith only [he i]
  · change x i ≤ 1
    nlinarith only [he i]

theorem recover (A : M) (o b : V) (t : ℝ) (ht : 0 < t) (i j : J) :
    ((A *ᵥ (o + t • Pi.single j (1 : ℝ)) + b) i - (A *ᵥ o + b) i) / t = A i j := by
  rw [mulVec_add, mulVec_smul, mulVec_single_one]
  change ((A *ᵥ o) i + t * A i j + b i - ((A *ᵥ o) i + b i)) / t = A i j
  apply (div_eq_iff ht.ne').mpr
  ring

theorem feasibleCompact (X : Set V) (ho : (interior X).Nonempty) :
    IsCompact {u : M × V | Fits X u.1 u.2} := by
  obtain ⟨o,ho⟩ := ho
  obtain ⟨t,ht,hs⟩ := step ho
  let box := Icc (-1 : V) 1
  have hbox : IsCompact box := isCompact_Icc
  let R (z : V × (J → V)) : M := Matrix.of fun i j => (z.2 j i - z.1 i)/t
  let T (z : V × (J → V)) := (R z, z.1 - R z *ᵥ o)
  have cr : Continuous R := by
    apply continuous_matrix
    intro i j
    change Continuous (fun z : V × (J → V) => (z.2 j i - z.1 i)/t)
    fun_prop
  have ct : Continuous T := by
    unfold T
    exact cr.prodMk (continuous_fst.sub (cr.matrix_mulVec continuous_const))
  refine ((hbox.prod (isCompact_univ_pi fun _ : J => hbox)).image ct).of_isClosed_subset ?_ ?_
  · simp only [Fits, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (contSq.comp ((continuous_fst.matrix_mulVec continuous_const).add continuous_snd))
        continuous_const
  · rintro ⟨A,b⟩ h
    change Fits X A b at h
    let u (x : V) := A *ᵥ x + b
    have hb (x : V) (hx : x ∈ X) : u x ∈ box := coordBound _ (h x hx)
    let z := (u o, fun j : J => u (o + t • Pi.single j (1 : ℝ)))
    refine ⟨z, ⟨hb _ (interior_subset ho), fun j _ => hb _ (hs j)⟩, ?_⟩
    have hr : R z = A := by
      ext i j
      exact recover A o b t ht i j
    change (R z, u o - R z *ᵥ o) = _
    rw [hr]
    simp [u]

theorem smallFit {X : Set V} (hc : IsCompact X) :
    ∃ A : M, Fits X A 0 ∧ 0 < |A.det| := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ X, normSq (t • x) < 1 := by
    apply hc.eventually_forall_of_forall_eventually
    intro x _
    exact (show Continuous (fun z : ℝ × V => normSq (z.1 • z.2)) by fun_prop).tendsto (0,x)
      |>.eventually (gt_mem_nhds (by simp [normSq] : normSq ((0 : ℝ) • x) < 1))
  obtain ⟨t, ht, h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  have hf : Fits X (t • (1 : M)) 0 := by
    intro x hx
    simpa [smul_mulVec] using (h x hx).le
  refine ⟨_,hf,?_⟩
  rw [det_smul, det_one]
  positivity


def score (z : M × V) : ℝ := |z.1.det|

theorem cs : Continuous score := continuous_fst.matrix_det.abs

set_option maxHeartbeats 800000 in
theorem optimum {X : Set V} (hc : IsCompact X) (ho : (interior X).Nonempty) :
    ∃ A b, Best X A b := by
  obtain ⟨C,hf,hpos⟩ := smallFit hc
  let D : Set (M × V) := {u | Fits X u.1 u.2}
  have hh : (C,(0 : V)) ∈ D := hf
  have hcompact : IsCompact D := feasibleCompact X ho
  obtain ⟨z,hz,hmax⟩ := hcompact.exists_isMaxOn ⟨_,hh⟩ cs.continuousOn
  have hb (P : M × V) (hP : P ∈ D) : score P ≤ score z := hmax hP
  refine ⟨z.1,z.2,hz,?_,?_⟩
  · exact lt_of_lt_of_le hpos (hb (C,0) hh)
  · intro T d hd
    exact hb (T,d) hd

