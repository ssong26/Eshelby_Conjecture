import John
import Contact
open MeasureTheory Filter Matrix Set
open scoped Topology
noncomputable section
namespace JohnV4

def openQuad (c : V) (H : M) := {x | (x-c) ⬝ᵥ (H *ᵥ (x-c)) < 1}

theorem openQ (c : V) (H : M) : IsOpen (openQuad c H) :=
  (V4.openEll H).preimage (continuous_id.sub continuous_const)


/-- Strict and weak quadratic inequalities give exactly the interior and
    its closed containing ellipsoid. Radial expansion rules out equality. -/
theorem interiorQuad (c : V) (H : M) : interior (closedQuad c H) = openQuad c H := by
  have hsub : openQuad c H ⊆ closedQuad c H := by
    intro x hx
    change (x-c) ⬝ᵥ (H *ᵥ (x-c)) < 1 at hx
    exact hx.le
  refine Set.Subset.antisymm ?_ (interior_maximal hsub (openQ c H))
  intro x hx
  have hle : (x-c) ⬝ᵥ (H *ᵥ (x-c)) ≤ 1 := interior_subset hx
  refine hle.lt_of_ne ?_
  intro he
  have ev : ∀ᶠ t : ℝ in 𝓝 0, x + t • (x-c) ∈ closedQuad c H :=
    (show Continuous (fun t : ℝ => x + t • (x-c)) by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  have eq : x + t • (x-c) - c = (1+t) • (x-c) := by
    rw [add_smul, one_smul, add_sub_right_comm]
  change (x + t • (x-c) - c) ⬝ᵥ (H *ᵥ (x + t • (x-c) - c)) ≤ 1 at h
  rw [eq, mulVec_smul, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, smul_eq_mul] at h
  nlinarith

theorem Certificate.supporting {Ω : Set V} (D : Certificate Ω) (i : D.I)
    (y : V) (hy : y ∈ openQuad D.c D.H) :
    0 < (D.H *ᵥ D.p i) ⬝ᵥ ((D.p i + D.c) - y) := by
  rw [show D.p i + D.c - y = D.p i - (y - D.c) by abel]
  exact V4.support D.H D.pd (D.contact i) hy

theorem Certificate.sub {Ω : Set V} (D : Certificate Ω) : Ω ⊆ openQuad D.c D.H := by
  intro x hx
  exact D.inside (x-D.c) (show x-D.c+D.c ∈ Ω by simpa using hx)

theorem Certificate.bdry {Ω : Set V} (D : Certificate Ω) (i : D.I) :
    D.p i + D.c ∈ frontier Ω ∩ frontier (openQuad D.c D.H) := by
  have h := D.boundary i
  refine ⟨h, closure_mono D.sub h.1, ?_⟩
  rw [(openQ _ _).interior_eq]
  simp [openQuad,D.contact]

theorem Certificate.pclosure {Ω : Set V} (D : Certificate Ω) (i : D.I) :
    D.p i ∈ closure (shift Ω D.c) := by
  let f := Homeomorph.addRight D.c
  have hh := f.isOpenMap.preimage_closure_subset_closure_preimage (s := Ω)
  exact hh (show D.p i ∈ f ⁻¹' closure Ω from (D.boundary i).1)

attribute [local instance] Certificate.fi Certificate.ne

theorem Certificate.trace {Ω : Set V} (D : Certificate Ω) (A : M) (a : V) :
    ∑ i : D.I, D.w i * V4.flux (D.H *ᵥ D.p i) (D.p i) A a = A.trace / 3 := by
  obtain ⟨h0,h2⟩ := V4.normalMoments (n := fun i => D.H *ᵥ D.p i)
    D.H D.G D.inverse D.first D.second (fun _ _ => rfl)
  exact V4.traceRule A a h0 h2

/-- V4 Lemma 4, including actual volume minimality and the affine trace identity. -/
theorem lemma4 {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) :
    ∃ D : Certificate Ω,
      (∀ d P, Matrix.PosDef P → closure Ω ⊆ closedQuad d P →
        volume (closedQuad D.c D.H) ≤ volume (closedQuad d P)) ∧
      interior (closedQuad D.c D.H) = openQuad D.c D.H ∧
      (∀ i y, y ∈ openQuad D.c D.H →
        0 < (D.H *ᵥ D.p i) ⬝ᵥ ((D.p i + D.c) - y)) ∧
      Ω ⊆ openQuad D.c D.H ∧
      (∀ i, D.p i + D.c ∈ frontier Ω ∩ frontier (openQuad D.c D.H)) ∧
      ∀ (A : M) (a : V), ∑ i : D.I, D.w i * V4.flux (D.H *ᵥ D.p i) (D.p i) A a =
        A.trace / 3 := by
  obtain ⟨D⟩ := john ho hb hne
  exact ⟨D,D.minimal,interiorQuad _ _,D.supporting,D.sub,D.bdry,D.trace⟩

/-- Remaining analytic assumptions. All fields and integration variables in
    this predicate are in coordinates centred at the constructed ellipsoid. -/
def FieldData {Ω : Set V} (D : Certificate Ω) (c : ℝ) : Prop :=
  ∃ (B : V → V) (A : M) (a : V), Continuous B ∧
    (∀ x ∈ shift Ω D.c, B x = A *ᵥ x + a) ∧ A.trace = 0 ∧
    (∀ i, Integrable (V4.kernel D.H c (D.p i))
      (volume.restrict (V4.ell D.H \ shift Ω D.c))) ∧
    (∀ i, D.H *ᵥ D.p i ⬝ᵥ B (D.p i) =
      ∫ y in V4.ell D.H \ shift Ω D.c, V4.kernel D.H c (D.p i) y)

theorem rigidity {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (ν r : ℝ) (hr : r ≠ 1) (hl : 2*ν ≤ r) (hu : r ≤ 3-4*ν)
    (physics : ∀ D : Certificate Ω, FieldData D ((1-2*ν)/(r-1))) :
    ∃ (c : V) (H : M), H.PosDef ∧ Ω ⊆ openQuad c H ∧ volume (openQuad c H \ Ω) = 0 ∧
      (Ω = interior (closure Ω) → Ω = openQuad c H) := by
  obtain ⟨D⟩ := john ho hb hne
  obtain ⟨B,A,a,hB,ha,ht,hint,hk⟩ := physics D
  have hopen : IsOpen (shift Ω D.c) := ho.preimage (continuous_id.add continuous_const)
  have hnull := (V4.v4 (shift Ω D.c) hopen D.H D.G D.pd D.inverse D.inside
    D.positive D.pclosure D.contact D.first D.second ν r hr hl hu B hB A a ha ht hint hk).1
  have eq : (fun x => x + D.c) ⁻¹' (openQuad D.c D.H \ Ω) =
      V4.ell D.H \ shift Ω D.c := by
    ext x
    simp [openQuad, shift, V4.ell]
  have hz : volume (openQuad D.c D.H \ Ω) = 0 := by
    rw [← measure_preimage_add_right volume D.c, eq]
    exact hnull
  exact ⟨D.c,D.H,D.pd,D.sub,hz,V4.exactOfNull (openQ _ _) D.sub hz⟩

#print axioms lemma4
#print axioms rigidity

