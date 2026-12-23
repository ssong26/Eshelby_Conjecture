import Uniqueness
import MainTheorem
open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter Set
open GeminiEshelbyV4 (axisymStress)
noncomputable section
namespace WholeV4

def load {Ω : Set V} (hs : MeasurableSet Ω) (hf : volume Ω ≠ ⊤) (τ : M) : Grad :=
  fun i j => indicatorConstLp 2 hs hf (τ i j)

theorem compliance (l m : ℝ) (hm : m ≠ 0) (hd : 3*l+2*m ≠ 0) (τ : M) :
    ∃ ε : M, LeanSolid.LinearElasticity.stress l m ε = τ := by
  let a := τ.trace / (3*l+2*m)
  let ε := (2*m)⁻¹ • (τ - (l*a) • (1 : M))
  have ht : ε.trace = a := by
    have ha : τ.trace = (3*l+2*m)*a := by unfold a; field_simp
    simp [ε,Matrix.trace_smul,Matrix.trace_sub]
    rw [ha]
    field_simp
    ring
  refine ⟨ε,?_⟩
  rw [LeanSolid.LinearElasticity.stress,ht]
  unfold ε
  rw [smul_smul,mul_inv_cancel₀ (by positivity : 2*m ≠ 0),one_smul,add_sub_cancel]

theorem compareGrad {Ω : Set V} (hs : MeasurableSet Ω) (hf : volume Ω ≠ ⊤)
    (l m : ℝ) (ε : M) (hm : m ≠ 0) (hl : l+2*m ≠ 0)
    {u : J → V → ℝ} {G : Grad} (gu : WeakGrad u G)
    (eu : Balance l m G (load hs hf (LeanSolid.LinearElasticity.stress l m ε))) :
    let U := fourierRegionEigenstrainDisplacement hs hf l m ε hm hl
    ∀ i j, G i j = Sobolev.grad (U : Sobolev.G 3) i j := by
  intro U
  let τ := LeanSolid.LinearElasticity.stress l m ε
  let H : Grad := fun i j => Sobolev.grad (U : Sobolev.G 3) i j
  let v := fun i => (Sobolev.disp (U : Sobolev.G 3) i : V → ℝ)
  have gv : WeakGrad v H := by
    intro i j φ _
    rw [pair_eq]
    unfold v d
    rw [Sobolev.grad_weakDerivative U.property i j φ,neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  apply uniqueGrad hm hl gu gv eu
  intro i φ _
  have hc (j : J) :
      realCartesianFourierStress l m τ hm hl (integrable_regionFourierIndicator hs hf)
        (memLp_regionFourierIndicator hs hf) i j = stress l m H i j - load hs hf τ i j := by
    rw [realCartesianFourierStress_eq l m τ hm hl
      (integrable_regionFourierIndicator hs hf) (memLp_regionFourierIndicator hs hf) i j,
      realCartesianL2_regionFourierIndicator hs hf]
    rfl
  have h := realCartesianFourierStress_test l m τ hm hl (integrable_regionFourierIndicator hs hf)
    (memLp_regionFourierIndicator hs hf) i φ
  simp_rw [hc] at h
  simp_rw [pair_eq]
  exact h
#print axioms compareGrad
theorem ratios {a b ν : ℝ} (hn : ν < 1/2)
    (hc : a*(1-2*ν)/(b-a) ≥ 1/2 ∨ a*(1-2*ν)/(b-a) ≤ -1) :
    a ≠ 0 ∧ 2*ν ≤ b/a ∧ b/a ≤ 3-4*ν := by
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at hc
  refine ⟨ha,?_⟩
  rw [V4.material a b ν ha] at hc
  rcases lt_trichotomy (b/a-1) 0 with h|h|h
  · rcases hc with h1|h1
    · have := (le_div_iff_of_neg h).mp h1
      linarith
    · have := (div_le_iff_of_neg h).mp h1
      constructor <;> linarith
  · rw [h] at hc
    norm_num at hc
  · rcases hc with h1|h1
    · have := (le_div_iff₀ h).mp h1
      constructor <;> linarith
    · have := (div_le_iff₀ h).mp h1
      linarith

theorem finiteVol {Ω : Set V} (hb : Bornology.IsBounded Ω) : volume Ω ≠ ⊤ :=
  ne_top_of_le_ne_top hb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)

theorem eshelby_v4 {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    (hc : a*(1-2*ν)/(b-a) ≥ 1/2 ∨ a*(1-2*ν)/(b-a) ≤ -1)
    {u : J → V → ℝ} {G : Grad} (gu : WeakGrad u G)
    (eu : Balance (2*m*ν/(1-2*ν)) m G
      (load ho.measurableSet (finiteVol hb) (axisymStress a b)))
    (A : M) (hs : ∀ i j, (fun x => (1/2 : ℝ)*(G i j x + G j i x)) =ᵐ[volume.restrict Ω]
      fun _ => A i j) :
    ∃ (c : V) (H : M), H.PosDef ∧ Ω ⊆ JohnV4.openQuad c H ∧
      volume (JohnV4.openQuad c H \ Ω) = 0 ∧
      (Ω = interior (closure Ω) → Ω = JohnV4.openQuad c H) := by
  let l := 2*m*ν/(1-2*ν)
  have hp : 0 < 1-2*ν := by linarith
  have hm' : 0 < l+m := by
    rw [show l+m = m/(1-2*ν) by unfold l; field_simp; ring]
    positivity
  have hl : 0 < l+2*m := by linarith
  have hd : 0 < 3*l+2*m := by
    rw [show 3*l+2*m = 2*m*(1+ν)/(1-2*ν) by unfold l; field_simp; ring]
    have : 0 < 1+ν := by linarith
    positivity
  have he : l/(2*(l+m)) = ν := by
    rw [div_eq_iff (by positivity)]
    unfold l
    field_simp
    ring
  obtain ⟨ha,h1,h2⟩ := ratios hn' hc
  obtain ⟨ε,hε⟩ := compliance l m hm.ne' hd.ne' (axisymStress a b)
  rw [← hε] at eu
  have eq := compareGrad ho.measurableSet (finiteVol hb) l m ε hm.ne' hl.ne' gu eu
  apply GeminiEshelbyV4.eshelby_v4_strong_rigidity ho hb hconn hne l m a b ε hε hm.ne'
    hm'.ne' hl.ne' ha (sub_ne_zero.mpr hk) (he.symm ▸ h1) (he.symm ▸ h2) A
  intro hf U i j
  rw [Sobolev.strain_apply,← eq i j,← eq j i]
  filter_upwards [hs i j, ae_restrict_of_ae (Lp.coeFn_smul (1/2 : ℝ) (G i j + G j i)),
    ae_restrict_of_ae (Lp.coeFn_add (G i j) (G j i))] with x hx hy hz
  rw [hy,Pi.smul_apply,hz]
  exact hx
#print axioms eshelby_v4
open scoped Topology

/-- A local Lipschitz epigraph in coordinates, allowing arbitrary homeomorphic charts. -/
def LipschitzCharts (Ω : Set V) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (e : V ≃ₜ ((Fin 2 → ℝ) × ℝ)) (f : (Fin 2 → ℝ) → ℝ)
    (K : NNReal), LipschitzWith K f ∧ (e p).2 = f (e p).1 ∧
      ∀ᶠ x in 𝓝 p, (x ∈ Ω ↔ f (e x).1 < (e x).2)

theorem regular {Ω : Set V} (ho : IsOpen Ω) (h : LipschitzCharts Ω) :
    Ω = interior (closure Ω) := by
  refine Set.Subset.antisymm (ho.subset_interior_iff.mpr subset_closure) ?_
  intro p hp
  by_contra hn
  have hf : p ∈ frontier Ω := ⟨interior_subset hp,fun hi => hn (interior_subset hi)⟩
  obtain ⟨e,f,K,hf,he,hl⟩ := h p hf
  let g := fun t : ℝ => e.symm ((e p).1,t)
  have hg : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝[<] (e p).2) (𝓝 p) := by
    simpa [ContinuousWithinAt,g] using (hg.continuousAt (x := (e p).2)).continuousWithinAt
      (s := Iio (e p).2)
  have hu : ∀ᶠ x in 𝓝 p, x ∈ closure Ω ∧ ∀ᶠ y in 𝓝 x, (y ∈ Ω ↔ f (e y).1 < (e y).2) :=
    Eventually.and (mem_interior_iff_mem_nhds.mp hp) (Eventually.eventually_nhds hl)
  obtain ⟨t,⟨hc,ha⟩,hlt⟩ := ((ht.eventually hu).and self_mem_nhdsWithin).exists
  have hb : ∀ᶠ x in 𝓝 (g t), (e x).2 < f (e x).1 :=
    (isOpen_lt (continuous_snd.comp e.continuous)
      (hf.continuous.comp (continuous_fst.comp e.continuous))).eventually_mem
        (by simpa [g,← he] using hlt)
  apply (mem_closure_iff_frequently.mp hc)
  filter_upwards [ha,hb] with x hx hy
  exact fun hm => (hx.mp hm).not_ge hy.le

#print axioms regular

theorem paper {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    (hc : a*(1-2*ν)/(b-a) ≥ 1/2 ∨ a*(1-2*ν)/(b-a) ≤ -1)
    {u : J → V → ℝ} {G : Grad}
    (gu : ∀ i j (φ : T), Compact φ →
      (∫ x, φ x * G i j x) = -∫ x, u i x * (d j φ) x)
    (eu : ∀ i (φ : T), Compact φ → (∑ j, ∫ x, (d j φ) x *
      ((2*m*ν/(1-2*ν)) * (1 : M) i j * (∑ k, G k k x) +
        m * (G i j x + G j i x) - Ω.indicator (fun _ => axisymStress a b i j) x)) = 0)
    (A : M) (hs : ∀ i j, (fun x => (1/2 : ℝ)*(G i j x + G j i x)) =ᵐ[volume.restrict Ω]
      fun _ => A i j) :
    ∃ (c : V) (H : M), H.PosDef ∧ Ω ⊆ JohnV4.openQuad c H ∧
      volume (JohnV4.openQuad c H \ Ω) = 0 ∧
      (LipschitzCharts Ω → Ω = JohnV4.openQuad c H) ∧
      (Ω = interior (closure Ω) → Ω = JohnV4.openQuad c H) := by
  have hg : WeakGrad u G := by
    intro i j φ hc
    rw [pair_eq]
    exact gu i j φ hc
  let l := 2*m*ν/(1-2*ν)
  let P := load ho.measurableSet (finiteVol hb) (axisymStress a b)
  have he : Balance l m G P := by
    intro i φ hφ
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (eu i φ hφ)
    rw [pair_eq]
    apply integral_congr_ae
    have ht : ∀ᵐ x ∂volume, tr G x = ∑ k, G k k x := by
      simp only [tr, Fin.sum_univ_three]
      filter_upwards [Lp.coeFn_add (G 0 0 + G 1 1) (G 2 2),
        Lp.coeFn_add (G 0 0) (G 1 1)] with x hx hy
      simp only [hx,Pi.add_apply,hy]
    filter_upwards [Lp.coeFn_sub (stress l m G i j) (P i j),
      Lp.coeFn_add ((l * (1 : M) i j) • tr G) (m • (G i j + G j i)),
      Lp.coeFn_smul (l * (1 : M) i j) (tr G),Lp.coeFn_smul m (G i j + G j i),
      Lp.coeFn_add (G i j) (G j i),ht,
      indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := ho.measurableSet) (hμs := finiteVol hb) (c := axisymStress a b i j)]
      with x h0 h1 h2 h3 h4 h5 h6
    rw [h0,Pi.sub_apply,stress,h1,Pi.add_apply,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,h5]
    unfold P load
    rw [h6]
    rfl
  obtain ⟨c,H,hH,hi,hv,hr⟩ := eshelby_v4 ho hb hconn hne ν m a b hn hn' hm hk hc hg he A hs
  exact ⟨c,H,hH,hi,hv,fun h => hr (regular ho h),hr⟩
#print axioms paper
end WholeV4
