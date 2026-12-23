import LeanSolid.Elastostatics.Eshelby.KelvinIdentification
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanSolid.Math.Definitions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Filter
namespace V4
abbrev V := LeanSolid.Math.Vector 3
abbrev Mat := LeanSolid.Math.Tensor 3

/- Independent audit of eshelby_contact_v4.tex, lines 66–96.
   Cartesian components. n is the unnormalised support normal.
   Multiplying John's moment equations by the inverse shape matrix. -/
variable {I : Type} [Fintype I] {w : I → ℝ} {p n : I → V}

theorem normalMoments (H G : Mat) (hHG : H * G = 1)
    (h0 : ∀ j, ∑ i, w i * p i j = 0)
    (h2 : ∀ j k, ∑ i, w i * (p i j * p i k) = G j k / 3)
    (hn : ∀ i j, n i j = ∑ k, H j k * p i k) :
    (∀ j, ∑ i, w i * n i j = 0) ∧
    (∀ j k, ∑ i, w i * (n i j * p i k) = (if j = k then 1 else 0 : ℝ) / 3) := by
  constructor
  · intro j
    simp only [hn, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (w _) (H _ _), ← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]
  · intro j k
    have hh := congrArg (fun M : Mat => M j k) hHG
    change (H * G) j k = (1 : Mat) j k at hh
    rw [Matrix.mul_apply, Matrix.one_apply] at hh
    rw [← hh, Finset.sum_div]
    simp only [hn, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_div_assoc, ← h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

noncomputable def flux (n x : V) (A : Mat) (a : V) : ℝ :=
  ∑ j, n j * ((∑ k, A j k * x k) + a j)

theorem traceRule (A : Mat) (a : V)
    (h0 : ∀ j, ∑ i, w i * n i j = 0)
    (h2 : ∀ j k, ∑ i, w i * (n i j * p i k) = (if j = k then 1 else 0 : ℝ) / 3) :
    ∑ i, w i * flux (n i) (p i) A a = A.trace / 3 := by
  unfold flux
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.trace, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, h0, zero_mul, add_zero]
  have eq : ∀ i, w i * n i j * (∑ k, A j k * p i k) =
      ∑ k, A j k * (w i * (n i j * p i k)) := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h2]
  simp [ite_div, mul_ite, Matrix.diag_apply]
  exact (div_eq_mul_inv _ _).symm

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem positiveIntegral (hm : μ ≠ 0) {f : X → ℝ} (hi : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  have : (ae μ).NeBot := ae_neBot.mpr hm
  have hn : 0 ≤ᵐ[μ] f := hp.mono (fun _ h => h.le)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm
  obtain ⟨x, hx, hz⟩ := (hp.and he).exists
  exact hx.ne' hz

/- μ is the volume measure restricted to the gap. d includes 1/(8π)
   and the support-plane factor. t is the squared axial direction cosine. -/
theorem contactRigidity [Nonempty I] (H G A : Mat) (a : V) (c : ℝ)
    (hc : 1/2 ≤ c ∨ c ≤ -1) (hw : ∀ i, 0 < w i)
    (hHG : H * G = 1) (h0 : ∀ j, ∑ i, w i * p i j = 0)
    (h2 : ∀ j k, ∑ i, w i * (p i j * p i k) = G j k / 3)
    (hn : ∀ i j, n i j = ∑ k, H j k * p i k)
    (ht : A.trace = 0) (d t : I → X → ℝ)
    (hd : ∀ i, ∀ᵐ x ∂μ, 0 < d i x)
    (hang : ∀ i, ∀ᵐ x ∂μ, 0 < t i x ∧ t i x < 1)
    (hint : ∀ i, Integrable (fun x => d i x * (1 - 2*c - 3*t i x)) μ)
    (he : ∀ i, flux (n i) (p i) A a =
      ∫ x, d i x * (1 - 2*c - 3*t i x) ∂μ) : μ = 0 := by
  obtain ⟨hb, hm⟩ := normalMoments H G hHG h0 h2 hn
  have hz := traceRule A a hb hm
  rw [ht, zero_div] at hz
  by_contra hμ
  rcases hc with hc | hc
  · have hs : ∑ i, w i * flux (n i) (p i) A a < 0 := by
      apply Finset.sum_neg _ Finset.univ_nonempty
      intro i _
      apply mul_neg_of_pos_of_neg (hw i)
      rw [he]
      have hh := positiveIntegral hμ (hint i).neg (by
        filter_upwards [hd i, hang i] with x hx hy
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hx (by linarith [hy.1])))
      simp only [Pi.neg_apply, integral_neg] at hh
      exact neg_pos.mp hh
    exact hs.ne hz
  · have hs : 0 < ∑ i, w i * flux (n i) (p i) A a := by
      apply Finset.sum_pos _ Finset.univ_nonempty
      intro i _
      apply mul_pos (hw i)
      rw [he]
      apply positiveIntegral hμ (hint i)
      filter_upwards [hd i, hang i] with x hx hy
      exact mul_pos hx (by linarith [hy.2])
    exact hs.ne' hz


noncomputable def r2 (q y : V) : ℝ :=
  (q 0-y 0)^2 + (q 1-y 1)^2 + (q 2-y 2)^2

noncomputable def axial (q y : V) : ℝ := (q 2-y 2)^2 / r2 q y

theorem angles (q : V) (D : Set V) :
    ∀ᵐ y ∂(volume.restrict D), 0 < axial q y ∧ axial q y < 1 := by
  apply ae_restrict_of_ae
  have ne (j : Fin 3) : ∀ᵐ y : V ∂volume, y j ≠ q j :=
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) j (q j)
  filter_upwards [ne 0, ne 2] with y h0 h2
  have a := sq_pos_of_ne_zero (sub_ne_zero.mpr h0.symm)
  have b := sq_pos_of_ne_zero (sub_ne_zero.mpr h2.symm)
  have h : (q 2-y 2)^2 < r2 q y := by
    unfold r2
    linarith [sq_nonneg (q 1-y 1)]
  exact ⟨div_pos b (b.trans h), (div_lt_one (b.trans h)).mpr h⟩

theorem loadRange (ν r : ℝ) (hne : r ≠ 1) (hl : 2*ν ≤ r) (hu : r ≤ 3-4*ν) :
    1/2 ≤ (1-2*ν)/(r-1) ∨ (1-2*ν)/(r-1) ≤ -1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · right
    apply (div_le_iff_of_neg (by linarith : r-1 < 0)).mpr
    linarith
  · left
    apply (le_div_iff₀ (by linarith : 0 < r-1)).mpr
    linarith


open Matrix
noncomputable def ell (H : Mat) : Set V := {y | y ⬝ᵥ H.mulVec y < 1}

theorem support (H : Mat) (hp : H.PosDef) {q y : V}
    (hq : q ⬝ᵥ H.mulVec q = 1) (hy : y ∈ ell H) :
    0 < H.mulVec q ⬝ᵥ (q - y) := by
  change y ⬝ᵥ H.mulVec y < 1 at hy
  have hne : q - y ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h, hq] at hy
    exact lt_irrefl _ hy)
  have h := hp.dotProduct_mulVec_pos hne
  have hs : H.transpose = H := by simpa using hp.isHermitian.eq
  have h1 : q ⬝ᵥ H.mulVec y = H.mulVec q ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hs]
  rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hq, h1, dotProduct_comm y (H.mulVec q)] at h
  rw [dotProduct_sub, dotProduct_comm (H.mulVec q) q, hq]
  linarith

noncomputable def radial (H : Mat) (q y : V) : ℝ :=
  (H.mulVec q ⬝ᵥ (q-y)) / (8 * Real.pi * Real.sqrt (r2 q y) ^ 3)

noncomputable def kernel (H : Mat) (c : ℝ) (q y : V) : ℝ :=
  radial H q y * (1 - 2*c - 3*axial q y)

theorem openEll (H : Mat) : IsOpen (ell H) := by
  unfold ell
  apply isOpen_lt _ continuous_const
  simp only [mulVec, dotProduct]
  fun_prop

theorem radialAE (H : Mat) (hp : H.PosDef) (Ω : Set V) (ho : IsOpen Ω)
    {q : V} (hq : q ⬝ᵥ H.mulVec q = 1) :
    ∀ᵐ y ∂(volume.restrict (ell H \ Ω)), 0 < radial H q y := by
  have hm := (openEll H).measurableSet.diff ho.measurableSet
  filter_upwards [ae_restrict_mem hm, angles q (ell H \ Ω)] with y hy ha
  have hr : 0 < r2 q y := by
    have hne : r2 q y ≠ 0 := by
      intro h
      have hh := ha.1
      simp [axial, h] at hh
    exact lt_of_le_of_ne (by unfold r2; positivity) hne.symm
  exact div_pos (support H hp hq hy.1) (by positivity)

theorem exactOfNull {Ω E : Set V} (he : IsOpen E) (hs : Ω ⊆ E)
    (h : volume (E \ Ω) = 0) (hr : Ω = interior (closure Ω)) : Ω = E := by
  have hh : E ⊆ closure Ω := by
    intro x hx
    by_contra ho
    have hp := (he.inter isClosed_closure.isOpen_compl).measure_pos
      (volume : Measure V) ⟨x, hx, ho⟩
    have hm : E ∩ (closure Ω)ᶜ ⊆ E \ Ω :=
      fun _ hy => ⟨hy.1, fun hz => hy.2 (subset_closure hz)⟩
    exact (hp.trans_le (measure_mono hm)).ne' h
  exact Set.Subset.antisymm hs (hr.symm ▸ interior_maximal hh he : E ⊆ Ω)

/-- Conditional V4 conclusion. B is the gap field in centred coordinates.
    The contact decomposition and the PDE/convolution facts are inputs. -/
theorem v4 [Nonempty I] (Ω : Set V) (ho : IsOpen Ω)
    (H G : Mat) (hp : H.PosDef) (hi : H * G = 1) (hs : Ω ⊆ ell H)
    (hw : ∀ i, 0 < w i)
    (hb : ∀ i, p i ∈ closure Ω)
    (hq : ∀ i, p i ⬝ᵥ H.mulVec (p i) = 1)
    (h0 : ∀ j, ∑ i, w i * p i j = 0)
    (h2 : ∀ j k, ∑ i, w i * (p i j * p i k) = G j k / 3)
    (ν r : ℝ) (hne : r ≠ 1) (hl : 2*ν ≤ r) (hu : r ≤ 3-4*ν)
    (B : V → V) (hB : Continuous B) (A : Mat) (a : V)
    (ha : ∀ x ∈ Ω, B x = A.mulVec x + a) (ht : A.trace = 0)
    (hint : ∀ i, Integrable (kernel H ((1-2*ν)/(r-1)) (p i)) (volume.restrict (ell H \ Ω)))
    (hk : ∀ i, H.mulVec (p i) ⬝ᵥ B (p i) =
       ∫ y in ell H \ Ω, kernel H ((1-2*ν)/(r-1)) (p i) y) :
    volume (ell H \ Ω) = 0 ∧ (Ω = interior (closure Ω) → Ω = ell H) := by
  have hc : IsClosed {x | B x = A.mulVec x + a} := by
    apply isClosed_eq hB
    change Continuous (fun x : V => A.mulVec x + a)
    apply Continuous.add _ continuous_const
    apply continuous_pi
    intro j
    change Continuous (fun x : V => ∑ k, A j k * x k)
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_apply k))
  have hcl := closure_minimal (show Ω ⊆ {x | B x = A.mulVec x + a} from
    fun x hx => ha x hx) hc
  have hnull : volume (ell H \ Ω) = 0 := by
    apply Measure.restrict_eq_zero.mp
    refine contactRigidity (n := fun i => H.mulVec (p i)) H G A a _
      (loadRange ν r hne hl hu) hw hi h0 h2 (fun _ _ => rfl) ht
      (fun i => radial H (p i)) (fun i => axial (p i))
      (fun i => radialAE H hp Ω ho (hq i)) (fun i => angles (p i) _) hint ?_
    intro i
    have he : B (p i) = A.mulVec (p i) + a := hcl (hb i)
    have hh := hk i
    rw [he] at hh
    exact hh
  exact ⟨hnull, exactOfNull (openEll H) hs hnull⟩


theorem material (k₁ k₃ ν : ℝ) (h : k₁ ≠ 0) :
    k₁*(1-2*ν)/(k₃-k₁) = (1-2*ν)/(k₃/k₁-1) := by
  rw [div_sub_one h, div_div_eq_mul_div]
  ring

/- Cancellation of the axial term in the directional derivative. -/
theorem cancel (c R z u v : ℝ) (h : R ≠ 0) :
    (u/R^3 + 2*z*v/R^3 - 3*z^2*u/R^5 - 2*c*u/R^3)/(8*Real.pi)
      - v*z/(4*Real.pi*R^3) =
    u/(8*Real.pi*R^3)*(1-2*c-3*(z^2/R^2)) := by
  have hpi := Real.pi_ne_zero
  field_simp
  ring

#print axioms cancel
#print axioms material
#print axioms v4
#print axioms contactRigidity
#print axioms normalMoments
#print axioms angles
end V4

-- Inventory checks only. These are not dependencies of the conditional theorem.
#print axioms LeanSolid.Elastostatics.Eshelby.kelvinVolume_ae_eq_fourierRegion
#print axioms LeanSolid.Elastostatics.Eshelby.fourierRegionEigenstrainDisplacement_equilibrium
