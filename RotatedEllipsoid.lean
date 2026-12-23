import LeanSolid.Elastostatics.Eshelby.KelvinContinuity
import LeanSolid.Elastostatics.Eshelby.AngularDisplacement
import LeanSolid.Elastostatics.Eshelby.RadialInversion
import Mathlib.Analysis.Matrix.Spectrum
import Integrated

/-! # Puzzle 1: Forward Eshelby affine interior displacement for general rotated ellipsoids

Proves that for any center `c0 : V`, any symmetric positive definite matrix `H : M`,
any Lamé parameters `(lam, mu)` (`mu ≠ 0`, `lam + 2 * mu ≠ 0`), and any eigenstrain
`ε : M`, `LeanSolid.Elastostatics.Eshelby.kelvinRegionField (JohnV4.openQuad c0 H) lam mu ε`
is affine on `JohnV4.openQuad c0 H`.

Eliminates the `hE_aff` hypothesis in `EndToEnd.eshelby_v4_rigidity_of_kelvin`.
-/

open MeasureTheory Filter Set Matrix
open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open scoped Topology
noncomputable section
namespace GeminiEshelbyV4

local notation "E" => EuclideanSpace ℝ (Fin 3)
abbrev V3 := LeanSolid.Math.Vector 3
abbrev M3 := LeanSolid.Math.Tensor 3

/-! ## 1. Vector-form contraction of `kelvinPartial` and its `O(3)`-equivariance -/

theorem kelvinPartial_contract_eq (lam mu : ℝ) (τ : M3) {z : E} (hz : z ≠ 0) (j : Fin 3) :
    (∑ k : Fin 3, ∑ l : Fin 3, τ k l * kelvinPartial lam mu z j k l) =
      (-(lam + 3 * mu) * (τ *ᵥ z.ofLp) j / ‖z‖ ^ 3 +
        (lam + mu) * (((τᵀ *ᵥ z.ofLp) j + τ.trace * z.ofLp j) / ‖z‖ ^ 3 -
          3 * z.ofLp j * (z.ofLp ⬝ᵥ (τ *ᵥ z.ofLp)) / ‖z‖ ^ 5)) /
        (8 * Real.pi * mu * (lam + 2 * mu)) := by
  simp_rw [kelvinPartial_eq lam mu hz]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.trace, Matrix.diag_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
       ↓reduceIte, one_mul, zero_mul, add_zero, zero_add, mul_one, mul_zero];
     ring)

theorem orthogonal_dotProduct {Q : M3} (hQtQ : Qᵀ * Q = 1) (x y : V3) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQtQ, one_mulVec]

theorem orthogonal_norm {Q : M3} (hQtQ : Qᵀ * Q = 1) (x : V3) :
    ‖(WithLp.toLp 2 (Q *ᵥ x) : E)‖ = ‖(WithLp.toLp 2 x : E)‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  have h := orthogonal_dotProduct hQtQ x x
  simp only [dotProduct, Real.norm_eq_abs, sq_abs] at h ⊢
  simpa only [pow_two] using h

theorem orthogonal_det_abs {Q : M3} (hQtQ : Qᵀ * Q = 1) : |Q.det| = 1 := by
  have h : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hQtQ
    rw [det_mul, det_transpose, det_one] at h1
    linarith [sq Q.det]
  have h2 : |Q.det| ^ 2 = 1 := by rwa [sq_abs]
  nlinarith [abs_nonneg Q.det]

theorem orthogonal_trace_conj {Q : M3} (hQtQ : Qᵀ * Q = 1) (τ : M3) :
    (Q * τ * Qᵀ).trace = τ.trace := by
  rw [Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul]

theorem isotropic_stress_conj {Q : M3} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (lam mu : ℝ) (ε : M3) :
    LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q) =
      Qᵀ * LeanSolid.LinearElasticity.stress lam mu ε * Q := by
  have htr : (Qᵀ * ε * Q).trace = ε.trace := by
    rw [Matrix.trace_mul_cycle, hQQt, Matrix.one_mul]
  unfold LeanSolid.LinearElasticity.stress
  rw [htr]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hQtQ, Matrix.mul_assoc]

theorem kelvinPartial_contract_orthogonal {Q : M3} (hQtQ : Qᵀ * Q = 1)
    (lam mu : ℝ) (τ : M3) {z : V3} (hz : z ≠ 0) (j : Fin 3) :
    (∑ k : Fin 3, ∑ l : Fin 3, (Q * τ * Qᵀ) k l *
      kelvinPartial lam mu (WithLp.toLp 2 (Q *ᵥ z)) j k l) =
    ∑ m : Fin 3, Q j m *
      (∑ k : Fin 3, ∑ l : Fin 3, τ k l * kelvinPartial lam mu (WithLp.toLp 2 z) m k l) := by
  have hzE : (WithLp.toLp 2 z : E) ≠ 0 := by
    intro h0; exact hz (congrArg WithLp.ofLp h0)
  have hQz : Q *ᵥ z ≠ 0 := by
    intro h0
    apply hz
    have := congrArg (Qᵀ *ᵥ ·) h0
    simpa [mulVec_mulVec, hQtQ] using this
  have hQzE : (WithLp.toLp 2 (Q *ᵥ z) : E) ≠ 0 := by
    intro h0; exact hQz (congrArg WithLp.ofLp h0)
  rw [kelvinPartial_contract_eq lam mu (Q * τ * Qᵀ) hQzE j]
  simp_rw [kelvinPartial_contract_eq lam mu τ hzE]
  rw [orthogonal_norm hQtQ z, orthogonal_trace_conj hQtQ τ]
  have h1 : ((Q * τ * Qᵀ) *ᵥ (Q *ᵥ z)) = Q *ᵥ (τ *ᵥ z) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQtQ, Matrix.mul_one, ← mulVec_mulVec]
  have h2 : ((Q * τ * Qᵀ)ᵀ *ᵥ (Q *ᵥ z)) = Q *ᵥ (τᵀ *ᵥ z) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQtQ, Matrix.mul_one, ← mulVec_mulVec]
  change (-(lam + 3 * mu) * ((Q * τ * Qᵀ) *ᵥ (Q *ᵥ z)) j / ‖(WithLp.toLp 2 z : E)‖ ^ 3 +
      (lam + mu) * ((((Q * τ * Qᵀ)ᵀ *ᵥ (Q *ᵥ z)) j + τ.trace * (Q *ᵥ z) j) / ‖(WithLp.toLp 2 z : E)‖ ^ 3 -
        3 * (Q *ᵥ z) j * ((Q *ᵥ z) ⬝ᵥ ((Q * τ * Qᵀ) *ᵥ (Q *ᵥ z))) / ‖(WithLp.toLp 2 z : E)‖ ^ 5)) /
      (8 * Real.pi * mu * (lam + 2 * mu)) = _
  rw [h1, h2, orthogonal_dotProduct hQtQ]
  have hQx (v : V3) : (Q *ᵥ v) j = ∑ m : Fin 3, Q j m * v m := rfl
  simp only [hQx, Fin.sum_univ_three]
  ring

/-! ## 2. Translation and `O(3)`-equivariance of `kelvinRegionField` -/

theorem kelvinRegionField_eq_integral_V (s : Set V3) (lam mu : ℝ) (ε : M3) (x : V3) (j : Fin 3) :
    kelvinRegionField s lam mu ε x j =
      -∫ y in s, ∑ k : Fin 3, ∑ l : Fin 3,
        LeanSolid.LinearElasticity.stress lam mu ε k l *
          kelvinPartial lam mu (WithLp.toLp 2 (x - y)) j k l := by
  unfold kelvinRegionField kelvinVolumeDisplacement
  have ht := Sobolev.Domain.coordinates_measurePreservingOn (Sobolev.Domain.coordinates ⁻¹' s)
  rw [Set.image_preimage_eq _ Sobolev.Domain.coordinates.surjective] at ht
  have hc := ht.integral_comp Sobolev.Domain.coordinates.toHomeomorph.measurableEmbedding
    (fun y : V3 => ∑ k : Fin 3, ∑ l : Fin 3,
      LeanSolid.LinearElasticity.stress lam mu ε k l *
        kelvinPartial lam mu (WithLp.toLp 2 (x - y)) j k l)
  exact congrArg Neg.neg hc

private theorem setIntegral_image_add_right (s : Set V3) (c0 : V3) (g : V3 → ℝ) :
    (∫ y in (fun y => y + c0) '' s, g y) = ∫ y in s, g (y + c0) := by
  have hmp : MeasurePreserving (fun y : V3 => y + c0) volume volume :=
    measurePreserving_add_right volume c0
  have hme : MeasurableEmbedding (fun y : V3 => y + c0) :=
    (Homeomorph.addRight c0).measurableEmbedding
  have hpre : (fun y : V3 => y + c0) ⁻¹' ((fun y : V3 => y + c0) '' s) = s :=
    Set.preimage_image_eq s (add_left_injective c0)
  have hset := hmp.setIntegral_preimage_emb hme g ((fun y : V3 => y + c0) '' s)
  rw [hpre] at hset
  exact hset.symm

theorem kelvinRegionField_translate (s : Set V3) (c0 : V3) (lam mu : ℝ) (ε : M3) (x : V3) :
    kelvinRegionField ((fun y => y + c0) '' s) lam mu ε (x + c0) =
      kelvinRegionField s lam mu ε x := by
  funext j
  rw [kelvinRegionField_eq_integral_V, kelvinRegionField_eq_integral_V]
  have h1 := setIntegral_image_add_right s c0 (fun y =>
    ∑ k : Fin 3, ∑ l : Fin 3,
      LeanSolid.LinearElasticity.stress lam mu ε k l *
        kelvinPartial lam mu (WithLp.toLp 2 ((x + c0) - y)) j k l)
  have h2 : (fun y : V3 => ∑ k : Fin 3, ∑ l : Fin 3,
      LeanSolid.LinearElasticity.stress lam mu ε k l *
        kelvinPartial lam mu (WithLp.toLp 2 ((x + c0) - (y + c0))) j k l) =
      (fun y : V3 => ∑ k : Fin 3, ∑ l : Fin 3,
      LeanSolid.LinearElasticity.stress lam mu ε k l *
        kelvinPartial lam mu (WithLp.toLp 2 (x - y)) j k l) := by
    funext y
    have hsub : (x + c0) - (y + c0) = x - y := by abel
    rw [hsub]
  rw [h2] at h1
  exact congrArg Neg.neg h1

theorem kelvinRegionField_orthogonal {Q : M3} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {s : Set V3} (hb : Bornology.IsBounded s)
    (lam mu : ℝ) (ε : M3) (x : V3) :
    kelvinRegionField ((fun y => Q *ᵥ y) '' s) lam mu ε (Q *ᵥ x) =
      Q *ᵥ kelvinRegionField s lam mu (Qᵀ * ε * Q) x := by
  funext j
  rw [kelvinRegionField_eq_integral_V]
  have hdet : Q.det ≠ 0 := by
    intro h0
    have := orthogonal_det_abs hQtQ
    simp [h0] at this
  have hQlin : MeasurePreserving (fun y : V3 => Q *ᵥ y) volume volume := by
    refine ⟨(JohnV4.mvCont Q).measurable, ?_⟩
    change Measure.map (toLin' Q) volume = volume
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, abs_inv, orthogonal_det_abs hQtQ,
      inv_one, ENNReal.ofReal_one, one_smul]
  let hQequiv : V3 ≃ₜ V3 :=
    { toFun := fun y => Q *ᵥ y
      invFun := fun y => Qᵀ *ᵥ y
      left_inv := fun y => by change Qᵀ *ᵥ (Q *ᵥ y) = y; rw [mulVec_mulVec, hQtQ, one_mulVec]
      right_inv := fun y => by change Q *ᵥ (Qᵀ *ᵥ y) = y; rw [mulVec_mulVec, hQQt, one_mulVec]
      continuous_toFun := JohnV4.mvCont Q
      continuous_invFun := JohnV4.mvCont Qᵀ }
  have hme : MeasurableEmbedding (fun y : V3 => Q *ᵥ y) := hQequiv.measurableEmbedding
  have hpre : (fun y : V3 => Q *ᵥ y) ⁻¹' ((fun y : V3 => Q *ᵥ y) '' s) = s :=
    Set.preimage_image_eq s hQequiv.injective
  have hset := hQlin.setIntegral_preimage_emb hme
    (fun y : V3 => ∑ k : Fin 3, ∑ l : Fin 3,
      LeanSolid.LinearElasticity.stress lam mu ε k l *
        kelvinPartial lam mu (WithLp.toLp 2 (Q *ᵥ x - y)) j k l)
    ((fun y : V3 => Q *ᵥ y) '' s)
  rw [hpre] at hset
  change -∫ y in (fun y => Q *ᵥ y) '' s, _ =
    ∑ m : Fin 3, Q j m * kelvinRegionField s lam mu (Qᵀ * ε * Q) x m
  rw [← hset]
  simp_rw [kelvinRegionField_eq_integral_V]
  have hint_m (m : Fin 3) : IntegrableOn (fun y : V3 =>
      ∑ k : Fin 3, ∑ l : Fin 3,
        LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q) k l *
          kelvinPartial lam mu (WithLp.toLp 2 (x - y)) m k l) s := by
    have hbE : Bornology.IsBounded (Sobolev.Domain.coordinates ⁻¹' s) := by
      rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
      exact (hb.isCompact_closure.image
        Sobolev.Domain.coordinates.symm.continuous).isBounded.subset (Set.image_mono subset_closure)
    have hiE := integrableOn_kelvinVolume_all (Sobolev.Domain.coordinates ⁻¹' s) hbE lam mu
      (LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q)) (WithLp.toLp 2 x) m
    exact (Sobolev.Domain.coordinates_measurePreserving.integrableOn_comp_preimage
      Sobolev.Domain.coordinates.toHomeomorph.measurableEmbedding).mp hiE
  have hrhs : (∑ m : Fin 3, Q j m *
      (-∫ y in s, ∑ k : Fin 3, ∑ l : Fin 3,
        LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q) k l *
          kelvinPartial lam mu (WithLp.toLp 2 (x - y)) m k l)) =
      -∫ y in s, ∑ m : Fin 3, Q j m *
        (∑ k : Fin 3, ∑ l : Fin 3,
          LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q) k l *
            kelvinPartial lam mu (WithLp.toLp 2 (x - y)) m k l) := by
    rw [← neg_inj, neg_neg, ← Finset.sum_neg_distrib]
    have h1 : ∀ m : Fin 3, -(Q j m * -∫ y in s, ∑ k : Fin 3, ∑ l : Fin 3,
        LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q) k l *
          kelvinPartial lam mu (WithLp.toLp 2 (x - y)) m k l) =
        ∫ y in s, Q j m * (∑ k : Fin 3, ∑ l : Fin 3,
          LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q) k l *
            kelvinPartial lam mu (WithLp.toLp 2 (x - y)) m k l) := by
      intro m; rw [mul_neg, neg_neg, integral_const_mul]
    rw [Finset.sum_congr rfl (fun m _ => h1 m),
      ← integral_finsetSum _ (fun m _ => (hint_m m).const_mul (Q j m))]
  rw [hrhs]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((volume : Measure V3).ae_ne x)] with y hy
  have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hsub : Q *ᵥ x - Q *ᵥ y = Q *ᵥ (x - y) := (mulVec_sub Q x y).symm
  rw [hsub]
  have hconj : Q * (LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q)) * Qᵀ =
      LeanSolid.LinearElasticity.stress lam mu ε := by
    rw [isotropic_stress_conj hQtQ hQQt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQt,
      Matrix.one_mul, Matrix.mul_assoc, hQQt, Matrix.mul_one]
  rw [← hconj]
  exact kelvinPartial_contract_orthogonal hQtQ lam mu
    (LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q)) hne j

/-! ## 3. Axis-aligned ellipsoid `kelvinRegionField` is affine, lifted to general `openQuad` -/

theorem kelvinRegionField_ellipsoid_affine (e : Ellipsoid) (lam mu : ℝ) (ε : M3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    ∀ x ∈ e.interior, kelvinRegionField e.interior lam mu ε x =
      (angularGradient e lam mu (LeanSolid.LinearElasticity.stress lam mu ε)) *ᵥ (x - e.center) := by
  let τ := LeanSolid.LinearElasticity.stress lam mu ε
  have hcont_k : Continuous (kelvinRegionField e.interior lam mu ε) :=
    continuous_kelvinRegionField e.isBounded_interior lam mu ε
  have hcont_aff : Continuous (fun x : V3 => (angularGradient e lam mu τ) *ᵥ (x - e.center)) :=
    (JohnV4.mvCont _).comp (continuous_id.sub continuous_const)
  have hae (j : Fin 3) :
      (fun x : V3 => kelvinRegionField e.interior lam mu ε x j) =ᵐ[volume.restrict e.interior]
        (fun x : V3 => ((angularGradient e lam mu τ) *ᵥ (x - e.center)) j) := by
    have hk := (fourierRegion_unique_continuous e.isOpen_interior.measurableSet
      e.isBounded_interior e.volume_interior_lt_top.ne lam mu ε hμ hLong
      (kelvinRegionField e.interior lam mu ε)).mpr rfl
    have ha := angularDisplacement_ae_eq_fourierEigenstrainDisplacement e lam mu ε hμ hLong j
    have heq_U : fourierRegionEigenstrainDisplacement e.isOpen_interior.measurableSet
        e.volume_interior_lt_top.ne lam mu ε hμ hLong =
        fourierEigenstrainDisplacement e lam mu ε hμ hLong := rfl
    filter_upwards [ae_restrict_of_ae (hk.2 j), ha, ae_restrict_mem e.isOpen_interior.measurableSet]
      with x hxk hxa hx
    rw [heq_U] at hxk
    rw [hxk, ← hxa, angularDisplacement_eq_mulVec e lam mu τ hμ hLong hx]
  intro x hx
  funext j
  have hopen := e.isOpen_interior
  have heqOn : Set.EqOn (fun y => kelvinRegionField e.interior lam mu ε y j)
      (fun y => ((angularGradient e lam mu τ) *ᵥ (y - e.center)) j) e.interior :=
    Measure.eqOn_open_of_ae_eq (hae j) hopen
      ((continuous_apply j).comp hcont_k).continuousOn
      ((continuous_apply j).comp hcont_aff).continuousOn
  exact heqOn hx

/-- Forward Eshelby theorem for an arbitrary rotated and translated open ellipsoid
    `JohnV4.openQuad c0 H` (`H.PosDef`): `kelvinRegionField` is affine on `openQuad c0 H`. -/
theorem kelvinRegionField_openQuad_affine (c0 : V3) (H : M3) (hp : H.PosDef)
    (lam mu : ℝ) (ε : M3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    ∃ (ME : M3) (mE : V3), ∀ x ∈ JohnV4.openQuad c0 H,
      kelvinRegionField (JohnV4.openQuad c0 H) lam mu ε x = ME *ᵥ x + mE := by
  have hH : H.IsHermitian := hp.isHermitian
  let Q : M3 := (hH.eigenvectorUnitary : M3)
  have hQtQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hQQt : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose] using h
  have hspec : H = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
    have h := hH.spectral_theorem
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hpos (i : Fin 3) : 0 < hH.eigenvalues i := hp.eigenvalues_pos i
  let e : Ellipsoid :=
    { center := 0
      semiaxis := fun i => (Real.sqrt (hH.eigenvalues i))⁻¹
      semiaxis_pos := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i)) }
  have hH_mul (v : V3) :
      v ⬝ᵥ (H *ᵥ v) = ∑ i : Fin 3, hH.eigenvalues i * ((Qᵀ *ᵥ v) i) ^ 2 := by
    have hHv : H *ᵥ v = Q *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ (Qᵀ *ᵥ v)) := by
      conv_lhs => rw [hspec]
      rw [← mulVec_mulVec, ← mulVec_mulVec]
    rw [hHv, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hquad_eq : JohnV4.openQuad c0 H =
      (fun y => y + c0) '' ((fun y => Q *ᵥ y) '' e.interior) := by
    ext x
    simp only [JohnV4.openQuad, mem_ofPred_eq, mem_image]
    constructor
    · intro hx
      refine ⟨x - c0, ⟨Qᵀ *ᵥ (x - c0), ?_, by rw [mulVec_mulVec, hQQt, one_mulVec]⟩,
        sub_add_cancel x c0⟩
      change (∑ i : Fin 3, (((Qᵀ *ᵥ (x - c0)) i - 0) / (Real.sqrt (hH.eigenvalues i))⁻¹) ^ 2) < 1
      have hcalc : (∑ i : Fin 3, (((Qᵀ *ᵥ (x - c0)) i - 0) / (Real.sqrt (hH.eigenvalues i))⁻¹) ^ 2) =
          (x - c0) ⬝ᵥ (H *ᵥ (x - c0)) := by
        rw [hH_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [sub_zero, div_inv_eq_mul, mul_pow, Real.sq_sqrt (hpos i).le]
        ring
      rwa [hcalc]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      change ((Q *ᵥ y + c0) - c0) ⬝ᵥ (H *ᵥ ((Q *ᵥ y + c0) - c0)) < 1
      rw [add_sub_cancel_right, hH_mul, mulVec_mulVec, hQtQ, one_mulVec]
      have hcalc : (∑ i : Fin 3, hH.eigenvalues i * (y i) ^ 2) =
          ∑ i : Fin 3, ((y i - 0) / (Real.sqrt (hH.eigenvalues i))⁻¹) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [sub_zero, div_inv_eq_mul, mul_pow, Real.sq_sqrt (hpos i).le]
        ring
      rw [hcalc]
      exact hy
  let G0 : M3 := angularGradient e lam mu (LeanSolid.LinearElasticity.stress lam mu (Qᵀ * ε * Q))
  let ME : M3 := Q * G0 * Qᵀ
  let mE : V3 := -(ME *ᵥ c0)
  refine ⟨ME, mE, fun x hx => ?_⟩
  rw [hquad_eq] at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
  rw [hquad_eq, kelvinRegionField_translate,
    kelvinRegionField_orthogonal hQtQ hQQt e.isBounded_interior,
    kelvinRegionField_ellipsoid_affine e lam mu (Qᵀ * ε * Q) hμ hLong y hy]
  have hec : e.center = 0 := rfl
  rw [hec, sub_zero]
  change Q *ᵥ (G0 *ᵥ y) = ME *ᵥ (Q *ᵥ y + c0) + mE
  dsimp only [ME, mE]
  have hQy : Qᵀ *ᵥ (Q *ᵥ y) = y := by rw [mulVec_mulVec, hQtQ, one_mulVec]
  rw [mulVec_add, add_neg_cancel_right, ← mulVec_mulVec, ← mulVec_mulVec, hQy]

#print axioms kelvinRegionField_orthogonal
#print axioms kelvinRegionField_ellipsoid_affine
#print axioms kelvinRegionField_openQuad_affine

end GeminiEshelbyV4
