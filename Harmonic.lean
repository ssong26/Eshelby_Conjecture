import LeanSolid.Elastostatics.Eshelby.FourierEquilibrium
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open FourierTransform MeasureTheory Filter Set
open scoped Topology SchwartzMap LineDeriv FourierTransform Laplacian ContDiff
noncomputable section
namespace WholeV4
abbrev J := Fin 3
abbrev V := LeanSolid.Math.Vector 3
abbrev E := EuclideanSpace ℝ J
abbrev L := Sobolev.L2 3
abbrev C := Lp ℂ 2 (volume : Measure E)
abbrev T := 𝓢(V, ℝ)
abbrev S := 𝓢(E, ℂ)

def mult (x : E) : ℂ := ↑(‖x‖^2 : ℝ)

theorem kill (u : C) (hz : TemperedDistribution.smulLeftCLM ℂ mult
    (Lp.toTemperedDistribution u) = 0) : u = 0 := by
  have hm : mult.HasTemperateGrowth := by unfold mult; fun_prop
  have hl : LocallyIntegrable (fun x => mult x * u x) volume :=
    (Lp.memLp u).locallyIntegrable (by norm_num) |>.continuous_smul
      (show Continuous mult by unfold mult; fun_prop)
  have he : ∀ᵐ x ∂volume, mult x * u x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    intro g hg hs
    let a := hs.toSchwartzMap hg
    let φ : S := a.postcompCLM Complex.ofRealCLM
    have h := congrArg (fun t : 𝓢'(E,ℂ) => t φ) hz
    change TemperedDistribution.smulLeftCLM ℂ mult (Lp.toTemperedDistribution u) φ = 0 at h
    rw [TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply,
      SchwartzMap.smulLeftCLM_apply hm] at h
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
    change g x • (mult x * u x) = (mult x * (g x : ℂ)) * u x
    rw [Complex.real_smul]
    ring
  apply Lp.ext
  filter_upwards [he, (volume : Measure E).ae_ne 0, Lp.coeFn_zero ℂ 2 (volume : Measure E)]
    with x hx hn h0
  rw [h0]
  exact (mul_eq_zero.mp hx).resolve_left (by simp [mult, hn])

theorem liouville (u : C) (h : Δ (Lp.toTemperedDistribution u) = 0) : u = 0 := by
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply,Lp.fourier_toTemperedDistribution_eq] at h
  have hz := (smul_eq_zero.mp h).resolve_left (by simp [Real.pi_ne_zero])
  have hh := congrArg (fun t : 𝓢'(E,ℂ) => 𝓕 t) hz
  simp only [fourier_fourierInv_eq] at hh
  have hu := kill (𝓕 u) hh
  exact (Lp.fourierTransformₗᵢ E ℂ).injective (hu.trans (map_zero (Lp.fourierTransformₗᵢ E ℂ)).symm)

def liftL (u : L) : C :=
  Complex.ofRealCLM.compLpL 2 volume (Lp.compMeasurePreserving Sobolev.Domain.coordinates
    Sobolev.Domain.coordinates_measurePreserving u)

theorem liftAE (u : L) : ∀ᵐ x : E ∂volume, liftL u x = (u x.ofLp : ℂ) := by
  unfold liftL
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
    (Lp.compMeasurePreserving Sobolev.Domain.coordinates Sobolev.Domain.coordinates_measurePreserving u),
    Lp.coeFn_compMeasurePreserving u Sobolev.Domain.coordinates_measurePreserving] with x hx hy
  rw [hx,hy]
  rfl

def pair (u : L) (φ : T) := inner ℝ u (φ.toLp 2 volume)

theorem pair_eq (u : L) (φ : T) : pair u φ = ∫ x, φ x * u x := by
  rw [pair, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [hx, Real.inner_apply, mul_comm]

theorem pair_re (u : L) (φ : S) :
    (Lp.toTemperedDistribution (liftL u) φ).re = pair u (realCartesianSchwartz φ) := by
  rw [pair_eq,Lp.toTemperedDistribution_apply]
  have hint : Integrable (fun x => φ x • liftL u x) :=
    (φ.memLp 2 volume).integrable_mul (Lp.memLp (liftL u))
  change Complex.reCLM (∫ x, φ x • liftL u x) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  rw [← Sobolev.Domain.coordinates_measurePreserving.integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [liftAE u] with x hx
  rw [hx]
  simp [realCartesianSchwartz,Sobolev.Domain.coordinates_apply,Sobolev.Domain.coordinates_symm_apply,SchwartzMap.postcompCLM_apply]

def d (j : J) (φ : T) : T := ∂_{(Pi.single j (1:ℝ) : V)} φ

theorem harmonic (u : L) (h : ∀ φ : T, ∑ j, pair u (d j (d j φ)) = 0) : u = 0 := by
  let Z := Δ (Lp.toTemperedDistribution (liftL u))
  have hr (φ : S) : (Z φ).re = 0 := by
    unfold Z
    rw [TemperedDistribution.laplacian_apply_apply,
      SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun J ℝ),map_sum,Complex.re_sum]
    simpa only [EuclideanSpace.basisFun_apply, pair_re, d, lineDeriv_realCartesianSchwartz]
      using h (realCartesianSchwartz φ)
  have hz : Z = 0 := by
    ext φ
    apply Complex.ext
    · exact hr φ
    · have hi := hr (Complex.I • φ)
      simpa using hi
  have hl := liouville (liftL u) hz
  have ht : realCartesianL2 (liftL u) = u := by
    apply Lp.ext
    filter_upwards [realCartesianL2_ae (liftL u),
      (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae (liftAE u)] with x hx hy
    rw [hx,hy]
    rfl
  rw [← ht, hl, map_zero]

theorem comm (i j : J) (φ : T) : d i (d j φ) = d j (d i φ) := by
  ext x
  have hf : DifferentiableAt ℝ (fderiv ℝ (φ : V → ℝ)) x := by
    have ha : ContDiff ℝ 1 (fderiv ℝ (φ : V → ℝ)) :=
      (φ.smooth 2).fderiv_right (by norm_num)
    exact ha.differentiable one_ne_zero x
  have hs : IsSymmSndFDerivAt ℝ (φ : V → ℝ) x :=
    (φ.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)
  have he (k : J) : ⇑(d k φ) = fun y => fderiv ℝ (φ : V → ℝ) y (Pi.single k 1) :=
    funext (SchwartzMap.lineDerivOp_apply_eq_fderiv _ _)
  change (∂_{(Pi.single i 1 : V)} (d j φ)) x = (∂_{(Pi.single j 1 : V)} (d i φ)) x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv,
    he,he,fderiv_clm_apply hf (differentiableAt_const _),
    fderiv_clm_apply hf (differentiableAt_const _)]
  have z (k : J) : fderiv ℝ (fun _ : V => (Pi.single k 1 : V)) x = 0 := (hasFDerivAt_const _ _).fderiv
  simp only [z, zero_apply, add_apply, ContinuousLinearMap.comp_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hs _ _
#print axioms harmonic
