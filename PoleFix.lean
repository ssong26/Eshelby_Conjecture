import Kernels
import Contact
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Stage 3 completion: Pole derivatives, convolution fields, and V4.kernel bridge

Read-only extension of `../EshelbyV4Audit` (`Convolve`, `Lines`, `Kernels`, `Contact`).
Fixes the two build issues in `EshelbyV4Audit/Derivatives.lean`, derives the convolution
differentiation formulas, defines the continuous vector fields `BField` and `vField`,
and proves exact agreement with `V4.kernel` at every point (including contact points).
-/

open MeasureTheory Filter Set Metric Matrix
open scoped Topology
noncomputable section
namespace GeminiEshelbyV4

abbrev J := Pole.J
abbrev V := Pole.V
abbrev M := LeanSolid.Math.Tensor 3

/-! ## 1. Fixed pointwise derivatives along coordinate lines (off the origin) -/

theorem coord (j l : J) (x : V) (t : ℝ) :
    HasDerivAt (fun s => Pole.line j x s l) (if l = j then (1 : ℝ) else 0) t := by
  simpa [Pole.line, Pi.single_apply] using
    (((hasDerivAt_id' t).mul_const ((Pi.single j 1 : V) l)).const_add (x l))

theorem dr (j : J) (x : V) (t : ℝ) (hx : Pole.line j x t ≠ 0) :
    HasDerivAt (fun s => Pole.R (Pole.line j x s))
      (Pole.line j x t j / Pole.R (Pole.line j x t)) t := by
  have hd : HasDerivAt (fun s => ∑ l, (Pole.line j x s l) ^ 2) (2 * Pole.line j x t j) t := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ)
      (fun (l : J) _ => (coord j l x t).fun_pow 2)
    simpa [mul_ite] using hh
  have hn : (∑ l, (Pole.line j x t l) ^ 2) ≠ 0 := (Real.sqrt_pos.mp (Pole.rpos hx)).ne'
  convert hd.sqrt hn using 1
  · rfl
  unfold Pole.R
  field_simp

theorem dh (x : V) (t : ℝ) (hx : Pole.line 2 x t ≠ 0) :
    HasDerivAt (fun s => Pole.h (Pole.line 2 x s)) (Pole.h1 (Pole.line 2 x t)) t := by
  convert (dr 2 x t hx).neg.div_const (8 * Real.pi) using 1
  · rfl
  unfold Pole.h1
  have hr := Pole.rpos hx
  have hp := Real.pi_pos
  field_simp

theorem dh1 (x : V) (t : ℝ) (hx : Pole.line 2 x t ≠ 0) :
    HasDerivAt (fun s => Pole.h1 (Pole.line 2 x s)) (Pole.h2 (Pole.line 2 x t)) t := by
  have hr := Pole.rpos hx
  have hp := Real.pi_pos
  have hnum : HasDerivAt (fun s => -(Pole.line 2 x s 2)) (-1 : ℝ) t := by
    simpa using (coord 2 2 x t).fun_neg
  have hden : HasDerivAt (fun s => 8 * Real.pi * Pole.R (Pole.line 2 x s))
      (8 * Real.pi * (Pole.line 2 x t 2 / Pole.R (Pole.line 2 x t))) t :=
    (dr 2 x t hx).const_mul (8 * Real.pi)
  convert hnum.div hden (by positivity) using 1
  · rfl
  unfold Pole.h2
  field_simp
  ring

theorem dn (x : V) (t : ℝ) (hx : Pole.line 2 x t ≠ 0) :
    HasDerivAt (fun s => Pole.n (Pole.line 2 x s)) (Pole.f (Pole.line 2 x t)) t := by
  have hr := Pole.rpos hx
  have hp := Real.pi_pos
  convert (hasDerivAt_const t (-1 : ℝ)).div ((dr 2 x t hx).const_mul (4 * Real.pi))
    (by dsimp; positivity) using 1
  · rfl
  unfold Pole.f
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem dk (c : ℝ) (j : J) (x : V) (t : ℝ) (hx : Pole.line j x t ≠ 0) :
    HasDerivAt (fun s => Pole.k c (Pole.line j x s)) (Pole.grad c j (Pole.line j x t)) t := by
  have hr := Pole.rpos hx
  have hp := Real.pi_pos
  have hR := dr j x t hx
  have ha := (hasDerivAt_const t (1 : ℝ)).div hR hr.ne'
  have hb := ((coord j 2 x t).fun_pow 2).div (hR.fun_pow 3)
    (by dsimp; positivity)
  have hn := (hasDerivAt_const t (-1 : ℝ)).div (hR.const_mul (4 * Real.pi))
    (by dsimp; positivity)
  convert (((ha.sub hb).neg.div_const (8 * Real.pi)).sub (hn.const_mul c)) using 1
  · rfl
  simp only [Pole.grad, Pole.b, Pole.f, Nat.cast_ofNat]
  field_simp
  ring

/-! ## 2. Convolution differentiation & continuous vector fields `BField`, `vField` -/

theorem hasDerivAt_conv_h {ρ : V → ℝ} (hρ : Pole.Density ρ) (x : V) :
    HasDerivAt (fun t => Pole.conv ρ Pole.h (Pole.line 2 x t)) (Pole.conv ρ Pole.h1 x) 0 :=
  Pole.differentiate hρ Pole.hLI Pole.h1LI Pole.h1Off 2 dh x

theorem hasDerivAt_conv_h1 {ρ : V → ℝ} (hρ : Pole.Density ρ) (x : V) :
    HasDerivAt (fun t => Pole.conv ρ Pole.h1 (Pole.line 2 x t)) (Pole.conv ρ Pole.h2 x) 0 :=
  Pole.differentiate hρ Pole.h1LI Pole.h2LI Pole.h2Off 2 dh1 x

theorem hasDerivAt_conv_n {ρ : V → ℝ} (hρ : Pole.Density ρ) (x : V) :
    HasDerivAt (fun t => Pole.conv ρ Pole.n (Pole.line 2 x t)) (Pole.conv ρ Pole.f x) 0 :=
  Pole.differentiate hρ Pole.nLI Pole.fLI Pole.fOff 2 dn x

theorem hasDerivAt_conv_k {ρ : V → ℝ} (hρ : Pole.Density ρ) (c : ℝ) (j : J) (x : V) :
    HasDerivAt (fun t => Pole.conv ρ (Pole.k c) (Pole.line j x t))
      (Pole.conv ρ (Pole.grad c j) x) 0 :=
  Pole.differentiate hρ (Pole.kLI c) (Pole.gradLI c j) (Pole.gradOff c j) j (dk c j) x

/-- The V4 gap vector field `B ρ = ∇(K ρ) - e₃ (F ρ)` written directly via its
    locally integrable convolution kernel `Pole.b c`. -/
def BField (c : ℝ) (ρ : V → ℝ) (x : V) : V :=
  fun j => Pole.conv ρ (Pole.b c j) x

/-- The normalized V4 displacement field `v ρ = B ρ - (1 - 2ν) e₃ (F ρ)`. -/
def vField (ν c : ℝ) (ρ : V → ℝ) (x : V) : V :=
  fun j => BField c ρ x j - (1 - 2 * ν) * (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ Pole.f x

theorem BField_continuous {ρ : V → ℝ} (hρ : Pole.Density ρ) (c : ℝ) :
    Continuous (BField c ρ) :=
  continuous_pi fun j => Pole.contConv hρ (Pole.bLI c j)

theorem vField_continuous {ρ : V → ℝ} (hρ : Pole.Density ρ) (ν c : ℝ) :
    Continuous (vField ν c ρ) :=
  continuous_pi fun j =>
    ((Pole.contConv hρ (Pole.bLI c j)).sub
      (continuous_const.mul (Pole.contConv hρ Pole.fLI)))

theorem BField_eq_grad_K_sub_F {ρ : V → ℝ} (hρ : Pole.Density ρ) (c : ℝ) (x : V) (j : J) :
    BField c ρ x j =
      Pole.D j (Pole.conv ρ (Pole.k c)) x -
        (if 2 = j then (1 : ℝ) else 0) * Pole.conv ρ Pole.f x := by
  have hd : Pole.D j (Pole.conv ρ (Pole.k c)) x = Pole.conv ρ (Pole.grad c j) x :=
    (hasDerivAt_conv_k hρ c j x).deriv
  rw [hd]
  unfold BField Pole.conv
  have h1 := Pole.absolute hρ (Pole.bLI c j) x
  have h2 := (Pole.absolute hρ Pole.fLI x).const_mul (if 2 = j then (1 : ℝ) else 0)
  have hsplit : (fun y => Pole.grad c j (x - y) * ρ y) =
      (fun y => Pole.b c j (x - y) * ρ y +
        (if 2 = j then (1 : ℝ) else 0) * (Pole.f (x - y) * ρ y)) := by
    funext y
    simp only [Pole.grad]
    ring
  rw [hsplit, integral_add h1 h2, integral_const_mul]
  ring

/-! ## 3. Indicator density and exact bridge to `V4.kernel` -/

theorem indicator_density {s : Set V} (hm : MeasurableSet s) (hb : Bornology.IsBounded s) :
    Pole.Density (s.indicator (1 : V → ℝ)) where
  meas := measurable_const.indicator hm
  bound := ⟨1, fun y => by
    by_cases hy : y ∈ s <;> simp [Set.indicator, hy]⟩
  supp := HasCompactSupport.intro hb.isCompact_closure fun y hy =>
    Set.indicator_of_notMem (fun h => hy (subset_closure h)) _

theorem R_sq_eq_r2 (q y : V) : Pole.R (q - y) ^ 2 = V4.r2 q y := by
  have hnn : 0 ≤ ∑ j : J, ((q - y) j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Pole.R, Real.sq_sqrt hnn, V4.r2, Fin.sum_univ_three]
  simp only [Pi.sub_apply]

theorem R_eq_sqrt_r2 (q y : V) : Pole.R (q - y) = Real.sqrt (V4.r2 q y) := by
  rw [← R_sq_eq_r2 q y, Real.sqrt_sq (by unfold Pole.R; positivity)]

theorem dot_b_eq_V4_kernel (H : M) (c : ℝ) (q y : V) :
    (∑ j : J, (H *ᵥ q) j * Pole.b c j (q - y)) = V4.kernel H c q y := by
  unfold Pole.b V4.kernel V4.radial V4.axial
  have hR : Pole.R (q - y) = Real.sqrt (V4.r2 q y) := R_eq_sqrt_r2 q y
  have hsq : Real.sqrt (V4.r2 q y) ^ 2 = V4.r2 q y := Real.sq_sqrt (by unfold V4.r2; positivity)
  simp only [hR, hsq, Pi.sub_apply, dotProduct]
  have hsum : (∑ j : J, (H *ᵥ q) j * ((q j - y j) / (8 * Real.pi * Real.sqrt (V4.r2 q y) ^ 3) *
      (1 - 2 * c - 3 * ((q 2 - y 2) ^ 2 / V4.r2 q y)))) =
      (∑ j : J, (H *ᵥ q) j * (q j - y j)) / (8 * Real.pi * Real.sqrt (V4.r2 q y) ^ 3) *
      (1 - 2 * c - 3 * ((q 2 - y 2) ^ 2 / V4.r2 q y)) := by
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact hsum

theorem integrable_V4_kernel {s : Set V} (hm : MeasurableSet s) (hb : Bornology.IsBounded s)
    (H : M) (c : ℝ) (q : V) :
    Integrable (V4.kernel H c q) (volume.restrict s) := by
  have hρ := indicator_density hm hb
  have hcomp (j : J) : IntegrableOn (fun y => (H *ᵥ q) j * Pole.b c j (q - y)) s := by
    have hi := (Pole.absolute hρ (Pole.bLI c j) q).const_mul ((H *ᵥ q) j)
    have hsi : IntegrableOn (fun y => (H *ᵥ q) j * (Pole.b c j (q - y) * s.indicator 1 y)) s :=
      hi.integrableOn
    refine hsi.congr_fun (fun y hy => ?_) hm
    simp [Set.indicator_of_mem hy]
  have hsum := integrable_finsetSum Finset.univ (fun j _ => hcomp j)
  refine hsum.congr (Eventually.of_forall fun y => ?_)
  exact dot_b_eq_V4_kernel H c q y

theorem dot_BField_eq_integral_V4_kernel {s : Set V} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (H : M) (c : ℝ) (q : V) :
    (H *ᵥ q) ⬝ᵥ BField c (s.indicator (1 : V → ℝ)) q =
      ∫ y in s, V4.kernel H c q y := by
  have hρ := indicator_density hm hb
  have hcomp (j : J) :
      (H *ᵥ q) j * BField c (s.indicator (1 : V → ℝ)) q j =
        ∫ y in s, (H *ᵥ q) j * Pole.b c j (q - y) := by
    unfold BField Pole.conv
    rw [← integral_const_mul]
    rw [← integral_indicator hm]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ s <;> simp [Set.indicator, hy]
  change (∑ j : J, (H *ᵥ q) j * BField c (s.indicator (1 : V → ℝ)) q j) = _
  simp_rw [hcomp]
  have hint (j : J) : IntegrableOn (fun y => (H *ᵥ q) j * Pole.b c j (q - y)) s := by
    have hi := (Pole.absolute hρ (Pole.bLI c j) q).const_mul ((H *ᵥ q) j)
    refine hi.integrableOn.congr_fun (fun y hy => ?_) hm
    simp [Set.indicator_of_mem hy]
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  exact dot_b_eq_V4_kernel H c q y

#print axioms dh1
#print axioms dn
#print axioms dk
#print axioms BField_continuous
#print axioms BField_eq_grad_K_sub_F
#print axioms integrable_V4_kernel
#print axioms dot_BField_eq_integral_V4_kernel

end GeminiEshelbyV4
