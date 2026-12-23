import PoleFix
open MeasureTheory GeminiEshelbyV4
noncomputable section
namespace Pole

def potential (ρ : V → ℝ) (c : ℝ) := fun x => D 2 (D 2 (conv ρ h)) x - c * conv ρ n x

theorem potential_eq {ρ : V → ℝ} (hr : Density ρ) (c : ℝ) :
    potential ρ c = conv ρ (k c) := by
  have a : D 2 (conv ρ h) = conv ρ h1 := funext fun x => (hasDerivAt_conv_h hr x).deriv
  have b : D 2 (conv ρ h1) = conv ρ h2 := funext fun x => (hasDerivAt_conv_h1 hr x).deriv
  funext x
  rw [potential,a,b]
  unfold conv
  simp only [k,sub_mul,mul_assoc]
  rw [integral_sub (absolute hr h2LI x) ((absolute hr nLI x).const_mul c),integral_const_mul]

theorem lemma2 {ρ : V → ℝ} (hr : Density ρ) (c : ℝ) :
    D 2 (conv ρ n) = conv ρ f ∧ Continuous (D 2 (conv ρ n)) ∧
    Continuous (fun x j => D j (potential ρ c) x) ∧ Continuous (BField c ρ) ∧
    ∀ x j, D j (potential ρ c) x = conv ρ (grad c j) x ∧
      D j (potential ρ c) x - (if 2 = j then (1 : ℝ) else 0) * D 2 (conv ρ n) x =
        conv ρ (b c j) x ∧
      Integrable (fun y => f (x-y) * ρ y) ∧
      Integrable (fun y => grad c j (x-y) * ρ y) ∧
      Integrable (fun y => b c j (x-y) * ρ y) := by
  have hf : D 2 (conv ρ n) = conv ρ f := funext fun x => (hasDerivAt_conv_n hr x).deriv
  have hg (j : Fin 3) : D j (conv ρ (k c)) = conv ρ (grad c j) :=
    funext fun x => (hasDerivAt_conv_k hr c j x).deriv
  rw [potential_eq hr,hf]
  refine ⟨rfl,contConv hr fLI,continuous_pi fun j => ?_,BField_continuous hr c,?_⟩
  · simp only [hg]
    exact contConv hr (gradLI c j)
  · exact fun x j => ⟨congrFun (hg j) x,(BField_eq_grad_K_sub_F hr c x j).symm,
      absolute hr fLI x,absolute hr (gradLI c j) x,absolute hr (bLI c j) x⟩
#print axioms lemma2
end Pole
