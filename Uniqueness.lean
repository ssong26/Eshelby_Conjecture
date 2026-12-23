import Harmonic
open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter Set
open scoped Topology SchwartzMap LineDeriv
noncomputable section
namespace WholeV4

abbrev Grad := J → J → L
abbrev M := LeanSolid.Math.Tensor 3

def Compact (φ : T) := HasCompactSupport (φ : V → ℝ)

def WeakGrad (u : J → V → ℝ) (G : Grad) : Prop :=
  ∀ i j (φ : T), Compact φ → pair (G i j) φ = -∫ x, u i x * (d j φ) x

def tr (G : Grad) : L := ∑ i, G i i
def stress (l m : ℝ) (G : Grad) (i j : J) : L :=
  (l * (1 : M) i j) • tr G + m • (G i j + G j i)

def Balance (l m : ℝ) (G P : Grad) : Prop :=
  ∀ i (φ : T), Compact φ → ∑ j, pair (stress l m G i j - P i j) (d j φ) = 0

theorem dc {φ : T} (hc : Compact φ) (j : J) : Compact (d j φ) := by
  apply HasCompactSupport.intro (hc.fderiv ℝ).isCompact
  intro x hx
  rw [d, SchwartzMap.lineDerivOp_apply_eq_fderiv, image_eq_zero_of_notMem_tsupport hx]
  rfl

theorem pc (u : L) (j : J) : Continuous (fun φ : T => pair u (d j φ)) :=
  continuous_const.inner ((SchwartzMap.continuous_toLp (p := 2) (μ := volume)).comp
    (LineDeriv.continuous_lineDerivOp _))

theorem extend {a b : T → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ φ, Compact φ → a φ = b φ) (φ : T) : a φ = b φ :=
  (isClosed_eq ha hb).closure_subset_iff.mpr
    (show {ψ : T | Compact ψ} ⊆ {ψ | a ψ = b ψ} from fun ψ hψ => h ψ hψ)
    (SchwartzMap.dense_hasCompactSupport φ)

def CurlFree (G : Grad) := ∀ i j k φ, pair (G i j) (d k φ) = pair (G i k) (d j φ)

theorem curl {u : J → V → ℝ} {G : Grad} (h : WeakGrad u G) : CurlFree G := by
  intro i j k φ
  apply extend (pc (G i j) k) (pc (G i k) j) _ φ
  intro ψ hψ
  rw [h i j _ (dc hψ k),h i k _ (dc hψ j), comm j k]

theorem pairSub (u v : L) (φ : T) : pair (u-v) φ = pair u φ - pair v φ :=
  inner_sub_left _ _ _

theorem pairTr (G : Grad) (φ : T) : pair (tr G) φ = ∑ i, pair (G i i) φ := by
  simp [tr,pair,sum_inner]

def Navier (l m : ℝ) (G : Grad) : Prop :=
  ∀ i φ, m * (∑ j, pair (G i j) (d j φ)) + (l+m)*pair (tr G) (d i φ) = 0

theorem navier {G : Grad} {l m : ℝ} (hc : CurlFree G)
    (he : ∀ i (φ : T), Compact φ → ∑ j, pair (stress l m G i j) (d j φ) = 0) :
    Navier l m G := by
  intro i φ
  have h : ∑ j, pair (stress l m G i j) (d j φ) = 0 :=
    extend (a := fun ψ => ∑ j, pair (stress l m G i j) (d j ψ))
      (b := fun _ => 0) (continuous_finsetSum _ (fun j _ => pc _ j)) continuous_const (he i) φ
  have hd (j : J) : pair (stress l m G i j) (d j φ) =
      l * (1 : M) i j * pair (tr G) (d j φ) +
      m * (pair (G i j) (d j φ) + pair (G j j) (d i φ)) := by
    rw [← hc j i j]
    simp only [stress,pair,inner_add_left,real_inner_smul_left]
  simp_rw [hd] at h
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← pairTr] at h
  simp only [Matrix.one_apply, mul_ite, mul_zero, mul_one, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  linarith

theorem zero {G : Grad} {l m : ℝ} (hm : m ≠ 0) (hl : l+2*m ≠ 0)
    (hc : CurlFree G) (he : Navier l m G) : ∀ i j, G i j = 0 := by
  have hz : tr G = 0 := by
    apply harmonic
    intro φ
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i (d i φ))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const_zero] at h
    have htr : ∑ i, ∑ j, pair (G i j) (d j (d i φ)) =
        ∑ j, pair (tr G) (d j (d j φ)) := by
      rw [Finset.sum_comm]
      simp_rw [pairTr]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [comm j i,hc i j i]
    rw [htr] at h
    apply (mul_eq_zero.mp (show (l+2*m) * (∑ j, pair (tr G) (d j (d j φ))) = 0 from
      by linarith)).resolve_left hl
  intro i k
  apply harmonic
  intro φ
  have hh := he i (d k φ)
  rw [hz, show pair 0 (d i (d k φ)) = 0 by simp [pair],mul_zero,add_zero] at hh
  refine Eq.trans ?_ ((mul_eq_zero.mp hh).resolve_left hm)
  apply Finset.sum_congr rfl
  intro j _
  rw [hc i k j,comm k j]

theorem uniqueGrad {u v : J → V → ℝ} {G H P : Grad} {l m : ℝ}
    (hm : m ≠ 0) (hl : l+2*m ≠ 0)
    (gu : WeakGrad u G) (gv : WeakGrad v H)
    (eu : Balance l m G P) (ev : Balance l m H P) : ∀ i j, G i j = H i j := by
  have hc : CurlFree (G-H) := by
    intro i j k φ
    simp only [Pi.sub_apply,pairSub,curl gu i j k φ,curl gv i j k φ]
  have he : Navier l m (G-H) := by
    apply navier hc
    intro i φ hφ
    have hh (j : J) : stress l m (G-H) i j =
        (stress l m G i j - P i j) - (stress l m H i j - P i j) := by
      simp only [stress,tr,Pi.sub_apply,Finset.sum_sub_distrib,smul_sub,smul_add]
      abel
    simp_rw [hh,pairSub]
    have h := congrArg₂ (fun x y : ℝ => x-y) (eu i φ hφ) (ev i φ hφ)
    simp only [pairSub,Finset.sum_sub_distrib] at h ⊢
    exact h.trans (sub_zero _)
  exact fun i j => sub_eq_zero.mp (zero hm hl hc he i j)
#print axioms uniqueGrad

