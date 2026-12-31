module

public import SigmaModel.Statements.Bg.Kernels.KernelAlgebra
import Mathlib.Tactic.Linarith

/-!
`KernelProduct`, `KernelTruncation`, and `KernelProductRange` give the weighted
kernel algebra used at L782, L980–L1011, and L1165–L1199.
`PolynomialExponentialConvolution` and `MixedPolynomialConvolution` give
the convolution bounds used at L3569–L3589 and L3714.
-/

public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

theorem KernelProductRange.proof : KernelProductRange.Stmt := by
  intro ι κ η R _ _ d₁ d₂ d₃ K J r s hdist hK hJ x z hz
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases h : r < d₁ x y
  · simp [hK x y h]
  · have hy : s < d₂ y z := by linarith [hdist x y z]
    simp [hJ y z hy]

theorem KernelTruncation.proof : KernelTruncation.Stmt := by
  intro ι κ R _ d a b r rK cK K hb hK
  have tail {α : Type} (cost : α → ℝ) (F : α → R) (M : ℝ)
      (h : Summable (fun x => Real.exp (a * cost x) * ‖F x‖) ∧
        (∑' x, Real.exp (a * cost x) * ‖F x‖) ≤ M) :
      Summable (fun x => Real.exp (b * cost x) * ‖if r < cost x then F x else 0‖) ∧
        (∑' x, Real.exp (b * cost x) * ‖if r < cost x then F x else 0‖) ≤
          Real.exp (-(a - b) * r) * M := by
    classical
    have hle (x : α) : Real.exp (b * cost x) * ‖if r < cost x then F x else 0‖ ≤
        Real.exp (-(a - b) * r) * (Real.exp (a * cost x) * ‖F x‖) := by
      split_ifs with hx
      · rw [← mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hx.le)]
      · simp only [norm_zero, mul_zero]
        positivity
    have hmajor := h.1.mul_left (Real.exp (-(a - b) * r))
    have hs := hmajor.of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hle
    refine ⟨hs, (hs.tsum_le_tsum hle hmajor).trans ?_⟩
    rw [h.1.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le
  exact ⟨fun x => tail (d x) (K x) rK (hK.1 x),
    fun y => tail (fun x => d x y) (fun x => K x y) cK (hK.2 y)⟩

theorem MixedPolynomialConvolution.proof : MixedPolynomialConvolution.Stmt := by
  intro X _ α M i j hα hM hij P hP x z
  have hpos : ∀ x y : X, 0 < 1 + α * dist x y := fun x y => by positivity
  have hle : ∀ y, P i x y * P j y z ≤ P i x z * P (j - i) z y := by
    intro y
    simp only [P]
    rw [← mul_inv, ← mul_inv]
    apply inv_anti₀ (by have := hpos x z; have := hpos z y; positivity)
    have h1 : 1 + α * dist x z ≤ (1 + α * dist x y) * (1 + α * dist y z) := by
      nlinarith [dist_triangle x y z, mul_le_mul_of_nonneg_left (dist_triangle x y z) hα,
        mul_nonneg (mul_nonneg hα (dist_nonneg (x := x) (y := y)))
          (mul_nonneg hα (dist_nonneg (x := y) (y := z)))]
    calc (1 + α * dist x z) ^ i * (1 + α * dist z y) ^ (j - i)
        ≤ ((1 + α * dist x y) * (1 + α * dist y z)) ^ i * (1 + α * dist z y) ^ (j - i) := by
          gcongr
      _ = (1 + α * dist x y) ^ i * (1 + α * dist y z) ^ j := by
          rw [mul_pow, dist_comm z y, mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
  have hs : Summable fun y => P i x z * P (j - i) z y := (hP z).1.mul_left _
  have hs' := hs.of_nonneg_of_le (fun y => by
    simp only [P]
    have := hpos x y
    have := hpos y z
    positivity) hle
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans ?_⟩
  rw [tsum_mul_left, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hP z).2 (by
    simp only [P]
    have := hpos x z
    positivity)

private theorem summable_row_majorant {A B : Type} (f : A → ℝ) (g : A → B → ℝ)
    (hf₀ : 0 ≤ f) (hg₀ : ∀ x y, 0 ≤ g x y)
    (hf : Summable f) (hg : ∀ x, Summable (g x))
    (r : ℝ) (hb : ∀ x, (∑' y, g x y) ≤ r) :
    Summable (fun p : A × B => f p.1 * g p.1 p.2) := by
  refine (summable_prod_of_nonneg (f := fun p : A × B => f p.1 * g p.1 p.2)
    (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.1 p.2))).2 ?_
  constructor
  · intro x
    change Summable (fun y => f x * g x y)
    exact (hg x).mul_left (f x)
  change Summable (fun x => ∑' y, f x * g x y)
  simp only [tsum_mul_left]
  exact (hf.mul_right r).of_nonneg_of_le
    (fun x => mul_nonneg (hf₀ x) (tsum_nonneg (hg₀ x)))
    (fun x => mul_le_mul_of_nonneg_left (hb x) (hf₀ x))

private theorem weighted_sum_bound {A B R : Type} [NormedAddCommGroup R]
    (f : A → ℝ) (g : A → B → ℝ) (w : B → ℝ) (T : A → B → R)
    (hf₀ : 0 ≤ f) (hg₀ : ∀ x y, 0 ≤ g x y) (hw : ∀ y, 0 < w y)
    (hf : Summable f) (hg : ∀ x, Summable (g x)) (r s : ℝ)
    (hs : 0 ≤ s) (hf' : (∑' x, f x) ≤ r) (hg' : ∀ x, (∑' y, g x y) ≤ s)
    (hT : ∀ x y, w y * ‖T x y‖ ≤ f x * g x y) :
    Summable (fun y => w y * ‖∑' x, T x y‖) ∧
      (∑' y, w y * ‖∑' x, T x y‖) ≤ r * s := by
  have hp := summable_row_majorant f g hf₀ hg₀ hf hg s hg'
  have hp' : Summable (fun p : B × A => f p.2 * g p.2 p.1) :=
    (Equiv.prodComm B A).summable_iff.mpr hp
  have hb := (summable_prod_of_nonneg
    (f := fun p : B × A => f p.2 * g p.2 p.1)
    (fun p => mul_nonneg (hf₀ p.2) (hg₀ p.2 p.1))).1 hp'
  have hnorm (y : B) : Summable (fun x => ‖T x y‖) :=
    ((hb.1 y).mul_left (w y)⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
      have h := mul_le_mul_of_nonneg_left (hT x y) (inv_nonneg.mpr (hw y).le)
      rwa [← mul_assoc, inv_mul_cancel₀ (hw y).ne', one_mul] at h
  have hle : ∀ y, w y * ‖∑' x, T x y‖ ≤ ∑' x, f x * g x y := by
    intro y
    calc
      _ ≤ w y * (∑' x, ‖T x y‖) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hnorm y)) (hw y).le
      _ ≤ _ := by
        rw [← tsum_mul_left]
        exact ((hnorm y).mul_left _).tsum_le_tsum (fun x => hT x y) (hb.1 y)
  have hout := hb.2.of_nonneg_of_le (fun y => mul_nonneg (hw y).le (norm_nonneg _)) hle
  refine ⟨hout, (hout.tsum_le_tsum hle hb.2).trans ?_⟩
  calc
    _ = ∑' p : B × A, f p.2 * g p.2 p.1 := hp'.tsum_prod.symm
    _ = ∑' p : A × B, f p.1 * g p.1 p.2 :=
      (Equiv.prodComm B A).tsum_eq (fun p => f p.1 * g p.1 p.2)
    _ = ∑' x, f x * (∑' y, g x y) := by
      rw [hp.tsum_prod]
      simp only [tsum_mul_left]
    _ ≤ ∑' x, f x * s :=
      (hf.mul_right s).of_nonneg_of_le
        (fun x => mul_nonneg (hf₀ x) (tsum_nonneg (hg₀ x)))
        (fun x => mul_le_mul_of_nonneg_left (hg' x) (hf₀ x))
        |>.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hg' x) (hf₀ x))
          (hf.mul_right s)
    _ ≤ _ := by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hf' hs

theorem KernelProduct.proof : KernelProduct.Stmt := by
  intro ι κ η R _ _ d₁ d₂ d₃ a K J rK cK rJ cJ ha _ hcK hrJ _ h₁ h₂ h₃ hK hJ
  let F := fun x y => Real.exp (a * d₁ x y) * ‖K x y‖
  let G := fun y z => Real.exp (a * d₂ y z) * ‖J y z‖
  let w := fun x z => Real.exp (a * d₃ x z)
  have hF (x : ι) (y : κ) : 0 ≤ F x y := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hG (y : κ) (z : η) : 0 ≤ G y z := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hw (x : ι) (z : η) : 0 < w x z := Real.exp_pos _
  have hprod (x : ι) (y : κ) (z : η) :
      w x z * ‖K x y * J y z‖ ≤ F x y * G y z := by
    have he : w x z ≤ Real.exp (a * d₁ x y) * Real.exp (a * d₂ y z) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h₃ x y z) ha)
    calc
      _ ≤ (Real.exp (a * d₁ x y) * Real.exp (a * d₂ y z)) * (‖K x y‖ * ‖J y z‖) :=
        mul_le_mul he (norm_mul_le _ _) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [F, G]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro x z
    have hJentry (y : κ) : ‖J y z‖ ≤ cJ := by
      calc
        _ ≤ G y z := le_mul_of_one_le_left (norm_nonneg _)
          (Real.one_le_exp (mul_nonneg ha (h₂ y z)))
        _ ≤ _ := ((hJ.2 z).1.le_tsum y (fun u _ => hG u z)).trans (hJ.2 z).2
    exact ((hK.1 x).1.mul_right cJ).of_nonneg_of_le (fun _ => norm_nonneg _) fun y =>
      (norm_mul_le _ _).trans (mul_le_mul
        (le_mul_of_one_le_left (norm_nonneg _)
          (Real.one_le_exp (mul_nonneg ha (h₁ x y))))
        (hJentry y) (norm_nonneg _) (hF x y))
  · intro x
    exact weighted_sum_bound (F x) G (w x) (fun y z => K x y * J y z)
      (hF x) hG (hw x) (hK.1 x).1 (fun y => (hJ.1 y).1)
      rK rJ hrJ (hK.1 x).2 (fun y => (hJ.1 y).2) (hprod x)
  · intro z
    have h := weighted_sum_bound (fun y => G y z) (fun y x => F x y) (fun x => w x z)
      (fun y x => K x y * J y z) (fun y => hG y z) (fun y x => hF x y)
      (fun x => hw x z) (hJ.2 z).1 (fun y => (hK.2 y).1)
      cJ cK hcK (hJ.2 z).2 (fun y => (hK.2 y).2)
      (fun y x => (hprod x y z).trans_eq (mul_comm _ _))
    rwa [mul_comm cJ cK] at h

private theorem polynomial_product_bound :
    ∀ (X : Type) [PseudoMetricSpace X] (α : ℝ) (j : ℕ), 0 ≤ α → ∀ x y z : X,
      ((1 + α * dist x y) ^ j)⁻¹ * ((1 + α * dist y z) ^ j)⁻¹ ≤
        2 ^ j * ((1 + α * dist x z) ^ j)⁻¹ *
          (((1 + α * dist x y) ^ j)⁻¹ + ((1 + α * dist y z) ^ j)⁻¹) := by
  intro X _ α j hα x y z
  have h1 : 0 < 1 + α * dist x y := by positivity
  have h2 : 0 < 1 + α * dist y z := by positivity
  have h3 : 0 < 1 + α * dist x z := by positivity
  have ht := mul_le_mul_of_nonneg_left (dist_triangle x y z) hα
  have key : ∀ a : ℝ, 0 < a → 1 + α * dist x z ≤ 2 * a →
      (a ^ j)⁻¹ ≤ 2 ^ j * ((1 + α * dist x z) ^ j)⁻¹ := by
    intro a ha h
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_pow]
    gcongr
  have p1 : 0 < ((1 + α * dist x y) ^ j)⁻¹ := by positivity
  have p2 : 0 < ((1 + α * dist y z) ^ j)⁻¹ := by positivity
  have p3 : 0 < 2 ^ j * ((1 + α * dist x z) ^ j)⁻¹ := by positivity
  rcases le_total (1 + α * dist x y) (1 + α * dist y z) with h | h
  · have := key _ h2 (by nlinarith)
    nlinarith
  · have := key _ h1 (by nlinarith)
    nlinarith

theorem PolynomialExponentialConvolution.proof : PolynomialExponentialConvolution.Stmt := by
  intro X _ α a M j hα ha _ P K hP x z
  have hP₀ (u v : X) : 0 ≤ P u v := by dsimp [P]; positivity
  have hsym (y : X) : P y z = P z y := by dsimp [P]; rw [dist_comm]
  let C := (2 : ℝ) ^ j * K x z
  have hC : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hP₀ x z))
  have hdom (y : X) : K x y * K y z ≤ C * (P x y + P z y) := by
    have he : Real.exp (-a * dist x y) * Real.exp (-a * dist y z) ≤
        Real.exp (-a * dist x z) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (dist_triangle x y z) (neg_nonpos.mpr ha))
    have hp : P x y * P y z ≤ (2 : ℝ) ^ j * P x z * (P x y + P y z) :=
      polynomial_product_bound X α j hα x y z
    calc
      _ = (Real.exp (-a * dist x y) * Real.exp (-a * dist y z)) * (P x y * P y z) := by
        dsimp [K]
        ring
      _ ≤ Real.exp (-a * dist x z) * ((2 : ℝ) ^ j * P x z * (P x y + P y z)) :=
        mul_le_mul he hp (mul_nonneg (hP₀ x y) (hP₀ y z)) (Real.exp_pos _).le
      _ = _ := by rw [hsym y]; dsimp [C, K]; ring
  have hsum := (hP x).1.add (hP z).1
  have hmajor := hsum.mul_left C
  have hs := hmajor.of_nonneg_of_le
    (fun y => mul_nonneg (mul_nonneg (Real.exp_pos _).le (hP₀ x y))
      (mul_nonneg (Real.exp_pos _).le (hP₀ y z))) hdom
  refine ⟨hs, (hs.tsum_le_tsum hdom hmajor).trans ?_⟩
  rw [tsum_mul_left, (hP x).1.tsum_add (hP z).1]
  calc
    _ ≤ C * (M + M) := mul_le_mul_of_nonneg_left (add_le_add (hP x).2 (hP z).2) hC
    _ = _ := by rw [pow_succ]; dsimp [C]; ring

end SigmaModel.Bg
