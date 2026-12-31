module

public import Phi44Eps.Proofs.S9.Transfer.Series
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interpolation between the derivatives

Paper `paper/phi44eps.tex`, lines 5160–5165. The equation (e.therm.linear) is used for the derivatives of every order, but the bound of the values by the norms (e.src.point) gives the convergence of the series only for `ℓ ≤ 7`. The norms of every order are
finite, and the inequality `|f'| ≤ 2 δ⁻¹ sup |f| + δ sup |f''|` improves the powers: if the derivatives of order `j` in one direction are at most `N^{s j + M}` for every `j`, and the function is at most `N^a`, then the first derivative is at most `N^e`
for every `e > a + s` (`PowerBound.chain`).
-/

public section

open Set

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {Y : Type*} {N : Y → ℝ}

/-- The functions `Φ y` of the source are at most `C_A N(y)^e` at the sources with `|h| ≤ A(1+|·|)`. -/
@[expose] def PowerBound (N : Y → ℝ) (Φ : Y → Field → ℝ) (e : ℝ) : Prop := ∀ A, 1 ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ y h, GrowsBy A h → |Φ y h| ≤ C * N y ^ e

theorem PowerBound.mono (hN : ∀ y, 1 ≤ N y) {Φ : Y → Field → ℝ} {e e' : ℝ} (h : PowerBound N Φ e) (he : e ≤ e') : PowerBound N Φ e' := fun A hA => by
  obtain ⟨C, hC, h1⟩ := h A hA
  exact ⟨C, hC, fun y h hh => (h1 y h hh).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hN y) he) hC)⟩

theorem PowerBound.congr_source {Φ Ψ : Y → Field → ℝ} {e : ℝ} (h : PowerBound N Φ e) (hΦ : ∀ y h, IsSource h → Φ y h = Ψ y h) : PowerBound N Ψ e := fun A hA => by
  obtain ⟨C, hC, h1⟩ := h A hA
  exact ⟨C, hC, fun y h hh => by rw [← hΦ y h (isSource_of_growsBy hh)]; exact h1 y h hh⟩

theorem PowerBound.congr {Φ Ψ : Y → Field → ℝ} {e : ℝ} (h : PowerBound N Φ e) (hΦ : ∀ y h, Φ y h = Ψ y h) : PowerBound N Ψ e := h.congr_source fun y h _ => hΦ y h

/-- `Ψ` is the derivative of `Φ` in the directions `δ_{u(y)}`. -/
@[expose] def DerivAlong (u : Y → Site) (Φ Ψ : Y → Field → ℝ) : Prop := ∀ y h, IsSource h → HasDerivAt (fun t : ℝ => Φ y (h + t • (Pi.single (u y) 1 : Field))) (Ψ y h) 0

private theorem growsBy_move {A : ℝ} {h : Field} (hh : GrowsBy A h) (x : Site) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : GrowsBy (A + 1) (h + t • (Pi.single x 1 : Field)) := fun z => by
  have h1 : |(Pi.single x (1 : ℝ) : Field) z| ≤ 1 := by
    by_cases hz : z = x
    · rw [hz, Pi.single_eq_same, abs_one]
    · rw [Pi.single_eq_of_ne hz, abs_zero]
      exact zero_le_one
  have h2 := one_le_weight z
  calc |h z + t * (Pi.single x (1 : ℝ) : Field) z| ≤ |h z| + |t * (Pi.single x (1 : ℝ) : Field) z| := abs_add_le _ _
    _ ≤ A * siteWeight z + 1 * siteWeight z := by
        refine add_le_add (hh z) ?_
        rw [abs_mul, abs_of_nonneg ht.1, one_mul]
        exact ((mul_le_mul ht.2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)).trans h2
    _ = _ := by ring

private theorem deriv_at {u : Y → Site} {Φ Ψ : Y → Field → ℝ} (h : DerivAlong u Φ Ψ) (y : Y) {k : Field} {A : ℝ} (hk : GrowsBy A k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Φ y (k + t • (Pi.single (u y) 1 : Field))) (Ψ y (k + t • (Pi.single (u y) 1 : Field))) t := by
  have h1 := h y _ (isSource_of_growsBy (growsBy_move hk (u y) ht))
  have h2 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h3 := HasDerivAt.comp (h₂ := fun s : ℝ => Φ y (k + t • (Pi.single (u y) 1 : Field) + s • (Pi.single (u y) 1 : Field))) (h := fun s : ℝ => s - t) t (by rw [sub_self]; exact h1) h2
  rw [mul_one] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp]
  rw [add_assoc, ← add_smul, add_sub_cancel]

/-- The inequality `|f'(0)| ≤ 2 δ⁻¹ sup |f| + δ sup |f''|`. -/
private theorem abs_deriv_le {f f' f'' : ℝ → ℝ} (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t) {a b δ : ℝ} (ha : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ a) (hb : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) : |f' 0| ≤ 2 * a / δ + b * δ := by
  have hsub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) δ) : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hδ1⟩
  obtain ⟨ξ, hξ, e1⟩ := exists_hasDerivAt_eq_slope f f' hδ (fun s hs => (h1 s (hsub hs)).continuousAt.continuousWithinAt) fun s hs => h1 s (hsub ⟨hs.1.le, hs.2.le⟩)
  have hsub' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ξ) : s ∈ Icc (0 : ℝ) 1 := hsub ⟨hs.1, hs.2.trans hξ.2.le⟩
  obtain ⟨ζ, hζ, e2⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.1 (fun s hs => (h2 s (hsub' hs)).continuousAt.continuousWithinAt) fun s hs => h2 s (hsub' ⟨hs.1.le, hs.2.le⟩)
  rw [sub_zero] at e1 e2
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 ⟨le_rfl, zero_le_one⟩)
  have e3 : f' 0 = f' ξ - f'' ζ * ξ := by
    rw [e2, div_mul_cancel₀ _ hξ.1.ne']
    ring
  have h3 : |f' ξ| ≤ 2 * a / δ := by
    rw [e1, abs_div, abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hδ.le
    linarith [ha δ ⟨hδ.le, hδ1⟩, ha 0 ⟨le_rfl, zero_le_one⟩]
  have h4 : |f'' ζ * ξ| ≤ b * δ := by
    rw [abs_mul, abs_of_pos hξ.1]
    exact mul_le_mul (hb ζ (hsub' ⟨hζ.1.le, hζ.2.le⟩)) hξ.2.le hξ.1.le hb0
  rw [e3]
  exact (abs_sub _ _).trans (add_le_add h3 h4)

theorem PowerBound.midpoint (hN : ∀ y, 1 ≤ N y) {u : Y → Site} {Φ₀ Φ₁ Φ₂ : Y → Field → ℝ} (h1 : DerivAlong u Φ₀ Φ₁) (h2 : DerivAlong u Φ₁ Φ₂) {e₀ e₁ : ℝ} (H₀ : PowerBound N Φ₀ e₀) (H₁ : PowerBound N Φ₂ e₁) (he : e₀ ≤ e₁) :
    PowerBound N Φ₁ ((e₀ + e₁) / 2) := fun A hA => by
  obtain ⟨C₀, hC₀, k0⟩ := H₀ (A + 1) (by linarith)
  obtain ⟨C₁, hC₁, k1⟩ := H₁ (A + 1) (by linarith)
  refine ⟨2 * C₀ + C₁, by positivity, fun y h hh => ?_⟩
  have hN0 : 0 < N y := one_pos.trans_le (hN y)
  have h3 := abs_deriv_le (f := fun t : ℝ => Φ₀ y (h + t • (Pi.single (u y) 1 : Field))) (f' := fun t : ℝ => Φ₁ y (h + t • (Pi.single (u y) 1 : Field))) (f'' := fun t : ℝ => Φ₂ y (h + t • (Pi.single (u y) 1 : Field)))
    (fun t ht => deriv_at h1 y hh ht) (fun t ht => deriv_at h2 y hh ht) (fun t ht => k0 y _ (growsBy_move hh _ ht)) (fun t ht => k1 y _ (growsBy_move hh _ ht)) (δ := N y ^ ((e₀ - e₁) / 2)) (Real.rpow_pos_of_pos hN0 _)
    (Real.rpow_le_one_of_one_le_of_nonpos (hN y) (by linarith))
  simp only [zero_smul, add_zero] at h3
  refine h3.trans_eq ?_
  rw [mul_assoc C₁, ← Real.rpow_add hN0, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub hN0, show e₀ - (e₀ - e₁) / 2 = (e₀ + e₁) / 2 by ring, show e₁ + (e₀ - e₁) / 2 = (e₀ + e₁) / 2 by ring, add_mul]

private theorem chain_step (hN : ∀ y, 1 ≤ N y) {u : Y → Site} {s : ℝ} (hs : 0 ≤ s) (m : ℕ) (hm : 2 ≤ m) : ∀ {Φ : ℕ → Y → Field → ℝ} {a M : ℝ}, (∀ j, DerivAlong u (Φ j) (Φ (j + 1))) → PowerBound N (Φ 0) a → a ≤ M → (∀ j : ℕ, PowerBound N (Φ j) (s * j + M)) →
    PowerBound N (Φ 1) (a + s + 2 / m * (M - a)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro Φ a M _ _ _ hM
    exact (hM 1).mono hN (by push_cast; linarith)
  | succ m hm ih =>
    intro Φ a M hd ha haM hM
    have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hθ1 : (2 : ℝ) / m ≤ 1 := (div_le_one (by linarith)).2 hm0
    have hθ0 : (0 : ℝ) < 2 / m := by positivity
    have hMa : 0 ≤ M - a := by linarith
    have h1 := ih hd ha haM hM
    have p1 : 0 ≤ 2 / (m : ℝ) * (M - a) := mul_nonneg hθ0.le hMa
    have p2 : 2 / (m : ℝ) * (M - a) ≤ M - a := mul_le_of_le_one_left hMa hθ1
    have p3 : 0 ≤ 2 / (m : ℝ) * (M - a - 2 / (m : ℝ) * (M - a)) := mul_nonneg hθ0.le (sub_nonneg.2 p2)
    have h2 := ih (Φ := fun j => Φ (j + 1)) (M := M + s) (fun j => hd (j + 1)) h1 (by linarith) fun j => (hM (j + 1)).mono hN (by push_cast; linarith)
    refine (PowerBound.midpoint hN (hd 0) (hd 1) ha h2 (by rw [show M + s - (a + s + 2 / (m : ℝ) * (M - a)) = M - a - 2 / (m : ℝ) * (M - a) by ring]; linarith)).mono hN ?_
    have h3 : (2 : ℝ) / m - (2 / m) ^ 2 / 2 ≤ 2 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_pow, div_div, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (m : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 hMa
    generalize (2 : ℝ) / m = θ at *
    linarith

/-- **Interpolation between the derivatives in one direction.** -/
theorem PowerBound.chain (hN : ∀ y, 1 ≤ N y) {u : Y → Site} {s : ℝ} (hs : 0 ≤ s) {Φ : ℕ → Y → Field → ℝ} {a M : ℝ} (hd : ∀ j, DerivAlong u (Φ j) (Φ (j + 1))) (ha : PowerBound N (Φ 0) a) (hM : ∀ j : ℕ, PowerBound N (Φ j) (s * j + M)) {e : ℝ} (he : a + s < e) :
    PowerBound N (Φ 1) e := by
  have hM' (j : ℕ) : PowerBound N (Φ j) (s * j + max M a) := (hM j).mono hN (by linarith [le_max_left M a])
  have hMa : 0 ≤ max M a - a := by linarith [le_max_right M a]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (max M a - a) / (e - (a + s)))
  have hpos : 0 < e - (a + s) := by linarith
  refine (chain_step hN hs (m + 2) (by omega) hd ha (le_max_right M a) hM').mono hN ?_
  have h1 : 2 / ((m + 2 : ℕ) : ℝ) * (max M a - a) ≤ e - (a + s) := by
    rw [div_lt_iff₀ hpos] at hm
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Phi44Eps.Proofs.SourceFlow
