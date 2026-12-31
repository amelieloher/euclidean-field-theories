module

public import YMFlow.M1.Proofs.Fluctuation.TorE

/-!
# Bounds on `ℤ⁴` pass to the periodic kernel on the torus (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem limit_aux {a b E : ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ 4 * a ≤ (N : ℝ) ^ 4 * b + E * (N : ℝ) ^ 3) : a ≤ b := by
  by_contra hab
  push Not at hab
  set δ := a - b
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (E / δ + 1)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) ≤ E / δ := by
      have h1 := h 1 le_rfl
      simp at h1
      exact div_nonneg (by linarith) hδ.le
    exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have h1 := h N hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : (N : ℝ) ^ 3 * (N * δ) ≤ (N : ℝ) ^ 3 * E := by
    simp only [δ]; nlinarith
  have h3 : (N : ℝ) * δ ≤ E := le_of_mul_le_mul_left h2 (by positivity)
  have h4 : E / δ < N := by linarith
  rw [div_lt_iff₀ hδ] at h4
  linarith

variable {L : ℕ+} {X : Kern} {C₀ a : ℝ} (hC : 0 ≤ C₀) (ha : 0 < a)
  (hD : ∀ e e', |X e e'| ≤ C₀ * Real.exp (-a * ldist e e'))
  (hP : ∀ (v : Pt ℤ) (e e' : Link ℤ),
    X (e.1 + (L : ℤ) • v, e.2) (e'.1 + (L : ℤ) • v, e'.2) = X e e')

include hC ha hD hP

theorem avg_bounds (x : Link (Torus L) → ℝ) {c C : ℝ}
    (hlo : ∀ N : ℕ, 1 ≤ N → c * l2sq (boxTr L x N) ≤ X.pair (boxTr L x N) (boxTr L x N))
    (hup : ∀ N : ℕ, 1 ≤ N → X.pair (boxTr L x N) (boxTr L x N) ≤ C * l2sq (boxTr L x N)) :
    c * ∑ t, x t ^ 2 ≤ ∑ t, x t * ∑ t', perKern L L X t t' * x t' ∧
      ∑ t, x t * ∑ t', perKern L L X t t' * x t' ≤ C * ∑ t, x t ^ 2 := by
  set E := 16 * (∑ t, |x t|) ^ 2 * (∑' w, gw C₀ a w * ∑ α, ((w α).natAbs : ℝ)) * (L : ℝ) ^ 3
  have herr : ∀ N : ℕ, |X.pair (boxTr L x N) (boxTr L x N) -
      (N : ℝ) ^ 4 * ∑ t, x t * ∑ t', perKern L L X t t' * x t'| ≤ E * (N : ℝ) ^ 3 := fun N => by
    refine (box_err hC ha hD hP x N).trans (le_of_eq ?_)
    simp only [E]; push_cast; ring
  constructor
  · refine limit_aux (E := E) fun N hN => ?_
    have h1 := hlo N hN
    have h2 := (abs_le.1 (herr N)).2
    rw [l2sq_boxTr] at h1
    nlinarith
  · refine limit_aux (E := E) fun N hN => ?_
    have h1 := hup N hN
    have h2 := (abs_le.1 (herr N)).1
    rw [l2sq_boxTr] at h1
    nlinarith

end YMFlow.M1.Fluctuation
