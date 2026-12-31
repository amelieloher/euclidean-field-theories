module

public import SigmaModel.Proofs.Compact.Covariance.Prediction
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Compact.Force.NoiseBounds
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Loc.Score.GoodCharts

/-!
# Uniform coordinate domain for ConditionalLocalMinimum, P2:L2523–2527
The block weights need only be nonnegative and have row sum one.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact CompactForce
open scoped Matrix

noncomputable section

theorem uniform_domain {n : ℕ} (hn : 3 ≤ n) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1/2 ∧
      ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ), g.Legal → L₀ ≤ g.L →
      IsBump φ → g.PredictionBound φ K a B → (∀ x, ∑ Y, g.P φ K x Y = 1) →
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ V : Config g.Y n, V ∈ chart (2*τ) →
      ∀ T : Config g.X n, (∀ x, (T x : Amb n) = g.T φ K V x) →
      (∀ x, 3/4 < ‖g.predict φ K V x‖) ∧
      (∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ/16) →
        ∃ Q : Config g.X n, (∀ x, (Q x : Amb n) = movingChart z x) ∧
          Q ∈ chart τ ∧ (∀ Y, g.mean φ Q Y ≠ 0)) := by
  obtain ⟨D, ρ, hD, hρ, hp⟩ := CompactPredictionTransfer.proof n hn a B ha hB
  let L₀ := max 10 ⌈8*D⌉₊
  let τ₀ := min (ρ/2) (1 / (8*(4*D+1)))
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hτ₀' : τ₀ < 1/2 := by
    apply (min_le_right _ _).trans_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨L₀, le_max_left _ _, τ₀, hτ₀, hτ₀', ?_⟩
  intro g φ K hg hL hφ hP hrow τ hτ hτ' V hV T hT
  have hL' : 8*D ≤ (g.L : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right 10 ⌈8*D⌉₊).trans hL)
  have hL₁ : 10 ≤ g.L := (le_max_left 10 ⌈8*D⌉₊).trans hL
  have hτρ : 2*τ ≤ ρ := by linarith [hτ'.trans (min_le_left (ρ/2) (1 / (8*(4*D+1))))]
  have hτs : (4*D+1)*τ ≤ 1/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*(4*D+1))).mp
      (hτ'.trans (min_le_right (ρ/2) (1 / (8*(4*D+1)))))
    linarith
  have hpred := hp g φ K hg hrow hP (2*τ) (by positivity) hτρ V (fun e => (hV e).le)
  have hn' (x : g.X) := (hpred x 0).2.1
  refine ⟨hn', ?_⟩
  intro z hz
  have hz1 (x : g.X) : ‖z x‖ < 1 := by linarith [hz x, hτ'.trans_lt hτ₀']
  let q : Config g.X n := fun x => ⟨movingChart z x, mem_sphere_zero_iff_norm.mpr
    (CompactMinimumComparison.graph_norm _ _ (hz1 x))⟩
  have hqT (x : g.X) : ‖(q x : Amb n) - T x‖ ≤ τ/8 := by
    refine (graph_dist z x (by linarith [hz x, hτ'.trans_lt hτ₀'])).trans ?_
    linarith [hz x]
  have hTV (x : g.X) : ‖(T x : Amb n) - V (g.index x)‖ ≤ 4*D*τ := by
    rw [hT, Grid.T, hat]
    exact (LocScore.normalize_near_spin _ _ (hpred x 0).1 (by linarith [hn' x])).trans_eq
      (by ring)
  refine ⟨q, fun _ => rfl, ?_, ?_⟩
  · intro e
    obtain ⟨x, μ⟩ := e
    let y := x + step g.fine g.fine μ
    have hxy : ‖(T y : Amb n) - T x‖ ≤ τ/4 := by
      have h := (hpred x μ).2.2
      rw [← hT y, ← hT x] at h
      apply le_of_mul_le_mul_left _ (show 0 < (g.L : ℝ) by positivity)
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hL' hτ.le])
    change ‖(q x : Amb n) - q y‖ < τ
    have h := norm_sub_le_norm_sub_add_norm_sub (q x : Amb n) (T x : Amb n) (q y : Amb n)
    have h' := norm_sub_le_norm_sub_add_norm_sub (T x : Amb n) (T y : Amb n) (q y : Amb n)
    rw [norm_sub_rev (T x : Amb n) (T y : Amb n),
      norm_sub_rev (T y : Amb n) (q y : Amb n)] at h'
    change ‖(T y : Amb n) - T x‖ ≤ τ/4 at hxy
    exact (h.trans (add_le_add (hqT x) (h'.trans (add_le_add hxy (hqT y))))).trans_lt
      (by linarith)
  · intro Y
    have hQ := CompactGridFacts.Q_sum hφ hg hL₁ Y
    have he : g.mean φ q Y - (V Y : Amb n) =
        ∑ x, g.Q φ Y x • ((q x : Amb n) - (V Y : Amb n)) := by
      simp only [Grid.mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hQ, one_smul]
    have hclose : ‖g.mean φ q Y - (V Y : Amb n)‖ ≤ (4*D+1)*τ := by
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ x, g.Q φ Y x * ((4*D+1)*τ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (Q_nonneg hφ g Y x)]
          by_cases hx : g.index x = Y
          · refine mul_le_mul_of_nonneg_left ?_ (Q_nonneg hφ g Y x)
            rw [← hx]
            have hh := norm_sub_le_norm_sub_add_norm_sub (q x : Amb n) (T x : Amb n)
              (V (g.index x) : Amb n)
            linarith [hqT x, hTV x]
          · rw [Q_support g φ Y x hx, zero_mul, zero_mul]
        _ = _ := by rw [← Finset.sum_mul, hQ, one_mul]
    intro hh
    rw [hh, zero_sub, norm_neg, show ‖(V Y : Amb n)‖ = 1 by simp] at hclose
    linarith

end

end SigmaModel.ConditionalLocalMinimum
