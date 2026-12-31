module

public import SigmaModel.Statements.Compact.MinimumForce
public import SigmaModel.Statements.Compact.Kernels
import SigmaModel.Proofs.Compact.Covariance.Prediction
import SigmaModel.Proofs.Loc.Score.GoodCharts
import SigmaModel.Proofs.Exp.TransferSmooth.Transport

/-!
# CompactCoordinateDomain

P2:L1029–1033. Prediction transfer controls the parent directions and their
fine chords. The moving graph chart and convex block means give the domain margins.
-/

public section

namespace SigmaModel

open Compact

noncomputable section

private theorem graph_readout {n : ℕ} (e : Sph n) (z : Bg.SpinTangent e)
    (hz : ‖z‖ ≤ 1) :
    (chartSpin e (z : Amb n) : Amb n) = Bg.spinGraphChart e z ∧
    ‖(chartSpin e (z : Amb n) : Amb n) - e‖ ≤ 2 * ‖z‖ := by
  have ht : ‖tang (e : Amb n) (z : Amb n)‖ ≤ 1 := by
    rw [GaussianCoordinates.tang_eq_self]
    exact hz
  constructor
  · rw [chartSpin, dite_eq_left ht]
    simp only [GaussianCoordinates.tang_eq_self, Bg.spinGraphChart]
    rfl
  · change ‖(chartSpin e (z : Amb n) : Amb n) - e‖ ≤ 2 * ‖(z : Amb n)‖
    simpa only [GaussianCoordinates.tang_eq_self] using
      TransferSmooth.chord_chartSpin_le ht

private theorem block_mean_near {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (q : Config g.X n) (V : Config g.Y n) (ε : ℝ)
    (hsum : ∀ Y, ∑ x, g.Q φ Y x = 1)
    (hnon : ∀ Y x, 0 ≤ g.Q φ Y x)
    (hnear : ∀ x, ‖(q x : Amb n) - (V (g.index x) : Amb n)‖ ≤ ε)
    (Y : g.Y) :
    ‖g.mean φ q Y - (V Y : Amb n)‖ ≤ ε := by
  classical
  have he : g.mean φ q Y - (V Y : Amb n) =
      ∑ x, g.Q φ Y x • ((q x : Amb n) - (V Y : Amb n)) := by
    simp only [Grid.mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsum, one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, g.Q φ Y x * ε := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_smul, Real.norm_of_nonneg (hnon Y x)]
      by_cases hx : g.index x = Y
      · apply mul_le_mul_of_nonneg_left _ (hnon Y x)
        simpa only [hx] using hnear x
      · have hzero : g.Q φ Y x = 0 := by
          simp [Grid.Q, Grid.raw, hx]
        rw [hzero, zero_mul, zero_mul]
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

theorem CompactCoordinateDomain.proof_of
    (hpartition : CompactGridPartition.Stmt) : CompactCoordinateDomain.Stmt := by
  intro n hn φ hφ c C hc hC
  obtain ⟨B, _, M, _, hp⟩ := hpartition φ hφ
  obtain ⟨D, ρ, hD, hρ, ht⟩ := CompactPredictionTransfer.proof n hn c C hc hC
  let L₀ := max (max 10 M) ⌈32 * D⌉₊
  refine ⟨L₀, by dsimp [L₀]; omega, ?_⟩
  intro L hL
  have hL10 : 10 ≤ L := by dsimp [L₀] at hL; omega
  have hLM : M ≤ L := by dsimp [L₀] at hL; omega
  have hLD : 32 * D ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈32 * D⌉₊ ≤ L by dsimp [L₀] at hL; omega))
  let τ₀ := min (ρ / 8) (min (1 / 2) (1 / (8 * (16 * D + 1))))
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hτ₀one : τ₀ < 1 := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (by norm_num))
  refine ⟨τ₀, hτ₀, hτ₀one, ?_⟩
  intro τ hτ hτle g K hg hLg hpred hrows V hV
  have hτone : τ < 1 := hτle.trans_lt hτ₀one
  have hτρ : 8 * τ ≤ ρ := by
    have h := hτle.trans (min_le_left (ρ / 8) (min (1 / 2) (1 / (8 * (16 * D + 1)))))
    linarith
  have hsmall : (16 * D + 1) * τ ≤ 1 / 8 := by
    have h : τ ≤ 1 / (8 * (16 * D + 1)) :=
      hτle.trans ((min_le_right (ρ / 8) _).trans (min_le_right (1 / 2) _))
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * (16 * D + 1))).mp h
    linarith only [hh]
  have hV' : ∀ e, chord V e ≤ 8 * τ := fun e => (hV e).le
  have hP := ht g φ K hg hrows hpred (8 * τ) (by positivity) hτρ V hV'
  have hPnorm (x : g.X) : 3 / 4 < ‖g.predict φ K V x‖ := (hP x 0).2.1
  refine ⟨hPnorm, ?_⟩
  intro T hT z hz
  have hz1 (x : g.X) : ‖z x‖ ≤ 1 := (hz x).trans (by linarith)
  let q : Config g.X n := fun x => chartSpin (T x) (z x : Amb n)
  have hq (x : g.X) := graph_readout (T x) (z x) (hz1 x)
  have hqT (x : g.X) : ‖(q x : Amb n) - (T x : Amb n)‖ ≤ τ / 16 :=
    (hq x).2.trans (by linarith [hz x])
  refine ⟨q, fun x => (hq x).1, ?_, ?_⟩
  · intro e
    obtain ⟨x, μ⟩ := e
    let y := x + step g.fine g.fine μ
    have hTxy : ‖(T y : Amb n) - (T x : Amb n)‖ ≤ τ / 4 := by
      have hh := (hP x μ).2.2
      rw [← hT y, ← hT x, hLg] at hh
      have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      apply (le_of_mul_le_mul_left ?_ hLpos)
      calc
        (L : ℝ) * ‖(T y : Amb n) - (T x : Amb n)‖ ≤ D * (8 * τ) := hh
        _ ≤ (L : ℝ) * (τ / 4) := by nlinarith only [mul_le_mul_of_nonneg_right hLD hτ.le]
    change ‖(q x : Amb n) - (q y : Amb n)‖ < τ / 2
    have h1 := dist_triangle (q x : Amb n) (T x : Amb n) (q y : Amb n)
    have h2 := dist_triangle (T x : Amb n) (T y : Amb n) (q y : Amb n)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h1 h2
    rw [norm_sub_rev (T x : Amb n) (T y : Amb n),
      norm_sub_rev (T y : Amb n) (q y : Amb n)] at h2
    linarith [hqT x, hqT y]
  · have hnear (x : g.X) : ‖(q x : Amb n) - (V (g.index x) : Amb n)‖ ≤
        (16 * D + 1) * τ := by
      have hnorm := LocScore.normalize_near_spin (g.predict φ K V x) (V (g.index x))
        (hP x 0).1 (by linarith [hPnorm x])
      have hTV : ‖(T x : Amb n) - (V (g.index x) : Amb n)‖ ≤ 2 * (D * (8 * τ)) := by
        rw [hT x, Grid.T, hat]
        exact hnorm
      have h := dist_triangle (q x : Amb n) (T x : Amb n) (V (g.index x) : Amb n)
      simp only [dist_eq_norm] at h
      linarith [hqT x]
    have hp' := hp g hg (hLg ▸ hLM)
    intro Y
    have hm := block_mean_near g φ q V ((16 * D + 1) * τ)
      hp'.2.2.1 (fun Y x => (hp'.2.2.2.1 Y x).1) hnear Y
    have hl := norm_sub_norm_le (V Y : Amb n) (g.mean φ q Y)
    rw [norm_sub_rev] at hl
    rw [show ‖(V Y : Amb n)‖ = 1 by simp] at hl
    linarith

end
end SigmaModel
