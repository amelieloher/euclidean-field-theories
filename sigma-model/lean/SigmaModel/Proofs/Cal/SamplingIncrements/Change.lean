module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Defs.Compact.Tests
import SigmaModel.Proofs.Moves.ReflectedIsolate.Proof
import SigmaModel.Proofs.Moves.ReflectedMagnitude.Magnitude
import SigmaModel.Proofs.Compact.Increment.Geometry
import SigmaModel.Proofs.Stiff.TerminalInput.Increment
import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics

/-!
# A local change of the level energy and of the penalty, for CalSamplingIncrements

P2:L4606, "l.cpt.changes bounds `|Δ_A U|`": a change in one square of fields in the chart of
radius τ/8, which need not be joined by a path in the chart, is bounded by the reflected energy
(P2:L1186–1222), with no smallness of τ. The penalty changes on the bonds at the changed sites.
-/

public section

namespace SigmaModel.CalSamplingIncrements

open Compact

/-- A change inside a square of radius ρ changes a regular energy with local increments by a
bounded amount, on every torus of side at least `200 (ρ + s₀ + 3)`. -/
theorem energy_change (n : ℕ) (hn : 3 ≤ n) {C a rate : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hrate : 0 < rate) (ρ s₀ : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℕ) [NeZero R], 200 * (ρ + s₀ + 3) ≤ R →
    ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ U : Config (Site R R) n → ℝ,
      IsRegularEnergy τ C a U → IncrementMatch true τ C rate s₀ U U →
    ∀ (x : Site R R) (q q' : Config (Site R R) n),
      q ∈ chart (τ / 8) → q' ∈ chart (τ / 8) → (∀ y ∉ ball x ρ, q y = q' y) →
      |U q' - U q| ≤ M := by
  obtain ⟨Di, hDi, hiso⟩ := CompactReflectedIsolate.proof n hn C rate hC hrate
  obtain ⟨Dm, hDm, hmag⟩ := CompactReflectedMagnitude.proof n hn C a hC ha
  set m := 2 * (ρ + (s₀ + 3)) with hm
  refine ⟨2 * (Dm * (m : ℝ) ^ 3) + Di * ((2 * ρ + 1) ^ 2 : ℕ), by positivity, ?_⟩
  intro R _ hR τ hτ hτ1 U hU hinc x q q' hq hq' hagree
  have hm2 : 2 ≤ m := by omega
  have hmR : 100 * m ≤ R := by omega
  have hchart (v : Config (Site R R) n) (hv : v ∈ chart (τ / 8)) : v ∈ chart τ :=
    fun e => (hv e).trans (by linarith)
  set o : Site R R := x - (((ρ + (s₀ + 3) : ℕ) : ZMod R), ((ρ + (s₀ + 3) : ℕ) : ZMod R)) with ho
  have hcore : ball x ρ ⊆ squareCore o m (s₀ + 3) := by
    rw [show squareCore o m (s₀ + 3) = ball x ρ from centered_squareCore x ρ (s₀ + 3)]
  have hI := hiso R m s₀ s₀ hm2 hmR le_rfl τ hτ U hinc o (ball x ρ) q q' hcore
    (hchart _ hq) (hchart _ hq') hagree 1 zero_le_one le_rfl
  have h₁ := (hmag R m hm2 hmR τ hτ hτ1 U hU o q hq).1
  have h₂ := (hmag R m hm2 hmR τ hτ hτ1 U hU o q' hq').1
  have hcard : ((ball x ρ).card : ℝ) ≤ ((2 * ρ + 1) ^ 2 : ℕ) := by
    exact_mod_cast ball_card_le_square x ρ
  have htail : Real.exp (-rate * s₀) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have hI' : |reflectedEnergy U q' o m 1 - reflectedEnergy U q o m 1 - (U q' - U q)| ≤
      Di * ((2 * ρ + 1) ^ 2 : ℕ) := by
    refine hI.trans ?_
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hcard hDi.le) htail
      (Real.exp_nonneg _) (by positivity)
    rwa [mul_one] at h
  rw [abs_le] at h₁ h₂ hI' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hI'.1, hI'.2]

/-- The penalty of the bond tests changes by a bounded amount per changed site. Chords of unit
spins are at most two. -/
theorem penalty_change (t : Tests) (hζ : 0 ≤ t.ζ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R n : ℕ) [NeZero R] (A : Finset (Site R R))
      (q q' : Config (Site R R) n), (∀ x ∉ A, q x = q' x) →
      |t.V q' - t.V q| ≤ M * A.card := by
  have hcont : Continuous fun u => t.B t.δ u :=
    (Compact.penalty_smooth t t.δ).continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 2) hcont.continuousOn
  refine ⟨t.ζ * (8 * |M|), by positivity, fun R n _ A q q' h => ?_⟩
  have hf (v : Config (Site R R) n) (e : Bond R) : |t.B t.δ (chord v e)| ≤ |M| := by
    rw [← Real.norm_eq_abs]
    refine (hM _ ⟨norm_nonneg _, ?_⟩).trans (le_abs_self _)
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_eq_of_mem_sphere]
    norm_num
  simp only [Tests.V, ← mul_sub, abs_mul, abs_of_nonneg hζ]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (TerminalHistoryInput.abs_bondSum_increment_le (abs_nonneg M) h
      fun e => ⟨hf q e, hf q' e⟩) hζ

end SigmaModel.CalSamplingIncrements
