module

public import SigmaModel.Proofs.Step.Long.Chart
public import SigmaModel.Proofs.Step.Long.Cutoff
public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Proofs.Exp.LogTuples.Jets
public import SigmaModel.Statements.Step.Contract

/-! A finite masked term along a smooth sample path (L1818–L1823, L1875–L1878).
The graph cutoff makes the integrand zero on a neighborhood of any failed test. -/

public section

namespace SigmaModel.MovedLongAux

open Filter LiftFlatScore
open scoped Matrix Topology

/-- A weighted spin path preserves the old jet budget up to the polynomial chart cost.
The scalar mask is allowed to kill the germ outside the domain of the old term. -/
theorem masked_term_budget : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G D : Type} [RCLike 𝕜] [AddCommGroup G]
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n r : ℕ}
      (T : Periods G) (u : ℝ) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (N : ℝ) (q : D → Config G n) (a : D)
      (mask : D → ℝ) (B M : ℝ),
      0 < u → r ≤ 8 → 1 ≤ B → 0 ≤ M → T.IsTermAt r u x Q E f N →
      LiftFlatScore.JetAt r mask a M →
      (¬ (∀ e ∈ E, ‖T.diff (q a) e‖ < 4 * u) → mask =ᶠ[𝓝 a] fun _ => 0) →
      (∀ i ∈ T.sites E, ContDiffAt ℝ r (fun z => (q z i : Amb n)) a) →
      (∀ i ∈ T.sites E, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun z => (q z i : Amb n)) a‖ ≤
          B * min 1 (u * (1 + (T.graphDist i x : ℝ)) ^ 8)) →
      LiftFlatScore.JetAt r (fun z => (mask z : 𝕜) * f (q z)) a (C * M * B ^ 8 * N) := by
  obtain ⟨C, hC, hc⟩ := path_budget_le8
  refine ⟨256 * C, by linarith, ?_⟩
  intro 𝕜 G D _ _ _ _ n r T u x Q E f N q a mask B M hu hr hB hM hf hm hz hs hd
  have htest : ∀ e ∈ E, ‖T.diff (fun _ => q a x) e‖ < 4 * u := by
    intro e _
    simp [Periods.diff, hu]
  have hN := (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu _ htest)
  by_cases hgood : ∀ e ∈ E, ‖T.diff (q a) e‖ < 4 * u
  · let w (y : G) := min 1 (u * (1 + (T.graphDist y x : ℝ)) ^ 8)
    have hw (i : G) : 0 < w i ∧ w i ≤ 1 := by
      dsimp [w]
      exact ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
    have hrot (j : ℕ) (hj : j ≤ r) (A : Fin j → G → Skew n)
        (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          w y * ‖v‖) :
        ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z (q a))) 0
          (fun i => Pi.single i 1)‖ ≤ N :=
      ExpLogTuples.mixed_le hf.bound.2 hu _ hgood j hj A
        (fun i y v => (hA i y v).trans (mul_le_mul_of_nonneg_right
          (min_le_right _ _) (norm_nonneg _)))
    have hpath := hc (T.sites E) w q a f N B hr hN hB hw hf.isLocal
      (hf.bound.1 _ hgood) hrot hs hd
    have hmul := hm.smul_fun hpath
    have hs : (fun z => (mask z : 𝕜) * f (q z)) = fun z => mask z • f (q z) := by
      funext z
      exact (RCLike.real_smul_eq_coe_mul _ _).symm
    rw [hs]
    refine hmul.mono ?_
    have hpow : (2 : ℝ) ^ r ≤ 256 := (pow_le_pow_right₀ (by norm_num) hr).trans_eq (by norm_num)
    calc
      _ ≤ 256 * M * (C * B ^ 8 * N) := by gcongr
      _ = _ := by ring
  · have hzero : (fun z => (mask z : 𝕜) * f (q z)) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [hz hgood] with z h
      simp [h]
    apply (LiftFlatScore.JetAt.const r (0 : 𝕜) a).congr hzero |>.mono
    simp only [norm_zero]
    positivity

end SigmaModel.MovedLongAux

