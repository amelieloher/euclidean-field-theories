module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Point.Susceptibility.Scales

/-!
# DelRefinementEstimates: spatial sides
The schedule supplies arbitrarily large sides at every level, P2:L4419–4422.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Filter

private theorem side_bound {s : Schedule} (hv : s.Valid) {a : ℝ} (ha : 0 < a)
    (hR : a * rBeta s.n s.β ≤ s.R) {i : ℕ} (hi : i ≤ s.J) :
    a * rBeta s.n s.H < (s.sideAt false i : ℝ)+1 := by
  have hL := hv.2.1
  have hL₁ : (1 : ℝ) < s.L := by exact_mod_cast (show 1 < s.L by omega)
  have hl := Real.log_pos hL₁
  have hfloor := (le_div_iff₀ hl).mp
    (Nat.floor_le (div_nonneg hv.2.2.2.2.2.2.2.1 hl.le))
  change (s.J : ℝ) * Real.log s.L ≤ _ at hfloor
  have hpow : (s.L : ℝ)^i ≤ Real.exp (logLength s.n s.β - logLength s.n s.H - s.D₀) := by
    calc
      _ ≤ (s.L : ℝ)^s.J := pow_le_pow_right₀ hL₁.le hi
      _ ≤ _ := by
        rw [← Real.exp_log (show (0 : ℝ) < s.L by linarith), ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr hfloor
  have htotal : a * rBeta s.n s.H * (s.L : ℝ)^i ≤ s.R := calc
    _ ≤ a * rBeta s.n s.H * Real.exp (logLength s.n s.β - logLength s.n s.H - s.D₀) :=
      mul_le_mul_of_nonneg_left hpow (by unfold rBeta; positivity)
    _ ≤ a * rBeta s.n s.β := by
      simp only [rBeta, mul_assoc, ← Real.exp_add]
      gcongr
      linarith [hv.2.2.2.2.2.2.1]
    _ ≤ _ := hR
  have hdiv : s.R < (s.sideAt false i + 1) * s.L ^ i :=
    (Nat.div_lt_iff_lt_mul (pow_pos (show 0 < s.L by omega) i)).1 (Nat.lt_succ_self _)
  have hdiv' : (s.R : ℝ) < ((s.sideAt false i : ℝ)+1) * (s.L : ℝ)^i := by
    exact_mod_cast hdiv
  exact lt_of_mul_lt_mul_right (htotal.trans_lt hdiv') (by positivity)

/-- A common lower bound on the sides can be obtained by increasing the stopping strength. -/
theorem eventually_large_sides (n : ℕ) (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (s : Schedule), s.n = n → s.Valid → H₀ ≤ s.H →
      a * rBeta n s.β ≤ s.R → ∀ i ≤ s.J, B < (s.sideAt false i : ℝ) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (Real.tendsto_exp_atTop.eventually_ge_atTop ((B+1)/a))
  refine ⟨max 1 (((n : ℝ)-2)*T), le_max_left .., fun s hs hv hH hR i hi => ?_⟩
  have hH₁ := (le_max_left 1 _).trans hH
  have hT' : T ≤ s.H / ((n : ℝ)-2) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith [(le_max_right 1 _).trans hH])
  have hExp := hT _ hT'
  have hbig : B+1 ≤ a * rBeta n s.H := calc
    _ ≤ a * Real.exp (s.H / ((n : ℝ)-2)) := by
      linarith [(div_le_iff₀ ha).mp hExp]
    _ ≤ _ := by
      unfold rBeta
      gcongr
      exact PointSusceptibilityTools.logLength_lower hn hH₁
  rw [← hs] at hR hbig
  linarith [hbig.trans_lt (side_bound hv ha hR hi)]

/-- Convert the power of the mesh to a geometric sequence in the depth. -/
theorem spacing_rpow {L : ℕ} (hL : 0 < L) (j : ℕ) (p : ℝ) :
    ((L : ℝ)^(-(j : ℤ)))^p = ((L : ℝ)^(-p))^j := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← Real.rpow_intCast, ← Real.rpow_mul hL'.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hL'.le]
  push_cast
  congr 1
  ring

/-- A logarithmically large buffer makes its exponential arbitrarily small. -/
theorem exists_small_exponential {rate δ : ℝ} (hr : 0 < rate) (hδ : 0 < δ) :
    ∃ m : ℕ, Real.exp (-rate*m) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_ge (-Real.log δ/rate)
  refine ⟨m, ?_⟩
  rw [← Real.exp_log hδ, Real.exp_le_exp]
  have h := (div_le_iff₀ hr).mp hm
  linarith

end SigmaModel.DelRefinementEstimates
