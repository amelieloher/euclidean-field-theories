module

public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Compact.Truncation.Truncation
public import SigmaModel.Proofs.Compact.Profiles.Truncation
public import SigmaModel.Proofs.Compact.Profiles.Penalty
public import SigmaModel.Proofs.Compact.FactorGuards.TerminalMargins

/-!
# `ClockLocalTests`: the facts on the tests alone, P2:L980–988, L1465–1469, L1895–1914

The order of choice is that of `ForLocalTests`. `T ≤ τ^p/9` gives `8T < τ^p`. The truncation
radius and the chord come from `CompactTruncationChoice`, whose bound is monotone in both. The
mesh is large so that `a₃/mesh < τ/8` and the hypothesis of `CompactTerminalMargins` holds. The
scale `δ` of the penalty is small against the square of the chord, so that
`CompactPenaltyProfile` bounds the reserved penalties below by a positive number.
-/

public section

open Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel

/-- The truncation bound decreases when the radius grows and the chord shrinks. -/
private theorem ClockLocalTests.truncation_mono {C rate u u₁ : ℝ} {rc r₁ : ℕ} (hC : 0 ≤ C)
    (hrate : 0 < rate) (hu : 0 ≤ u) (huu : u ≤ u₁) (hr : r₁ ≤ rc) :
    C * (∑' j : ℕ, if rc < j then (j + 1 : ℕ) * Real.exp (-rate * j) else 0) +
        C * rate⁻¹ ^ 2 * (2 * u) ^ p ≤
      C * (∑' j : ℕ, if r₁ < j then (j + 1 : ℕ) * Real.exp (-rate * j) else 0) +
        C * rate⁻¹ ^ 2 * (2 * u₁) ^ p := by
  have hs : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * Real.exp (-rate * j)) := by
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 hrate
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hrate
    convert h1.add h0 using 1
    funext j
    push_cast
    ring
  have hnn (j : ℕ) : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.exp (-rate * j) := by positivity
  have hsum (k : ℕ) : Summable (fun j : ℕ =>
      if k < j then ((j + 1 : ℕ) : ℝ) * Real.exp (-rate * j) else 0) := by
    refine hs.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    · split_ifs
      exacts [hnn j, le_rfl]
    · split_ifs
      exacts [le_rfl, hnn j]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC) (mul_le_mul_of_nonneg_left ?_ ?_)
  · refine Summable.tsum_le_tsum (fun j => ?_) (hsum rc) (hsum r₁)
    by_cases h : rc < j
    · rw [ite_eq_left h, ite_eq_left (hr.trans_lt h)]
    · rw [ite_eq_right h]
      split_ifs
      exacts [hnn j, le_rfl]
  · exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [p])
  · exact mul_nonneg hC (sq_nonneg _)

/-- A large mesh puts the terminal chords in any chart and below the terminal margin. -/
private theorem ClockLocalTests.exists_mesh (a C rate τ T : ℝ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ m₁ : ℕ, ∀ mesh ≥ m₁, 2 ≤ mesh ∧ a / (mesh : ℝ) < τ / 8 ∧
      C * rate⁻¹ ^ 2 * (a / (mesh : ℝ)) ^ p < T / 2 := by
  have h0 : Tendsto (fun m : ℕ => a / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat a
  have h1 : Tendsto (fun m : ℕ => C * rate⁻¹ ^ 2 * (a / (m : ℝ)) ^ p) atTop (𝓝 0) := by
    have hp : p ≠ 0 := by norm_num [p]
    have := (h0.rpow_const (p := p) (Or.inr (by norm_num [p]))).const_mul (C * rate⁻¹ ^ 2)
    simpa only [Real.zero_rpow hp, mul_zero] using this
  exact eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((h0.eventually_lt_const (by positivity : (0 : ℝ) < τ / 8)).and
      (h1.eventually_lt_const (by positivity : (0 : ℝ) < T / 2))))

theorem ClockLocalTests.proof : ClockLocalTests.Stmt := by
  intro d hd φ _ pen cut a₂ ha₂ c B aPred cK csp η _ _ _ _ _ _
  obtain ⟨Ctr, hCtr, htr⟩ := CompactTruncation.proof
  obtain ⟨Cm, _, hterm⟩ := CompactTerminalMargins.proof
  obtain ⟨cl, _, A, _, hcl, _, hA, _, _, _, _, hpen⟩ := CompactPenaltyProfile.proof pen
  refine ⟨1, one_pos, fun ε _ _ => ⟨1000001, by norm_num, fun L _ _ _ M M' p₀ Cc ac _ _ _ _ _ =>
    ⟨1, 1, one_pos, one_pos, fun hh k _ _ _ =>
      ⟨1, 1 / 2, one_pos, le_rfl, by norm_num, by norm_num, fun ζ τ _ _ hτ _ =>
        ⟨1, one_pos, fun ν _ _ => ?_⟩⟩⟩⟩⟩
  refine ⟨τ ^ p / 9, div_pos (Real.rpow_pos_of_pos hτ _) (by norm_num), fun T hT hTτ =>
    ⟨1 / 2, by norm_num, by norm_num, fun ω hω hω2 => ⟨1, one_pos, fun σ _ _ => ?_⟩⟩⟩
  obtain ⟨r₁, u₁, hu₁, hsmall⟩ :=
    CompactTruncationChoice.proof Ctr T ω hCtr hT hω (by linarith)
  refine ⟨r₁, u₁, hu₁, fun rc u hrc hu huu a₃ ha₃ => ?_⟩
  obtain ⟨m₁, hm⟩ := ClockLocalTests.exists_mesh a₃ Cm ω τ T hτ hT
  refine ⟨m₁, fun mesh hmesh _ _ => ⟨(u / A) ^ 2, pow_pos (div_pos hu hA) _, fun δ hδ hδu r
    _ hvalid rpen _ ra₂ ra₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rτ _ rT rω _ rrc ru rmesh rδ _ _ =>
    ?_⟩⟩
  obtain ⟨hm2, hmτ, hmT⟩ := hm mesh hmesh
  refine ⟨hvalid, ?_, ?_, by omega, ?_⟩
  · intro R _ hR
    refine ⟨hvalid, by rw [rT, rτ]; linarith [Real.rpow_pos_of_pos hτ p], fun q x => ?_⟩
    have hq := htr r.t hvalid (d + 1) R (by omega) hR q x
    rw [rω, rrc, ru] at hq
    rw [rω, rT]
    exact ⟨hq.1, hq.2.trans_lt
      ((ClockLocalTests.truncation_mono hCtr.le hω hu.le huu hrc).trans_lt hsmall)⟩
  · intro v hv
    rw [ru] at hv
    have hsq : Real.sqrt δ ≤ u / A := (Real.sqrt_le_left (div_pos hu hA).le).mpr hδu
    have hAv : A * Real.sqrt δ ≤ v := by
      rw [le_div_iff₀' hA] at hsq
      exact hsq.trans hv
    have hv0 : 0 < v := hu.trans_le hv
    have hlow := (((hpen δ hδ).2.1 v hv0.le).2.2.2) hAv
    rw [Tests.B, rpen, rδ]
    exact lt_of_lt_of_le (mul_pos (mul_pos hcl (Real.rpow_pos_of_pos hδ _))
      (Real.rpow_pos_of_pos hv0 _)) hlow
  · intro R _ hR q hq
    rw [ra₃, rmesh] at hq
    refine ⟨fun e => ?_, ?_⟩
    · rw [rτ]
      exact (hq e).trans_lt hmτ
    · have hE := hterm r.t hvalid r.a₂ r.a₃ (by rw [ra₂]; exact ha₂)
        (by rw [ra₂, ra₃]; exact ha₃) (by rw [rω, ra₃, rmesh, rT]; exact hmT)
        R (d + 1) hR (by omega) q
      exact (hE.1 (by rwa [ra₃, rmesh])).1

end SigmaModel
