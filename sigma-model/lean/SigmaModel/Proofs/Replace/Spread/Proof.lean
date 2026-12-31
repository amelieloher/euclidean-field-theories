module

public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Proofs.Replace.Spread.EnergyBounds
public import SigmaModel.Proofs.Replace.Spread.Iteration

/-! CompactReplacementSpread, P2:L1370–1379, from the normalized
replacement recursion of P2:L1368. -/

public section

namespace SigmaModel

open Compact Replace

private theorem choose_exponent {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k : ℕ, 2 ≤ k ∧ 2/(k:ℝ) < ρ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (2/ρ))
  have hk2 : (2:ℝ) ≤ k := (le_max_left _ _).trans hk.le
  have hkpos : 0 < (k:ℝ) := by linarith
  refine ⟨k, by exact_mod_cast hk2, (div_lt_iff₀ hkpos).2 ?_⟩
  have h := (div_lt_iff₀ hρ).1 ((le_max_right _ _).trans_lt hk)
  simpa [mul_comm] using h

private theorem choose_ratio {B ρ s : ℝ} (hB : 0 < B) (hs : s < ρ) :
    ∃ m : ℕ, 16 ≤ m ∧ B*(m:ℝ)^s ≤ (m:ℝ)^ρ/2 := by
  have hgap : 0 < ρ-s := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max 16 ((2*B)^(1/(ρ-s))))
  have hm16 : (16:ℝ) ≤ m := (le_max_left _ _).trans hm.le
  have hmpos : 0 < (m:ℝ) := by linarith
  have hp : 2*B ≤ (m:ℝ)^(ρ-s) := calc
    _ = ((2*B)^(1/(ρ-s)))^(ρ-s) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hm.le) hgap.le
  rw [Real.rpow_sub hmpos] at hp
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hmpos s)).1 hp
  refine ⟨m, by exact_mod_cast hm16, (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2 ?_⟩
  nlinarith only [h]

/-- Spread of energy from the central bond under stationarity. -/
theorem CompactReplacementSpread.proof_of (hrec : CompactReplaceRecursion.Stmt) :
    CompactReplacementSpread.Stmt := by
  intro c C rate hc hC hrate α hα hα1
  let ρ := α/8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1/8 := by dsimp [ρ]; linarith
  obtain ⟨k, hk, hkρ⟩ := choose_exponent hρ
  obtain ⟨B, η, hB, hη, hrec⟩ := hrec c C rate hc hC hrate k hk
  obtain ⟨m, hm, hmcoef⟩ := choose_ratio hB hkρ
  have hm16 : (16:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨l₀, ε, us, hl₀, hε, hus, hus1, hspread⟩ :=
    spread_from_recursion (m := (m:ℝ)) (b := B*(m:ℝ)^2) (by linarith) hρ hρ1 hη
  refine ⟨k, m, l₀, ε, hk, hm, hl₀, hε, ?_⟩
  intro CL cr agr hCL hcr hagr
  obtain ⟨τ₀, ur, hτ₀, hur, hur1, hrec⟩ := hrec CL cr agr hCL hcr hagr
  refine ⟨τ₀, min ur us, hτ₀, lt_min hur hus, (min_le_left _ _).trans hur1, ?_⟩
  intro R inst P hquad hreg hlocal hτ hu hstat
  have hv := hlocal.1
  have hζ : 0 < P.d.ζ := hv.2.2.1
  have hδ : 0 < P.d.δ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hv
    exact hδ
  have hupos : 0 < P.u := hδ.trans_le hlocal.2.2.1
  have hlam : 0 ≤ lambda P.d := by unfold lambda; positivity
  have hmono : Monotone P.F := F_mono hlam _ _
  have hcentral : P.u^2 ≤ P.F l₀ :=
    central_bond_lower P hlocal (by exact_mod_cast (show 1 ≤ l₀ by omega))
  have hiter := hspread P.u P.F hupos (hu.trans (min_le_right _ _)) hmono hcentral
  rw [show 8*ρ = α by dsimp [ρ]; ring] at hiter
  apply hiter
  intro r hr64 hrupper hmr
  have hr := hrec ε hε R P hquad hreg hlocal hτ (hu.trans (min_le_left _ _))
    hstat r m hr64 hrupper hm16 hmr
  have hnonneg : 0 ≤ P.F r := F_nonneg hlam _ _ _
  have hn : 0 ≤ P.F r / (r*P.u)^2 := by positivity
  exact hr.trans (add_le_add_left (mul_le_mul_of_nonneg_right hmcoef hn) _)

end SigmaModel
