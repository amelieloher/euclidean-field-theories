module

public import Phi44Eps.Statements.S9.LinearEquation
import Phi44Eps.Proofs.S9.LinearLoss.Bound
import Phi44Eps.Proofs.S9.LinearLoss.Laws

/-!
# Theorem 9.10, situation (b)

Paper `paper/phi44eps.tex`, lines 3243–3321. The loss contracts orders
three and four. The fixed step and the boundedness on compact intervals
allow the remaining orders to be absorbed as in Step 5.
-/

public section

open Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearLoss

private theorem exists_small_rate {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 1 / 2 ≤ ρ ^ c := by
  set c := min (1 / 4 : ℝ) (1 / (2 * (1 + |Real.log ρ|)))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  have hlog : Real.log ρ ≤ 0 := Real.log_nonpos hρ.le hρ1
  have h1 : c * (2 * (1 + |Real.log ρ|)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rw [abs_of_nonpos hlog] at h1
  have h2 : -(1 / 2 : ℝ) ≤ Real.log ρ * c := by nlinarith
  rw [Real.rpow_def_of_pos hρ]
  exact (by have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ))).trans (Real.exp_le_exp.2 h2)

variable {ε : ℝ} {g : ℝ≥0∞} {lam R₀ : ℝ} {R₁ : ℝ≥0∞} {κ : ℝ → ℝ} {T S : ℝ → SourceJet}

private theorem goodJet_of_solution (H : IsLossSolution ε g lam R₀ R₁ κ T S) (hR₀ : 1 ≤ R₀)
    {R : ℝ} (hR : R₀ ≤ R) (hR1 : ENNReal.ofReal R < R₁) : IsGoodJet ε R (T R) ∧ IsGoodJet ε R (S R) := by
  have hp := H.jet R hR hR1
  have hloc := H.isLocal R hR hR1
  have hb (l : ℕ) (hl : 1 ≤ l) := H.bounded l hl R hR1
  refine ⟨⟨hR₀.trans hR, hp.1, hloc.1, fun l hl => ?_⟩, ⟨hR₀.trans hR, hp.2, hloc.2, fun l hl => ?_⟩⟩
  · obtain ⟨M, hM⟩ := hb l hl
    exact (hM R ⟨hR, le_rfl⟩).1.trans_lt ENNReal.ofReal_lt_top
  · obtain ⟨M, hM⟩ := hb l hl
    exact (hM R ⟨hR, le_rfl⟩).2.trans_lt ENNReal.ofReal_lt_top

private theorem solution_compact_bound (H : IsLossSolution ε g lam R₀ R₁ κ T S) {R : ℝ}
    (hR1 : ENNReal.ofReal R < R₁) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ r ∈ Set.Icc R₀ R, ∀ l, 1 ≤ l → l ≤ 4 → norms ε T l r ≤ M := by
  choose! M hM using fun l (hl : 1 ≤ l) => H.bounded l hl R hR1
  refine ⟨ENNReal.ofReal (∑ l ∈ Icc 1 4, |M l|), ENNReal.ofReal_ne_top, ?_⟩
  intro r hr l hl hl4
  exact ((hM l hl r hr).1).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
    (single_le_sum (f := fun l => |M l|) (fun _ _ => abs_nonneg _) (mem_Icc.2 ⟨hl, hl4⟩))))

private theorem solution_loss_bound (H : IsLossSolution ε g lam R₀ R₁ κ T S) (hR₀ : 0 < R₀)
    {a b : ℝ} (ha : R₀ ≤ a) (hab : a ≤ b) (hb : ENNReal.ofReal b < R₁) :
    lossFactor κ a b ≤ (a / b) ^ (alphaExp ε - 1 / 50) := by
  have hm (r : ℝ) (hr : r ∈ Set.Icc a b) : R₀ ≤ r ∧ ENNReal.ofReal r < R₁ :=
    ⟨ha.trans hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hb⟩
  refine lossFactor_le_power (hR₀.trans_le ha) hab (H.continuous_loss.mono hm) ?_
  intro r hr
  have h := H.loss r (hm r hr).1 (hm r hr).2
  linarith [(abs_le.1 h).1]

end Phi44Eps.Proofs.LinearLoss

namespace Phi44Eps.Proofs

open LinearLoss

/-- Theorem 9.10(b), with the required hypothesis. -/
theorem linearEquationLoss_of (_h : Phi44Eps.LinearEquation.partTwoLaws.Stmt) : Phi44Eps.LinearEquation.partLoss.Stmt := by
  filter_upwards [exists_hasLossTransfer, exists_laws] with Cw ⟨cp, hcp, B, D, HP⟩ ⟨cc, hcc, K, hK, HL⟩
  obtain ⟨C₀, hC₀, HF⟩ := exists_forcing_bound hK
  obtain ⟨C₁, hC₁, ρ, hρ, hρ1, HO⟩ := exists_orders hcp B D hC₀
  obtain ⟨c, hc, hc4, hρc⟩ := exists_small_rate hρ hρ1
  obtain ⟨C₂, hC₂, gw₀, hgw₀, HA⟩ := exists_combine 4 hC₁
  refine ⟨c, hc, C₂, ?_⟩
  refine ((HP.and HL).and (forStaticConstants_bounds Cw one_pos (G := fun _ => gw₀) (fun _ _ => hgw₀) fun _ _ => 1)).mono ?_
  rintro S - ⟨⟨⟨ε₁, hε₁, HP⟩, hstar, ε₂, hε₂, HL⟩, -, hgw, -⟩
  refine ⟨min (min ε₁ ε₂) (1 / 10), by positivity, ?_⟩
  intro ε hε0 hε g lam R₀ R₁ H κ T U HS
  have hε1 : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε10 : ε ≤ 1 / 10 := (hε.trans_le (min_le_right _ _)).le
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, by linarith⟩
  have hR₀ := hstar.trans H.start
  have hR₀p := one_pos.trans_le hR₀
  have hLaw := HL ε hε0 hε2 g lam R₀ R₁ H
  have hGood (r : ℝ) (hr : R₀ ≤ r) (hr1 : ENNReal.ofReal r < R₁) := goodJet_of_solution HS hR₀ hr hr1
  obtain ⟨hgap, hstep⟩ := HO hε0 hε10 hR₀p (fun r hr hr1 => (hGood r hr hr1).1)
    (HP ε hε0 hε1 g lam R₀ R₁ H κ T U HS hR₀)
    (fun a b ha hab hb => solution_loss_bound HS hR₀p ha hab hb)
    (fun l hl hl4 r hr hr1 => HF (hLaw r hr hr1) hε5 hl hl4 (hGood r hr hr1).1 (hGood r hr hr1).2)
  have hgap' (l : ℕ) (hl : 2 < l) (hl4 : l ≤ 4) (R : ℝ) (hR : R₀ ≤ R) (hR1 : ENNReal.ofReal R < R₁) :
      norms ε T l R ≤ ENNReal.ofReal (C₁ * (R₀ / R) ^ c) * norms ε T l R₀ + ENNReal.ofReal C₁ *
        ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) * bracket (runningCoupling ε g lam) (norms ε T) (norms ε U) l r := by
    have hRp := hR₀p.trans_le hR
    refine (hgap l hl hl4 R hR hR1).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (div_pos hR₀p hRp) ((div_le_one hRp).2 hR) hc4) (by linarith))) _
    · refine mul_le_mul_right (iSup₂_mono fun r hr => ?_) _
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge (div_pos (hR₀p.trans_le hr.1) hRp) ((div_le_one hRp).2 hr.2) hc4)) _
  exact HA (l₀ := 2) (by norm_num) hR₀p hc.le hρ hρ1 hρc hgw.2
    (fun r hr hr1 => ⟨(hLaw r hr hr1).coupling_nonneg, (H.weak r ⟨H.start.trans hr, hr1⟩).coupling⟩)
    (fun R _ hR1 => solution_compact_bound HS hR1) hgap' hstep

end Phi44Eps.Proofs
