module

public import SigmaModel.Proofs.Moves.SpinTrace.Calculus
public import SigmaModel.Proofs.Moves.SpinTrace.Cutoff
public import SigmaModel.Proofs.Moves.PairTrace.Pair

/-! CompactInitialTrace, P2:L1586–1590. The selected bond supplies the negative
quartic contribution, and the logarithmic cutoff has arbitrarily small cost. -/

public section

namespace SigmaModel
open Compact MoveSpinTrace

private theorem initial_energy_eq {R n : ℕ} [NeZero R] :
    (torusEnergy 1 : Config (Site R R) n → ℝ) =
      fun q => ∑ e : Bond R, pairEnergy e.1 e.tip q := by
  funext q
  unfold torusEnergy energyOn
  simp only [bondsMeeting_univ]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  unfold bondEnergy
  rw [show (1 : ℝ) / 2 * ‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 =
      ‖(q x : Amb n) - (q (x + step R R i) : Amb n)‖ ^ 2 / 2 by ring,
    pairEnergy_chord]
  rfl

private theorem initial_bond_bound {N s a b : ℝ} (hN : 3 ≤ N)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (N - 1) * (1 - s) * (a - b)^2 - 2 * a * b * s * (N - 3 + s) ≤
      (N - 1) * (a - b)^2 := by
  have h₁ := mul_nonneg (mul_nonneg (show 0 ≤ N - 1 by linarith) hs) (sq_nonneg (a - b))
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg ha hb) hs)
    (show 0 ≤ N - 3 + s by linarith)
  linarith

private theorem initial_selected_bound {N s δ : ℝ} (hN : 3 ≤ N) (hδ : 0 < δ)
    (hs : δ^2 / 2 ≤ s) :
    -2 * s * (N - 3 + s) ≤ -(δ^4 / 2) := by
  have h₁ : 0 ≤ s := by linarith [sq_nonneg δ]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ δ^2 / 2 by positivity) hs 2
  have h₃ := mul_nonneg h₁ (show 0 ≤ N - 3 by linarith)
  nlinarith

private theorem initial_trace_bound {R n : ℕ} [NeZero R] (hn : 3 ≤ n)
    (δ : ℝ) (hδ : 0 < δ) (η : Site R R → ℝ)
    (q : Config (Site R R) n) (e₀ : Bond R) (hc : δ ≤ chord q e₀)
    (hη : ∀ x, 0 ≤ η x) (h₁ : η e₀.1 = 1) (h₂ : η e₀.tip = 1) :
    flowTrace η (torusEnergy 1) q ≤ (n - 1 : ℝ) * dirichlet η - δ^4 / 2 := by
  classical
  rw [initial_energy_eq, trace_sum Finset.univ _ η q
    (fun e _ z => pair_smooth η q z e.1 e.tip)]
  unfold dirichlet
  rw [Finset.mul_sum]
  have hsum : (∑ e : Bond R, ((n - 1 : ℝ) * (η e.tip - η e.1)^2 -
      if e = e₀ then δ^4 / 2 else 0)) =
        (∑ e : Bond R, (n - 1 : ℝ) * (η e.tip - η e.1)^2) - δ^4 / 2 := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [← hsum]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨ht, _⟩ := pair_trace CompactPairTrace.proof hn η q e.1 e.tip
  rw [ht]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases he : e = e₀
  · subst e
    simp only [ite_true, h₁, h₂, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_sub, mul_one]
    rw [← neg_mul, ← neg_mul]
    apply initial_selected_bound hn' hδ
    have hh := pow_le_pow_left₀ hδ.le hc 2
    unfold chord at hh
    rw [← pairEnergy_chord q e₀.1 e₀.tip]
    linarith
  · rw [ite_eq_right he, sub_zero,
      show (η e.tip - η e.1)^2 = (η e.1 - η e.tip)^2 by ring]
    exact initial_bond_bound hn' (pairEnergy_bounds q e.1 e.tip).1 (hη _) (hη _)

theorem CompactInitialTrace.proof : CompactInitialTrace.Stmt := by
  intro n hn δ hδ _
  have hδ4 : 0 < δ^4 := by positivity
  let L := 256 * (n : ℝ) / δ^4
  have hL : 0 < L := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (max 2 (Real.exp L))
  have hk2 : 2 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk : (2 : ℝ) ≤ k)
  have hlog : L ≤ Real.log k := by
    rw [← Real.log_exp L]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hk)
  have hl : 0 < Real.log k := hL.trans_le hlog
  refine ⟨k, δ^4 / 4, hk2, by positivity, ?_⟩
  intro R _ hR e q hc
  dsimp only
  let η := logMoveCutoff e.1 k
  obtain ⟨hη, hη1, hη0⟩ := log_cutoff_bounds e.1 k hk2
  have hx : siteMaxDist e.1 e.1 = 0 := by simp [siteMaxDist]
  have hy : siteMaxDist e.tip e.1 ≤ 1 := by
    have h := (JoinCutoff.radius_step e.1 e.1 e.2).1
    simpa [JoinCutoff.radius_eq_maxDist, Bond.tip, hx] using h
  have h₁ := hη1 e.1 (by omega)
  have h₂ := hη1 e.tip hy
  refine ⟨hη, h₁, h₂, hη0, ?_⟩
  have hfit : JoinFits R k := Or.inr (by omega)
  have hcut := log_dirichlet_le e.1 hk2 hfit
  have htrace := initial_trace_bound hn δ hδ η q e hc (fun x => (hη x).1) h₁ h₂
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hmul : (n - 1 : ℝ) * dirichlet η ≤ δ^4 / 4 := by
    calc
      (n - 1 : ℝ) * dirichlet η ≤ (n - 1 : ℝ) * (64 / Real.log k) :=
        mul_le_mul_of_nonneg_left hcut (by linarith)
      _ ≤ (n : ℝ) * (64 / Real.log k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ δ^4 / 4 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hl).mpr
        have hh := (div_le_iff₀ hδ4).mp hlog
        linarith
  linarith

end SigmaModel
