module

public import SigmaModel.Proofs.Stiff.LocalMinimum.WeightedTaylor
public import SigmaModel.Defs.Pred.Matrix

/-!
# Incoming remainder for ConditionalLocalMinimum, P2:L3110–3122
The bounds required for localized Taylor integration follow from the supplied step jets.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact CompactQuartic

noncomputable section

private theorem quadratic_jet_finite
    {R n : ℕ} [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Config (Site R R) n) (m : ℕ), m ≤ 4 →
      ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
      |jet (spinQuadratic K) q I v| ≤ C := by
  obtain ⟨B, hB, h⟩ := pairJet_uniform n
  refine ⟨∑ x, ∑ y, |K x y / 2| * B, by positivity, ?_⟩
  intro q m hm I v hv
  rw [quadratic_jet_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (h (q x) (q y) m hm _ (fun i => pairProjection_single_norm x y (I i) (v i) (hv i)))
    (abs_nonneg _)

private theorem step_energy_regular_finite {R n : ℕ} [NeZero R] {τ r b M M' p : ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r)
    (h : Pred.StepRegular τ r b (fun _ => M) M' p U K) :
    ∃ B : ℝ, IsRegularEnergy τ B 0 U := by
  obtain ⟨C, _, hC⟩ := quadratic_jet_finite (n := n) K
  have hj (q : Config (Site R R) n) (hq : q ∈ chart τ) (m : ℕ)
      (hm : 1 ≤ m) (hm' : m ≤ 4) (I : Fin m → Site R R) (v : Fin m → Amb n)
      (hv : ∀ i, ‖v i‖ ≤ 1) : |jet U q I v| ≤ M + C := by
    have hs := h.2.2.2 m hm (hm'.trans (by decide)) I v hv q hq
    have he : jet U q I v = jet (remainder K U) q I v + jet (spinQuadratic K) q I v := by
      unfold jet
      rw [remainder_extension,
        iteratedFDeriv_sub_apply ((smooth_at_config h.1 hq).of_le (by simp))
          ((smooth_at_config (quadratic_smooth K) hq).of_le (by simp))]
      simp
    rw [he]
    have hs' := hs.1.trans (mul_le_of_le_one_right hM
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (Nat.cast_nonneg _))))
    exact (abs_add_le _ _).trans (add_le_add hs' (hC q m hm' I v hv))
  refine ⟨2 * (M + C), h.1, h.2.1, ?_, ?_⟩
  · intro q hq m hm hm' I v hv
    have hq' := hj q hq m hm hm' I v hv
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    linarith [abs_nonneg (jet U q I v)]
  · intro q hq q' hq' m hm hm' I v hv _ _ _
    have hh := abs_sub_le (jet U q I v) 0 (jet U q' I v)
    simp only [sub_zero, zero_sub, abs_neg, neg_zero, zero_mul, Real.exp_zero, mul_one] at *
    linarith [hj q hq m hm (hm'.trans (by decide)) I v hv,
      hj q' hq' m hm (hm'.trans (by decide)) I v hv]

theorem step_remainder_regular {R n : ℕ} [NeZero R] {τ r b M M' p : ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hτ : 0 < τ) (hr : 0 < r) (hM : 0 < M)
    (hstep : Pred.StepRegular τ r b (fun _ => M) M' p U K) :
    IsRegularEnergy τ (max M M') r (remainder K U) ∧
      (∀ e : Sph n, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        iteratedFDeriv ℝ m (normalizedExtension (remainder K U)) (aligned e) = 0) := by
  obtain ⟨_, hU⟩ := step_energy_regular_finite hM.le hr.le hstep
  have hreg : IsRegularEnergy τ (max M M') r (remainder K U) := by
    refine ⟨remainder_smooth hU K, remainder_invariant hU K, ?_, ?_⟩
    · intro q hq m hm hm' I v hv
      exact ((hstep.2.2.2 m hm (hm'.trans (by decide)) I v hv q hq).1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · intro q hq q' hq' m hm hm' I v hv i l he
      have hh := (hstep.2.2.2 m hm (hm'.trans (by decide)) I v hv q hq).2 q' hq' i l he
      rw [ite_eq_left (hm'.trans_lt (by decide))] at hh
      rw [mul_comm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  exact ⟨hreg, remainder_aligned_flat hU hstep.2.2.1 hτ⟩

theorem step_remainder_force {n : ℕ} (hn : 3 ≤ n) {r M M' : ℝ}
    (hr : 0 < r) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (τ b p : ℝ)
      (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      0 < τ → Pred.StepRegular τ r b (fun _ => M) M' p U K →
      ∀ q ∈ chart τ, ∀ (o : Site R R) (v : Amb n), ‖v‖ ≤ 1 →
        |jet (remainder K U) q ![o] ![v]| ≤ C *
          (∑ x, Real.exp (-(r / 8) * siteDist o x) * ‖(q x : Amb n) - q o‖) ^ 3 := by
  obtain ⟨C, hC, h⟩ := weighted_quartic_force hn (show 0 < max M M' by positivity) hr
  refine ⟨C, hC, ?_⟩
  intro R _ τ b p U K hτ hstep
  obtain ⟨hreg, hflat⟩ := step_remainder_regular hτ hr hM hstep
  exact h R τ (remainder K U) hreg hflat

theorem uniform_remainder_jets {n : ℕ} (hn : 3 ≤ n) {r M M' : ℝ}
    (hr : 0 < r) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (τ b p : ℝ)
      (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      0 < τ → τ ≤ 1 → Pred.StepRegular τ r b (fun _ => M) M' p U K →
      ∀ q ∈ chart τ,
      (∀ x (v : Amb n), ‖v‖ ≤ 1 →
        |jet (remainder K U) q ![x] ![v]| ≤ C*τ^3) ∧
      (∀ x y (v w : Amb n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |jet (remainder K U) q ![x,y] ![v,w]| ≤ C*τ^2*Real.exp (-(r/8)*siteDist x y)) := by
  obtain ⟨C, hC, h⟩ := quartic_global n hn (show 0 < max M M' by positivity) hr
  refine ⟨C, hC, ?_⟩
  intro R _ τ b p U K hτ hτ' hstep q hq
  obtain ⟨hreg, hflat⟩ := step_remainder_regular hτ hr hM hstep
  have hb := h R τ (remainder K U) hreg hflat q hq τ hτ.le hτ' (fun e => (hq e).le)
  constructor
  · intro x v hv
    refine (hb 1 le_rfl (by decide) ![x] ![v] (fun i => by fin_cases i; exact hv)).trans ?_
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))
  · intro x y v w hv hw
    refine (hb 2 (by decide) (by decide) ![x,y] ![v,w] (fun i => by
      fin_cases i <;> assumption)).trans ?_
    have hd : siteDist x y ≤ diameter (![x,y] : Fin 2 → Site R R) := by
      simpa using dist_le_diameter (![x,y] : Fin 2 → Site R R) 0 1
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast hd) (by linarith))) (by positivity)

end

end SigmaModel.ConditionalLocalMinimum

