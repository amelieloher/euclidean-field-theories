module

public import SigmaModel.Proofs.Moves.PenaltyJets.BondJets
import SigmaModel.Proofs.Moves.PenaltyJets.Bonds
import SigmaModel.Proofs.Moves.InitialSelecting
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Penalty jets at the terminal history (P2:L2459–2463)

The bond-jet argument in `Moves/PenaltyJets/Regularity.lean` applies through any fixed order.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPenaltyRegularity

namespace SigmaModel.TerminalHistoryInput

section

variable {R n : ℕ} [NeZero R]

private theorem abs_sum_bondJet_le (d : Tests) (q : Config (Site R R) n) {m : ℕ}
    (I : Fin m → Site R R) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) (i : Fin m) {M : ℝ}
    (hM₀ : 0 ≤ M)
    (hM : ∀ u w : Sph n, ‖iteratedFDeriv ℝ m (bondTerm d n) ((u : Amb n), (w : Amb n))‖ ≤ M) :
    |∑ e : Bond R, bondJet d q e I v| ≤ 4 * M := by
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun e : Bond R => e.1 = I i ∨ e.tip = I i) Finset.univ)
    fun e _ he => by
      rw [Finset.mem_filter, not_and, not_or] at he
      obtain ⟨h₁, h₂⟩ := he (Finset.mem_univ _)
      exact bondJet_eq_zero d q e I v i (Ne.symm h₁) (Ne.symm h₂)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ M fun e _ =>
    abs_bondJet_le d q e I v hv (hM _ _)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_bonds_at_le (I i)) hM₀

omit [NeZero R] in
/-- A nonzero bond jet forces the differentiated sites to lie within distance one. -/
private theorem diameter_le_one (e : Bond R) {m : ℕ} (I : Fin m → Site R R)
    (h : ∀ i, I i = e.1 ∨ I i = e.tip) : diameter I ≤ 1 := by
  exact (CompactQuartic.diameter_pair I e.1 e.tip h).trans (Bg.PathGeometry.dist_step_le e)

private theorem abs_jet_le (d : Tests) (hδ : 0 < d.δ) (hζ : 0 ≤ d.ζ)
    (q : Config (Site R R) n) {m : ℕ} (hm : 1 ≤ m) (I : Fin m → Site R R) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u w : Sph n, ‖iteratedFDeriv ℝ m (bondTerm d n) ((u : Amb n), (w : Amb n))‖ ≤ M) :
    |jet (d.V : Config (Site R R) n → ℝ) q I v| ≤ d.ζ * (4 * M) := by
  rw [jet_V d hδ, abs_mul, abs_of_nonneg hζ]
  exact mul_le_mul_of_nonneg_left
    (abs_sum_bondJet_le d q I v hv ⟨0, hm⟩ hM₀ hM) hζ

private theorem jet_eq_zero (d : Tests) (hδ : 0 < d.δ)
    (q : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n)
    (h : 1 < diameter I) : jet (d.V : Config (Site R R) n → ℝ) q I v = 0 := by
  rw [jet_V d hδ, Finset.sum_eq_zero, mul_zero]
  intro e _
  by_cases he : ∀ i, I i = e.1 ∨ I i = e.tip
  · exact absurd (diameter_le_one e I he) (not_le.mpr h)
  · obtain ⟨i, hi⟩ := not_forall.mp he
    rw [not_or] at hi
    exact bondJet_eq_zero d q e I v i hi.1 hi.2

/-- A jet only reads the configuration within distance one of any of its sites. -/
private theorem jet_congr (d : Tests) (hδ : 0 < d.δ)
    (q q' : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n)
    (j : Fin m) (h : ∀ x, siteDist x (I j) ≤ 1 → q x = q' x) :
    jet (d.V : Config (Site R R) n → ℝ) q I v = jet (d.V : Config (Site R R) n → ℝ) q' I v := by
  rw [jet_V d hδ, jet_V d hδ]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have self (x : Site R R) : siteDist x x ≤ 1 := by simp [siteDist]
  by_cases he : e.1 = I j ∨ e.tip = I j
  · refine bondJet_congr d e I v (h _ ?_) (h _ ?_) <;> rcases he with he | he <;> rw [← he]
    · exact self _
    · exact Bg.PathGeometry.dist_step_le e
    · exact siteDist_tip_le e
    · exact self _
  · rw [not_or] at he
    rw [bondJet_eq_zero d q e I v j (Ne.symm he.1) (Ne.symm he.2),
      bondJet_eq_zero d q' e I v j (Ne.symm he.1) (Ne.symm he.2)]

end

/-- Exponential diameter and agreement bounds of any fixed order for the local penalty. -/
theorem penaltyJetEstimates (n k : ℕ) (d : Tests) (hδ : 0 < d.δ) (hζ : 0 ≤ d.ζ)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℕ) [NeZero R],
      (∀ (q : Config (Site R R) n) m, 1 ≤ m → m ≤ k →
        ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
        |jet d.V q I v| ≤ D * Real.exp (-a * diameter I)) ∧
      (∀ (q q' : Config (Site R R) n) m, m ≤ k →
        ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ j, ‖v j‖ ≤ 1) →
        ∀ j s, (∀ x, siteDist x (I j) ≤ s → q x = q' x) →
        |jet d.V q I v - jet d.V q' I v| ≤ D * Real.exp (-a * s)) := by
  let S : Set (Amb n × Amb n) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  let D : Set (Amb n × Amb n) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hD : IsOpen D :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hsub : S ⊆ D := fun p hp =>
    ⟨ne_zero_of_mem_unit_sphere ⟨p.1, hp.1⟩, ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩⟩
  have hpen := Compact.smooth_norm_comp (E := Amb n)
    (Compact.penalty_smooth d d.δ) (r := Real.sqrt d.δ) (Real.sqrt_pos.2 hδ)
    (fun u _ hu => Compact.penalty_zero d hδ (by
      nlinarith [Real.sq_sqrt hδ.le]))
  have hterm : ContDiffOn ℝ (↑(⊤ : ENat)) (bondTerm d n) D := by
    intro p hp
    rw [show bondTerm d n = (fun z : Amb n × Amb n =>
      d.B d.δ ‖hat z.1 - hat z.2‖) from funext (bondTerm_apply d n)]
    have h₁ := (CompactMinimumComparison.hat_smooth hp.1).comp p contDiffAt_fst
    have h₂ := (CompactMinimumComparison.hat_smooth hp.2).comp p contDiffAt_snd
    simpa only [Function.comp_def] using (hpen.contDiffAt.comp p (h₁.sub h₂)).contDiffWithinAt
  obtain ⟨M, hM₀, hM⟩ := PenaltyJets.exists_iteratedFDeriv_bound hD hterm hS hsub k
  let A := d.ζ * (4 * M)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let D := 2 * A * Real.exp a
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hAD : 2 * A ≤ D := le_mul_of_one_le_right (by positivity) (Real.one_le_exp ha)
  have hb (u w : Sph n) := hM ((u : Amb n), (w : Amb n)) (show _ ∈ S from ⟨u.2, w.2⟩)
  refine ⟨D, hD, fun R _ => ⟨?_, ?_⟩⟩
  · intro q m hm hk I v hv
    by_cases h : diameter I ≤ 1
    · have hcast : (diameter I : ℝ) ≤ 1 := by exact_mod_cast h
      have he : 1 ≤ Real.exp a * Real.exp (-a * diameter I) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc
        _ ≤ A := abs_jet_le d hδ hζ q hm I v hv hM₀ fun u w => hb u w m hk
        _ ≤ 2 * A := by linarith
        _ ≤ 2 * A * (Real.exp a * Real.exp (-a * diameter I)) :=
          le_mul_of_one_le_right (by positivity) he
        _ = D * Real.exp (-a * diameter I) := by rw [← mul_assoc]
    · rw [jet_eq_zero d hδ q I v (lt_of_not_ge h), abs_zero]
      exact mul_nonneg hD (Real.exp_nonneg _)
  · intro q q' m hk I v hv j s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs₁
    · have h (r : Config (Site R R) n) : |jet d.V r I v| ≤ A :=
        abs_jet_le d hδ hζ r (Nat.zero_lt_of_lt j.isLt) I v hv hM₀ fun u w => hb u w m hk
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact (abs_sub _ _).trans ((add_le_add (h q) (h q')).trans (by linarith))
    · rw [jet_congr d hδ q q' I v j fun x hx => hs x (hx.trans hs₁), sub_self, abs_zero]
      exact mul_nonneg hD (Real.exp_nonneg _)

end SigmaModel.TerminalHistoryInput
