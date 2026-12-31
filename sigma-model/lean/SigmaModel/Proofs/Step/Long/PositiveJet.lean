module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Obs.Jets.InverseJet

/-! Keep a factor of the input derivative scale in positive-order jets (L1875–L1878). -/

public section

namespace SigmaModel.MovedLongAux

open LiftFlatScore

variable {D V W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Each positive derivative of a composition contains a positive derivative of the inner map. -/
theorem positive_comp (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {D V W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      {f : D → V} {g : V → W} {a : D} {A B : ℝ},
      0 ≤ A → ContDiffAt ℝ r f a →
      (∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j f a‖ ≤ A) →
      LiftFlatScore.JetAt r g (f a) B →
      ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j (g ∘ f) a‖ ≤ C * B * A * (max 1 A) ^ r := by
  classical
  let C : ℝ := 1 + ∑ k ∈ Finset.range (r + 1), (Fintype.card (OrderedFinpartition k) : ℝ)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro D V W _ _ _ _ _ _ f g a A B hA hf hb hg j hj hj₀
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  rw [iteratedFDeriv_comp hg.smooth hf hj', FormalMultilinearSeries.taylorComp]
  have hc (p : OrderedFinpartition j) : 0 < p.length := by
    by_contra! hp
    have hzero : p.length = 0 := Nat.eq_zero_of_le_zero hp
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hj₀
    let k := (OrderedFinpartition.equivSigma p).symm i
    have hk := k.1.isLt
    omega
  have hterm (p : OrderedFinpartition j) :
      ‖(ftaylorSeries ℝ g (f a)).compAlongOrderedFinpartition (ftaylorSeries ℝ f a) p‖ ≤
        B * A * (max 1 A) ^ r := by
    apply ObsJets.multilinear_norm_le (by have := hg.nonneg; positivity)
    intro v hv
    let u := fun i : Fin p.length =>
      iteratedFDeriv ℝ (p.partSize i) f a (fun k => v (p.emb i k))
    change ‖iteratedFDeriv ℝ p.length g (f a) u‖ ≤ _
    have hu (i : Fin p.length) : ‖u i‖ ≤ A :=
      ((iteratedFDeriv ℝ (p.partSize i) f a).unit_le_opNorm
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => hv (p.emb i k))).trans
        (hb _ ((p.partSize_le i).trans hj) (p.partSize_pos i))
    have hpow : A ^ p.length ≤ A * (max 1 A) ^ r := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hc p))
      have hl : p.length ≤ j := p.length_le
      rw [hk, pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ hA
      exact (pow_le_pow_left₀ hA (le_max_right 1 A) k).trans
        (pow_le_pow_right₀ (le_max_left 1 A) (by omega : k ≤ r))
    calc
      _ ≤ ‖iteratedFDeriv ℝ p.length g (f a)‖ * ∏ i, ‖u i‖ :=
        (iteratedFDeriv ℝ p.length g (f a)).le_opNorm _
      _ ≤ B * ∏ _ : Fin p.length, A :=
        mul_le_mul (hg.norm_le _ (p.length_le.trans hj))
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu i))
          (by positivity) hg.nonneg
      _ = B * A ^ p.length := by simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow hg.nonneg
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : OrderedFinpartition j, B * A * (max 1 A) ^ r :=
      Finset.sum_le_sum fun p _ => hterm p
    _ = (Fintype.card (OrderedFinpartition j) : ℝ) * (B * A * (max 1 A) ^ r) := by simp
    _ ≤ _ := by
      have hjC : (Fintype.card (OrderedFinpartition j) : ℝ) ≤ C := by
        dsimp [C]
        have hs := Finset.single_le_sum
          (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
          (s := Finset.range (r + 1)) (fun k _ => Nat.cast_nonneg _) (by simpa using hj)
        linarith
      calc
        _ ≤ C * (B * A * (max 1 A) ^ r) :=
          mul_le_mul_of_nonneg_right hjC (by have := hg.nonneg; positivity)
        _ = _ := by ring

end SigmaModel.MovedLongAux

