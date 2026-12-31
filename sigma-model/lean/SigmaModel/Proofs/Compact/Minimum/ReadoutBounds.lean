module

public import SigmaModel.Proofs.Compact.Minimum.Composition
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Weighted site readout calculus, P2:L1053.

The bounds retain decay from a readout site to every differentiation label.
Local compositions and exponentially weighted linear averages preserve them.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

noncomputable section

open LiftFlatScore

@[expose] def partitionBudget : ℝ := 1 + ∑ k : Fin 5, (Fintype.card (OrderedFinpartition k.val) : ℝ)

theorem partitionBudget_ge_one : 1 ≤ partitionBudget := by
  unfold partitionBudget
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem partitionBudget_le (k : ℕ) (hk : k ≤ 4) :
    (Fintype.card (OrderedFinpartition k) : ℝ) ≤ partitionBudget := by
  unfold partitionBudget
  have h := Finset.single_le_sum (f := fun k : Fin 5 =>
    (Fintype.card (OrderedFinpartition k.val) : ℝ)) (fun _ _ => by positivity)
    (Finset.mem_univ (⟨k, by omega⟩ : Fin 5))
  linarith

theorem anchored_comp_four {α J E F G : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (x : α) (lab : J → α) (d : J → G) (p : G) (f : E → F) (g : G → E)
    {a B C : ℝ} (ha : 0 ≤ a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hf : JetAt 4 f (g p) C) (hg : ContDiffAt ℝ 4 g p)
    (hinner : ∀ k : ℕ, 0 < k → k ≤ 4 → ∀ I : Fin k → J,
      ∀ j, ‖iteratedFDeriv ℝ k g p (d ∘ I)‖ ≤ B * Real.exp (-a * dist x (lab (I j)))) :
    ∀ k : ℕ, 0 < k → k ≤ 4 → ∀ I : Fin k → J,
      ∀ j, ‖iteratedFDeriv ℝ k (f ∘ g) p (d ∘ I)‖ ≤
        partitionBudget * C * B ^ 4 * Real.exp (-a * dist x (lab (I j))) := by
  intro k hk hk4 I j
  have hle : (k : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hk4
  apply (anchored_composition_decay hk x (lab ∘ I) p f g (d ∘ I)
    (hf.smooth.of_le hle) (hg.of_le hle) ha hB hC
    (fun l _ hl => hf.norm_le l (hl.trans hk4))
    (fun l hl hlk K i => hinner l hl (hlk.trans hk4) (I ∘ K) i) j).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (partitionBudget_le k hk4) hC)
      (pow_le_pow_right₀ hB hk4) (by positivity)
      (mul_nonneg (by linarith [partitionBudget_ge_one]) hC)) (Real.exp_nonneg _)

theorem pair_deriv_norm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {p : E} {m : ℕ} (v : Fin m → E)
    (hf : ContDiffAt ℝ m f p) (hg : ContDiffAt ℝ m g p) :
    ‖iteratedFDeriv ℝ m (fun p => (f p, g p)) p v‖ =
      max ‖iteratedFDeriv ℝ m f p v‖ ‖iteratedFDeriv ℝ m g p v‖ := by
  have h := hf.prodMk hg
  have h₁ := congrArg (fun l => l v)
    ((ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left h le_rfl)
  have h₂ := congrArg (fun l => l v)
    ((ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left h le_rfl)
  change iteratedFDeriv ℝ m f p v = (iteratedFDeriv ℝ m (fun p => (f p, g p)) p v).1 at h₁
  change iteratedFDeriv ℝ m g p v = (iteratedFDeriv ℝ m (fun p => (f p, g p)) p v).2 at h₂
  rw [Prod.norm_def, ← h₁, ← h₂]

theorem weighted_sum_deriv {X α E F : Type*} [Fintype X] [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : α) (loc : X → α) (w : X → ℝ) (f : X → E → F)
    (p : E) (m : ℕ) (d : Fin m → E) {a B C N : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : ∀ i, ContDiffAt ℝ m (f i) p)
    (hw : ∀ i, |w i| ≤ C * Real.exp (-a * dist x (loc i)))
    (hf : ∀ i, ‖iteratedFDeriv ℝ m (f i) p d‖ ≤ B * Real.exp (-a * dist (loc i) y))
    (hN : ∑ i, Real.exp (-(a / 2) * dist x (loc i)) ≤ N) :
    ‖iteratedFDeriv ℝ m (fun z => ∑ i, w i • f i z) p d‖ ≤
      C * B * N * Real.exp (-(a / 2) * dist x y) := by
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hs i).const_smul _)]
  simp only [sum_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, C * B * Real.exp (-(a / 2) * dist x y) *
        Real.exp (-(a / 2) * dist x (loc i)) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖iteratedFDeriv ℝ m (w i • f i) p d‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hs i), smul_apply,
        norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (C * Real.exp (-a * dist x (loc i))) *
            (B * Real.exp (-a * dist (loc i) y)) :=
          mul_le_mul (hw i) (hf i) (norm_nonneg _) (by positivity)
        _ = C * B * Real.exp (-a * (dist x (loc i) + dist (loc i) y)) := by
          rw [mul_add, neg_mul, Real.exp_add]
          ring
        _ ≤ _ := by
          rw [mul_assoc (C * B), ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
          have ht := mul_le_mul_of_nonneg_left (dist_triangle x (loc i) y)
            (by positivity : 0 ≤ a / 2)
          nlinarith [mul_nonneg ha (dist_nonneg (x := loc i) (y := y))]
    _ = C * B * Real.exp (-(a / 2) * dist x y) * ∑ i, Real.exp (-(a / 2) * dist x (loc i)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [mul_assoc (C * B) N, mul_comm N, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hN (by positivity)

theorem local_sum_deriv {X α E F : Type*} [Fintype X] [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : α) (loc : X → α) (f : X → E → F) (p : E) (m : ℕ) (d : Fin m → E)
    {a B N : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hs : ∀ i, ContDiffAt ℝ m (f i) p)
    (hx : ∀ i, ‖iteratedFDeriv ℝ m (f i) p d‖ ≤ B * Real.exp (-a * dist (loc i) x))
    (hy : ∀ i, ‖iteratedFDeriv ℝ m (f i) p d‖ ≤ B * Real.exp (-a * dist (loc i) y))
    (hN : ∑ i, Real.exp (-(a / 4) * dist (loc i) x) ≤ N) :
    ‖iteratedFDeriv ℝ m (fun z => ∑ i, f i z) p d‖ ≤
      B * N * Real.exp (-(a / 4) * dist x y) := by
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => hs i)]
  simp only [sum_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, B * Real.exp (-(a / 4) * dist x y) *
        Real.exp (-(a / 4) * dist (loc i) x) := by
      apply Finset.sum_le_sum
      intro i _
      have havg := average_exponential_bound (k := 2) (t := ‖iteratedFDeriv ℝ m (f i) p d‖)
        (by decide) ha hB ![dist (loc i) x, dist (loc i) y] (fun j => by
          fin_cases j
          · exact hx i
          · exact hy i)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.cast_ofNat] at havg
      apply havg.trans
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
      have ht := dist_triangle x (loc i) y
      rw [dist_comm x (loc i)] at ht
      nlinarith [mul_le_mul_of_nonneg_left ht ha,
        mul_nonneg ha (dist_nonneg (x := loc i) (y := y))]
    _ = B * Real.exp (-(a / 4) * dist x y) * ∑ i, Real.exp (-(a / 4) * dist (loc i) x) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      calc
        _ ≤ B * Real.exp (-(a / 4) * dist x y) * N :=
          mul_le_mul_of_nonneg_left hN (by positivity)
        _ = _ := by ring

end

end SigmaModel.CompactMinimumTools

