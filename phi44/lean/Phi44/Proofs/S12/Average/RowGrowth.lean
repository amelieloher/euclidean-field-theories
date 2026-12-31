module

public import Phi44.Proofs.S12.Average.WeightedUnroll
public import Phi44.Proofs.S12.Average.UnweightedTransfer
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Unweighted growth of full link products

The product from the spin level grows by at most the ordinary ratio
of scales. Extending that ratio by one power of (b) at the spin level
also bounds it, and permits the same recurrence at every extended level.
Paper line 4288.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Average

private theorem extended_ratio_le {Ch : ObservationChain} (i n : ℕ) (hin : i ≤ n) :
    (Ch.extEll i / Ch.extEll n)⁻¹ ≤ (Ch.b : ℝ) ^ (n - i) := by
  have hb₀ : (0 : ℝ) < Ch.b := Nat.cast_pos.mpr Ch.b_pos
  have hb₁ : (1 : ℝ) ≤ Ch.b := by exact_mod_cast (show 1 ≤ Ch.b from Ch.b_pos)
  rw [inv_div]
  cases i with
  | zero =>
    cases n with
    | zero => simp [ObservationChain.extEll]
    | succ k =>
      simp only [ObservationChain.extEll, div_one, Nat.sub_zero]
      exact pow_le_pow_right₀ hb₁ (Nat.le_succ k)
  | succ i =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hin
    rw [show i + 1 + k = (i + k) + 1 by omega]
    change (Ch.b : ℝ) ^ (i + k) / (Ch.b : ℝ) ^ i ≤ (Ch.b : ℝ) ^ (i + k + 1 - (i + 1))
    rw [pow_add, mul_comm, mul_div_cancel_right₀ _ (pow_pos hb₀ i).ne', show i + k + 1 - (i + 1) = k by omega]

private theorem extended_ratio_nonneg (Ch : ObservationChain) (i n : ℕ) :
    0 ≤ (Ch.extEll i / Ch.extEll n)⁻¹ := by
  apply inv_nonneg.mpr (div_nonneg ?_ ?_)
  all_goals first | (cases i <;> simp only [ObservationChain.extEll] <;> positivity) |
    (cases n <;> simp only [ObservationChain.extEll] <;> positivity)

/-- Applied to a single row, the first inequality of (T2) bounds the
product of the additive maps between any two extended levels. -/
public theorem tuned_row_growth (hT : TransferOfGradients.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C ≥ (1 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (P : ∀ e, rowSpace Ch e →+ rowSpace Ch (e + 1)),
      (∀ e (he : e ≤ M) F s y, (P e F).1 s y =
        Ch.linkStepExt J e he (fun z (_ : Unit) u => F.1 z u) s () y) →
      ∀ i n (hin : i ≤ n) (_hn : n ≤ M + 1) (F : rowSpace Ch i),
        instantaneousRowNorm Ch n (propagate (fun e => rowSpace Ch e) P i n hin F) ≤
          C * (D.b : ℝ) ^ (n - i) * instantaneousRowNorm Ch i F := by
  refine MobilityAux.tunedEventually_mono ?_ (unweighted_array_transfer hT hCons)
  intro D ⟨B, hB, hT⟩
  let C := 1 + Real.sqrt B
  have hC : 1 ≤ C := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hT] with g hT
  intro hg T M hM Ch J hJ P hP i n hin hn F
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hin
  cases d with
  | zero =>
    have hself : propagate (fun n => rowSpace Ch n) P i i le_rfl = AddMonoidHom.id _ :=
      Nat.leRecOn_self _
    change instantaneousRowNorm Ch i (propagate (fun e => rowSpace Ch e) P i i le_rfl F) ≤ _
    rw [hself, AddMonoidHom.id_apply, Nat.add_zero, Nat.sub_self, pow_zero, mul_one]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hC
  | succ d =>
    let G := propagate (fun e => rowSpace Ch e) P i (i + (d + 1)) (by omega) F
    have hu := hT hg T M hM J hJ i d hn Unit (fun z (_ : Unit) u => F.1 z u) (fun _ u => F.2 u)
    simp only [Fintype.sum_unique] at hu
    have he := row_propagate_eq Ch J P hP i (d + 1)
      (show i + (d + 1) ≤ Ch.M + 1 from hn) F
    have hsq :
        sqNormField (Ch.extLaw (i + (d + 1))) G.1 ≤
          ENNReal.ofReal ((Real.sqrt B * (Ch.extEll i / Ch.extEll (i + (d + 1)))⁻¹) ^ 2) *
            sqNormField (Ch.extLaw i) F.1 := by
      rw [mul_pow, Real.sq_sqrt hB.le]
      simpa only [sqNormField, G, he] using hu
    have hr := extended_ratio_nonneg Ch i (i + (d + 1))
    have hh := field_norm_le_of_sq_le F.2 (mul_nonneg (Real.sqrt_nonneg _) hr) hsq
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (extended_ratio_le i _ hin) hr
      (zero_le_one.trans hC)

end Phi44.Proofs.Average
