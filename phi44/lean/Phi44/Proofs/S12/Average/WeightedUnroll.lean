module

public import Phi44.Proofs.S12.Average.RowPropagation
public import Phi44.Proofs.S12.Average.WeightedEstimate

/-!
# Norms in the weighted expansion

At paper lines 4284–4288, each term of the finite expansion is bounded
by the full product estimate between its injection and output levels.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem propagate_succ_map {E : ℕ → Type*} [∀ n, AddCommMonoid (E n)]
    (T : ∀ n, E n →+ E (n + 1)) (i n : ℕ) (h : i ≤ n) :
    propagate E T i (n + 1) (by omega) = (T n).comp (propagate E T i n h) :=
  Nat.leRecOn_succ h _

private theorem unroll_of_bounded {E : ℕ → Type*} [∀ n, AddCommMonoid (E n)]
    (T : ∀ n, E n →+ E (n + 1)) (X : (n : ℕ) → E n) (R : (n : ℕ) → E (n + 1))
    (j : ℕ) (hX : ∀ n < j, X (n + 1) = T n (X n) + R n) (n : ℕ) (hn : n ≤ j) :
    X n = propagate E T 0 n (Nat.zero_le n) (X 0) +
      ∑ k : Fin n, propagate E T (k + 1) n k.isLt (R k) := by
  induction n with
  | zero =>
    have hself : propagate E T 0 0 (Nat.zero_le 0) = AddMonoidHom.id _ := Nat.leRecOn_self _
    simp [hself]
  | succ n ih =>
    rw [hX n hn, Fin.sum_univ_castSucc, ih (by omega), map_add, map_sum,
      propagate_succ_map T 0 n (Nat.zero_le n)]
    have he (k : Fin n) : propagate E T (k.castSucc + 1) (n + 1) k.castSucc.isLt (R k.castSucc) =
        T n (propagate E T (k + 1) n k.isLt (R k)) := by
      exact DFunLike.congr_fun (propagate_succ_map T (k + 1) n k.isLt) (R k)
    simp only [AddMonoidHom.comp_apply, he, Fin.val_last]
    have hself : propagate E T (n + 1) (n + 1) le_rfl = AddMonoidHom.id _ :=
      Nat.leRecOn_self _
    rw [hself, AddMonoidHom.id_apply, add_assoc]

/-- Row norm on the pointwise representatives of the additive domain. -/
@[expose] public noncomputable def instantaneousRowNorm (Ch : ObservationChain) (e : ℕ)
    (F : rowSpace Ch e) : ℝ := cubicFieldNorm (Ch.extLaw e) F.1

private theorem row_norm_add (Ch : ObservationChain) (e : ℕ) (F G : rowSpace Ch e) :
    instantaneousRowNorm Ch e (F + G) ≤ instantaneousRowNorm Ch e F + instantaneousRowNorm Ch e G :=
  cubic_fieldNorm_add F.2 G.2

private theorem row_norm_sum {I : Type} (Ch : ObservationChain) (e : ℕ)
    (s : Finset I) (F : I → rowSpace Ch e) :
    instantaneousRowNorm Ch e (∑ k ∈ s, F k) ≤ ∑ k ∈ s, instantaneousRowNorm Ch e (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [instantaneousRowNorm, cubicFieldNorm, sqNormField]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (row_norm_add Ch e _ _).trans (add_le_add_right ih _)

/-- The weighted expansion preserves the normalized bound when the
unweighted products and the commutator have their scale-dependent bounds. -/
public theorem weighted_rows_le (Ch : ObservationChain)
    (T : ∀ n, rowSpace Ch n →+ rowSpace Ch (n + 1))
    (X : (n : ℕ) → rowSpace Ch n) (R : (n : ℕ) → rowSpace Ch (n + 1))
    (j : ℕ) (hX : ∀ n < j, X (n + 1) = T n (X n) + R n)
    {A B D q δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hq : 0 < q) (hq₁ : q < 1) (hδ : 0 < δ)
    (h0 : instantaneousRowNorm Ch 0 (X 0) ≤ A * (δ * q ^ (4 * j)))
    (hR : ∀ k < j, instantaneousRowNorm Ch (k + 1) (R k) ≤
      B * (q ^ (3 * (j - k)) * instantaneousRowNorm Ch k (X k) + q ^ (7 * (j - k)) * δ))
    (hT : ∀ i n (hin : i ≤ n) (_hn : n ≤ j) (F : rowSpace Ch i),
      instantaneousRowNorm Ch n (propagate (fun n => rowSpace Ch n) T i n hin F) ≤
        D * instantaneousRowNorm Ch i F / q ^ (4 * (n - i))) :
    ∀ n ≤ j, instantaneousRowNorm Ch n (X n) ≤
      ((1 + D * A) * Real.exp ((D * B) * (1 - q ^ 3)⁻¹)) * (δ * q ^ (4 * (j - n))) := by
  let W n := instantaneousRowNorm Ch n (X n)
  let E k := D * instantaneousRowNorm Ch (k + 1) (R k)
  apply weighted_estimate W E (D * A) (D * B) q δ (mul_nonneg hD hA) (mul_nonneg hD hB) hq hq₁ hδ j
    (fun n _ => Real.sqrt_nonneg _)
  · intro k hk
    simpa only [E, W, mul_assoc] using mul_le_mul_of_nonneg_left (hR k hk) hD
  · intro n hn
    have hh := unroll_of_bounded T X R j hX n hn
    have hfirst :
        instantaneousRowNorm Ch n
          (propagate (fun k => rowSpace Ch k) T 0 n (Nat.zero_le n) (X 0)) ≤
            D * A * (δ * q ^ (4 * (j - n))) := by
      have hh := hT 0 n (Nat.zero_le n) hn (X 0)
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h0 hD) (pow_nonneg hq.le (4 * n))
      simp only [Nat.sub_zero] at hh
      refine hh.trans (h.trans_eq ?_)
      rw [show 4 * j = 4 * n + 4 * (j - n) by omega, pow_add]
      field_simp [(pow_pos hq (4 * n)).ne']
    change instantaneousRowNorm Ch n (X n) ≤ _
    rw [hh]
    refine (row_norm_add Ch _ _ _).trans ?_
    apply add_le_add hfirst
    rw [← Fin.sum_univ_eq_sum_range]
    refine (row_norm_sum Ch _ _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact hT (k + 1) n k.isLt hn (R k)

end Phi44.Proofs.Average
