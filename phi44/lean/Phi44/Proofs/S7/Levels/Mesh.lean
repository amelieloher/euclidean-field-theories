module

public import Phi44.Defs.S7.Torus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Comparison on nested spatial grids

For the profile comparison of paper lines 781–785, each coarse mesh corner
has exactly `b^4` fine mesh points, reached by coordinate steps from the
corner. This gives a discrete comparison of the two quadratures.
-/

public section

namespace Phi44.Proofs

private def levelsMeshEquiv (b N : ℕ) [NeZero b] [NeZero N] :
    (TorusSite N × (Fin 4 → Fin b)) ≃ TorusSite (b * N) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans <|
    Equiv.piCongrRight fun _ =>
      (Equiv.prodCongr (ZMod.finEquiv N).symm (Equiv.refl (Fin b))).trans
        (finProdFinEquiv.trans ((finCongr (Nat.mul_comm N b)).trans (ZMod.finEquiv (b * N)).toEquiv))

/-- The bijection from coarse mesh corners and coordinate offsets onto the finer torus. -/
def levelsMeshIndex {b N P : ℕ} [NeZero b] [NeZero N] (hP : b * N = P) :
    (TorusSite N × (Fin 4 → Fin b)) ≃ TorusSite P :=
  (levelsMeshEquiv b N).trans (Equiv.cast (congrArg TorusSite hP))

private theorem levelsMeshEquiv_val {b N : ℕ} [NeZero b] [NeZero N]
    (y : TorusSite N) (r : Fin 4 → Fin b) (i : Fin 4) :
    (levelsMeshEquiv b N (y, r) i).val = (y i).val * b + (r i).val := by
  have h (n : ℕ) [NeZero n] (a : Fin n) : ((ZMod.finEquiv n) a).val = a.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  change ((ZMod.finEquiv (b * N))
    (finCongr (Nat.mul_comm N b) (finProdFinEquiv ((ZMod.finEquiv N).symm (y i), r i)))).val = _
  rw [h, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, ← h N ((ZMod.finEquiv N).symm (y i)),
    RingEquiv.apply_symm_apply]
  change (r i).val + b * (y i).val = _
  ac_rfl

theorem levelsMeshIndex_val {b N P : ℕ} [NeZero b] [NeZero N] (hP : b * N = P)
    (y : TorusSite N) (r : Fin 4 → Fin b) (i : Fin 4) :
    (levelsMeshIndex hP (y, r) i).val = (y i).val * b + (r i).val := by
  subst P
  exact levelsMeshEquiv_val y r i

theorem levelsMeshIndex_zero_val {b N P : ℕ} [NeZero b] [NeZero N] (hP : b * N = P)
    (y : TorusSite N) (i : Fin 4) :
    (levelsMeshIndex hP (y, 0) i).val = (y i).val * b := by
  rw [levelsMeshIndex_val]
  rfl

theorem levels_mesh_sum {b N P : ℕ} [NeZero b] [NeZero N] [NeZero P] (hP : b * N = P)
    (f : TorusSite N → ℝ) :
    ∑ x : TorusSite P, f ((levelsMeshIndex hP).symm x).1 = (b : ℝ) ^ 4 * ∑ y : TorusSite N, f y := by
  have h := (levelsMeshIndex hP).sum_comp (fun x => f ((levelsMeshIndex hP).symm x).1)
  rw [← h]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]

private theorem levels_mesh_offset {b N P : ℕ} [NeZero b] [NeZero N] [NeZero P] (hP : b * N = P)
    (y : TorusSite N) (r : Fin 4 → Fin b) :
    levelsMeshIndex hP (y, r) = levelsMeshIndex hP (y, 0) + ∑ i, (r i).val • unitSite i := by
  funext k
  rw [Pi.add_apply, Finset.sum_apply]
  change _ = _ + ∑ i, (r i).val • (unitSite i : TorusSite P) k
  simp only [unitSite, Pi.single_apply, smul_ite, nsmul_eq_mul, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
  nth_rw 1 [← ZMod.natCast_zmod_val (levelsMeshIndex hP (y, r) k)]
  rw [levelsMeshIndex_val, Nat.cast_add, ← levelsMeshIndex_zero_val hP y k, ZMod.natCast_zmod_val]

private theorem levels_steps_bound {P : ℕ} (f : TorusSite P → ℝ) (D : ℝ)
    (h : ∀ x i, |f (x + unitSite i) - f x| ≤ D) (x : TorusSite P) (i : Fin 4) (n : ℕ) :
    |f (x + n • unitSite i) - f x| ≤ n * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le _ (f (x + n • unitSite i)) _).trans (add_le_add (h _ i) ih |>.trans_eq (add_comm _ _))

/-- The discrete gradient bound controls the fine mesh samples between coarse corners. -/
theorem levels_mesh_oscillation {b N P : ℕ} [NeZero b] [NeZero N] [NeZero P] (hP : b * N = P)
    (f : TorusSite P → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ x i, |f (x + unitSite i) - f x| ≤ D) (y : TorusSite N) (r : Fin 4 → Fin b) :
    |f (levelsMeshIndex hP (y, r)) - f (levelsMeshIndex hP (y, 0))| ≤ 4 * b * D := by
  rw [levels_mesh_offset]
  let x := levelsMeshIndex hP (y, 0)
  have he (S : Finset (Fin 4)) :
      |f (x + ∑ i ∈ S, (r i).val • unitSite i) - f x| ≤ ∑ i ∈ S, ((r i).val : ℝ) * D := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm ((r i).val • unitSite i), ← add_assoc]
      exact (abs_sub_le _ (f (x + ∑ j ∈ S, (r j).val • unitSite j)) _).trans
        (add_le_add (levels_steps_bound f D h _ i _) ih)
  refine (he Finset.univ).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, (b : ℝ) * D :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast (r i).isLt.le) hD
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]; ring

end Phi44.Proofs
