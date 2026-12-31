module

public import Phi44.Proofs.S1011.Cov.BlockWave
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! Reindexing coarse momenta and their aliases by fine momenta, as at paper line 3083. -/

namespace Phi44.Proofs

/-- The fine grid enumerated by the coarse index and the alias index. -/
public def covariance_aliasIndexEquiv (s N : ℕ) [NeZero s] [NeZero N] :
    (TorusSite N × (Fin 4 → Fin s)) ≃ TorusSite (s * N) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans <|
    Equiv.piCongrRight fun _ =>
      ((Equiv.prodCongr (ZMod.finEquiv N).symm (Equiv.refl (Fin s))).trans
        (Equiv.prodComm _ _)).trans (finProdFinEquiv.trans (ZMod.finEquiv (s * N)).toEquiv)

private theorem aliasIndexEquiv_val {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (c : Fin 4) :
    (covariance_aliasIndexEquiv s N (j, k) c).val = (j c).val + N * (k c : ℕ) := by
  have h (n : ℕ) [NeZero n] (a : Fin n) : ((ZMod.finEquiv n) a).val = a.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  change ((ZMod.finEquiv (s * N)) (finProdFinEquiv (k c, (ZMod.finEquiv N).symm (j c)))).val = _
  rw [h, finProdFinEquiv_apply_val, ← h N ((ZMod.finEquiv N).symm (j c)),
    RingEquiv.apply_symm_apply]

public theorem covariance_aliasIndexEquiv_apply {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) :
    covariance_aliasIndexEquiv s N (j, k) = covariance_aliasIndex j k := by
  funext c
  apply ZMod.val_injective
  rw [aliasIndexEquiv_val, covariance_aliasIndex_val]

public theorem covariance_aliasIndex_momentum {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) :
    torusMomentum (covariance_aliasIndex j k) = aliasMomentum s (torusMomentum j) k := by
  funext c
  unfold torusMomentum aliasMomentum
  rw [covariance_aliasIndex_val]
  push_cast
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

/-- Summing a fine-grid observable over all the coarse momenta and aliases
counts each fine-grid momentum once. -/
public theorem covariance_sum_aliasGrid {s N : ℕ} [NeZero s] [NeZero N]
    {E : Type*} [AddCommMonoid E] (F : TorusSite (s * N) → E) :
    (∑ j : TorusSite N, ∑ k : Fin 4 → Fin s, F (covariance_aliasIndex j k)) = ∑ l, F l := by
  have h := (covariance_aliasIndexEquiv s N).sum_comp F
  rw [Fintype.sum_prod_type] at h
  simpa only [Function.comp_apply, covariance_aliasIndexEquiv_apply] using h

end Phi44.Proofs
