module

public import SigmaModel.Statements.Field.Dual
public import SigmaModel.Proofs.Field.Dual.Tests

/-! # PointDualTransport

The change of periods for the conditional dual in L7508 and L7656–L7660.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
namespace PointDual

private noncomputable def reindex {ι κ : Type*} (n : ℕ) (e : ι ≃ κ) :
    Config ι n ≃ᵐ Config κ n where
  toFun q y := q (e.symm y)
  invFun q x := q (e x)
  left_inv q := funext fun x => congrArg q (e.symm_apply_apply x)
  right_inv q := funext fun y => congrArg q (e.apply_symm_apply y)
  measurable_toFun := Measurable.of_eval fun y => measurable_pi_apply (e.symm y)
  measurable_invFun := Measurable.of_eval fun x => measurable_pi_apply (e x)

private theorem transport_le {n t w t' w' : ℕ} {I : Type*} [Fintype I]
    (β s : ℝ) (Q : Finset (Site t w)) (Q' : Finset (Site t' w')) (e : Q ≃ Q')
    (η : Config (Site t w) n) (η' : Config (Site t' w') n)
    (V : Config (Site t w) n → EuclideanSpace ℂ I)
    (V' : Config (Site t' w') n → EuclideanSpace ℂ I)
    (hν : (condLaw β Q η).map (reindex n e) = condLaw β Q' η')
    (hv : ∀ q, V (glue Q q η) = V' (glue Q' (reindex n e q) η')) :
    pointDual β s Q' V' η' ≤ pointDual β s Q V η := by
  classical
  let v := fun q => V (glue Q q η)
  let v' := fun q => V' (glue Q' q η')
  have hm : MemLp v' 2 (condLaw β Q' η') ↔ MemLp v 2 (condLaw β Q η) := by
    rw [← hν, (reindex n e).memLp_map_measure_iff]
    have heq : v' ∘ reindex n e = v := funext (fun q => (hv q).symm)
    rw [heq]
  unfold pointDual
  change (if MemLp v' 2 _ then ⨆ f, ⨆ (_ : pointTestEnergy _ β s f ≤ 1),
    pointTestPairing _ v' f else 0) ≤
    (if MemLp v 2 _ then ⨆ f, ⨆ (_ : pointTestEnergy _ β s f ≤ 1),
    pointTestPairing _ v f else 0)
  rw [hm]
  split_ifs
  · refine iSup₂_le fun f hf => ?_
    let g : I → LocalFun Q n := fun i => pullback (f i) e.toEmbedding Finset.univ 0
    have hj (q : Config Q n) (x : Q) : (reindex n e q) (e x) = q x := by
      change q (e.symm (e x)) = q x
      rw [e.symm_apply_apply]
    have hc (q : Config Q n) (x : Q') (hx : x ∉ Set.range e.toEmbedding) :
        ((reindex n e q) x : Amb n) = 0 :=
      (hx ⟨e.symm x, e.apply_symm_apply x⟩).elim
    have hval (q : Config Q n) (i : I) :
        (g i).val q = (f i).val (reindex n e q) :=
      pullback_val _ _ _ _ _ _ (fun _ _ => Finset.mem_univ _) (hj q) (hc q)
    have hgrad (q : Config Q n) (i : I) (x : Q) :
        (g i).grad q x = (f i).grad (reindex n e q) (e x) :=
      pullback_grad _ _ _ _ _ _ (fun _ _ => Finset.mem_univ _) (hj q) (hc q) x
    have hE : pointTestEnergy (condLaw β Q η) β s g =
        pointTestEnergy (condLaw β Q' η') β s f := by
      rw [← hν]
      unfold pointTestEnergy
      rw [integral_map_equiv, integral_map_equiv]
      have hsum (q : Config Q n) (i : I) :
          (∑ x : Q, ‖(f i).grad (reindex n e q) (e x)‖ ^ 2) =
            ∑ x : Q', ‖(f i).grad (reindex n e q) x‖ ^ 2 :=
        e.sum_comp (fun x => ‖(f i).grad (reindex n e q) x‖ ^ 2)
      simp only [hval, hgrad, hsum]
    have hpair : pointTestPairing (condLaw β Q η) v g =
        pointTestPairing (condLaw β Q' η') v' f := by
      rw [← hν]
      unfold pointTestPairing
      rw [integral_map_equiv]
      simp only [hval, show ∀ q, v q = v' (reindex n e q) from hv]
    rw [← hpair]
    exact le_iSup₂ (f := fun a (_ : pointTestEnergy (condLaw β Q η) β s a ≤ 1) =>
      pointTestPairing (condLaw β Q η) v a) g (hE.trans_le hf)
  · exact le_rfl

end PointDual

theorem PointDualTransport.proof : PointDualTransport.Stmt := by
  intro n t w t' w' I _ β s _ _ Q Q' e η η' hν V V' hv
  have hν' : (condLaw β Q' η').map (PointDual.reindex n e.symm) = condLaw β Q η := by
    change (condLaw β Q η).map (PointDual.reindex n e) = _ at hν
    rw [← hν, Measure.map_map (PointDual.reindex n e.symm).measurable
      (PointDual.reindex n e).measurable]
    have he : (PointDual.reindex n e.symm) ∘ (PointDual.reindex n e) =
        id (α := Config Q n) := funext (PointDual.reindex n e).left_inv
    rw [he, Measure.map_id]
  apply le_antisymm
  · apply PointDual.transport_le β s Q' Q e.symm η' η V' V hν'
    intro q
    have hright : PointDual.reindex n e (PointDual.reindex n e.symm q) = q :=
      (PointDual.reindex n e).right_inv q
    have h := hv (PointDual.reindex n e.symm q)
    change V (glue Q (PointDual.reindex n e.symm q) η) =
      V' (glue Q' (PointDual.reindex n e (PointDual.reindex n e.symm q)) η') at h
    rw [hright] at h
    exact h.symm
  · exact PointDual.transport_le β s Q Q' e η η' V V' hν hv

end SigmaModel


