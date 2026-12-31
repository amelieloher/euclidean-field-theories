module

public import SigmaModel.Proofs.Drift.MapRegularity.WickJet
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Labelled vertex expectations for `DriftMapRegularity`

L2257–2269. A single vertex uses its own noise slots. In the covariance sum
the label sets of the two vertices are disjoint, including coincident sites.
-/

@[expose] public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

noncomputable section

/-- A vertex after prediction, with the fine slots marked for Wick contraction. -/
structure WickVertex (κ E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  arity : ℕ
  noise : Finset (Fin arity)
  index : Fin arity → κ
  mean : Fin arity → E →L[ℝ] ℝ

namespace WickVertex

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def eval (A : WickVertex κ E) (v : E) : (κ → ℝ) → ℝ :=
  mixedSlotProduct univ A.noise A.index (fun i => A.mean i v)

def left (A B : WickVertex κ E) : Fin A.arity ↪ Fin (A.arity + B.arity) :=
  Fin.castAddEmb B.arity

def right (A B : WickVertex κ E) : Fin B.arity ↪ Fin (A.arity + B.arity) :=
  Fin.natAddEmb A.arity

theorem left_disjoint_right (A B : WickVertex κ E)
    (s : Finset (Fin A.arity)) (t : Finset (Fin B.arity)) :
    Disjoint (s.map (A.left B)) (t.map (A.right B)) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  obtain ⟨k, _, he⟩ := mem_map.mp hj
  have hn : A.arity + k.val = j.val := congrArg Fin.val he
  omega

def joinIndex (A B : WickVertex κ E) (i : Fin (A.arity + B.arity)) : κ :=
  Sum.elim A.index B.index (finSumFinEquiv.symm i)

def joinMean (A B : WickVertex κ E) (i : Fin (A.arity + B.arity)) : E →L[ℝ] ℝ :=
  Sum.elim A.mean B.mean (finSumFinEquiv.symm i)

private theorem equiv_left (A B : WickVertex κ E) (i : Fin A.arity) :
    finSumFinEquiv.symm (A.left B i) = Sum.inl i :=
  finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_left i).symm

private theorem equiv_right (A B : WickVertex κ E) (i : Fin B.arity) :
    finSumFinEquiv.symm (A.right B i) = Sum.inr i :=
  finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_right i).symm

theorem eval_left (A B : WickVertex κ E) (v : E) (z : κ → ℝ) :
    A.eval v z = mixedSlotProduct (univ.map (A.left B)) (A.noise.map (A.left B))
      (A.joinIndex B) (fun i => A.joinMean B i v) z := by
  unfold WickVertex.eval mixedSlotProduct
  rw [← map_sdiff, prod_map, prod_map]
  simp only [joinIndex, joinMean, equiv_left, Sum.elim_inl]

theorem eval_right (A B : WickVertex κ E) (v : E) (z : κ → ℝ) :
    B.eval v z = mixedSlotProduct (univ.map (A.right B)) (B.noise.map (A.right B))
      (A.joinIndex B) (fun i => A.joinMean B i v) z := by
  unfold WickVertex.eval mixedSlotProduct
  rw [← map_sdiff, prod_map, prod_map]
  simp only [joinIndex, joinMean, equiv_right, Sum.elim_inr]

variable [Fintype κ] [DecidableEq κ]

theorem integral_eval_integrable (S : Matrix κ κ ℝ) (A : WickVertex κ E) (v : E) :
    Integrable (A.eval v) (gaussianCoords 0 S) :=
  integrable_mixed_slots S univ A.noise A.index (fun i => A.mean i v)

theorem covariance_integrable (S : Matrix κ κ ℝ) (A B : WickVertex κ E) (v : E) :
    let μ := gaussianCoords 0 S
    Integrable (fun z => (A.eval v z - ∫ x, A.eval v x ∂μ) *
      (B.eval v z - ∫ x, B.eval v x ∂μ)) μ :=
  integrable_mixed_slot_covariance S univ A.noise univ B.noise A.index B.index
    (fun i => A.mean i v) (fun i => B.mean i v)

def momentJet (S : Matrix κ κ ℝ) (A : WickVertex κ E) {m : ℕ} (w : Fin m → E) : ℝ :=
  ∑ U ∈ A.noise.powerset, sumWeights (blockWeight S A.index) U * slotJet (univ \ U) A.mean w

def covarianceJet (S : Matrix κ κ ℝ) (A B : WickVertex κ E) {m : ℕ} (w : Fin m → E) : ℝ :=
  ∑ U ∈ (A.noise.map (A.left B)).powerset, ∑ V ∈ (B.noise.map (A.right B)).powerset,
    joiningWeight S (A.joinIndex B) U V *
      slotJet (((univ.map (A.left B)) \ U) ∪ ((univ.map (A.right B)) \ V))
        (A.joinMean B) w

theorem momentJet_eq (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A : WickVertex κ E) {m : ℕ} (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => ∫ z, A.eval v z ∂gaussianCoords 0 S) 0 w = A.momentJet S w :=
  differentiated_mixed_moment S hS univ A.noise (subset_univ _) A.index A.mean w

theorem covarianceJet_eq (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A B : WickVertex κ E) {m : ℕ} (w : Fin m → E) :
    let μ := gaussianCoords 0 S
    iteratedFDeriv ℝ m (fun v => ∫ z,
      (A.eval v z - ∫ x, A.eval v x ∂μ) * (B.eval v z - ∫ x, B.eval v x ∂μ) ∂μ) 0 w =
      A.covarianceJet S B w := by
  dsimp only
  simp_rw [A.eval_left B, A.eval_right B]
  exact differentiated_mixed_covariance S hS _ _ _ _
    (A.left_disjoint_right B _ _) (map_subset_map.mpr (subset_univ _))
    (map_subset_map.mpr (subset_univ _)) _ _ w


theorem moment_smooth (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A : WickVertex κ E) (m : ℕ) :
    ContDiff ℝ m (fun v => ∫ z, A.eval v z ∂gaussianCoords 0 S) := by
  classical
  have he := funext (mixed_moment_as_slot_sum S hS univ A.noise (subset_univ _)
    A.index A.mean)
  change ContDiff ℝ m (fun v =>
    ∫ z, mixedSlotProduct univ A.noise A.index (fun i => A.mean i v) z ∂gaussianCoords 0 S)
  rw [he]
  exact ContDiff.sum fun U _ => contDiff_const.mul
    (contDiff_prod fun i _ => (A.mean i).contDiff)

theorem covariance_smooth (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A B : WickVertex κ E) (m : ℕ) :
    let μ := gaussianCoords 0 S
    ContDiff ℝ m (fun v => ∫ z,
      (A.eval v z - ∫ x, A.eval v x ∂μ) * (B.eval v z - ∫ x, B.eval v x ∂μ) ∂μ) := by
  classical
  dsimp only
  simp_rw [A.eval_left B, A.eval_right B]
  have he := funext (mixed_covariance_as_slot_sum S hS
    (univ.map (A.left B)) (univ.map (A.right B)) (A.noise.map (A.left B))
    (B.noise.map (A.right B)) (A.left_disjoint_right B _ _)
    (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
    (A.joinIndex B) (A.joinMean B))
  rw [he]
  exact ContDiff.sum fun U _ => ContDiff.sum fun V _ =>
    contDiff_const.mul (contDiff_prod fun i _ => (A.joinMean B i).contDiff)

end WickVertex

end

end SigmaModel.DriftMapRegularity
