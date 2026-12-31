module

public import SigmaModel.Proofs.Drift.OneStep.FoldTimePath
import SigmaModel.Proofs.Drift.OneStep.MatchedJetLimit
public import SigmaModel.Proofs.Drift.MapContraction.FoldLimit
import SigmaModel.Proofs.Drift.MapContraction.Norms
import SigmaModel.Proofs.Drift.MapRegularity.DirectionNormalization
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Folded coupling jets, L2283–L2286 and L2302

Absolute folding and the time polynomial allow the dilated coefficient
jets to converge entrywise on expanding square tori.
-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftMapMatching

open DriftMapContraction DriftMapOneStepBounds

private theorem finite_sum_jet_limit {ι : Type*} [Fintype ι]
    (p : ι → ℝ → ℝ) (a : ℕ → ι → ℝ) (b : ι → ℝ)
    (j : ℕ) (hp : ∀ i, ContDiffAt ℝ j (p i) 0)
    (ha : ∀ i, Tendsto (fun s => a s i) atTop (𝓝 (b i))) :
    Tendsto (fun s => iteratedDeriv j (fun t => ∑ i, p i t * a s i) 0)
      atTop (𝓝 (iteratedDeriv j (fun t => ∑ i, p i t * b i) 0)) := by
  have h (v : ι → ℝ) :
      iteratedDeriv j (fun t => ∑ i, p i t * v i) 0 =
        ∑ i, iteratedDeriv j (p i) 0 * v i := by
    rw [iteratedDeriv_fun_sum (fun i _ => (hp i).mul contDiffAt_const)]
    simp only [iteratedDeriv_mul_const_field]
  simp_rw [h]
  exact tendsto_finsetSum _ fun i _ => (ha i).const_mul _

private theorem coupling_factor_smooth (α ζ : ℝ) (k j : ℕ) :
    ContDiffAt ℝ j (fun t => driftCoupling α ζ t *
      (t / driftCoupling α ζ t) ^ k) 0 := by
  have hr : ContDiffAt ℝ j (driftCoupling α ζ) 0 := by unfold driftCoupling; fun_prop
  exact hr.mul ((contDiffAt_id.div hr (by simp [driftCoupling])).pow k)

private theorem scalar_coefficient_limit {d : ℕ} {T : DriftSeries d Lattice}
    {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (k : Fin 3) (x y : Lattice) :
    Tendsto (fun s : ℕ => foldKernel (jetPeriods s).lift (jetPeriods s).proj (T.K k)
      ((jetPeriods s).proj x) ((jetPeriods s).proj y)) atTop (𝓝 (T.K k x y)) := by
  obtain ⟨κ, hK, hs, _, _⟩ := hT.1 k
  rw [hK]
  have ha : Summable (fun z => |κ z|) := hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  exact tendsto_square_foldKernel κ ha x y

/-- The folded dilated polynomial has the corresponding plane time jets
as limits at every list of sites and directions. -/
theorem coupled_entry_limit {d m : ℕ} {T : DriftSeries d Lattice} {h : ℝ}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (α ζ : ℝ)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → Lattice) (w : Fin m → Amb d) (j : ℕ) :
    Tendsto (fun s : ℕ => iteratedDeriv j (fun t =>
      let r := driftCoupling α ζ t
      r * ((T.eval (t / r)).fold (jetPeriods s)).entry m ((jetPeriods s).proj ∘ I) w) 0)
      atTop (𝓝 (iteratedDeriv j (fun t =>
      let r := driftCoupling α ζ t
      r * (T.eval (t / r)).entry m I w) 0)) := by
  let r := driftCoupling α ζ
  rcases hm with rfl | rfl | rfl
  · let a (s : ℕ) (k : Fin 3) :=
      foldKernel (jetPeriods s).lift (jetPeriods s).proj (T.K k)
        ((jetPeriods s).proj (I 0)) ((jetPeriods s).proj (I 1)) * inner ℝ (w 0) (w 1)
    let b (k : Fin 3) := T.K k (I 0) (I 1) * inner ℝ (w 0) (w 1)
    let p (k : Fin 3) (t : ℝ) := r t * (t / r t) ^ k.val
    have H := finite_sum_jet_limit p a b j
      (fun k => coupling_factor_smooth α ζ k.val j)
      (fun k => (scalar_coefficient_limit hh hT k (I 0) (I 1)).mul_const _)
    have he (s : ℕ) (t : ℝ) :
        r t * ((T.eval (t / r t)).fold (jetPeriods s)).entry 2 ((jetPeriods s).proj ∘ I) w =
          ∑ k, p k t * a s k := by
      simp only [DriftTensors.entry, fold_eval_K hh hT, Function.comp_apply,
        p, a, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have he' (t : ℝ) : r t * (T.eval (t / r t)).entry 2 I w = ∑ k, p k t * b k := by
      simp only [DriftTensors.entry, DriftSeries.eval, p, b, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [← funext (he _), ← funext he'] at H
    exact H
  · let a (s : ℕ) (k : Fin 2) :=
      driftFoldTensor (jetPeriods s) (T.F k) ((jetPeriods s).proj ∘ I) w
    let b (k : Fin 2) := T.F k I w
    let p (k : Fin 2) (t : ℝ) := r t * (t / r t) ^ k.val
    have H := finite_sum_jet_limit p a b j
      (fun k => coupling_factor_smooth α ζ k.val j)
      (fun k => tendsto_square_foldTensor (T.F k) (hT.2.1 k).2.2 I w
        (summable_tensor_anchor hh (hT.2.1 k) (I 0) w))
    have he (s : ℕ) (t : ℝ) :
        r t * ((T.eval (t / r t)).fold (jetPeriods s)).entry 4 ((jetPeriods s).proj ∘ I) w =
          ∑ k, p k t * a s k := by
      simp only [DriftTensors.entry, fold_eval_F hh hT, p, a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have he' (t : ℝ) : r t * (T.eval (t / r t)).entry 4 I w = ∑ k, p k t * b k := by
      simp only [DriftTensors.entry, DriftSeries.eval, p, b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [← funext (he _), ← funext he'] at H
    exact H
  · simp only [DriftTensors.entry, DriftTensors.fold, DriftSeries.eval,
      iteratedDeriv_mul_const_field]
    exact (tendsto_square_foldTensor T.G hT.2.2.2.2 I w
      (summable_tensor_anchor hh hT.2.2 (I 0) w)).const_mul _

end SigmaModel.DriftMapMatching
