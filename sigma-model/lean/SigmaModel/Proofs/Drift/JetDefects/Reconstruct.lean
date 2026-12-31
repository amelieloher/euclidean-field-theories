module

public import SigmaModel.Proofs.Drift.MapFolding.MonomialJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Reconstruction of a finite polynomial from its homogeneous derivatives

Used for DriftFiniteJetDefects at L2260–2271. Products of linear forms
have exactly one nonzero homogeneous Taylor term.
-/

public section

namespace SigmaModel.DriftJetDefects

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sum of the indicated homogeneous Taylor terms at the origin. -/
@[expose] def homogeneousSum (S : Finset ℕ) (f : E → ℝ) (v : E) : ℝ :=
  ∑ m ∈ S, iteratedFDeriv ℝ m f 0 (fun _ => v) / m.factorial

theorem homogeneousSum_prod {J : Type*} [Fintype J] [DecidableEq J]
    (S : Finset ℕ) (L : J → E →L[ℝ] ℝ) (v : E)
    (hm : Fintype.card J ∈ S) :
    homogeneousSum S (fun v => ∏ j, L j v) v = ∏ j, L j v := by
  classical
  let n := Fintype.card J
  unfold homogeneousSum
  rw [Finset.sum_eq_single n]
  · let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hc : ContDiff ℝ n (fun v => ∏ j, L j v) :=
      contDiff_prod fun j _ => (L j).contDiff
    have he := g.iteratedFDeriv_comp_right hc 0 (i := n) le_rfl
    have hz := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) ℝ =>
      D (fun _ => 1)) he
    simp only [g, ContinuousLinearMap.map_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] at hz
    have hr : (fun t : ℝ => (∏ j, L j (g t))) =
        fun t => (∏ j, L j v) * t ^ n := by
      funext t
      simp [g, Finset.prod_mul_distrib, n, mul_comm]
    change iteratedFDeriv ℝ n (fun v => ∏ j, L j v) 0 (fun _ => v) / n.factorial = _
    rw [← hz, ← iteratedDeriv_eq_iteratedFDeriv]
    change iteratedDeriv n (fun t : ℝ => ∏ j, L j (g t)) 0 / n.factorial = _
    rw [hr, iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow]
    simp [Nat.descFactorial_self, Nat.factorial_ne_zero, mul_comm, mul_div_cancel_left₀]
  · intro m _ h
    rw [DriftMapFold.monomial_jet_eq_zero_of_ne_card L m h, zero_div]
  · exact fun h => (h hm).elim

theorem homogeneousSum_const_mul (S : Finset ℕ) (a : ℝ) (f : E → ℝ) (v : E)
    (hf : ∀ m ∈ S, ContDiffAt ℝ m f 0) :
    homogeneousSum S (fun v => a * f v) v = a * homogeneousSum S f v := by
  unfold homogeneousSum
  rw [Finset.mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [show (fun v => a * f v) = (fun v => a • f v) from rfl,
    iteratedFDeriv_const_smul_apply' (hf m hm)]
  simp [mul_div_assoc]

theorem homogeneousSum_add (S : Finset ℕ) (f g : E → ℝ) (v : E)
    (hf : ∀ m ∈ S, ContDiffAt ℝ m f 0) (hg : ∀ m ∈ S, ContDiffAt ℝ m g 0) :
    homogeneousSum S (fun v => f v + g v) v =
      homogeneousSum S f v + homogeneousSum S g v := by
  unfold homogeneousSum
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  change iteratedFDeriv ℝ m (f + g) 0 (fun _ => v) / m.factorial = _
  rw [iteratedFDeriv_add_apply (hf m hm) (hg m hm), add_apply, add_div]

theorem homogeneousSum_sum {J : Type*} (S : Finset ℕ) (J₀ : Finset J)
    (f : J → E → ℝ) (v : E) (hf : ∀ j ∈ J₀, ∀ m ∈ S, ContDiffAt ℝ m (f j) 0) :
    homogeneousSum S (fun v => ∑ j ∈ J₀, f j v) v =
      ∑ j ∈ J₀, homogeneousSum S (f j) v := by
  unfold homogeneousSum
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun j hj => hf j hj m hm), _root_.sum_apply]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem homogeneousSum_weighted_prod {J : Type*} [DecidableEq J] (U : Finset J)
    (S : Finset ℕ) (a : ℝ) (L : J → E →L[ℝ] ℝ) (v : E)
    (hm : a = 0 ∨ U.card ∈ S) :
    homogeneousSum S (fun v => a * ∏ j ∈ U, L j v) v = a * ∏ j ∈ U, L j v := by
  rw [homogeneousSum_const_mul S a _ _ (fun m _ =>
    contDiffAt_prod fun j _ => (L j).contDiff.contDiffAt)]
  rcases hm with rfl | hm
  · simp
  · have he : (fun v => ∏ j ∈ U, L j v) = fun v => ∏ j : U, L j v := by
      funext v
      rw [Finset.prod_subtype _ (fun _ => Iff.rfl)]
    rw [he, homogeneousSum_prod S (fun j : U => L j.val) v (by simpa using hm)]
    exact congrArg (a * ·) (congrFun he v).symm

end

end SigmaModel.DriftJetDefects
