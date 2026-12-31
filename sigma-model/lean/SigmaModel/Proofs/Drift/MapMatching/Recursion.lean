module

public import SigmaModel.Statements.Drift.MapMatching
import SigmaModel.Proofs.Drift.OneStep.MatchedJetLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# DriftMapRecursion, L2375–L2408

Extract the six coefficient equations from the normalized map congruence.
-/

public section

namespace SigmaModel
namespace DriftMapMatching

private theorem path_jet_two (S A H : ℝ → ℝ)
    (hS : ContDiffAt ℝ 2 S 0) (hA : ContDiffAt ℝ 2 A 0)
    (hH : ContDiffAt ℝ 2 H 0) :
    iteratedDeriv 2 (fun t => S t + t * A t + t ^ 2 * H t) 0 =
      iteratedDeriv 2 S 0 + 2 * deriv A 0 + 2 * H 0 := by
  have hi : ContDiffAt ℝ (2 : ℕ) (fun t : ℝ => t) 0 := by fun_prop
  have hp : ContDiffAt ℝ (2 : ℕ) (fun t : ℝ => t ^ 2) 0 := by fun_prop
  rw [iteratedDeriv_fun_add (hS.add (hi.mul hA)) (hp.mul hH),
    iteratedDeriv_fun_add hS (hi.mul hA), iteratedDeriv_fun_mul hi hA,
    iteratedDeriv_fun_mul hp hH]
  norm_num [Finset.sum_range_succ, iteratedDeriv_fun_id, iteratedDeriv_pow,
    Nat.descFactorial, iteratedDeriv_one]
private theorem path_jet_one (S A : ℝ → ℝ)
    (hS : ContDiffAt ℝ 1 S 0) (hA : ContDiffAt ℝ 1 A 0) :
    deriv (fun t => S t + t * A t) 0 = deriv S 0 + A 0 := by
  have hdS := hS.differentiableAt (by norm_num)
  have hdA := hA.differentiableAt (by norm_num)
  have hi : DifferentiableAt ℝ (fun t : ℝ => t) 0 := differentiableAt_id
  rw [deriv_fun_add hdS (show DifferentiableAt ℝ (fun t => t * A t) 0 from hi.mul hdA),
    deriv_fun_mul hi hdA]
  simp

private theorem path_jet_one_three (S A H : ℝ → ℝ)
    (hS : ContDiffAt ℝ 2 S 0) (hA : ContDiffAt ℝ 2 A 0)
    (hH : ContDiffAt ℝ 2 H 0) :
    deriv (fun t => S t + t * A t + t ^ 2 * H t) 0 = deriv S 0 + A 0 := by
  have hdS := hS.differentiableAt (by norm_num)
  have hdA := hA.differentiableAt (by norm_num)
  have hdH := hH.differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ (fun t : ℝ => t ^ 2) 0 := by fun_prop
  have hdSA : DifferentiableAt ℝ (fun t => S t + t * A t) 0 :=
    hdS.add (differentiableAt_id.mul hdA)
  have hdPH : DifferentiableAt ℝ (fun t => t ^ 2 * H t) 0 := hp.mul hdH
  rw [deriv_fun_add hdSA hdPH,
    path_jet_one S A (hS.of_le (by norm_num)) (hA.of_le (by norm_num)),
    deriv_fun_mul hp hdH]
  simp

end DriftMapMatching

open DriftMapMatching DriftMapOneStepBounds in
theorem DriftMapRecursion.proof : DriftMapRecursion.Stmt := by
  intro d hd S A₂ H₂ A₄ H₄ H₆ M T' α ζ hs hf hk hq hg hm
  have hK (x y : Lattice) :
      (fun t => (M t).K x y) = fun t => S t x y + t * A₂ t x y + t ^ 2 * H₂ t x y :=
    funext fun t => congrFun (congrFun (hk t) x) y
  have hF (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) :
      (fun t => (M t).F I w) = fun t => A₄ t I w + t * H₄ t I w :=
    funext fun t => congrFun (congrFun (hq t) I) w
  have h0 (x y : Lattice) := matching_scalar_entry (by omega : 0 < d) hm x y 0
  have h1 (x y : Lattice) := matching_scalar_entry (by omega : 0 < d) hm x y 1
  have h2 (x y : Lattice) := matching_scalar_entry (by omega : 0 < d) hm x y 2
  have hf0 (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) := matching_quartic_entry hm I w 0
  have hf1 (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) := matching_quartic_entry hm I w 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x y
    have H := h0 x y
    rw [hK] at H
    simpa using H.symm
  · funext I w
    have H := hf0 I w
    rw [hF] at H
    simpa using H.symm
  · intro x y
    obtain ⟨hS, hA, hH⟩ := hs x y
    have H := h1 x y
    rw [hK] at H
    norm_num [iteratedDeriv_one] at H
    rw [path_jet_one_three _ _ _ hS hA hH] at H
    linarith
  · funext I w
    have H := hm 6 (Or.inr (Or.inr rfl)) I w 0 (by decide)
    simpa [DriftTensors.entry, DriftSeries.eval, hg, driftCoupling] using H.symm
  · intro I w
    obtain ⟨hA, hH⟩ := hf I w
    have H := hf1 I w
    rw [hF] at H
    norm_num [iteratedDeriv_one] at H
    rw [path_jet_one _ _ hA hH] at H
    linarith
  · intro x y
    obtain ⟨hS, hA, hH⟩ := hs x y
    have H := h2 x y
    rw [hK] at H
    norm_num at H
    rw [path_jet_two _ _ _ hS hA hH] at H
    linarith

end SigmaModel
