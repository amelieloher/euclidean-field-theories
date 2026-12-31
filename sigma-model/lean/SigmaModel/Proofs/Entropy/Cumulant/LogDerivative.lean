module

public import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Scalar derivatives of a logarithm as partition polynomials
P2:L5362–5368. The moment insertion identity applies to any smooth positive
function, in particular a finite Taylor polynomial.
-/

public section

open Finset Filter
open SigmaModel.Bg.Cumulants
open scoped Topology

namespace SigmaModel.EntropyCumulant

private theorem normalized_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ENat) f)
    {x : ℝ} (hx : f x ≠ 0) (k : ℕ) :
    HasDerivAt (fun y => iteratedDeriv k f y / f y)
      (iteratedDeriv (k + 1) f x / f x -
        (iteratedDeriv 1 f x / f x) * (iteratedDeriv k f x / f x)) x := by
  have hd := (hf.differentiable_iteratedDeriv k (by simp) x).hasDerivAt
  have hi := (hf.differentiable (by simp) x).hasDerivAt
  rw [iteratedDeriv_succ]
  have h := hd.div hi hx
  rw [iteratedDeriv_one]
  convert h using 1
  field_simp

/-- The derivative of a logarithm of a smooth function, expressed using
normalized derivatives in the partition formula. -/
theorem iteratedDeriv_log_subsetCumulant {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ENat) f)
    (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : f x ≠ 0) :
    iteratedDeriv n (fun y => Real.log (f y)) x =
      subsetCumulant (fun B : Finset ℕ => iteratedDeriv B.card f x / f x) (range n) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [iteratedDeriv_one, range_one, subsetCumulant_singleton]
      have h := (Real.hasDerivAt_log hx).comp x (hf.differentiable (by simp) x).hasDerivAt
      simpa [Function.comp_def, div_eq_inv_mul] using h.deriv
    | succ n =>
      let M (y : ℝ) (B : Finset ℕ) := iteratedDeriv B.card f y / f y
      let s := range (n + 1)
      have ha : n + 1 ∉ s := by simp [s]
      have hs : s.Nonempty := by simp [s]
      have hd (B : Finset ℕ) (hB : B ⊆ s) :
          HasDerivAt (fun y => M y B)
            (M x (insert (n + 1) B) - M x {n + 1} * M x B) x := by
        have hne : n + 1 ∉ B := fun h => ha (hB h)
        simpa [M, card_insert_of_notMem hne] using normalized_deriv hf hx B.card
      have h := hasDerivAt_partitionSum ha hs (fun B _ => rfl) hd
      change HasDerivAt (fun y => subsetCumulant (M y) s)
        (subsetCumulant (M x) (insert (n + 1) s)) x at h
      have hnear : ∀ᶠ y in 𝓝 x, f y ≠ 0 :=
        hf.continuous.continuousAt.eventually_ne hx
      have he : (iteratedDeriv (n + 1) (fun y => Real.log (f y))) =ᶠ[𝓝 x]
          (fun y => subsetCumulant (M y) s) := by
        filter_upwards [hnear] with y hy
        exact ih (by omega) hy
      rw [iteratedDeriv_succ, (h.congr_of_eventuallyEq he).deriv]
      rw [show insert (n + 1) s = range (n + 1 + 1) by
        ext i
        simp [s]
        omega]

/-- The same identity with occurrences indexed by Fin n. -/
theorem iteratedDeriv_log_partition {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ENat) f)
    (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : f x ≠ 0) :
    iteratedDeriv n (fun y => Real.log (f y)) x =
      subsetCumulant (fun B : Finset (Fin n) => iteratedDeriv B.card f x / f x) univ := by
  rw [iteratedDeriv_log_subsetCumulant hf n hn hx]
  have he : (univ : Finset (Fin n)).map Fin.valEmbedding = range n := by
    ext i
    simp only [Finset.mem_map, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩
  rw [← he, subsetCumulant_map]
  simp

end SigmaModel.EntropyCumulant
