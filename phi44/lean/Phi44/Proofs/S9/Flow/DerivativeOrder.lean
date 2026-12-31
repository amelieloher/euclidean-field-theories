module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Defs.S7.Energy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Moving the anchored index of an energy derivative

The Wick computation differentiates the score at the origin. The
tensor total in Definition 8.1 puts the origin at the first index.
The symmetry of the real second derivative permits moving that index
through the nested site derivatives.
-/

open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

private theorem cons_entry {k : ℕ} {r : ℕ∞ω} (hH : ContDiff ℝ r H) (hk : k < r)
    (i : TorusSite N) (xs : Fin k → TorusSite N) :
    (fun z => derivEntry (k + 1) H z (Fin.cons i xs)) =
      sitePartial i (fun z => derivEntry k H z xs) := by
  funext z
  rw [derivEntry, (hH.differentiable_iteratedFDeriv hk z).iteratedFDeriv_succ_apply_left']
  have he : Fin.tail (fun a => (Pi.single ((Fin.cons i xs : Fin (k + 1) → TorusSite N) a) 1 : TorusField N)) =
      fun a => Pi.single (xs a) 1 := by
    funext a
    simp only [Fin.tail, Fin.cons_succ]
  rw [he, Fin.cons_zero]
  rfl

private theorem one_entry (i : TorusSite N) :
    (fun z => derivEntry 1 H z (Fin.cons i Fin.elim0)) = sitePartial i H := by
  funext z
  rw [derivEntry, iteratedFDeriv_one_apply, Fin.cons_zero]
  rfl

private theorem two_entry (hH : ContDiff ℝ 2 H) (i j : TorusSite N) :
    (fun z => derivEntry 2 H z ![i, j]) = sitePartial i (sitePartial j H) := by
  rw [show (![i, j] : Fin 2 → TorusSite N) = Fin.cons i (Fin.cons j Fin.elim0) by
    ext x; fin_cases x <;> rfl, cons_entry hH (by norm_num), one_entry]

private theorem partial_comm (hH : ContDiff ℝ 2 H) (i j : TorusSite N) :
    sitePartial i (sitePartial j H) = sitePartial j (sitePartial i H) := by
  rw [← two_entry hH i j, ← two_entry hH j i]
  funext z
  have hh := IsSymmSndFDerivAt.iteratedFDeriv_cons (x := z)
    (v := (Pi.single i 1 : TorusField N)) (w := (Pi.single j 1 : TorusField N))
    (hf := hH.contDiffAt.isSymmSndFDerivAt (show minSmoothness ℝ 2 ≤ 2 by simp))
  unfold derivEntry
  convert hh using 2 <;> ext x <;> fin_cases x <;> rfl

private theorem partial_smooth {k n : ℕ∞ω} (hH : ContDiff ℝ n H) (hk : k + 1 ≤ n) (i : TorusSite N) :
    ContDiff ℝ k (sitePartial i H) := by
  let L : (TorusField N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  exact L.contDiff.comp (hH.fderiv_right hk)

private theorem four_entry (hH : ContDiff ℝ 4 H) (i j k o : TorusSite N) :
    (fun z => derivEntry 4 H z ![i, j, k, o]) =
      sitePartial i (sitePartial j (sitePartial k (sitePartial o H))) := by
  rw [show (![i, j, k, o] : Fin 4 → TorusSite N) = Fin.cons i ![j, k, o] by
    ext x; fin_cases x <;> rfl, cons_entry hH (by norm_num),
    show (![j, k, o] : Fin 3 → TorusSite N) = Fin.cons j ![k, o] by
      ext x; fin_cases x <;> rfl, cons_entry hH (by norm_num), two_entry (hH.of_le (by norm_num))]

/-- The order-two anchored entry is unchanged by swapping its indices. -/
public theorem criticalFlow_hessian_symm (hH : ContDiff ℝ 2 H) (z : TorusField N) (i j : TorusSite N) :
    hessian H z i j = hessian H z j i := by
  change derivEntry 2 H z ![i, j] = derivEntry 2 H z ![j, i]
  rw [congrFun (two_entry hH i j), congrFun (two_entry hH j i), partial_comm hH]

/-- Move a fixed index through the three other directions of the
fourth derivative. -/
public theorem criticalFlow_fourth_rotate (hH : ContDiff ℝ 4 H) (z : TorusField N) (i j k o : TorusSite N) :
    derivEntry 4 H z ![o, i, j, k] = derivEntry 4 H z ![i, j, k, o] := by
  rw [congrFun (four_entry hH o i j k), congrFun (four_entry hH i j k o)]
  have hk := partial_smooth hH (k := 3) (by norm_num) k
  have hjk := partial_smooth hk (k := 2) (by norm_num) j
  rw [partial_comm hjk o i, partial_comm (hk.of_le (by norm_num)) o j,
    partial_comm (hH.of_le (by norm_num)) o k]

end Phi44.Proofs
