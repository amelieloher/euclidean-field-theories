module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.M1.Defs.Forms

/-!
# YMFlow.Lib.LatticeSym.PJ1

For the M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.Pullback.Sums`: `tupleDiam_le`
-/

@[expose] public section

section

open scoped ENNReal

namespace YMFlow.Lib.LatticeSym

open YMFlow

/-- The diameter of `e_1,…,e_l` is at most that of `f_1,…,f_l` plus `2 Σ_s |f_s - b e_s|` (10:162). -/
theorem tupleDiam_le {b : ℕ} (hb : 1 ≤ b) {l : ℕ} (E fs : Fin l → Link ℤ) :
    tupleDiam E ≤ tupleDiam fs + 2 * ∑ s, pdist (fs s).1 (coarseZ b (E s).1) := by
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  have h0 : ldist (fs st.1) (fs st.2) ≤ Finset.univ.sup fun st : Fin l × Fin l =>
      ldist (fs st.1) (fs st.2) := Finset.le_sup (f := fun st : Fin l × Fin l =>
        ldist (fs st.1) (fs st.2)) (Finset.mem_univ st)
  have h1 := Finset.single_le_sum (f := fun s => pdist (fs s).1 (coarseZ b (E s).1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ st.1)
  have h2 := Finset.single_le_sum (f := fun s => pdist (fs s).1 (coarseZ b (E s).1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ st.2)
  have h3 := pdist_le_coarse hb (E st.1).1 (E st.2).1
  have h4 := pdist_triangle (coarseZ b (E st.1).1) (fs st.1).1 (coarseZ b (E st.2).1)
  have h5 := pdist_triangle (fs st.1).1 (fs st.2).1 (coarseZ b (E st.2).1)
  have h6 := YMFlow.Lib.LatticeSym.pdist_comm' (coarseZ b (E st.1).1) (fs st.1).1
  have h7 := YMFlow.Lib.LatticeSym.pdist_comm' (coarseZ b (E st.2).1) (fs st.2).1
  simp only [ldist] at h0 ⊢
  omega

end YMFlow.Lib.LatticeSym
end
