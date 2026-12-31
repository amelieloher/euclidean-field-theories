module

public import YMFlow.M2.Proofs.HeatOps.Lifts
public import YMFlow.M2.Proofs.HeatOps.Trace

/-!
# x.heatops: periodisation commutes with the permutation average
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem sym_deg0 {Fi Co : Type} (F : MKern Fi Co N 0) : MKern.sym F = F := by
  funext s
  simp only [MKern.sym, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  rw [Fintype.sum_unique]
  congr 1

theorem perMK_sym {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    {F : MKern (FineZ b) (Link ℤ) N d} (hF : PerInv b Lc Lf F) (hn : kernANorm (posZ b) r F ≠ ⊤) :
    perMK b Lc Lf (MKern.sym F) = MKern.sym (perMK b Lc Lf F) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [sym_deg0, sym_deg0]
  funext s
  let j0 : Fin d := ⟨0, hd⟩
  have hσ : ∀ σ : Equiv.Perm (Fin d),
      ∑' V : AnchV d, F (liftT hL s V.1 ∘ σ) = perMK b Lc Lf F (s ∘ σ) := by
    intro σ
    rw [perMK_eq hL, tsum_anchV (fun W => F (liftT hL (s ∘ σ) W)) (perInv_shift hL hF (s ∘ σ)) (σ.symm j0)]
    have h1 : ∑' V : AnchV d, F (liftT hL s V.1 ∘ σ) =
        ∑' V : {V : Fin d → Pt ℤ // V j0 = 0}, F (liftT hL (s ∘ σ) (V.1 ∘ σ)) :=
      (anchVEquiv j0).tsum_eq (fun V => F (liftT hL (s ∘ σ) (V.1 ∘ σ)))
    rw [h1, ← (permSubEquiv σ (0 : Pt ℤ) j0).tsum_eq]
    rfl
  have hs : ∀ σ : Equiv.Perm (Fin d), Summable fun V : AnchV d => F (liftT hL s V.1 ∘ σ) := by
    intro σ
    refine summable_comp_of_kernANorm (posZ b) hr hn (slZ hL (s j0) 0).1 (σ.symm j0)
      (fun V : AnchV d => liftT hL s V.1 ∘ σ) ?_ ?_
    · intro V V' h
      have h' : liftT hL s V.1 = liftT hL s V'.1 := by
        funext k
        have := congrFun h (σ.symm k)
        simpa using this
      exact Subtype.ext (liftT_inj hL h').2
    · intro V
      simp only [Function.comp_apply, Equiv.apply_symm_apply, liftT, V.2 j0 rfl]
  rw [perMK_eq hL]
  simp only [MKern.sym]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => hs σ)]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => hσ σ

end YMFlow.M2.Proofs.HeatOps
