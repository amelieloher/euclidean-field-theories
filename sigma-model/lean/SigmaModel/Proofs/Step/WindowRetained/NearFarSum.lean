module

public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! Collecting the inner-origin covariance errors and the two outer-origin tails,
LowWindowRetainedBound, L2050–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LowExpansionAux

variable {G I : Type} [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

theorem near_far_sum (S P W : Finset I) (hSP : S ⊆ P) (hSW : S ⊆ W)
    (f g : I → Config G n → ℝ) (A B C : ℝ)
    (hA : ∀ i ∈ S, T.SmoothLe r u o E (fun V => f i V-g i V) A)
    (hB : ∀ i ∈ P \ S, T.SmoothLe r u o E (f i) B)
    (hC : ∀ i ∈ W \ S, T.SmoothLe r u o E (g i) C) :
    T.SmoothLe r u o E (fun V => (∑ i ∈ P, f i V)-∑ i ∈ W, g i V)
      ((S.card:ℝ)*A+((P \ S).card:ℝ)*B+((W \ S).card:ℝ)*C) := by
  have H := smoothLe_sub ((smoothLe_sum_real S _ (fun _ => A) hA).add
    (smoothLe_sum_real (P \ S) f (fun _ => B) hB))
    (smoothLe_sum_real (W \ S) g (fun _ => C) hC)
  have he : (fun V => (∑ i ∈ P, f i V)-∑ i ∈ W, g i V) =
      fun V => ((∑ i ∈ S, (f i V-g i V))+(∑ i ∈ P \ S, f i V))-
        ∑ i ∈ W \ S, g i V := by
    funext V
    rw [sum_sub_distrib,← sum_sdiff hSP,← sum_sdiff hSW]
    ring
  rw [he]
  simpa only [sum_const,nsmul_eq_mul,Pi.add_apply] using H

end SigmaModel.WindowRetained
