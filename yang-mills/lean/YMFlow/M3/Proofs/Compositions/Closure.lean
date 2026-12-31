module

public import YMFlow.M3.Proofs.Compositions.ReprEq
import YMFlow.Lib.Misc.Misc15
import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Resolvent.PK4

/-!
# l.compositions, helper: the closure of `O_a` under `J·` (B:474)

`J` decaying exponentially in transport frames, commuting with the magnetic translations and `ad_X`, and `F ∈ O_a`:
`JF` converges absolutely and is in `O_a`. The coefficients of `F` are extended (`ext`) to functions with `DBound`,
`JF` is then given by `Ψ` (`fc_mul_eq_psi`), and `isClassO_of_psi` assembles the class.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

variable {N : ℕ}

/-- **Clause 1** (B:474): `JF` converges absolutely and is in `O_a`. -/
theorem closure_left (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ₀ κ' : JSpace) (a : ℤ) (J : TKer N κ.Ty κ₀.Ty)
    (hJE : J.ExpDecay X (κ.sites b) (κ₀.sites b)) (hJM : J.CommMagnetic X (κ.sites b) (κ₀.sites b))
    (hJC : J.CommColourX X) (F : ℝ → TKer N κ₀.Ty κ'.Ty)
    (hF : IsClassO X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) a F) :
    (∀ R : ℝ, 2 ≤ R → J.MulSummable (F R)) ∧
      IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) a (fun R => J.mul (F R)) := by
  obtain ⟨C, Cq, Fn, hC, hCq, hd⟩ := Lib.Resolvent.isClassO_data hF
  obtain ⟨CJ, cJ, hCJ, hcJ, hJ⟩ := jDecay_of hJE
  obtain ⟨A, hA0, hA⟩ := Lib.Resolvent.chi_bound
  set Kp : Fin 3 → ℕ → ℝ := fun k => Lib.Resolvent.extK A Cq ((a : ℝ) - 4 + 2 * (k : ℕ)) C C
  have hKp : ∀ k p, 0 ≤ Kp k p := fun k p => Lib.Resolvent.extK_nonneg hA0 hCq _ (by linarith) p
  have hE := fun R (hR : 2 ≤ R) => Lib.Resolvent.extG_spec X hb κ₀ κ' a F hC hCq hd hA0 hA hR
  have hs : ∀ R : ℝ, 2 ≤ R → J.MulSummable (F R) := fun R hR =>
    mulSummable_of_G X hb κ κ₀ κ' J (F R) (Lib.Resolvent.extG X b κ₀ κ' F Fn R) hR (by linarith) (hE R hR).1 hKp hCJ hcJ hJ
      fun k s' s'' γ β => (hE R hR).2 k s' s'' s'' rfl γ β
  refine ⟨hs, Lib.Resolvent.isClassO_of_psi X hb κ κ' a (fun R => J.mul (F R))
    (fun R hR => Lib.Resolvent.comm_mul hb hJM hJC (hF.1 R hR).1 (hF.1 R hR).2 (hs R hR))
    (fun R => Psi X b κ κ₀ κ' J (Lib.Resolvent.extG X b κ₀ κ' F Fn R)) (by linarith : (0 : ℝ) ≤ C)
    (PK X κ₀ hb hcJ CJ ((a : ℝ) - 4) C Kp) (fun q => ?_) (fun R hR j s r α β => ?_)
    (fun R hR j s r s'' α β h => ?_)⟩
  · simp only [PK]
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun γ _ => ?_
    have htA : 0 ≤ tA (Kp k) q := Finset.sum_nonneg fun i _ => by have := hKp k (q - i); positivity
    have := KcW_nonneg κ₀ hb hcJ ((2 : ℝ) + |m + ((a : ℝ) - 4 + 2 * (k : ℕ)) - q| + C)
    have := mx_nonneg (Lib.Misc.Am X m)
    positivity
  · exact psi_spec X hb κ κ₀ κ' J _ hR (by linarith) (hE R hR).1 hKp hCJ hcJ hJ j s r α β
  · exact fc_mul_eq_psi X hb κ κ₀ κ' J (F R) _ hR (by linarith) (hE R hR).1 hKp hCJ hcJ hJ hJC (hs R hR)
      (fun k s' s'' h' γ β => (hE R hR).2 k s' s'' r h' γ β) j s h α β

end YMFlow.M3.Proofs.Compositions
