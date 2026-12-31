module

public import YMFlow.M2.Statements.Common
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Misc.Misc09

/-!
# p.onestep, the data of Section 9 for a perturbative flow

Step 1 of the proof of p.onestep (09:460) applies p.comparison to the actions `W_h = W_{m,h}` of the flow:
the data `W F m hm = Fd.W m` (independent of the flow `F`), with the constant `CW` of part (ii) of
d.admissible from p.perturbative (iv) and the constants `CR` of Definition d.order from the hypothesis that the
remainders are of order `u`. The form `K = D²W_{m,0}(1)` of the data is `K_m` (p.perturbative (ii)), so `J`,
`Γ`, `K'` of the data are `J_m`, `Γ_m`, `K_{m+1}`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **The data of Section 9** (09:13-20) for the actions of a perturbative flow whose remainders are of
order `u ≥ 1/2`, with named constants (the interface of p.comparison and l.gaussaverage). -/
theorem oneStepDataWith (Fd : PertFlow K q) {u : ℝ} (hu : 1 / 2 ≤ u)
    (hR : RemaindersOfOrder K q Fd.W u) :
    ∃ (CW : ℝ) (CR : ℝ → ℝ → ℝ), OneStepDataWith K q (fun _ m _ => Fd.W m) u CW CR := by
  classical
  obtain ⟨C, hC⟩ := Fd.isFlow.2.2.2.2.2.1
  refine ⟨max C 1, fun D ε₁ => if h : 1 ≤ D ∧ 0 < ε₁ then Classical.choose (hR.2.2 D h.1 ε₁ h.2) else 0,
    hu, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun _ m _ => ⟨fun A => ⟨((hC m).1 A).1, ((hC m).1 A).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩, fun k => ((hC m).2 k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) 3))⟩,
    hR.2.1, fun D hD ε₁ hε F m hm => ?_⟩
  have h := Classical.choose_spec (hR.2.2 D hD ε₁ hε) F m hm
  simp only [dif_pos (And.intro hD hε)]
  exact h

/-- **`K = D²W_{m,0}(1)` is `K_m`** (p.perturbative (ii)), for `N ≥ 2`. -/
theorem kernel_eq_Kseq (hN : 2 ≤ N) (Fd : PertFlow K q) (m : ℕ) :
    (Fd.W m 0).kernel = Kseq K.params m :=
  YMFlow.Lib.Resolvent.kernel_eq_of_hessian hN _ _ (Fd.isFlow.2.2.2.1 m).1

end YMFlow.M2.Proofs.OneStep
