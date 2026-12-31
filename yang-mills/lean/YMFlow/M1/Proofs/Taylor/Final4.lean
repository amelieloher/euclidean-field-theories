module

public import YMFlow.M1.Proofs.Taylor.Final3
public import YMFlow.M1.Proofs.Taylor.Ident
public import YMFlow.M1.Proofs.Taylor.Act1
public import YMFlow.Lib.Taylor.Taylor12

/-!
# The fine derivative of `Y^s - Y_0` (for Statement 6.5)

`dirDeriv` of the action term and of the Haar term in one fine direction, and the sum with the likelihood.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem Bf_contDiff {L : ℕ+} (Kc : Link (Torus L) → Link (Torus L) → ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun A' : Field (Torus L) (Lie N) => Bf Kc A' A') := by
  unfold Bf
  refine ContDiff.sum fun e _ => ContDiff.sum fun e' _ => ?_
  exact contDiff_const.mul ((contDiff_apply ℝ (Lie N) e).inner ℝ (contDiff_apply ℝ (Lie N) e'))

theorem actG_contDiffAt {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {Kc : Link ℤ → Link ℤ → ℝ} {L : ℕ+}
    {s : ℝ} (hw : ContDiff ℝ 3 (Lib.Taylor.what a L s)) :
    ContDiff ℝ 3 (actG a Kc L s) := by
  unfold actG
  exact (contDiff_const.mul hw).sub ((Bf_contDiff _).div_const _)

theorem fin1_fun {α : Type*} (e : α) : (![e] : Fin 1 → α) = fun _ => e := by
  funext i; fin_cases i; rfl

theorem dirDeriv_actG {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {Kc : Link ℤ → Link ℤ → ℝ} {L : ℕ+}
    {s : ℝ} (hw : ContDiff ℝ 3 (Lib.Taylor.what a L s))
    (hsym : ∀ e e', perKern L L Kc e e' = perKern L L Kc e' e)
    (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) (X : Lie N) :
    dirDeriv (actG a Kc L s) A ![e] ![X] =
      s⁻¹ ^ 2 * fderiv ℝ (Lib.Taylor.what a L s) A (atLink e X) - Bf (perKern L L Kc) A (atLink e X) := by
  rw [fin1_fun e, fin1_fun X]
  have h1 : HasDerivAt (fun t : ℝ => Lib.Taylor.what a L s (A + t • atLink e X)) (fderiv ℝ (Lib.Taylor.what a L s) A (atLink e X)) 0 := by
    have h := ((hw.differentiable (by norm_num)) A).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => A + t • atLink e X) (atLink e X) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (atLink e X)).const_add A
    have h' : HasFDerivAt (Lib.Taylor.what a L s) (fderiv ℝ (Lib.Taylor.what a L s) A) ((fun t : ℝ => A + t • atLink e X) 0) := by
      simpa using h
    exact h'.comp_hasDerivAt (0 : ℝ) h2
  have h3 := hasDerivAt_Bf (perKern L L Kc) A (atLink e X)
  have h4 : HasDerivAt (fun t : ℝ => actG a Kc L s (A + t • atLink e X))
      (s⁻¹ ^ 2 * fderiv ℝ (Lib.Taylor.what a L s) A (atLink e X) -
        (Bf (perKern L L Kc) A (atLink e X) + Bf (perKern L L Kc) (atLink e X) A) / 2) 0 := by
    unfold actG
    exact (h1.const_mul _).sub (h3.div_const _)
  rw [dirDeriv_one _ _ _ _ h4, Bf_symm hsym (atLink e X) A]
  ring

theorem dirDeriv_haarF (H : HaarChart N) (b : ℕ) {L : ℕ+} {s : ℝ} (hs : 0 < s) (A : Field (Torus L) (Lie N))
    (hA : ∀ e, ‖s • A e‖ ≤ H.r / 2) {C : ℝ}
    (hC : ∀ x : Lie N, ‖x‖ ≤ H.r / 2 → ‖fderiv ℝ (fun Y => Real.log (H.J Y)) x‖ ≤ C)
    (e : Link (Torus L)) (X : Lie N) :
    |dirDeriv (haarF H b L s) A ![e] ![X]| ≤ C * (s * ‖X‖) := by
  obtain ⟨d, hd, hb⟩ := haarF_hasDerivAt H b hs A hA hC e X
  rw [fin1_fun e, fin1_fun X, dirDeriv_one _ _ _ _ hd]
  exact hb

end YMFlow.M1.Taylor
