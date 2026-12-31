module

public import YMFlow.M2.Proofs.OneStep.Bridge
public import YMFlow.M2.Proofs.OneStep.PolyForms

/-!
# p.onestep, Step 1: the polynomials `P_j` in terms of the jets of the next actions

`PjDerivZ_j = Σ_d Σ_i a^{(h)}_i TT(W_{m+1,h})_d`, `h = (j+2-d)/2 - i`, for `1 ≤ j ≤ 2q+1` (`PjDerivZ_eq`): the forms
of the heat recursion are the jet combinations (`heatOut_eq_jetComb`), `CKern.polyDeriv` is linear on finite sums of
kernels whose series converge, and it takes the coordinates of `D^dW(1)` to `TT W d` (`polyDeriv_covC`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- `TT (W h) d`, and `0` for `h > q`. -/
@[expose] noncomputable def TTa {c : ℝ} {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj) (h d : ℕ) {l : ℕ}
    (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  if hh : h < q + 1 then TT (W ⟨h, hh⟩).toLocalTerms d B es Xs else 0

/-- The coordinates of `actionForms W h d`. -/
private noncomputable def actC {c : ℝ} {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj) (h d : ℕ) :
    CKern (Link ℤ) N d := fun s => actionForms W h d (fun i => (s i).1) fun i => lieBasis N (s i).2

/-- `polyDerivTerm` is linear on finite sums of kernels. -/
private theorem polyDerivTerm_sum {ι : Type} (S : Finset ι) (a : ι → ℝ) {d : ℕ} (F : ι → CKern (Link ℤ) N d)
    (B : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) (cs : Fin (d - l) → Link ℤ) :
    polyDerivTerm (fun s => ∑ i ∈ S, a i * F i s) B es Xs cs =
      ∑ i ∈ S, a i * polyDerivTerm (F i) B es Xs cs := by
  unfold polyDerivTerm CKern.symC
  simp only [Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `CKern.polyDeriv` is linear on finite sums of kernels whose series converge. -/
private theorem polyDeriv_sum {ι : Type} (S : Finset ι) (a : ι → ℝ) {d : ℕ} (F : ι → CKern (Link ℤ) N d)
    (B : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (hs : l ≤ d → ∀ i ∈ S, Summable fun cs => polyDerivTerm (F i) B es Xs cs) :
    CKern.polyDeriv (fun s => ∑ i ∈ S, a i * F i s) B es Xs = ∑ i ∈ S, a i * (F i).polyDeriv B es Xs := by
  unfold CKern.polyDeriv
  split_ifs with h
  · simp only [polyDerivTerm_sum]
    rw [Summable.tsum_finsetSum fun i hi => (hs h i hi).mul_left (a i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left]
    ring
  · simp

/-- The polynomial of the form `D^dW_h(1)`. -/
private theorem polyDeriv_actC {c : ℝ} {Cj : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c Cj) (h : ℕ) {l d : ℕ}
    (hd : 1 ≤ d) (hl : 1 ≤ l) {B : Field ℤ (Lie N)} {L : ℝ} (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L)
    (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    (l ≤ d → Summable fun cs => polyDerivTerm (actC W h d) B es Xs cs) ∧
      (actC W h d).polyDeriv B es Xs = TTa W h d B es Xs := by
  by_cases hh : h < q + 1
  · have e1 : actC W h d = covC (W ⟨h, hh⟩).toLocalTerms d hd := by
      funext s
      unfold actC actionForms covC
      rw [dif_pos hd, dif_pos hh]
    rw [e1]
    unfold TTa
    rw [dif_pos hh]
    exact polyDeriv_covC _ hd hl hL hB es hX
  · have e1 : actC W h d = fun _ => 0 := by
      funext s
      unfold actC actionForms
      rw [dif_pos hd, dif_neg hh]
      rfl
    have e2 : ∀ cs, polyDerivTerm (fun _ => 0 : CKern (Link ℤ) N d) B es Xs cs = 0 := fun cs => by
      simp [polyDerivTerm, CKern.symC]
    rw [e1]
    unfold TTa CKern.polyDeriv
    simp only [e2, dif_neg hh]
    exact ⟨fun _ => summable_zero, by simp⟩

/-- **The polynomials `P_j`, `1 ≤ j ≤ 2q+1`, in the jets of the next actions** (09:467-471). -/
theorem PjDerivZ_eq (hOut : Output.PartSeries N ε K) (hJ : JetForm.PartCoeff N)
    (Fd : PertFlow K q) (m : ℕ) (H : HaarChart N) {j : ℕ} (hj : 1 ≤ j) (hjq : j ≤ 2 * q + 1) {l : ℕ} (hl : 1 ≤ l)
    {B : Field ℤ (Lie N)} {L : ℝ} (hL : 1 ≤ L) (hB : ∀ e, ‖B e‖ ≤ L)
    (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    PjDerivZ K H q (Fd.W m 0).kernel (actionForms (Fd.W m)) j B es Xs =
      ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0),
        ∑ i ∈ Finset.range ((j + 2 - d) / 2 + 1),
          coupCoeff q (Fd.a m) ((j + 2 - d) / 2 - i) i * TTa (Fd.W (m + 1)) ((j + 2 - d) / 2 - i) d B es Xs := by
  unfold PjDerivZ
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hd
  obtain ⟨⟨hd1, hd2⟩, hpar⟩ := hd
  have e1 : heatOut (gammaZ K (Fd.W m 0).kernel) (jZ K (Fd.W m 0).kernel)
        (seedZ K H q (actionForms (Fd.W m))) j d =
      fun s => ∑ i ∈ Finset.range ((j + 2 - d) / 2 + 1),
        coupCoeff q (Fd.a m) ((j + 2 - d) / 2 - i) i * actC (Fd.W (m + 1)) ((j + 2 - d) / 2 - i) d s := by
    funext s
    rw [heatOut_eq_jetComb hOut hJ Fd m H hj hjq hd1 hd2 hpar s]
    unfold jetComb
    rw [if_pos ⟨hd1, hd2, hpar⟩, Finset.sum_apply, _root_.sum_apply]
    rfl
  rw [e1, polyDeriv_sum _ _ (fun i => actC (Fd.W (m + 1)) ((j + 2 - d) / 2 - i) d) B es Xs
    fun h i _ => (polyDeriv_actC (Fd.W (m + 1)) _ hd1 hl hL hB es hX).1 h]
  exact Finset.sum_congr rfl fun i _ => by rw [(polyDeriv_actC (Fd.W (m + 1)) _ hd1 hl hL hB es hX).2]

end YMFlow.M2.Proofs.OneStep
