module

public import YMFlow.M3.Proofs.Retained.CritV
public import YMFlow.M3.Proofs.Retained.TorE
public import YMFlow.Lib.Taylor.RY1

/-!
# x.retained, stage D13: the derivatives of `log det` of a Hessian

`nM e F x`: the Hessian of `F` in the directions `e`. `ldF1`, `ldF2`: the first and second derivatives of `log det` of it at `0` as traces
of its inverse with the third and fourth derivatives of `F`. `inv_c2`: the entries of the inverse of a family are as smooth as the family.
`tr_emb`: a trace over a part of the labels is the trace over all labels of the matrices extended by `0`.
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix
open YMFlow.Lib.Ward
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr

section Gen

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [DecidableEq ι]

section Mat

variable {M : X → Matrix ι ι ℝ} (hM : ∀ i j, ContDiffAt ℝ 2 (fun x => M x i j) 0) (h0 : 0 < (M 0).det)

include h0

omit [NormedSpace ℝ X] in
theorem nrm_one : (M 0)⁻¹ * M 0 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0.ne')

include hM

theorem nrm_sm (i j : ι) : ContDiffAt ℝ 2 (fun x => ((M 0)⁻¹ * M x) i j) 0 := by
  have := h0
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (hM k j)

/-- `log det M = log det(M(0)⁻¹M) + log det M(0)`. -/
theorem nrm_log : (fun x => Real.log (M x).det) =ᶠ[𝓝 0] fun x => Real.log ((M 0)⁻¹ * M x).det + Real.log (M 0).det := by
  have hc := (YMFlow.Lib.Taylor.contDiffAt_det hM).continuousAt
  filter_upwards [hc.eventually_ne h0.ne'] with x hx
  have h1 : ((M 0)⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 h0.ne')).ne_zero
  rw [Matrix.det_mul, Real.log_mul h1 hx, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]; ring

theorem nrm_d1 (i j : ι) (v : X) : fderiv ℝ (fun x => ((M 0)⁻¹ * M x) i j) 0 v = ∑ k, (M 0)⁻¹ i k * fderiv ℝ (fun x => M x k j) 0 v := by
  have := h0
  have hd : ∀ k, HasFDerivAt (fun x => (M 0)⁻¹ i k * M x k j) ((M 0)⁻¹ i k • fderiv ℝ (fun x => M x k j) 0) 0 := fun k =>
    ((hM k j).differentiableAt (by norm_num)).hasFDerivAt.const_mul _
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hd k
  simp only [Matrix.mul_apply]
  rw [h.fderiv, _root_.sum_apply]
  rfl

theorem nrm_d2 (i j : ι) (v w : X) : D2 (fun x => ((M 0)⁻¹ * M x) i j) 0 v w = ∑ k, (M 0)⁻¹ i k * D2 (fun x => M x k j) 0 v w := by
  have e : (fun x => fderiv ℝ (fun x => ((M 0)⁻¹ * M x) i j) x w) =ᶠ[𝓝 0] fun x => ∑ k, (M 0)⁻¹ i k * fderiv ℝ (fun x => M x k j) x w := by
    have h1 : ∀ᶠ x in 𝓝 (0 : X), ∀ k, ContDiffAt ℝ 2 (fun x => M x k j) x := eventually_all.2 fun k => (hM k j).eventually (by norm_num)
    filter_upwards [h1] with x h1
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => ((h1 k).differentiableAt (by norm_num)).hasFDerivAt.const_mul ((M 0)⁻¹ i k)
    simp only [Matrix.mul_apply]
    rw [h.fderiv, _root_.sum_apply]
    rfl
  rw [← L1 (nrm_sm hM h0 i j) v, e.fderiv_eq]
  have hd : ∀ k, HasFDerivAt (fun x => (M 0)⁻¹ i k * fderiv ℝ (fun x => M x k j) x w)
      ((M 0)⁻¹ i k • fderiv ℝ (fun x => fderiv ℝ (fun x => M x k j) x w) 0) 0 := fun k =>
    (((sm_df (n := 0) (sm_fd (hM k j))).clm_apply (differentiableAt_const w)).hasFDerivAt).const_mul _
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hd k).fderiv, _root_.sum_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg ((M 0)⁻¹ i k * ·) (L1 (hM k j) v)

/-- **The first derivative of `log det`.** -/
theorem ld1 (v : X) : fderiv ℝ (fun x => Real.log (M x).det) 0 v = ∑ i, ∑ j, (M 0)⁻¹ i j * fderiv ℝ (fun x => M x j i) 0 v := by
  have h := YMFlow.Lib.Taylor.logdet_one (nrm_sm hM h0) (nrm_one h0) v
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h
  rw [(nrm_log hM h0).fderiv_eq, fderiv_add_const, h]
  exact Finset.sum_congr rfl fun i _ => nrm_d1 hM h0 i i v

/-- **The second derivative of `log det`.** -/
theorem ld2 (v w : X) : D2 (fun x => Real.log (M x).det) 0 v w = ∑ i, ∑ j, (M 0)⁻¹ i j * D2 (fun x => M x j i) 0 v w -
    ∑ i, ∑ j, (∑ k, (M 0)⁻¹ i k * fderiv ℝ (fun x => M x k j) 0 v) * ∑ k, (M 0)⁻¹ j k * fderiv ℝ (fun x => M x k i) 0 w := by
  have h := YMFlow.Lib.Taylor.logdet_two (nrm_sm hM h0) (nrm_one h0) v w
  simp only [iteratedFDeriv_two_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : fderiv ℝ (fun x => Real.log (M x).det) =ᶠ[𝓝 0] fderiv ℝ fun x => Real.log ((M 0)⁻¹ * M x).det := by
    refine (nrm_log hM h0).fderiv.trans (Eventually.of_forall fun x => ?_)
    exact fderiv_add_const _
  unfold D2
  rw [e.fderiv_eq, h]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => nrm_d2 hM h0 i i v w) ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (nrm_d1 hM h0 i j v) (nrm_d1 hM h0 j i w)

/-- The inverse of a family. -/
theorem inv_sm (i j : ι) : ContDiffAt ℝ 2 (fun x => (M x)⁻¹ i j) 0 := by
  have e : (fun x => (M x)⁻¹ i j) = fun x => ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rw [e]
  refine ((YMFlow.Lib.Taylor.contDiffAt_det hM).inv h0.ne').mul (YMFlow.Lib.Taylor.contDiffAt_det fun a b => ?_)
  by_cases h : a = j
  · subst h; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne h]; exact hM a b

end Mat

/-- The Hessian of `F` in the directions `e`. -/
def nM (e : ι → X) (F : X → ℝ) (x : X) : Matrix ι ι ℝ := fun i j => D2 F x (e j) (e i)

variable {e : ι → X} {F : X → ℝ} (hF : ContDiffAt ℝ (4 : ℕ) F 0) (h0 : 0 < (nM e F 0).det)

include hF

omit [Fintype ι] [DecidableEq ι] in
theorem nM_sm (i j : ι) : ContDiffAt ℝ 2 (fun x => nM e F x i j) 0 :=
  ((sm_fd (n := 2) (sm_fd (n := 3) hF)).clm_apply contDiffAt_const).clm_apply contDiffAt_const

omit [Fintype ι] [DecidableEq ι] in
theorem nM_d1 (i j : ι) (v : X) : fderiv ℝ (fun x => nM e F x i j) 0 v = D3 F 0 v (e j) (e i) := L1' (sm_le hF (by norm_num)) v (e j)

omit [Fintype ι] [DecidableEq ι] in
theorem nM_d2 (i j : ι) (v w : X) : D2 (fun x => nM e F x i j) 0 v w = D4 F 0 v w (e j) (e i) := by
  have e1 : (fun x => fderiv ℝ (fun x => nM e F x i j) x w) =ᶠ[𝓝 0] fun x => D3 F x w (e j) (e i) := by
    filter_upwards [hF.eventually (by simp)] with x hx
    exact L1' (sm_le hx (by norm_num)) w (e j)
  rw [← L1 (nM_sm hF i j) v, e1.fderiv_eq, L1'' hF]

include h0

/-- **The first derivative of `log det F''`.** -/
theorem ldF1 (v : X) : fderiv ℝ (fun x => Real.log (nM e F x).det) 0 v = ∑ i, ∑ j, (nM e F 0)⁻¹ i j * D3 F 0 v (e i) (e j) := by
  rw [ld1 (nM_sm hF) h0]
  simp only [nM_d1 hF]

/-- **The second derivative of `log det F''`.** -/
theorem ldF2 (v w : X) : D2 (fun x => Real.log (nM e F x).det) 0 v w = ∑ i, ∑ j, (nM e F 0)⁻¹ i j * D4 F 0 v w (e i) (e j) -
    ∑ i, ∑ j, (∑ k, (nM e F 0)⁻¹ i k * D3 F 0 v (e j) (e k)) * ∑ k, (nM e F 0)⁻¹ j k * D3 F 0 w (e i) (e k) := by
  rw [ld2 (nM_sm hF) h0]
  simp only [nM_d1 hF, nM_d2 hF]

end Gen

/-! ## Traces over a part of the labels -/

section Emb

/-- A matrix extended by `0`. -/
def emb {ι J : Type} (j : ι → J) (C : ι → ι → T3) : J → J → T3 := fun a b => if h : (∃ i, j i = a) ∧ ∃ i, j i = b then C h.1.choose h.2.choose else 0

variable {ι J : Type} [Fintype ι] [Fintype J] {j : ι → J} (hj : Function.Injective j)

include hj

omit [Fintype ι] [Fintype J] in
theorem emb_in (C : ι → ι → T3) (i k : ι) : emb j C (j i) (j k) = C i k := by
  have h : (∃ i', j i' = j i) ∧ ∃ i', j i' = j k := ⟨⟨i, rfl⟩, ⟨k, rfl⟩⟩
  unfold emb
  rw [dif_pos h, hj h.1.choose_spec, hj h.2.choose_spec]

omit [Fintype ι] [Fintype J] hj in
theorem emb_l (C : ι → ι → T3) {a : J} (h : a ∉ Set.range j) (b : J) : emb j C a b = 0 := dif_neg fun h' => h h'.1

omit [Fintype ι] [Fintype J] hj in
theorem emb_r (C : ι → ι → T3) (a : J) {b : J} (h : b ∉ Set.range j) : emb j C a b = 0 := dif_neg fun h' => h h'.2

theorem mm_emb (C : ι → ι → T3) (X : J → J → T3) (i : ι) (b : J) : mm (emb j C) X (j i) b = ∑ k, C i k * X (j k) b := by
  unfold mm
  rw [tsum_fintype]
  refine (Fintype.sum_of_injective j hj _ _ (fun k hk => by rw [emb_r C _ hk, zero_mul]) fun k => ?_).symm
  rw [emb_in hj]

omit [Fintype ι] hj in
theorem mm_emb0 (C : ι → ι → T3) (X : J → J → T3) {a : J} (h : a ∉ Set.range j) (b : J) : mm (emb j C) X a b = 0 := by
  unfold mm
  rw [tsum_fintype]
  exact Finset.sum_eq_zero fun k _ => by rw [emb_l C h, zero_mul]

/-- **The trace with one line.** -/
theorem tr_emb (C : ι → ι → T3) (X : J → J → T3) : tr (mm (emb j C) X) = ∑ i, ∑ k, C i k * X (j k) (j i) := by
  unfold tr
  rw [tsum_fintype]
  refine (Fintype.sum_of_injective j hj _ _ (fun k hk => mm_emb0 C X hk _) fun i => ?_).symm
  rw [mm_emb hj]

/-- **The trace with two lines.** -/
theorem tr_emb2 (C : ι → ι → T3) (X Y : J → J → T3) : tr (mm (mm (mm (emb j C) X) (emb j C)) Y) =
    ∑ i, ∑ l, (∑ k, C i k * X (j k) (j l)) * ∑ k, C l k * Y (j k) (j i) := by
  have e : mm (mm (mm (emb j C) X) (emb j C)) Y = mm (mm (emb j C) X) (mm (emb j C) Y) := by
    funext a b
    unfold mm
    simp only [tsum_fintype, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [e]
  unfold tr
  rw [tsum_fintype]
  refine (Fintype.sum_of_injective j hj _ _ (fun k hk => ?_) fun i => ?_).symm
  · unfold mm; rw [tsum_fintype]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show (∑' b, emb j C k b * X b l) = 0 from mm_emb0 C X hk l, zero_mul]
  · show _ = ∑' l, mm (emb j C) X (j i) l * mm (emb j C) Y l (j i)
    rw [tsum_fintype]
    refine Fintype.sum_of_injective j hj _ _ (fun k hk => ?_) fun l => ?_
    · rw [mm_emb0 C Y hk, mul_zero]
    · rw [mm_emb hj, mm_emb hj]

end Emb

end YMFlow.M3.Proofs.Retained
