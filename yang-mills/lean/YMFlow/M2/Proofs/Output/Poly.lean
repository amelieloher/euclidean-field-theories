module

public import YMFlow.M2.Statements.Heat
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import YMFlow.Lib.Taylor.Taylor23

/-!
# The torus coefficients `P_j` are polynomials

By x.heatgauss `PartP`, `P^Λ_j = PT_j`, for `j ≥ 1` a sum over the degrees `d ∈ D_j = {1 ≤ d ≤ j+2, d ≡ j}` of
homogeneous polynomials `polyK (G'^Λ_{·,d})` of degree `d`; `P^Λ_0` is a quadratic form. So `P^Λ_j` is smooth, and
its derivatives at `0` of an order `l ∉ D_j` vanish (homogeneity: `x ↦ 2x` multiplies the `l`-th derivative by
`2^l` and the function by `2^d`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem evalFin_eq_polyK {Co : Type} [Fintype Co] [DecidableEq Co] {d : ℕ} (F : CKern Co N d)
    (B : Co → Lie N) : F.evalFin (Finsupp.equivFunOnFinite.symm B) = Lib.Taylor.formE F B := by
  unfold CKern.evalFin Lib.Taylor.formE
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
  rw [Fintype.mem_piFinset] at hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  rw [Finsupp.notMem_support_iff] at hi
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp
  · simp only [Finsupp.coe_equivFunOnFinite_symm] at hi ⊢
    rw [hi, inner_zero_right]

theorem contDiff_polyK {Co : Type} [Fintype Co] {d : ℕ} (F : CKern Co N d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun B : Co → Lie N => Lib.Taylor.formE F B) := by
  unfold Lib.Taylor.formE
  refine ContDiff.sum fun c _ => ContDiff.sum fun α _ => contDiff_const.mul ?_
  exact contDiff_prod fun i _ => contDiff_const.inner ℝ (contDiff_apply ℝ (Lie N) (c i))

/-- The derivatives at `0` of a smooth function homogeneous of degree `d` vanish in the orders `l ≠ d`. -/
theorem iteratedFDeriv_homog_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {d l : ℕ} (hg : ContDiff ℝ l g) (hh : ∀ x, g ((2 : ℝ) • x) = 2 ^ d * g x) (hl : l ≠ d) :
    iteratedFDeriv ℝ l g 0 = 0 := by
  set L : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E
  have h1 : g ∘ L = fun x => (2 : ℝ) ^ d • g x := by
    funext x
    simp only [Function.comp_apply, L, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    exact hh x
  have h2 := L.iteratedFDeriv_comp_right hg (0 : E) (i := l) le_rfl
  rw [h1, iteratedFDeriv_const_smul_apply' hg.contDiffAt, map_zero] at h2
  set D := iteratedFDeriv ℝ l g 0
  have h3 : (2 : ℝ) ^ d • D = (2 : ℝ) ^ l • D := by
    rw [h2]
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
      L, ContinuousLinearMap.id_apply]
    rw [D.map_smul_univ (fun _ => (2 : ℝ)) v]
    simp [Finset.prod_const]
  have h4 : ((2 : ℝ) ^ d - (2 : ℝ) ^ l) • D = 0 := by rw [sub_smul, h3, sub_self]
  have h5 : (2 : ℝ) ^ d - (2 : ℝ) ^ l ≠ 0 := by
    intro h
    exact hl ((pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)) (sub_eq_zero.1 h)).symm
  exact (smul_eq_zero.1 h4).resolve_left h5

/-- The line `t ↦ Σ_i t_i v_i`. -/
def lineL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ} (v : Fin l → E) :
    (Fin l → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)

theorem lineL_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ} (v : Fin l → E)
    (t : Fin l → ℝ) : lineL v t = ∑ i, t i • v i := by
  simp [lineL]

/-- A homogeneous smooth function along a line: the derivatives at `0` of other orders vanish. -/
theorem iteratedFDeriv_line_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ℝ}
    {d l : ℕ} (hP : ContDiff ℝ l P) (hh : ∀ x, P ((2 : ℝ) • x) = 2 ^ d * P x) (hl : l ≠ d)
    (v : Fin l → E) :
    iteratedFDeriv ℝ l (fun t : Fin l → ℝ => P (∑ i, t i • v i)) 0 = 0 := by
  have e : (fun t : Fin l → ℝ => P (∑ i, t i • v i)) = P ∘ lineL v := by
    funext t; simp [lineL_apply]
  rw [e]
  refine iteratedFDeriv_homog_eq_zero (hP.comp (lineL v).contDiff) (fun t => ?_) hl
  simp only [Function.comp_apply, map_smul]
  exact hh _

/-! ## The torus `P_j` -/

/-- The degrees of `P_j`, `j ≥ 1`. -/
def degSet (j : ℕ) : Finset ℕ := (Icc 1 (j + 2)).filter fun d => (j + 2 - d) % 2 = 0

/-- `P^Λ_j`, `j ≥ 1`, as a sum of homogeneous polynomials (x.heatgauss `PartP`). -/
theorem torusPj_eq_sum (K : Construction N ε) (hP : _root_.YMFlow.M2.HeatGauss.PartP K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc : ℕ+)
    (hcl : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) {j : ℕ} (hj : j ≠ 0)
    (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H (K.fineSide Lc) j B = ∑ d ∈ degSet j, ((d.factorial : ℝ))⁻¹ *
      Lib.Taylor.formE (heatOut (gammaTor K (W 0).kernel Lc (K.fineSide Lc)) (jTor K (W 0).kernel Lc (K.fineSide Lc))
        (seedT K H q (actionForms W) Lc (K.fineSide Lc)) j d) B := by
  rw [← hP c Cj q W H Lc (K.fineSide Lc) hcl rfl j B, PT, if_neg hj, heatP]
  simp only [evalFin_eq_polyK, degSet]

theorem torusPj_zero_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lc : ℕ+} (Lf : ℕ+) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H Lf 0 B =
      (1 / 2) * ∑ f, ∑ f', torusKprime K (W 0) Lc Lf f f' * inner ℝ (B f) (B f') := by
  simp [torusPj]

theorem contDiff_torusPj_zero (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lc : ℕ+} (Lf : ℕ+) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun B : Field (Torus Lc) (Lie N) => torusPj K W H Lf 0 B) := by
  simp only [torusPj_zero_eq]
  refine contDiff_const.mul (ContDiff.sum fun f _ => ContDiff.sum fun f' _ => contDiff_const.mul ?_)
  exact (contDiff_apply ℝ (Lie N) f).inner ℝ (contDiff_apply ℝ (Lie N) f')

theorem torusPj_zero_smul (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lc : ℕ+} (Lf : ℕ+) (r : ℝ) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H Lf 0 (r • B) = r ^ 2 * torusPj K W H Lf 0 B := by
  simp only [torusPj_zero_eq, Pi.smul_apply, inner_smul_left, inner_smul_right, mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
  simp only [RCLike.conj_to_real]
  ring

/-- `P^Λ_j` is smooth. -/
theorem contDiff_torusPj (K : Construction N ε) (hP : _root_.YMFlow.M2.HeatGauss.PartP K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc : ℕ+)
    (hcl : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) (j : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun B : Field (Torus Lc) (Lie N) => torusPj K W H (K.fineSide Lc) j B) := by
  rcases eq_or_ne j 0 with rfl | hj
  · exact contDiff_torusPj_zero K W H _
  · simp only [torusPj_eq_sum K hP W H Lc hcl hj]
    exact ContDiff.sum fun d _ => contDiff_const.mul (contDiff_polyK _)

theorem torusPj_at_zero (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lc : ℕ+} (Lf : ℕ+) (j : ℕ) :
    torusPj K W H Lf j (0 : Field (Torus Lc) (Lie N)) = 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [torusPj]
  · simp [torusPj, hj]

/-- The orders `l` of the derivatives which `P_j` can have at `0` (those of `seriesForms`). -/
def Matches (j l : ℕ) : Prop := 1 ≤ l ∧ l ≤ j + 2 ∧ (j + 2 - l) % 2 = 0

theorem mem_degSet {j l : ℕ} : l ∈ degSet j ↔ Matches j l := by
  simp [degSet, Matches, and_assoc]

theorem iteratedFDeriv_sum_eq_zero {ι : Type} {l : ℕ} (s : Finset ι) (g : ι → (Fin l → ℝ) → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ l (g i)) (h0 : ∀ i ∈ s, iteratedFDeriv ℝ l (g i) 0 = 0) :
    iteratedFDeriv ℝ l (fun t => ∑ i ∈ s, g i t) 0 = 0 := by
  rw [iteratedFDeriv_fun_sum_apply fun i hi => (hg i hi).contDiffAt]
  exact Finset.sum_eq_zero h0

/-- **The derivatives of `P^Λ_j` at `0` of the other orders vanish.** -/
theorem iteratedFDeriv_torusPj_eq_zero (K : Construction N ε) (hP : _root_.YMFlow.M2.HeatGauss.PartP K)
    {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (Lc : ℕ+)
    (hcl : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (W 0).kernel) {j l : ℕ} (hl : ¬ Matches j l)
    (v : Fin l → Field (Torus Lc) (Lie N)) :
    iteratedFDeriv ℝ l (fun t : Fin l → ℝ => torusPj K W H (K.fineSide Lc) j (∑ i, t i • v i)) 0 = 0 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · ext v'
    simp [torusPj_at_zero]
  rcases eq_or_ne j 0 with rfl | hj
  · refine iteratedFDeriv_line_eq_zero (d := 2) (contDiff_torusPj_zero K W H _)
      (fun x => torusPj_zero_smul K W H _ 2 x) ?_ v
    rintro rfl
    exact hl ⟨by norm_num, by norm_num, by norm_num⟩
  · set F : (d : ℕ) → CKern (Link (Torus Lc)) N d := fun d =>
      heatOut (gammaTor K (W 0).kernel Lc (K.fineSide Lc)) (jTor K (W 0).kernel Lc (K.fineSide Lc))
        (seedT K H q (actionForms W) Lc (K.fineSide Lc)) j d with hF
    have e : (fun t : Fin l → ℝ => torusPj K W H (K.fineSide Lc) j (∑ i, t i • v i)) =
        fun t => ∑ d ∈ degSet j, ((d.factorial : ℝ))⁻¹ * Lib.Taylor.formE (F d) (∑ i, t i • v i) := by
      funext t; rw [torusPj_eq_sum K hP W H Lc hcl hj]
    rw [e]
    clear_value F
    have hcd : ∀ d, ContDiff ℝ l (fun t : Fin l → ℝ => Lib.Taylor.formE (F d) (∑ i, t i • v i)) := by
      intro d
      have h := (contDiff_polyK (F d) (n := l)).comp (lineL v).contDiff
      simpa [Function.comp_def, lineL_apply] using h
    refine iteratedFDeriv_sum_eq_zero (degSet j)
      (fun d t => ((d.factorial : ℝ))⁻¹ * Lib.Taylor.formE (F d) (∑ i, t i • v i))
      (fun d _ => contDiff_const.mul (hcd d)) fun d hd => ?_
    refine iteratedFDeriv_line_eq_zero (d := d) (contDiff_const.mul (contDiff_polyK _))
      (fun x => by rw [Lib.Taylor.formE_smul]; ring) ?_ v
    rintro rfl
    exact hl (mem_degSet.1 hd)

end YMFlow.M2.Proofs.Output
