module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.Taylor.Taylor23

/-!
# BackstepM, helper: the polynomial `f̃` with the forms restricted to a set of links (Step 3)

"Let `f̃_k` be the polynomial whose forms are those of `f_k` restricted to the links of `bY`. Then
`f̃_k(A) = f_k(A)`" (12:162) and "`‖f_k - f̃_k‖°_{ν/4} ≤ C e^{-νR/4}`" (12:177). For a finite set `X` of links
of `ℤ⁴`, `zres X P` keeps the kernels of `P` on the tuples of links of `X`:
* it keeps the degree and the symmetry, and does not increase `‖·‖°_ν`;
* it has the value of `P` at every field which vanishes off `X`;
* if every tuple with a link outside `X` has radius at least `R`, then
  `‖P - zres X P‖°_{ν'} ≤ e^{-(ν-ν')R} ‖P‖°_ν` for `ν' ≤ ν`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow
open scoped ENNReal

variable {N : ℕ}

/-- The kernels of `P` restricted to the tuples of links of `X`. -/
@[expose] def zres (X : Finset (Link ℤ)) (P : ZPoly N) : ZPoly N := fun d s =>
  if ∀ i, (s i).1 ∈ X then P d s else 0

theorem zres_degLE (X : Finset (Link ℤ)) {P : ZPoly N} {d : ℕ} (hP : P.DegLE d) :
    (zres X P).DegLE d := by
  intro l hl
  funext s
  simp [zres, hP l hl]

theorem zres_symm (X : Finset (Link ℤ)) {P : ZPoly N} (hP : P.IsSymm) : (zres X P).IsSymm := by
  intro d s σ
  have h : (∀ i, ((s ∘ σ) i).1 ∈ X) ↔ ∀ i, (s i).1 ∈ X :=
    ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  simp only [zres, h, hP d s σ]

/-- The form of a kernel cut off by a condition on its links. -/
theorem toForm_ite {l : ℕ} (F : CKern (Link ℤ) N l) (p : (Fin l → Link ℤ) → Prop) [DecidablePred p]
    (es : Fin l → Link ℤ) :
    CKern.toForm (fun s => if p (fun i => (s i).1) then F s else 0) es =
      if p es then CKern.toForm F es else 0 := by
  by_cases h : p es
  · simp only [CKern.toForm, h, if_true]
  · simp only [CKern.toForm, h, if_false, zero_smul, Finset.sum_const_zero]

theorem toForm_zres (X : Finset (Link ℤ)) (P : ZPoly N) (l : ℕ) (es : Fin l → Link ℤ) :
    CKern.toForm (zres X P l) es = if ∀ i, es i ∈ X then CKern.toForm (P l) es else 0 :=
  toForm_ite (P l) (fun es => ∀ i, es i ∈ X) es

theorem toForm_sub_zres (X : Finset (Link ℤ)) (P : ZPoly N) (l : ℕ) (es : Fin l → Link ℤ) :
    CKern.toForm ((P - zres X P) l) es = if ∀ i, es i ∈ X then 0 else CKern.toForm (P l) es := by
  have h : (P - zres X P) l = fun s => if ¬ ∀ i, (s i).1 ∈ X then P l s else 0 := by
    funext s
    simp only [Pi.sub_apply, zres]
    split_ifs <;> simp
  rw [h, toForm_ite (P l) (fun es => ¬ ∀ i, es i ∈ X) es]
  by_cases h' : ∀ i, es i ∈ X <;> simp [h']

theorem wnorm_zres_le (X : Finset (Link ℤ)) (P : ZPoly N) (ν : ℝ) :
    ZPoly.wnorm ν (zres X P) ≤ ZPoly.wnorm ν P := by
  refine ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun es => ?_
  rw [toForm_zres]
  split_ifs
  · exact le_rfl
  · rw [nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)]
    simp

/-- **The tail** (12:177): `‖P - zres X P‖°_{ν'} ≤ e^{-(ν-ν')R} ‖P‖°_ν` if every tuple with a link outside
`X` has radius at least `R`. -/
theorem wnorm_sub_zres_le (X : Finset (Link ℤ)) (P : ZPoly N) {ν ν' R : ℝ} (hν : ν' ≤ ν)
    (hX : ∀ (l : ℕ) (es : Fin l → Link ℤ), (¬ ∀ i, es i ∈ X) → R ≤ tupleRadius es) :
    ZPoly.wnorm ν' (P - zres X P) ≤
      ENNReal.ofReal (Real.exp (-((ν - ν') * R))) * ZPoly.wnorm ν P := by
  unfold ZPoly.wnorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [toForm_sub_zres]
  split_ifs with h
  · rw [nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)]
    simp
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    gcongr
    have hR := hX l es h
    nlinarith

/-- `f̃(A) = f(A)` at the fields which vanish off `X` (12:162). -/
theorem eval_zres (X : Finset (Link ℤ)) (P : ZPoly N) {A : Field ℤ (Lie N)}
    (hA : ∀ e, e ∉ X → A e = 0) : (zres X P).eval A = P.eval A := by
  unfold ZPoly.eval
  refine tsum_congr fun d => tsum_congr fun s => ?_
  simp only [zres]
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hA _ hi, inner_zero_right])]
    simp

end YMFlow.M2.Proofs.BackstepM
