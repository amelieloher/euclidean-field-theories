module

public import YMFlow.Lib.Taylor.PJ1
public import YMFlow.M2.Proofs.LocalExp.Eval

/-!
# p.local: the polynomials `P_{0,j}` (Steps 2 and 6)

`toForm_P0`: the form of `P_{0,j}` is `D^jF(1)/j!`; `P0_eval`: `P_{0,j}(A) = D^jF(1)[A,…,A]/j!`.
-/

public section

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ}

section P0

variable {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}

/-- The Taylor kernel of degree `j` of `A ↦ F(exp A)` is the coordinate kernel of `D^jF(1)/j!`. -/
theorem tk_coordZ (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (j : ℕ) : taylorKernelZ (fun A => F (expField A)) j =
      ((j.factorial : ℝ)⁻¹ • derivForm F X j).coordZ := by
  funext s
  have e : ((j.factorial : ℝ)⁻¹ • derivForm F X j).coordZ s = (j.factorial : ℝ)⁻¹ *
      derivForm F X j (fun i => (s i).1) (fun i => lieBasis N (s i).2) := rfl
  rw [e, YMFlow.Lib.Taylor.derivForm_apply_LocalFn]
  split_ifs with h
  · rw [tk_eq F X hDep hCk]
    congr 2
    funext i x
    by_cases hx : x = ⟨(s i).1, h i⟩
    · subst hx; simp [wX]
    · have hx' : x.1 ≠ (s i).1 := fun h' => hx (Subtype.ext h')
      simp [wX, Pi.single_eq_of_ne hx', Pi.single_eq_of_ne hx]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [tk_off F X hDep hCk j s i hi, mul_zero]

/-- The forms of `P_{0,j}`. -/
theorem toForm_P0 (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (j l : ℕ) : CKern.toForm (P0 F j l) =
      if l = j then (l.factorial : ℝ)⁻¹ • derivForm F X l else 0 := by
  unfold P0
  split_ifs with h
  · rw [tk_coordZ hDep hCk, toForm_coordZ]
  · exact YMFlow.Lib.Taylor.toForm_zero

/-- `P_{0,j}(A) = D^jF(1)[A,…,A]/j!`. -/
theorem P0_eval (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (j : ℕ) {A : Field ℤ (Lie N)} (hA : {e | A e ≠ 0}.Finite) :
    (P0 F j).eval A = (j.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ j (chart F X 1) 0 (fun _ => fun f : X => A f.1) := by
  have hg := P0_good F X hDep hCk j
  obtain ⟨ν, hν, hn⟩ := hg.2.2
  have hne := ne_top_of_le_ne_top hn (YMFlow.Lib.Taylor.wnorm_toPoly _ hg.1 hg.2.1 ν)
  have h1 := eval_toZ (YMFlow.Lib.Taylor.toPoly (P0 F j) hg.1 hg.2.1) hν.le hne hA
  rw [toZ_toPoly] at h1
  rw [h1, YMFlow.Lib.Taylor.iteratedFDeriv_chart_eq]
  unfold Poly.eval
  have hc : ∀ l, (YMFlow.Lib.Taylor.toPoly (P0 F j) hg.1 hg.2.1).coef l =
      if l = j then (l.factorial : ℝ)⁻¹ • derivForm F X l else 0 := toForm_P0 hDep hCk j
  rw [Finset.sum_eq_single j]
  · rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin j => X)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun es _ => ?_
      rw [hc, if_pos rfl]; rfl
    · intro es hes
      rw [hc, if_pos rfl]
      have : ¬ ∀ i, es i ∈ X := fun h => hes (Fintype.mem_piFinset.2 h)
      show (j.factorial : ℝ)⁻¹ * derivForm F X j es (fun i => A (es i)) = 0
      rw [YMFlow.Lib.Taylor.derivForm_apply_LocalFn, dif_neg this, mul_zero]
  · intro l _ hl
    rw [hc, if_neg hl]
    exact (tsum_congr fun es => rfl).trans tsum_zero
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) h

end P0

end YMFlow.M2.Proofs.LocalExp
