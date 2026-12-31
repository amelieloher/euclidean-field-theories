module

public import YMFlow.M3.Proofs.PolyGen.Pp

/-!
# l.polygen, helper: `ℳ̇𝒦 = 0`

`ℳ̇𝒦 = ℳ̇𝒫𝒫 - ℳ̇𝒟𝒟`; both are multiples of `Aⁿ` (helpers Pp, Dd). At order `0` both vanish (`ℳ̇⁰ = 0`), at
order `1` both vanish (`(e_i^⊥)_i = 0` and the moments), at order `2` the two scalars agree: a polynomial
identity in the coordinates of `x` and `e''`, one for each direction of `e''`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.PolyGen

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem dsc_zero (x z : Pt ℤ) (s : ℝ) : dsc 0 x z s = 0 := by
  simp [dsc, Lib.Critical.ec]

theorem dsc_one (x z : Pt ℤ) (s : ℝ) : dsc 1 x z s = 0 := by
  simp [dsc, Lib.Critical.ec, Lib.Critical.pp, Lib.Critical.m1, Lib.Critical.perpV_apply, Lib.Critical.midpt_apply, ptR, unit, Pi.single_apply, Pi.sub_apply,
    Fin.sum_univ_four]

/-- **The scalar identity at order `2`.** -/
theorem psc_eq (x : Pt ℤ) (e'' : Link ℤ) :
    psc x e'' = dsc 2 x e''.tgt (-Lib.Taylor.theta e'') - dsc 2 x e''.1 (Lib.Taylor.theta e'') := by
  obtain ⟨z, j⟩ := e''
  fin_cases j <;>
    simp [psc, tpr, tq, dsc, Lib.Critical.ec, Lib.Critical.rr, Lib.Critical.pp, Lib.Critical.qq, Lib.Misc.kU, Lib.Critical.m1, Lib.Critical.m2, esq, Lib.Misc.dot, sev, vp, Fin.sum_univ_four, Lib.Critical.perpV_apply,
      Lib.Critical.midpt_apply, Lib.Critical.theta_eq, ptR, Link.tgt, unit, Pi.single_apply, Pi.sub_apply, Lib.Misc.OmegaM_apply] <;> ring

/-- **`ℳ̇𝒦 = 0`**, from the moments of x.spin. -/
theorem MK_zero (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (H0 : ∀ f, Lib.Series.MomH0 W X f)
    (H1 : ∀ f, Lib.Series.MomH1 W X f) : (MdotKer X).mul (Kker W X) = 0 := by
  funext n x e''
  rw [Lib.Critical.Kker_split W hX, Lib.Series.mul_sub_eq _ _ _ (Lib.Critical.mulSummable_MP W hX) (Lib.Critical.mulSummable_MD X), MD_eq]
  have p0 : (MdotKer X).mul (Lib.Critical.PPk W X) 0 x e'' -
      (dsc ((0 : Fin 3) : ℕ) x e''.tgt (-Lib.Taylor.theta e'') - dsc ((0 : Fin 3) : ℕ) x e''.1 (Lib.Taylor.theta e'')) •
        adMat X ^ ((0 : Fin 3) : ℕ) = 0 := by
    rw [MP_zero]
    simp [dsc_zero]
  have p1 : (MdotKer X).mul (Lib.Critical.PPk W X) 1 x e'' -
      (dsc ((1 : Fin 3) : ℕ) x e''.tgt (-Lib.Taylor.theta e'') - dsc ((1 : Fin 3) : ℕ) x e''.1 (Lib.Taylor.theta e'')) •
        adMat X ^ ((1 : Fin 3) : ℕ) = 0 := by
    rw [MP_one hX x e'' (H0 e'')]
    simp [dsc_one]
  have p2 : (MdotKer X).mul (Lib.Critical.PPk W X) 2 x e'' -
      (dsc ((2 : Fin 3) : ℕ) x e''.tgt (-Lib.Taylor.theta e'') - dsc ((2 : Fin 3) : ℕ) x e''.1 (Lib.Taylor.theta e'')) •
        adMat X ^ ((2 : Fin 3) : ℕ) = 0 := by
    rw [MP_two hX x e'' (H0 e'') (H1 e''), psc_eq]
    simp
  fin_cases n
  · exact p0
  · exact p1
  · exact p2

end YMFlow.M3.Proofs.PolyGen
