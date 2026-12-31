module

public import YMFlow.Lib.Haar.PJ1
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.M2.Proofs.BackstepM.PolyBd
public import YMFlow.M2.Proofs.BackstepM.Step3

/-!
# BackstepM, helper: continuity and measurability of the polynomials

The value of `zres X P` (finite `X`, finite degree) is a polynomial in finitely many coordinates, so it is a
continuous function of the field; hence `P(B_{m'})` and `𝒮P(B_{m'+1})` are Borel functions of the fields, and
`V ↦ ⟨f̃⟩(V)` is Borel (M1 CondLaw (a)). Also the scaling of the estimate of Step 3.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The value of `zres X P` is a continuous function of the field. -/
theorem continuous_zres (X : Finset (Link ℤ)) {P : ZPoly N} {D : ℕ} (hd : P.DegLE D) :
    Continuous fun A : Field ℤ (Lie N) => (zres X P).eval A := by
  classical
  have h : ∀ A : Field ℤ (Lie N), (zres X P).eval A = ∑ m ∈ Finset.range (D + 1),
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => X ×ˢ (Finset.univ : Finset (LieIdx N))),
        zres X P m w * ∏ j, inner ℝ (lieBasis N (w j).2) (if (w j).1 ∈ X then A (w j).1 else 0) := by
    intro A
    rw [eval_zres_congr X P (A' := fun e => if e ∈ X then A e else 0) fun e he => by simp [he]]
    refine YMFlow.Lib.Taylor.eval_polyRep (zres_degLE X hd) (X ×ˢ Finset.univ) _ fun x hx => ?_
    have hx' : x.1 ∉ X := fun h => hx (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
    simp [YMFlow.Lib.Taylor.coord, hx']
  simp_rw [h]
  refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun w _ =>
    continuous_const.mul (continuous_finsetProd _ fun j _ => continuous_const.inner ?_)
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- `U ↦ Q(B_{m'}(U))` is Borel. -/
theorem measurable_eval_Bfield {L : ℕ+} {c₁ : ℝ} (hc : LogRadius N c₁) (β : ℝ) (X₀ : Lie N) (R : ℕ)
    {Q : ZPoly N} {D : ℕ} (hd : Q.DegLE D) :
    Measurable fun U : Field (Torus L) (SU N) => Q.eval (Bfield β c₁ X₀ R U) := by
  have h : (fun U : Field (Torus L) (SU N) => Q.eval (Bfield β c₁ X₀ R U)) =
      fun U => (zres (boxLinks R) Q).eval (Bfield β c₁ X₀ R U) := by
    funext U
    exact (eval_zres _ _ fun e he => Bfield_of_not_box β c₁ X₀ U fun h => he (mem_boxLinks.2 h)).symm
  rw [h]
  exact (continuous_zres (boxLinks R) hd).measurable.comp (YMFlow.Lib.Haar.measurable_Bfield hc β X₀ R)

section

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ}

/-- `V ↦ Q(B)` is Borel for the coarse field of the setting, read on the box. -/
theorem measurable_eval_boxField (hc : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ 10)
    {Q : ZPoly N} {D : ℕ} (hd : Q.DegLE D) :
    Measurable fun V : Field (Torus (F.side (m + 1))) (SU N) => Q.eval (boxField S.RY (S.Bfld V)) := by
  have h : (fun V : Field (Torus (F.side (m + 1))) (SU N) => Q.eval (boxField S.RY (S.Bfld V))) =
      fun V => (zres (boxLinks S.RY) Q).eval (periodic (F.side (m + 1)) (S.Bfld V)) := by
    funext V
    rw [← eval_zres (boxLinks S.RY) Q fun e he => boxField_of_not _ fun h => he (mem_boxLinks.2 h)]
    exact eval_zres_congr _ _ fun e he => boxField_of _ (mem_boxLinks.1 he)
  rw [h]
  refine (continuous_zres (boxLinks S.RY) hd).measurable.comp (measurable_pi_lambda _ fun e => ?_)
  exact (measurable_pi_apply _).comp (measurable_Bfld hc S)

/-- The fine field enters `f̃` continuously. -/
theorem continuous_zres_periodic (X : Finset (Link ℤ)) {P : ZPoly N} {D : ℕ} (hd : P.DegLE D) (L : ℕ+) :
    Continuous fun A : Field (Torus L) (Lie N) => (zres X P).eval (periodic L A) :=
  (continuous_zres X hd).comp (continuous_pi fun _ => continuous_apply _)

theorem avgIntegrable_zres (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ 10)
    (X : Finset (Link ℤ)) {P : ZPoly N} {D : ℕ} (hd : P.DegLE D) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    AvgIntegrable S (fun A _ => (zres X P).eval (periodic (F.side m) A)) V :=
  avgIntegrable_of_continuous hc hχ S V (continuous_zres_periodic X hd _)

/-- The cut-off integrand of `⟨f̃⟩`, as a function of the pair of fields. -/
theorem measurable_cut_zres (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ 10)
    (X : Finset (Link ℤ)) {P : ZPoly N} {D : ℕ} (hd : P.DegLE D) :
    Measurable fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) =>
      S.chi p.1 p.2 • (zres X P).eval (periodic (F.side m) (S.Afld p.1 p.2)) := by
  have h2 := (continuous_zres_periodic X hd (F.side m)).measurable.comp (measurable_Afld_joint hc S)
  exact (measurable_chi_joint hc hχ.1.continuous S).smul h2

theorem cut_zres_le (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ 10)
    (X : Finset (Link ℤ)) {P : ZPoly N} {D : ℕ} (hd : P.DegLE D)
    (hS : P.IsSymm) {ν : ℝ} (hν : 0 ≤ ν) (hP : ZPoly.wnorm ν P ≠ ⊤)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    |S.chi U V • (zres X P).eval (periodic (F.side m) (S.Afld U V))| ≤
      (ZPoly.wnorm ν (zres X P)).toReal * (1 + 2 * |S.s⁻¹|) ^ D := by
  have hz : ZPoly.wnorm ν (zres X P) ≠ ⊤ := ne_top_of_le_ne_top hP (wnorm_zres_le X P ν)
  have h1 : |(zres X P).eval (periodic (F.side m) (S.Afld U V))| ≤
      (ZPoly.wnorm ν (zres X P)).toReal * (1 + 2 * |S.s⁻¹|) ^ D :=
    zeval_le (zres_degLE X hd) (zres_symm X hS) hν ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hz).ge fun e => norm_Afld_le hc S _ _ _
  rw [smul_eq_mul, abs_mul, abs_of_nonneg (YMFlow.Lib.Misc.chi_nonneg hχ S U V)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (YMFlow.Lib.Misc.chi_le_one hχ S U V)).trans h1

/-- M1 CondLaw (a): the `P̃_V`-average of a bounded Borel function of the two fields is Borel in `V`. -/
theorem measurable_condLaw_int (hCL : CondLaw.PartA N ε K)
    {g : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ p, |g p| ≤ C) :
    Measurable fun V => ∫ q, g (q.1, V) ∂(F.condLaw m hm1 V) := by
  obtain ⟨-, -, -, -, h5, -⟩ := hCL F m hm1
  exact (h5 (fun p => g (p.1.1, p.2))
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) ⟨C, fun p => hC _⟩).1

/-- `V ↦ ⟨f̃⟩(V)` is Borel. -/
theorem measurable_avg_zres (hCL : CondLaw.PartA N ε K) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ 10) (X : Finset (Link ℤ)) {P : ZPoly N} {D : ℕ} (hd : P.DegLE D)
    (hS : P.IsSymm) {ν : ℝ} (hν : 0 ≤ ν) (hP : ZPoly.wnorm ν P ≠ ⊤) :
    Measurable fun V => S.avg (fun A _ => (zres X P).eval (periodic (F.side m) A)) V :=
  measurable_condLaw_int hCL (measurable_cut_zres hc hχ S X hd)
    fun p => cut_zres_le hc hχ S X hd hS hν hP p.1 p.2

end

/-- `⟨M f⟩_j = M ⟨f⟩_j` for a natural number `M` (from the additivity `FormalZ.PartLin`). -/
theorem avgLevel_nat_smul (hL : FormalZ.PartLin K) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    {f : ZPoly N} {D : ℕ} (hf : YMFlow.Lib.Poly.Good f D) (m' j M : ℕ) :
    avgLevel K H n Fd.W m' ((M : ℝ) • f) j = (M : ℝ) • avgLevel K H n Fd.W m' f j := by
  induction M with
  | zero => simp [YMFlow.Lib.Poly.avg_zero K H Fd hL]
  | succ M ih =>
    rw [Nat.cast_succ, add_smul, one_smul, YMFlow.Lib.Poly.avg_add K H Fd hL (hf.smul _) hf, ih, add_smul,
      one_smul]

theorem zres_smul (X : Finset (Link ℤ)) (a : ℝ) (P : ZPoly N) : zres X (a • P) = a • zres X P := by
  funext d s
  simp only [zres, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end YMFlow.M2.Proofs.BackstepM
