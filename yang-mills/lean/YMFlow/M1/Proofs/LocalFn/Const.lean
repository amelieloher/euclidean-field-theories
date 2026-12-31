module

public import YMFlow.M1.Proofs.LocalFn.PolyK
public import YMFlow.M1.Proofs.LocalFn.Tower
public import YMFlow.M1.Proofs.LocalFn.Chain
public import YMFlow.M1.Proofs.LocalFn.Tele
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Poly.Poly01

/-!
# LocalFn, helper: small facts about `polyK`, `Jexp` at `0` and boxes containing `X`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal NNReal

variable {N : ℕ} {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)} {k : ℕ} {hk : k ≤ 4}
  {hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X}

/-- `P_k(ϱ B) = ϱ^k P_k(B)`. -/
theorem polyK_hom (ϱ : ℝ) (B : Field ℤ (Lie N)) :
    (polyK G X k hk hG).eval (ϱ • B) = ϱ ^ k * (polyK G X k hk hG).eval B := by
  rw [Lib.Poly.eval_smul]
  unfold Poly.eval
  rw [Finset.mul_sum, Finset.sum_congr rfl (g := fun l => ϱ ^ k * ∑' es : Fin l → Link ℤ,
    (polyK G X k hk hG).coef l es (fun i => B (es i)))]
  intro l _
  by_cases h : l = k
  · subst h; rfl
  · simp [polyK_coef_ne h]

theorem polyK_X (A A' : Field ℤ (Lie N)) (h : ∀ e ∈ X, A e = A' e) :
    (polyK G X k hk hG).eval A = (polyK G X k hk hG).eval A' :=
  Lib.Poly.eval_congr_on _ (X : Set (Link ℤ)) (fun _ es hes => polyK_coef_eq_zero es hes) h

theorem gaussTerm_smul_form {l : ℕ} (Γ : Kern) (μ : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (c : ℝ) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    gaussTerm Γ μ es (c • F) = c * gaussTerm Γ μ es F := by
  unfold gaussTerm
  simp only [smul_apply, smul_eq_mul]
  rw [← integral_const_mul]

theorem gauss_polyK (μ : Field ℤ (Lie N)) (Γ : Kern) :
    gaussPolyExp (polyK G X k hk hG) μ Γ =
      ((k.factorial : ℝ)⁻¹) * formGaussExp (derivForm G X k) μ Γ := by
  unfold gaussPolyExp formGaussExp
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (by omega))]
  · rw [← tsum_mul_left]
    refine tsum_congr fun es => ?_
    rw [polyK_coef_self, Pi.smul_apply, gaussTerm_smul_form]
  · intro l _ hl
    refine (tsum_congr fun es => ?_).trans tsum_zero
    rw [polyK_coef_ne hl]
    simp [gaussTerm]

theorem act_zero (K : Kern) : K.act (0 : Field ℤ (Lie N)) = 0 := by
  funext e
  simp [Kern.act]

/-- The constant term of `Q`, where `Jexp m i P = Q` on fields of polynomial growth, is `Jexp` at `0`
which is the Gaussian expectation with mean `0`. -/
theorem const_eq_gauss {d : ℕ} (p : BlockParams) (m i : ℕ) (P Q : Poly N d)
    (hQ : ∀ B : Field ℤ (Lie N), GrowsPoly B → Jexp p m i P B = Q.eval B) :
    Q.const = gaussPolyExp P 0 (covMulti p m i) := by
  have h := hQ 0 (Lib.Poly.growsPoly_of_bound (M := 0) fun e => by simp)
  rw [← Poly.eval_zero, ← h]
  unfold Jexp
  rw [act_zero]

/-- A finite set of links lies in a box. -/
theorem exists_box (X : Finset (Link ℤ)) : ∃ R : ℕ, ∀ e ∈ X, InBox R e := by
  refine ⟨X.sup fun e => Finset.univ.sup fun α => max (e.1 α).natAbs (e.tgt α).natAbs,
    fun e he => ⟨fun α => ?_, fun α => ?_⟩⟩
  · have h1 : (e.1 α).natAbs ≤ X.sup fun e => Finset.univ.sup fun α => max (e.1 α).natAbs (e.tgt α).natAbs :=
      (le_max_left _ _).trans ((Finset.le_sup (f := fun α => max (e.1 α).natAbs (e.tgt α).natAbs)
        (Finset.mem_univ α)).trans (Finset.le_sup (f := fun e => Finset.univ.sup fun α =>
          max (e.1 α).natAbs (e.tgt α).natAbs) he))
    simp only [Pt, Pi.zero_apply, sub_zero]
    exact_mod_cast (Int.abs_eq_natAbs _ ▸ (by exact_mod_cast h1 : ((e.1 α).natAbs : ℤ) ≤ _))
  · have h1 : (e.tgt α).natAbs ≤ X.sup fun e => Finset.univ.sup fun α => max (e.1 α).natAbs (e.tgt α).natAbs :=
      (le_max_right _ _).trans ((Finset.le_sup (f := fun α => max (e.1 α).natAbs (e.tgt α).natAbs)
        (Finset.mem_univ α)).trans (Finset.le_sup (f := fun e => Finset.univ.sup fun α =>
          max (e.1 α).natAbs (e.tgt α).natAbs) he))
    simp only [Pt, Pi.zero_apply, sub_zero]
    exact_mod_cast (Int.abs_eq_natAbs _ ▸ (by exact_mod_cast h1 : ((e.tgt α).natAbs : ℤ) ≤ _))

theorem inBox_mono {R R' : ℕ} (h : R ≤ R') {e : Link ℤ} (he : InBox R e) : InBox R' e :=
  ⟨fun α => (he.1 α).trans (by exact_mod_cast h), fun α => (he.2 α).trans (by exact_mod_cast h)⟩

theorem jexp_zero (p : BlockParams) (m : ℕ) {d : ℕ} (P : Poly N d) (B : Field ℤ (Lie N)) :
    Jexp p m 0 P B = P.eval B := by
  have h1 : (Jmulti p m 0).act B = B := by
    funext e
    simp only [Jmulti, Kern.act, Kern.idK]
    rw [tsum_eq_single e]
    · simp
    · intro f hf
      simp [hf.symm]
  have h2 : covMulti p m 0 = fun _ _ => 0 := by
    funext e e'
    simp [covMulti]
  unfold Jexp
  rw [h1, h2, gaussPolyExp_zero_cov]

/-- The norm of a polynomial with bounded constant term and small non-constant part. -/
theorem wnorm_le_of_const {d : ℕ} (Q : Poly N d) {ν Cm c : ℝ} {i : ℕ} (hc : 0 ≤ c)
    (h1 : |Q.const| ≤ Cm) (h2 : Q.wnormNC ν ≤ ENNReal.ofReal (Cm * Real.exp (-(c * i)))) :
    Q.wnorm ν ≤ ENNReal.ofReal (2 * |Cm|) := by
  refine (wnorm_le_const_add Q ν).trans ?_
  have he : Real.exp (-(c * i)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have h3 : Cm * Real.exp (-(c * i)) ≤ |Cm| := by
    calc Cm * Real.exp (-(c * i)) ≤ |Cm| * Real.exp (-(c * i)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |Cm| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = |Cm| := mul_one _
  calc ENNReal.ofReal |Q.const| + Q.wnormNC ν ≤ ENNReal.ofReal |Cm| + ENNReal.ofReal |Cm| :=
        add_le_add (ENNReal.ofReal_le_ofReal (h1.trans (le_abs_self _))) (h2.trans (ENNReal.ofReal_le_ofReal h3))
    _ = ENNReal.ofReal (2 * |Cm|) := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; ring_nf

theorem wnormNC_toReal_le {d : ℕ} (Q : Poly N d) {ν Cm c : ℝ} {i : ℕ} (hν : 0 ≤ ν)
    (h2 : Q.wnormNC ν ≤ ENNReal.ofReal (Cm * Real.exp (-(c * i)))) :
    (Q.wnormNC 0).toReal ≤ |Cm| * Real.exp (-(c * i)) := by
  have h3 := (Lib.OneStep.wnormNC_mono Q hν).trans h2
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  refine h4.trans ?_
  rw [ENNReal.toReal_ofReal']
  exact max_le (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

end YMFlow.M1.LocalFn
