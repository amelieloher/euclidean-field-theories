module

public import YMFlow.M2.Proofs.HSEquation.PSet
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import YMFlow.M1.Defs.Torus
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc16
import YMFlow.Lib.Poly.PC2
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Taylor.Taylor28
import YMFlow.Lib.Torus.Torus10

/-!
# HSEquation, helper: row sums, the numbers `F_e`, and measurability of the integrands

* `Σ_{e' ∉ 𝒯} |Γ(e,e')| ≤ 4|C| B1(c/4)⁴` and `Σ_f |J(e,f)| ≤ 4|C| B1(c/4)⁴` from the decay of l.fluctuation (vi);
* `|f_{[e]}|, |∂_{e'}f_{[e]}| ≤ F_e` on the ball from the definition of `F_e` (`FeSup`), and `Σ F_e` is finite;
* `𝓜_Q f` at a field which vanishes on `𝒯` through jointly measurable pieces (`MGz`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open MeasureTheory YMFlow

variable {N : ℕ} {b : ℕ} {Lf Lc : ℕ+}

/-! ## Row sums -/

theorem rowsumΓ_le {c C : ℝ} (hc : 0 < c) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (hΓ : ∀ e e', |Γ e e'| ≤ C * Real.exp (-(c * ldist e e'))) (e : Link (Torus Lf)) :
    ∑ e' : FreeT b Lf, |Γ e e'.1| ≤ |C| * (4 * Lib.Graphs.B1 (c / 4) ^ 4) := by
  refine (Lib.Series.sum_free_le (fun e' => |Γ e e'|) fun _ => abs_nonneg _).trans ?_
  calc ∑ e', |Γ e e'| ≤ ∑ e', |C| * Real.exp (-(c * ldist e e')) :=
        Finset.sum_le_sum fun e' _ => (hΓ e e').trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    _ = |C| * ∑ e', Real.exp (-(c * ldist e e')) := by rw [Finset.mul_sum]
    _ ≤ |C| * (4 * Lib.Graphs.B1 (c / 4) ^ 4) := mul_le_mul_of_nonneg_left (Lib.Graphs.sum_ldist_le hc e) (abs_nonneg _)

theorem coarsePt_injective (h : (Lf : ℕ) = b * Lc) : Function.Injective (coarsePt h) := by
  intro y y' hy
  funext α
  have h1 := congrArg (fun x : Pt (Torus Lf) => (x α).val) hy
  simp only [Lib.Critical.val_coarsePt h] at h1
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (Lib.Misc.b_pos h) h1)

theorem rowsumJ_le (h : (Lf : ℕ) = b * Lc) {c C : ℝ} (hc : 0 < c)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (hJ : ∀ e f, |J e f| ≤ C * Real.exp (-(c * (pdist e.1 (coarsePt h f.1) : ℝ)))) (e : Link (Torus Lf)) :
    ∑ f, |J e f| ≤ 4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4 := by
  classical
  have h1 : ∀ f : Link (Torus Lc), |J e f| ≤ |C| * Real.exp (-(c * (pdist e.1 (coarsePt h f.1) : ℝ))) :=
    fun f => (hJ e f).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have h2 : ∑ y : Pt (Torus Lc), Real.exp (-(c * (pdist e.1 (coarsePt h y) : ℝ))) ≤ Lib.Graphs.B1 (c / 4) ^ 4 := by
    rw [← Finset.sum_image (f := fun x => Real.exp (-(c * (pdist e.1 x : ℝ)))) (s := Finset.univ)
      fun y _ y' _ hy => coarsePt_injective h hy]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => (Real.exp_pos _).le).trans (Lib.Graphs.sum_pdist_right_le hc e.1)
  rw [Fintype.sum_prod_type]
  calc ∑ y : Pt (Torus Lc), ∑ i : Dir, |J e (y, i)|
      ≤ ∑ y : Pt (Torus Lc), ∑ _i : Dir, |C| * Real.exp (-(c * (pdist e.1 (coarsePt h y) : ℝ))) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => h1 (y, i)
    _ = 4 * (|C| * ∑ y : Pt (Torus Lc), Real.exp (-(c * (pdist e.1 (coarsePt h y) : ℝ)))) := by
        simp [Finset.sum_const, Finset.mul_sum, Dir]
    _ ≤ 4 * (|C| * Lib.Graphs.B1 (c / 4) ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by norm_num)
    _ = _ := by ring

/-! ## The numbers `F_e` -/

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}

theorem fe_le {ρ : ℝ} {e : Link (Torus Lf)} (hfin : FeSup b Γ J f ρ e ≠ ⊤) {e' : Link (Torus Lf)}
    (he' : ¬ inTreeT b e') {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) (hAρ : ∀ e, ‖A e‖ ≤ ρ) (hBρ : ∀ f, ‖B f‖ ≤ ρ) :
    ‖fBracket Γ J f e A B‖ ≤ (FeSup b Γ J f ρ e).toReal ∧
      ‖fderiv ℝ (fun X : Lie N => fBracket Γ J f e (A + atLink e' X) B) 0‖ ≤ (FeSup b Γ J f ρ e).toReal := by
  have h : max (‖fBracket Γ J f e A B‖₊ : ENNReal)
      (‖fderiv ℝ (fun X : Lie N => fBracket Γ J f e (A + atLink e' X) B) 0‖₊ : ENNReal) ≤
        FeSup b Γ J f ρ e := by
    unfold FeSup
    exact le_iSup_of_le e' (le_iSup_of_le he' (le_iSup_of_le A (le_iSup_of_le hA
      (le_iSup_of_le B (le_iSup_of_le hAρ (le_iSup_of_le hBρ le_rfl))))))
  have h1 := ENNReal.toReal_mono hfin ((le_max_left _ _).trans h)
  have h2 := ENNReal.toReal_mono hfin ((le_max_right _ _).trans h)
  rw [ENNReal.coe_toReal, coe_nnnorm] at h1 h2
  exact ⟨h1, h2⟩

theorem sum_toReal_le {ι : Type*} (T : Finset ι) (g : ι → ENNReal) {x : ℝ}
    (h : ∑ i ∈ T, g i ≤ ENNReal.ofReal x) :
    (∀ i ∈ T, g i ≠ ⊤) ∧ ∑ i ∈ T, (g i).toReal ≤ max x 0 := by
  have hlt : ∑ i ∈ T, g i < ⊤ := h.trans_lt ENNReal.ofReal_lt_top
  have hne : ∀ i ∈ T, g i ≠ ⊤ := fun i hi => (ENNReal.sum_lt_top.1 hlt i hi).ne
  refine ⟨hne, ?_⟩
  rw [← ENNReal.toReal_sum hne, ← ENNReal.toReal_ofReal']
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-! ## Measurability -/

theorem zeroTree_idem (A : Field (Torus Lf) (Lie N)) : zeroTree b (zeroTree b A) = zeroTree b A := by
  funext e
  by_cases he : inTreeT b e <;> simp [zeroTree, he]

theorem measurable_applyJT (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) :
    Measurable (applyJT (N := N) J) := by
  refine measurable_pi_lambda _ fun e => ?_
  exact Finset.measurable_sum _ fun f _ => (by fun_prop : Measurable fun B : Field (Torus Lc) (Lie N) => J e f • B f)

/-- `B ↦ E[f(JB+Z,B)]` is measurable. -/
theorem measurable_gaussE (hf : Measurable fun x : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
    f x.1 x.2) : Measurable fun B : Field (Torus Lc) (Lie N) => gaussExpT Γ (fun Z => f (applyJT J B + Z) B) := by
  unfold gaussExpT
  have hm : Measurable fun p : Field (Torus Lc) (Lie N) × EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      f (applyJT J p.1 + fieldOfCoord p.2) p.1 :=
    hf.comp ((((measurable_applyJT J).comp measurable_fst).add
      ((Lib.Torus.measurable_fieldOfCoord (N := N) Lf).comp measurable_snd)).prodMk measurable_fst)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) Γ))).measurable

/-- `𝓜_Q f` at the fields which vanish on `𝒯`, through `f_{[e]} ∘ zeroTree` and the free links. -/
def MGz (b : ℕ) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Q f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : ℝ :=
  ∑ e : FreeT b Lf, ∑ e' : FreeT b Lf, Γ e.1 e'.1 *
    inner ℝ (fBracket Γ J f e.1 (zeroTree b A) B) (coordGrad (fun A' => Q A' B) A e'.1)

theorem MG_eq_MGz (hΓ : ∀ e e', inTreeT b e → Γ e e' = 0) (hΓ' : ∀ e e', inTreeT b e' → Γ e e' = 0)
    (Q Q' : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) {A : Field (Torus Lf) (Lie N)}
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT b e → A e = 0)
    (hQ : ∀ e' : FreeT b Lf, coordGrad (fun A' => Q A' B) A e'.1 = coordGrad (fun A' => Q' A' B) A e'.1) :
    MG Γ J Q f A B = MGz b Γ J Q' f A B := by
  rw [Lib.Poly.MG_eq_free hΓ hΓ', MGz, Lib.Graphs.zeroTree_eq_self hA]
  simp only [hQ]

theorem coordGrad_zt (Q : Field (Torus Lf) (Lie N) → ℝ) {A : Field (Torus Lf) (Lie N)}
    (hA : ∀ e, inTreeT b e → A e = 0) {e' : Link (Torus Lf)} (he' : ¬ inTreeT b e') :
    coordGrad Q A e' = coordGrad (fun A' => Q (zeroTree b A')) A e' := by
  unfold coordGrad
  congr 2
  funext X
  show Q _ = Q (zeroTree b _)
  rw [zt_add_atLink hA he' X]

theorem measurable_MGz (Q : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (hfb : ∀ e : FreeT b Lf, Measurable fun x : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      fBracket Γ J f e.1 (zeroTree b x.1) x.2)
    (hQ : ∀ e' : FreeT b Lf, Measurable fun x : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      coordGrad (fun A' => Q A' x.2) x.1 e'.1) :
    Measurable fun x : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => MGz b Γ J Q f x.1 x.2 := by
  unfold MGz
  exact Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun e' _ =>
    measurable_const.mul (Measurable.inner (hfb e) (hQ e'))

/-- The gradient of a function which is `C¹` through `zeroTree` is jointly measurable. -/
theorem measurable_coordGrad_zt (G : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (hGm : Measurable fun x : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) => G x.1 x.2)
    (hG : ∀ B, ContDiff ℝ 1 fun A => G (zeroTree b A) B) (e' : Link (Torus Lf)) :
    Measurable fun x : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      coordGrad (fun A' => G (zeroTree b A') x.2) x.1 e' :=
  Lib.Misc.measurable_coordGrad_of' (fun B A => G (zeroTree b A) B)
    (hGm.comp ((Lib.Graphs.measurable_zeroTree.comp measurable_fst).prodMk measurable_snd)) e' fun B A =>
      ((hG B).comp (Lib.Taylor.contDiff_add_atLink A e')).differentiable one_ne_zero 0

end YMFlow.M2.Proofs.HSEquation
