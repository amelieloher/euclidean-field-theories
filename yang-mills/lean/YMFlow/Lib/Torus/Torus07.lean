module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Derivative
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Statements.Heat
public import YMFlow.Paper.Defs.S11
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc27
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series09
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Torus.Torus07

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Vertices.TorusSum`
- `YMFlow.M2.Proofs.HeatGauss.PartT`
- `YMFlow.M2.Proofs.Image.PartTwo`
- `YMFlow.M2.Proofs.LaplaceRadius.QTorus`
- `YMFlow.M2.Proofs.Vertices.Cover`
- `YMFlow.M2.Proofs.FormalTorus.VT.Torus`
- `YMFlow.M2.Proofs.Vertices.Torus`
- `YMFlow.M2.Proofs.FormalTorus.VT.Rho`
- `YMFlow.M2.Proofs.HeatGauss.Torus`
- `YMFlow.M2.Proofs.Vertices.Domain`
- `YMFlow.M2.Proofs.Vertices.Rho`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {L : ℕ+}
variable {c : ℝ} {Cj : ℕ → ℝ}

/-- The torus sum along a ray is smooth. -/
theorem contDiff_onTorus (W : LocalTerms N c Cj) (A : Field (Torus L) (Lie N)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => W.onTorus (expField (s • A))) := by
  simp only [onTorus_expField]
  exact ContDiff.sum fun x _ => contDiff_tsum_summ W x A

theorem iteratedFDeriv_tsum_summ_apply (W : LocalTerms N c Cj) (x : Pt (Torus L))
    (A : Field (Torus L) (Lie N)) (d : ℕ) :
    iteratedFDeriv ℝ d (fun s : ℝ => ∑' X, summ W.a x X A s) 0 (fun _ => 1) =
      ∑' X, derivX (W.a X) X 1 d (fun _ => AX x X A) := by
  have h2 : iteratedFDeriv ℝ d (fun s : ℝ => ∑' X, summ W.a x X A s) 0 =
      ∑' X, iteratedFDeriv ℝ d (summ W.a x X A) 0 :=
    iteratedFDeriv_tsum_apply (f := fun X => summ W.a x X A) (N := ⊤)
      (fun X => contDiff_summ W.a X (W.dep X) (W.smooth X) x A)
      (fun k _ => summable_cNorm_mul W A k) (fun k X s _ => norm_iteratedFDeriv_summ_le' W x A k X s)
      le_top 0
  have h3 : Summable fun X => iteratedFDeriv ℝ d (summ W.a x X A) 0 :=
    Summable.of_norm_bounded (summable_cNorm_mul W A d) fun X => norm_iteratedFDeriv_summ_le' W x A d X 0
  rw [h2, ContinuousMultilinearMap.tsum_eval h3]
  refine tsum_congr fun X => ?_
  rw [iteratedFDeriv_summ W.a X (W.dep X) (W.smooth X), Wf_one,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  simp [rayL]

/-- The derivative of order `d` at `0` of the torus sum along a ray, term by term. -/
theorem iteratedDeriv_onTorus (W : LocalTerms N c Cj) (A : Field (Torus L) (Lie N)) (d : ℕ) :
    iteratedDeriv d (fun s : ℝ => W.onTorus (expField (s • A))) 0 =
      ∑ x, ∑' X, derivX (W.a X) X 1 d (fun _ => AX x X A) := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have h1 : (fun s : ℝ => W.onTorus (expField (s • A))) =
      ∑ x ∈ Finset.univ, (fun s : ℝ => ∑' X, summ W.a x X A s) := by
    funext s
    rw [Finset.sum_apply]
    rfl
  rw [h1, iteratedFDeriv_sum_apply fun x _ => (contDiff_tsum_summ W x A).contDiffAt.of_le
    (YMFlow.Lib.Taylor.le_smooth d), sum_apply]
  exact Finset.sum_congr rfl fun x _ => iteratedFDeriv_tsum_summ_apply W x A d

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Matrix
open YMFlow
variable {N : ℕ} {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] {Lf : ℕ+}

/-- The selection matrix: the fine slot `(x, α)` reads `√t` times the coordinate `(ι x, α)`. -/
def selM (ι : Fi → Link (Torus Lf)) (t : ℝ) :
    Matrix (MSlot Fi Co N) (Link (Torus Lf) × LieIdx N) ℝ
  | (Sum.inl x, α), q => if q = (ι x, α) then Real.sqrt t else 0
  | (Sum.inr _, _), _ => 0

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem selM_cov (ι : Fi → Link (Torus Lf)) {t : ℝ} (ht : 0 ≤ t)
    (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (a b : MSlot Fi Co N) :
    ((selM (Co := Co) (N := N) ι t * covMatT (N := N) Γ * (selM ι t)ᵀ :
      Matrix (MSlot Fi Co N) (MSlot Fi Co N) ℝ) a b) =
      t * YMFlow.Lib.Gaussian.ghat (fun x y => Γ (ι x) (ι y)) a b := by
  rcases a with ⟨x | c, α⟩ <;> rcases b with ⟨y | c', β⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, selM, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_right_comm, Real.mul_self_sqrt ht]
    by_cases h : α = β <;> simp [covMatT, YMFlow.Lib.Gaussian.ghat, h]
  · simp [Matrix.mul_apply, selM, YMFlow.Lib.Gaussian.ghat]
  · simp [Matrix.mul_apply, selM, YMFlow.Lib.Gaussian.ghat]
  · simp [Matrix.mul_apply, selM, YMFlow.Lib.Gaussian.ghat]

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem coordV_shift (ι : Fi → Link (Torus Lf)) (t : ℝ) (X : Fi ⊕ Co → Lie N)
    (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) (a : MSlot Fi Co N) :
    YMFlow.Lib.Gaussian.coordV (fun e => X e + Sum.elim (fun y => Real.sqrt t • fieldOfCoord x (ι y)) (fun _ => 0) e) a =
      YMFlow.Lib.Gaussian.coordV X a + (selM ι t *ᵥ x.ofLp) a := by
  rcases a with ⟨y | c, α⟩
  · simp only [YMFlow.Lib.Gaussian.coordV, Sum.elim_inl, inner_add_right, inner_smul_right, YMFlow.Lib.SUChart.inner_fieldOfCoord]
    congr 1
    simp [Matrix.mulVec, dotProduct, selM]
  · simp [YMFlow.Lib.Gaussian.coordV, Matrix.mulVec, dotProduct, selM]

/-- `T_t P(X) = E P(X + √t Z)` for the Gaussian field `Z` on the fine links with covariance `Γ`, read on the fine slots
`ι x`. -/
theorem heat_gaussExpT (ι : Fi → Link (Torus Lf)) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e) (P : MFam Fi Co N) (D : ℕ) (t : ℝ)
    (hP : P.DegLE D) (ht : 0 ≤ t) (X : Fi ⊕ Co → Lie N) :
    M2.polyEvalT (MFam.heat (fun x y => Γ (ι x) (ι y)) t P) D X =
      gaussExpT (N := N) Γ fun Z =>
        M2.polyEvalT P D (fun e => X e + Sum.elim (fun x => Real.sqrt t • Z (ι x)) (fun _ => 0) e) := by
  rw [YMFlow.Lib.Gaussian.heat_gauss _ (fun x y => hsym _ _) t P D hP _ hΓ (selM ι t) (selM_cov ι ht Γ) X]
  unfold gaussExpT
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [YMFlow.Lib.Gaussian.polyEvalT_eq]
  refine congrArg (fun V => eval V (YMFlow.Lib.Gaussian.polyF P D)) (funext fun a => ?_)
  exact (coordV_shift ι t X x a).symm

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The translation `x ↦ x + u`. -/
def transSym (u : Pt ℤ) : Sym ℤ := ⟨1, fun _ => false, u⟩

theorem transSym_pull {G : Type} [Group G] (u : Pt ℤ) (U : Link ℤ → G) :
    (transSym u).pull U = translate u U := by
  funext e
  simp only [Sym.pull, Sym.applyLink, transSym, Bool.false_eq_true, if_false, if_true,
    Equiv.Perm.one_apply, translate]
  congr 2
  funext k
  simp [Sym.apply, Sym.sgn]
  rfl

theorem diff_gauge (W : LocalTerms N c Cj) (g : Gauge ℤ N) (U V : Field ℤ (SU N)) :
    W.diff (gaugeAct g U) (gaugeAct g V) = W.diff U V := by
  unfold LocalTerms.diff
  congr 1
  funext t
  have h : ∀ U' : Field ℤ (SU N),
      translate t.1 (gaugeAct g U') = gaugeAct (fun z => g (z + t.1)) (translate t.1 U') := by
    intro U'
    funext f
    simp [translate, gaugeAct, Link.tgt, add_right_comm]
  rw [h, h, W.gauge, W.gauge]

theorem finDiff_expMul (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) (s : ℝ) :
    FinDiff U (expMul (s • atLink e Y) U) := by
  refine (Set.finite_singleton e).subset fun f hf => ?_
  by_contra hfe
  apply hf
  simp only [expMul, Pi.smul_apply, atLink, Pi.single_eq_of_ne (show f ≠ e from hfe), smul_zero,
    YMFlow.Lib.SUChart.expSU_zero', one_mul]

theorem expMul_gauge (g : Gauge ℤ N) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) (s : ℝ)
    (hg : g e.1 = 1) :
    expMul (s • atLink e Y) (gaugeAct g U) = gaugeAct g (expMul (s • atLink e Y) U) := by
  funext f
  by_cases hf : f = e
  · subst hf
    simp [expMul, gaugeAct, hg, mul_assoc]
  · simp [expMul, gaugeAct, atLink, Pi.single_eq_of_ne hf, YMFlow.Lib.SUChart.expSU_zero', mul_assoc]

theorem inv_magField (X : Lie N) (t : ℝ) : (invSym (0 : Pt ℤ)).pull (magField X t) = magField X t := by
  funext e
  obtain ⟨z, j⟩ := e
  rw [invSym_pull]
  simp only [magField]
  by_cases hj : j = 1
  · subst hj
    have h1 : (unit (1 : Dir) : Pt ℤ) 0 = 0 := YMFlow.Lib.Misc.unit_apply_ne (by decide)
    simp only [if_true, Pi.sub_apply, Pi.neg_apply, h1, sub_zero, add_zero,
      YMFlow.Lib.SUChart.expSU_inv, Int.cast_neg]
    congr 2; ring
  · simp [hj]

/-- `f_e(s) = W(exp(sY1_e)M) - W(M)`, `M = U^{(t)}`. -/
def fe (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) (s : ℝ) : ℝ :=
  W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))

/-- The link `e' = (-x - e_i, i)` of `e = (x, i)`. -/
def flipLink (e : Link ℤ) : Link ℤ := (-e.1 - unit e.2, e.2)

theorem flipLink_eq_iff (e f : Link ℤ) : ((-f.1 + 0 - unit f.2, f.2) : Link ℤ) = e ↔ f = flipLink e := by
  obtain ⟨x, i⟩ := e
  obtain ⟨z, j⟩ := f
  simp only [flipLink, Prod.mk.injEq, add_zero]
  constructor
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    rw [← h1]; abel
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    rw [h1]; abel

theorem magField_commute (X : Lie N) (t : ℝ) (f f' : Link ℤ) :
    Commute (magField X t f) (magField X t f') := by
  rw [YMFlow.Lib.Misc.magField_eq]; exact YMFlow.Lib.Misc.magA_commute X t 0 t 0 f f'

theorem gauge_const_magField (X : Lie N) (t : ℝ) (e : Link ℤ) :
    gaugeAct (fun _ => magField X t e) (magField X t) = magField X t := by
  funext f
  simp only [gaugeAct]
  rw [(magField_commute X t e f).eq, mul_assoc, mul_inv_cancel, mul_one]

theorem inv_expMul (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) (s : ℝ) :
    gaugeAct (fun _ => magField X t e) ((invSym (0 : Pt ℤ)).pull (expMul (s • atLink e Y) (magField X t))) =
      expMul ((-s) • atLink (flipLink e) Y) (magField X t) := by
  set M := magField X t
  have hM : ∀ f, (invSym (0 : Pt ℤ)).pull M f = M f := fun f => congrFun (inv_magField X t) f
  funext f
  simp only [gaugeAct]
  rw [invSym_pull]
  by_cases hf : f = flipLink e
  · have hpt : ((-f.1 + 0 - unit f.2, f.2) : Link ℤ) = e := (flipLink_eq_iff e f).2 hf
    have hMf : M f = (M e)⁻¹ := by rw [← hM, invSym_pull, hpt]
    rw [hpt]
    simp only [expMul, Pi.smul_apply, atLink, hf, Pi.single_eq_same]
    rw [← hf, hMf, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, YMFlow.Lib.SUChart.expSU_inv]
  · have hpt : ((-f.1 + 0 - unit f.2, f.2) : Link ℤ) ≠ e := fun h => hf ((flipLink_eq_iff e f).1 h)
    simp only [expMul, Pi.smul_apply, atLink, Pi.single_eq_of_ne hpt, Pi.single_eq_of_ne hf,
      smul_zero, YMFlow.Lib.SUChart.expSU_zero', one_mul]
    have : (M (-f.1 + 0 - unit f.2, f.2))⁻¹ = M f := by rw [← hM f, invSym_pull]
    rw [this, (magField_commute X t e f).eq, mul_assoc, mul_inv_cancel, mul_one]

theorem fe_inv (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) (s : ℝ) :
    fe W X t e Y s = fe W X t (flipLink e) Y (-s) := by
  unfold fe
  have h1 := W.symm (invSym 0) (magField X t) _ (finDiff_expMul (magField X t) e Y s)
  rw [inv_magField] at h1
  have h2 := diff_gauge W.toLocalTerms (fun _ => magField X t e) (magField X t)
    ((invSym (0 : Pt ℤ)).pull (expMul (s • atLink e Y) (magField X t)))
  rw [gauge_const_magField, inv_expMul] at h2
  rw [← h1]
  exact h2.symm

theorem fe_trans (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) (σ : ℝ) :
    fe W X t (flipLink e) Y σ = fe W X t e Y σ := by
  unfold fe
  set M := magField X t
  set u := (flipLink e).1 - e.1 with hu
  rw [← W.symm (transSym u) _ _ (finDiff_expMul M _ Y σ), transSym_pull, transSym_pull]
  have h1 : translate u (expMul (σ • atLink (flipLink e) Y) M) =
      expMul (σ • atLink e Y) (translate u M) := by
    funext f
    simp only [translate, expMul, Pi.smul_apply, atLink]
    by_cases hf : f = e
    · subst hf
      have : ((f.1 + u, f.2) : Link ℤ) = flipLink f := by
        refine Prod.ext ?_ rfl
        simp only [hu]; abel
      rw [this, Pi.single_eq_same, Pi.single_eq_same]
    · have : ((f.1 + u, f.2) : Link ℤ) ≠ flipLink e := by
        intro h
        apply hf
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        refine Prod.ext ?_ h2
        calc f.1 = f.1 + u - (flipLink e).1 + e.1 := by rw [hu]; abel
          _ = e.1 := by rw [h1]; abel
      rw [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hf]
  rw [h1]
  set a := -(t * (u 0 : ℝ))
  have h2 : translate u M = gaugeAct (YMFlow.Lib.SUChart.gaugeG X a (-(a * (e.1 1 : ℝ)))) M := by
    rw [YMFlow.Lib.Misc.translate_magField, YMFlow.Lib.SUChart.gaugeAct_magField]
  rw [h2, expMul_gauge _ _ _ _ _ (by simp [YMFlow.Lib.SUChart.gaugeG, YMFlow.Lib.SUChart.expSU_zero']), diff_gauge]

theorem fe_even (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) (s : ℝ) :
    fe W X t e Y (-s) = fe W X t e Y s := by
  rw [fe_inv, fe_trans, neg_neg]

/-- **Part (ii).** -/
theorem part_two (W : LocalAction N c Cj) (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) :
    HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0 := by
  obtain ⟨d, hd⟩ := YMFlow.Lib.Series.hasDerivAt_diff W.toLocalTerms (magField X t) e Y
  have hd' : HasDerivAt (fun s => fe W X t e Y s) d (-(0 : ℝ)) := by rw [neg_zero]; exact hd
  have h2 := hd'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have h3 : ((fun s => fe W X t e Y s) ∘ Neg.neg) = fun s => fe W X t e Y s := by
    funext s; exact fe_even W X t e Y s
  rw [h3] at h2
  have := hd.unique h2
  have hd0 : d = 0 := by linarith
  rw [hd0] at hd
  exact hd

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

variable {N : ℕ} {ε : ℝ}

theorem sum_sq_unitary (U : Matrix (Fin N) (Fin N) ℂ) (hU : U * star U = 1) :
    ∑ s, ∑ t, ‖U s t‖ ^ 2 = N := by
  have h1 : ∀ s, ∑ t, ‖U s t‖ ^ 2 = 1 := by
    intro s
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M s s).re) hU
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.sq_norm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp [h1]

theorem rho_mul_inv_eq (hN : 0 < N) (V W : SU N) :
    rho (V * W⁻¹) = (2 * (N : ℝ))⁻¹ * ∑ s, ∑ t,
      ‖(V : Matrix (Fin N) (Fin N) ℂ) s t - (W : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 := by
  have hV : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 V.2).1
  have hW : (W : Matrix (Fin N) (Fin N) ℂ) * star (W : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 W.2).1
  have e1 : ∑ s, ∑ t, ‖(V : Matrix (Fin N) (Fin N) ℂ) s t - (W : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 =
      ∑ s, ∑ t, ‖(V : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 +
        ∑ s, ∑ t, ‖(W : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 -
        2 * (∑ s, ∑ t, (V : Matrix (Fin N) (Fin N) ℂ) s t *
          star ((W : Matrix (Fin N) (Fin N) ℂ) s t)).re := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Complex.re_sum, Finset.mul_sum, RCLike.star_def]
  have e2 : ((V * W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ).trace =
      ∑ s, ∑ t, (V : Matrix (Fin N) (Fin N) ℂ) s t * star ((W : Matrix (Fin N) (Fin N) ℂ) s t) := by
    show ((V : Matrix (Fin N) (Fin N) ℂ) * star (W : Matrix (Fin N) (Fin N) ℂ)).trace = _
    simp [Matrix.trace, Matrix.mul_apply, Matrix.star_apply]
  rw [e1, sum_sq_unitary _ hV, sum_sq_unitary _ hW]
  unfold rho
  rw [e2]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp
  ring

/-- Reading a fine field at the links `g + b y` of the ball around the coarse link `f = (y, i)`. -/
def piQ (K : Construction N ε) {Lc Lf : ℕ+} (f : Link (Torus Lc)) :
    Field (Torus Lf) (Lie N) →L[ℝ] YMFlow.Lib.Taylor.Cc K :=
  ContinuousLinearMap.pi fun g =>
    ContinuousLinearMap.proj (projLink Lf (g.1.1 + coarseZ K.b (liftPt f.1), g.1.2))

theorem piQ_apply (K : Construction N ε) {Lc Lf : ℕ+} (f : Link (Torus Lc))
    (A : Field (Torus Lf) (Lie N)) (g : YMFlow.Lib.Taylor.XB K) :
    piQ K f A g = A (projLink Lf (g.1.1 + coarseZ K.b (liftPt f.1), g.1.2)) := rfl

theorem norm_piQ_apply_le (K : Construction N ε) {Lc Lf : ℕ+} (f : Link (Torus Lc))
    (A : Field (Torus Lf) (Lie N)) : ‖piQ K f A‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun _ => norm_le_pi_norm A _

theorem qLocal_eq (K : Construction N ε) {Lc Lf : ℕ+} (A : Field (Torus Lf) (Lie N))
    (f : Link (Torus Lc)) :
    K.qLocal (expField A) f = K.q f.2 (expMul (extendZero (YMFlow.Lib.Taylor.XB K) (piQ K f A)) 1) := by
  unfold Construction.qLocal
  refine K.q_local f.2 _ _ fun g hg => ?_
  have hgX : g ∈ YMFlow.Lib.Taylor.XB K := YMFlow.Lib.Taylor.mem_ballLinks_of_ldist hg
  simp [translate, periodic, expField, expMul, YMFlow.Lib.Taylor.extendZero_mem _ hgX, piQ_apply]

theorem rho_qLocal_eq (K : Construction N ε) {Lc Lf : ℕ+} (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (f : Link (Torus Lc)) :
    rho (expSU (B f) * (K.qLocal (expField A) f)⁻¹) = Hq K f.2 (piQ K f A, B f) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  rw [rho_mul_inv_eq hN, qLocal_eq]
  unfold Hq
  rw [show ∑ j : YMFlow.Lib.Misc.Idx N, ucomp K f.2 j (piQ K f A, B f) ^ 2 =
    ∑ s, ∑ t, ‖phiE K f.2 (piQ K f A, B f) s t‖ ^ 2 from sum_comp_sq _]
  rfl

/-- The likelihood part `χ_B(A) = Σ_f ρ(exp(B_f) Q_f(exp A)⁻¹)` of `Φ`. -/
def chiQ (K : Construction N ε) {Lc Lf : ℕ+} (B : Field (Torus Lc) (Lie N))
    (A : Field (Torus Lf) (Lie N)) : ℝ :=
  ∑ f, rho (expSU (B f) * (K.qLocal (expField A) f)⁻¹)

theorem torusPhi_eq {c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj)
    {Lc Lf : ℕ+} (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    torusPhi K W0 (expField A) (expField B) = W0.onTorus (expField A) + chiQ K B A := rfl

/-- One term of `χ_B`. -/
def qterm (K : Construction N ε) {Lc Lf : ℕ+} (B : Field (Torus Lc) (Lie N))
    (f : Link (Torus Lc)) (A : Field (Torus Lf) (Lie N)) : ℝ :=
  Hq K f.2 (piQ K f A, B f)

theorem chiQ_eq (K : Construction N ε) {Lc Lf : ℕ+} (B : Field (Torus Lc) (Lie N)) :
    (chiQ K B : Field (Torus Lf) (Lie N) → ℝ) = fun A => ∑ f, qterm K B f A := by
  funext A
  exact Finset.sum_congr rfl fun f _ => rho_qLocal_eq K A B f

/-- The bounds of `H_i` on the ball of radius `r`. -/
def HqBound (K : Construction N ε) (r M : ℝ) : Prop :=
  ∀ (i : Dir), ∀ w ∈ Metric.ball (0 : YMFlow.Lib.Taylor.Cc K × Lie N) r,
    ContDiffAt ℝ 3 (Hq K i) w ∧ ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (Hq K i) w‖ ≤ M

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

variable {N : ℕ} {ε : ℝ}
variable {K : Construction N ε} {r M : ℝ} (hH : HqBound K r M) {Lc Lf : ℕ+}

theorem norm_pair_lt {a : YMFlow.Lib.Taylor.Cc K} {β : Lie N} (ha : ‖a‖ < r) (hβ : ‖β‖ < r) :
    (a, β) ∈ Metric.ball (0 : YMFlow.Lib.Taylor.Cc K × Lie N) r := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  exact max_lt ha hβ

theorem qterm_eq_comp (B : Field (Torus Lc) (Lie N)) (f : Link (Torus Lc)) :
    (qterm K B f : Field (Torus Lf) (Lie N) → ℝ) =
      (fun w => Hq K f.2 (w + (0, B f))) ∘ ((piQ K f).prod 0) := by
  funext A
  simp [qterm]

include hH in
theorem qterm_d2 (B : Field (Torus Lc) (Lie N)) (hB : ‖B‖ < r) (f : Link (Torus Lc))
    {A : Field (Torus Lf) (Lie N)} (hA : ‖A‖ < r) (D : Field (Torus Lf) (Lie N)) :
    ContDiffAt ℝ 3 (qterm K B f) A ∧
      iteratedFDeriv ℝ 2 (qterm K B f) A ![D, D] =
        iteratedFDeriv ℝ 2 (Hq K f.2) (piQ K f A, B f) ![(piQ K f D, 0), (piQ K f D, 0)] := by
  have hw : (piQ K f A, B f) ∈ Metric.ball (0 : YMFlow.Lib.Taylor.Cc K × Lie N) r :=
    norm_pair_lt ((norm_piQ_apply_le K f A).trans_lt hA) ((norm_le_pi_norm B f).trans_lt hB)
  have hc := (hH f.2 _ hw).1
  have e0 : ((piQ K f).prod (0 : Field (Torus Lf) (Lie N) →L[ℝ] Lie N)) A + (0, B f) =
      (piQ K f A, B f) := by simp
  have hc' : ContDiffAt ℝ (3 : ℕ) (fun w => Hq K f.2 (w + (0, B f)))
      (((piQ K f).prod (0 : Field (Torus Lf) (Lie N) →L[ℝ] Lie N)) A) := by
    have h1 : ContDiffAt ℝ 3 (fun w : YMFlow.Lib.Taylor.Cc K × Lie N => w + (0, B f))
        (((piQ K f).prod (0 : Field (Torus Lf) (Lie N) →L[ℝ] Lie N)) A) :=
      (contDiff_id.add contDiff_const).contDiffAt
    rw [← e0] at hc
    exact ContDiffAt.comp (g := Hq K f.2) (f := fun w : YMFlow.Lib.Taylor.Cc K × Lie N => w + (0, B f)) _ hc h1
  rw [qterm_eq_comp]
  refine ⟨hc'.comp A (ContinuousLinearMap.contDiff _).contDiffAt, ?_⟩
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at _ hc' (i := 2) (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right, e0]
  congr 1
  funext i
  fin_cases i <;> simp

include hH in
theorem chiQ_contDiffAt (B : Field (Torus Lc) (Lie N)) (hB : ‖B‖ < r)
    {A : Field (Torus Lf) (Lie N)} (hA : ‖A‖ < r) : ContDiffAt ℝ 2 (chiQ K B) A := by
  rw [chiQ_eq]
  exact ContDiffAt.sum fun f _ => ((qterm_d2 hH B hB f hA 0).1).of_le (by norm_num)

include hH in
theorem chiQ_d2 (B : Field (Torus Lc) (Lie N)) (hB : ‖B‖ < r) {A : Field (Torus Lf) (Lie N)}
    (hA : ‖A‖ < r) (D : Field (Torus Lf) (Lie N)) :
    iteratedFDeriv ℝ 2 (chiQ K B) A ![D, D] =
      ∑ f, iteratedFDeriv ℝ 2 (Hq K f.2) (piQ K f A, B f) ![(piQ K f D, 0), (piQ K f D, 0)] := by
  rw [chiQ_eq, iteratedFDeriv_fun_sum_apply (fun f _ =>
    ((qterm_d2 hH B hB f hA D).1).of_le (by norm_num))]
  have e := map_sum (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Field (Torus Lf) (Lie N)) ℝ
    ![D, D]) (fun f => iteratedFDeriv ℝ 2 (qterm K B f) A) Finset.univ
  simp only [ContinuousMultilinearMap.apply_apply] at e
  rw [e]
  exact Finset.sum_congr rfl fun f _ => (qterm_d2 hH B hB f hA D).2

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal
open YMFlow
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

theorem derivForm_apply_sub (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) {d : ℕ} (f : Fin d → X)
    (v : Fin d → Lie N) :
    derivForm G X d (fun i => (f i).1) v = derivX G X 1 d (fun i => Pi.single (f i) (v i)) := by
  unfold derivForm
  rw [dif_pos (fun i => (f i).2), ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

theorem dvd_of_projLink {e : Link ℤ} {y : Link (Torus L)} (h : projLink L e = y) (k : Dir) :
    ((L : ℕ) : ℤ) ∣ e.1 k - liftPt y.1 k := by
  have h1 : ((e.1 k : ℤ) : ZMod (L : ℕ)) = y.1 k := by
    have := congrArg (fun z => z.1 k) h
    simpa [projLink, proj] using this
  have h2 : ((liftPt y.1 k : ℤ) : ZMod (L : ℕ)) = y.1 k := by simp [liftPt]
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (liftPt y.1 k) (e.1 k) (L : ℕ)).1 (by rw [h1, h2])
  exact this

/-- The translation vectors of the lifts `e'_2, …` (`0` for the first link). -/
def fibreW {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} (fs : FibreLifts es) : Fin (j + 1) → Pt ℤ :=
  Fin.cons 0 fun i k => ((fs i).1.1 k - liftPt (es i.succ).1 k) / ((L : ℕ) : ℤ)

theorem fibreW_link {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} (fs : FibreLifts es) (i : Fin j) :
    liftPt (es i.succ).1 + ((L : ℕ) : ℤ) • fibreW fs i.succ = (fs i).1.1 := by
  funext k
  simp only [fibreW, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (dvd_of_projLink (fs i).2 k)]
  ring

theorem fibreW_dir {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} (fs : FibreLifts es) (i : Fin j) :
    (fs i).1.2 = (es i.succ).2 := by
  have := congrArg Prod.snd (fs i).2
  simpa [projLink] using this

theorem fibreW_injective {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} :
    Function.Injective (fibreW (L := L) (es := es)) := by
  intro fs gs h
  funext i
  apply Subtype.ext
  refine Prod.ext ?_ ((fibreW_dir fs i).trans (fibreW_dir gs i).symm)
  rw [← fibreW_link fs i, ← fibreW_link gs i, h]

/-- The summand of `Form.perT`. -/
def perTerm {j : ℕ} (F : Form N (j + 1)) (es : Fin (j + 1) → Link (Torus L)) (w : Fin (j + 1) → Pt ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => Lie N) ℝ :=
  if ∀ i : Fin (j + 1), (i : ℕ) = 0 → w i = 0 then
    F (fun i => (liftPt (es i).1 + ((L : ℕ) : ℤ) • w i, (es i).2)) else 0

theorem perTerm_fibreW {j : ℕ} (F : Form N (j + 1)) (es : Fin (j + 1) → Link (Torus L))
    (fs : FibreLifts es) : perTerm F es (fibreW fs) = F (fs.links (liftLink (es 0))) := by
  unfold perTerm
  rw [if_pos]
  · congr 1
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [fibreW, FibreLifts.links, liftLink]
    · simp only [FibreLifts.links, Fin.cons_succ]
      rw [fibreW_link fs k, ← fibreW_dir fs k]
  · intro i hi
    have : i = 0 := Fin.ext hi
    subst this
    simp [fibreW]

theorem perTerm_support {j : ℕ} (F : Form N (j + 1)) (es : Fin (j + 1) → Link (Torus L))
    (w : Fin (j + 1) → Pt ℤ) (hw : w ∉ Set.range (fibreW (L := L) (es := es))) : perTerm F es w = 0 := by
  unfold perTerm
  rw [if_neg]
  intro h0
  apply hw
  let fs : FibreLifts es := fun i => ⟨(liftPt (es i.succ).1 + ((L : ℕ) : ℤ) • w i.succ, (es i.succ).2), by
    unfold projLink; rw [YMFlow.Lib.OneStep.proj_liftPt_add_smul]⟩
  refine ⟨fs, ?_⟩
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [fibreW, Fin.cons_zero]
    exact (h0 0 rfl).symm
  · funext m
    simp only [fibreW, Fin.cons_succ, fs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact Int.mul_ediv_cancel_left _ (by have := L.pos; omega)

theorem perT_eq_tsum_perTerm {j : ℕ} (F : Form N (j + 1)) (es : Fin (j + 1) → Link (Torus L)) :
    Form.perT L F es = ∑' w, perTerm F es w := rfl

/-- `Form.perT` is the sum over the `FibreLifts` with the first lift fixed at `liftLink`. -/
theorem perT_eq_fibre {j : ℕ} (F : Form N (j + 1)) (es : Fin (j + 1) → Link (Torus L)) :
    Form.perT L F es = ∑' fs : FibreLifts es, F (fs.links (liftLink (es 0))) := by
  rw [perT_eq_tsum_perTerm, ← fibreW_injective.tsum_eq (f := perTerm F es)]
  · exact tsum_congr fun fs => perTerm_fibreW F es fs
  · intro w hw
    by_contra h
    exact hw (perTerm_support F es w h)

theorem summable_perTerm_iff {j : ℕ} (F : Form N (j + 1)) (es : Fin (j + 1) → Link (Torus L)) :
    (Summable fun fs : FibreLifts es => ‖F (fs.links (liftLink (es 0)))‖) ↔
      Summable fun w => ‖perTerm F es w‖ := by
  refine Iff.trans ?_ ((fibreW_injective (L := L) (es := es)).summable_iff
    (f := fun w => ‖perTerm F es w‖) ?_)
  · rw [show ((fun w => ‖perTerm F es w‖) ∘ fibreW) = fun fs => ‖F (fs.links (liftLink (es 0)))‖ from
      funext fun fs => by simp only [Function.comp_apply]; rw [perTerm_fibreW]]
  · intro w hw
    rw [perTerm_support F es w hw]
    exact YMFlow.Lib.Laplace.norm_form_zero

theorem cmm_norm_nonneg {l : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ) : 0 ≤ ‖D‖ := norm_nonneg D

theorem cmm_norm_tsum_le {ι : Type} {l : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ι → ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ) (hD : Summable fun t => ‖D t‖) :
    ‖∑' t, D t‖ ≤ ∑' t, ‖D t‖ := norm_tsum_le_tsum_norm hD

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus.VT

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {Lc Lf : ℕ+}
variable {ε : ℝ}

/-- The level `0` and the levels `1 ≤ h`, `2h ≤ j + 2` as one sum, when the terms of degree at most one vanish. -/
theorem level_split {q j : ℕ} (T : Fin (q + 1) → ℝ) (hvan : ∀ h : Fin (q + 1), j + 2 - 2 * (h : ℕ) ≤ 1 → T h = 0) :
    T 0 + ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2), T h =
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 2 * (h : ℕ) + 2 ≤ j + 2), T h := by
  rw [Finset.sum_filter]
  show T 0 + ∑ h : Fin (q + 1), (if 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2 then T h else 0) = _
  have hz : T 0 = ∑ h : Fin (q + 1), (if h = 0 then T h else 0) := by simp
  rw [hz, ← Finset.sum_add_distrib]
  have step1 : ∀ h : Fin (q + 1), ((if h = 0 then T h else 0) +
      if 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2 then T h else 0) =
      if 2 * (h : ℕ) + 2 ≤ j + 2 then T h else 0 := by
    intro h
    by_cases h0 : h = 0
    · subst h0
      simp
    · have h1 : 1 ≤ (h : ℕ) := by
        rcases Nat.eq_zero_or_pos (h : ℕ) with e | e
        · exact absurd (Fin.ext e) h0
        · exact e
      rw [if_neg h0, zero_add]
      by_cases h2 : 2 * (h : ℕ) + 2 ≤ j + 2
      · rw [if_pos ⟨h1, by omega⟩, if_pos h2]
      · rw [if_neg h2]
        split_ifs
        · exact hvan h (by omega)
        · rfl
  rw [Finset.sum_congr rfl fun h _ => step1 h, ← Finset.sum_filter]

end YMFlow.Lib.Torus.VT

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2

theorem taylorCoeff_fun_add {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    taylorCoeff n (fun s => f s + g s) = taylorCoeff n f + taylorCoeff n g := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_add hf hg, add_div]

theorem taylorCoeff_fun_sum {ι : Type} (I : Finset ι) {f : ι → ℝ → ℝ} {n : ℕ}
    (hf : ∀ i ∈ I, ContDiffAt ℝ n (f i) 0) :
    taylorCoeff n (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, taylorCoeff n (f i) := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_sum hf, Finset.sum_div]

theorem taylorCoeff_fun_neg (f : ℝ → ℝ) (n : ℕ) :
    taylorCoeff n (fun s => -f s) = -taylorCoeff n f := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_neg, neg_div]

theorem contDiffAt_ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ)
    (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g 0) (V : E) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => g (s • V)) 0 := by
  have hg' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ((fun s : ℝ => s • V) 0) := by
    simpa using hg
  exact ContDiffAt.comp (g := g) (f := fun s : ℝ => s • V) 0 hg'
    (contDiff_id.smul contDiff_const).contDiffAt

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The sum over the tuples of links of a torus of a multilinear map at a field which vanishes on the tree is the
sum over the tuples of free links. -/
theorem sum_links_eq_sum_free (b : ℕ) {L : ℕ+} {d : ℕ}
    (Φ : (Fin d → Link (Torus L)) → ContinuousMultilinearMap ℝ (fun _ : Fin d => Lie N) ℝ)
    (A : Field (Torus L) (Lie N)) (hA : ∀ e, inTreeT b e → A e = 0) :
    ∑ es : Fin d → Link (Torus L), Φ es (fun i => A (es i)) =
      ∑ xs : Fin d → FreeT b L, Φ (fun i => (xs i).1) (fun i => A (xs i).1) := by
  classical
  let emb : (Fin d → FreeT b L) → (Fin d → Link (Torus L)) := fun xs i => (xs i).1
  have hemb : Function.Injective emb := by
    intro xs xs' h
    funext i
    exact Subtype.ext (congrFun h i)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)), Finset.sum_image
    (fun s _ s' _ h => hemb h)]
  intro es _ hes
  have : ∃ i, inTreeT b (es i) := by
    by_contra hn
    exact hes (Finset.mem_image.2 ⟨fun i => ⟨es i, fun h => hn ⟨i, h⟩⟩, Finset.mem_univ _, rfl⟩)
  obtain ⟨i, hi⟩ := this
  exact (Φ es).map_coord_zero i (hA _ hi)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {Lc Lf : ℕ+}

/-- The Taylor coefficient of order `0` of a torus sum along a ray vanishes. -/
theorem taylorCoeff_zero_onTorus (W : LocalAction N c Cj) (A : Field (Torus Lf) (Lie N)) :
    taylorCoeff 0 (fun s => W.onTorus (expField (s • A))) = 0 := by
  unfold taylorCoeff
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [onTorus_expField]
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold summ
  simp only [Wf_one, W.flat, tsum_zero]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {Lc Lf : ℕ+}
variable {ε : ℝ}

theorem fineFieldT_smul (K : Construction N ε) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT K.b e → A e = 0) (s : ℝ) :
    fineFieldT K.b (s • Sum.elim (fun x : FreeT K.b Lf => A x.1) B) = s • A := by
  funext e
  unfold fineFieldT
  split_ifs with h
  · simp [hA e h]
  · rfl

theorem gT_ray (K : Construction N ε) (f : Link (Torus Lc)) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) (s : ℝ) :
    gT K f (s • Sum.elim (fun x : FreeT K.b Lf => A x.1) B) =
      rho (expField (s • B) f * (K.qLocal (expField (s • A)) f)⁻¹) := by
  unfold gT
  rw [fineFieldT_smul K A B hA]
  rfl

theorem contDiffAt_logUpsilonNeg (H : HaarChart N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logUpsilonNeg H) 0 := by
  have hJ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H.J 0 :=
    H.J_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self H.r_pos))
  have h0 : 0 < H.J 0 := H.J_pos 0 (Metric.mem_ball_self H.r_pos)
  show ContDiffAt ℝ _ (fun X => -Real.log (H.J X / H.J 0)) 0
  exact ((hJ.div_const (H.J 0)).log (by rw [div_self h0.ne']; exact one_ne_zero)).neg

theorem contDiffAt_lu_slot {Fi Co : Type} [Fintype Fi] [Fintype Co] (H : HaarChart N) (x : Fi) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : Fi ⊕ Co → Lie N => logUpsilonNeg H (X (Sum.inl x))) 0 := by
  have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logUpsilonNeg H)
      ((fun X : Fi ⊕ Co → Lie N => X (Sum.inl x)) 0) := contDiffAt_logUpsilonNeg H
  exact ContDiffAt.comp (g := logUpsilonNeg H) (f := fun X : Fi ⊕ Co → Lie N => X (Sum.inl x)) 0 hg
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fi ⊕ Co => Lie N) (Sum.inl x)).contDiff.contDiffAt

theorem actionForms_eq {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (h : Fin (q + 1)) (d : ℕ) (hd : 1 ≤ d) :
    actionForms W h d = coverForm (W h).a d hd := by
  unfold actionForms
  rw [dif_pos hd, dif_pos h.isLt]

theorem torusPhi_ray (K : Construction N ε) (W0 : LocalAction N c Cj) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    (fun s : ℝ => torusPhi K W0 (expField (s • A)) (expField (s • B))) =
      fun s => W0.onTorus (expField (s • A)) +
        ∑ f, gT K f (s • Sum.elim (fun x : FreeT K.b Lf => A x.1) B) := by
  funext s
  unfold torusPhi
  simp only [gT_ray K _ A B hA]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus.VT

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}
variable {Lc Lf : ℕ+}

end YMFlow.Lib.Torus.VT

namespace YMFlow.Lib.Torus

open MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped Matrix
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem ae_tree_zero {Lf : ℕ+} (b : ℕ) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (h0 : ∀ e, inTreeT b e → Γ e e = 0) :
    ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)), ∀ e, inTreeT b e → fieldOfCoord x e = 0 := by
  have h1 : ∀ i : Link (Torus Lf) × LieIdx N, ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)),
      inTreeT b i.1 → x i = 0 := by
    intro i
    by_cases hi : inTreeT b i.1
    · have hm := measurePreserving_eval_multivariateGaussian (μ := 0) hΓ (i := i)
      have hv : covMatT (N := N) Γ i i = 0 := by simp [covMatT, h0 _ hi]
      rw [hv, Real.toNNReal_zero] at hm
      have hd : ∀ᵐ y ∂(gaussianReal ((0 : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) i) 0), y = 0 := by
        rw [gaussianReal_zero_var, ae_dirac_eq]
        exact Filter.eventually_pure.2 (by simp)
      filter_upwards [hm.quasiMeasurePreserving.ae hd] with x hx _
      exact hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  filter_upwards [ae_all_iff.2 h1] with x hx e he
  unfold fieldOfCoord
  exact Finset.sum_eq_zero fun a _ => by rw [hx (e, a) he, zero_smul]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped Matrix
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {ε : ℝ}

theorem gammaT_tree (K : Construction N ε) (Kq : Kern) {Lc Lf : ℕ+} {e : Link (Torus Lf)} (he : inTreeT K.b e)
    (e' : Link (Torus Lf)) : gammaT K.params Lc Lf Kq e e' = 0 := by
  unfold gammaT
  rw [dif_neg]
  exact fun h => h.1 he

theorem jmapT_tree (K : Construction N ε) (Kq : Kern) {Lc Lf : ℕ+} {e : Link (Torus Lf)} (he : inTreeT K.b e)
    (f : Link (Torus Lc)) : jmapT K.params Lc Lf Kq e f = 0 := by
  unfold jmapT
  simp [gammaT_tree K Kq he]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The cover form is invariant under all translations of `ℤ⁴`. -/
theorem coverForm_shift (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) (v : Pt ℤ) (es : Fin l → Link ℤ) :
    coverForm W.a l hl (fun i => ((es i).1 + v, (es i).2)) = coverForm W.a l hl es := by
  unfold coverForm
  simp only [derivForm_shift (W.a _) _ (W.dep _) (W.smooth _)]
  rw [← (Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)).tsum_eq]
  refine tsum_congr fun t => ?_
  simp only [Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq,
    add_sub_add_right_eq_sub]

theorem contDiffAt_torusPhi_ray (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun s : ℝ => torusPhi K W0 (expField (s • A)) (expField (s • B))) 0 := by
  rw [torusPhi_ray K W0 A B hA]
  exact (contDiff_onTorus W0.toLocalTerms A).contDiffAt.add
    (ContDiffAt.sum fun f _ => contDiffAt_ray _ (contDiffAt_gT K f) _)

theorem contDiffAt_log_ray (H : HaarChart N) (X : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => Real.log (H.J (s • X) / H.J 0)) 0 := by
  have h := (contDiffAt_ray _ (contDiffAt_logUpsilonNeg H) X).neg
  have he : (fun s : ℝ => -logUpsilonNeg H (s • X)) = fun s : ℝ => Real.log (H.J (s • X) / H.J 0) := by
    funext s
    simp [logUpsilonNeg]
  rw [← he]
  exact h

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}
variable {Lc Lf : ℕ+}

theorem Tbar_periodic (K : Construction N ε) (a : Field (Torus Lf) (Lie N)) (g : Link ℤ) :
    Tbar K.b K.r K.R₀ K.ψ (periodic Lf a) g =
      ∑ e : Link (Torus Lf), K.params.Tb (periodic Lf (Pi.single e (1 : ℝ))) g • a e := by
  have h1 : periodic Lf a = fun g => ∑ e : Link (Torus Lf), (periodic Lf (Pi.single e (1 : ℝ)) g) • a e := by
    funext g
    simp [periodic, Pi.single_apply]
  rw [h1, ← TbarM_eq_Tbar, YMFlow.Lib.Misc.TbarM_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [TbarM_smul]
  rfl

theorem fineFieldT_V (K : Construction N ε) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT K.b e → A e = 0) :
    fineFieldT K.b (Sum.elim (fun x : FreeT K.b Lf => A x.1) B) = A := by
  have := fineFieldT_smul K A B hA 1
  simpa using this

theorem Tbar_ellT (K : Construction N ε) (f : Link (Torus Lc)) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    Tbar K.b K.r K.R₀ K.ψ (extendZero (YMFlow.Lib.Taylor.XB K) (ellT K f (Sum.elim (fun x : FreeT K.b Lf => A x.1) B)))
        ((0 : Pt ℤ), f.2) = ∑ e, TbT K.params Lc Lf f e • A e := by
  rw [YMFlow.Lib.Misc.Tbar_local K f.2 _ (translate (coarseZ K.b (liftPt f.1)) (periodic Lf A)) fun g hg => ?_]
  · rw [← TbarM_eq_Tbar, YMFlow.Lib.Misc.TbarM_translate, TbarM_eq_Tbar, Tbar_periodic]
    rfl
  · rw [YMFlow.Lib.Taylor.extendZero_mem _ hg, ellT_apply, fineFieldT_V K A B hA]
    rfl

open scoped Matrix.Norms.Frobenius in
theorem hasDerivAt_expEntry (b : Lie N) (s t : Fin N) :
    HasDerivAt (fun u : ℝ => (expSU (u • b) : Matrix (Fin N) (Fin N) ℂ) s t) (b.mat s t) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (𝔸 := Matrix (Fin N) (Fin N) ℂ) b.mat (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have h2 := (YMFlow.Lib.Taylor.entriesL N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have h3 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 s) t
  exact h3

end YMFlow.Lib.Torus
