module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Paper.Defs.S11Calc
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor12

/-!
# YMFlow.Lib.OneStep.OneStep02

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.Texp`
- `YMFlow.M2.Proofs.ScalingAll.Wnorm`
- `YMFlow.M2.Proofs.ThirdStep.Pull`
- `YMFlow.M2.Proofs.TreePolyN.Wexp`
- `YMFlow.M2.Proofs.FieldDensity.Terms`
- `YMFlow.M2.Proofs.Completion.Symm`
- `YMFlow.M2.Proofs.Vertices.Cover`
- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.Completion.CoverRaw`
- `YMFlow.M2.Proofs.Completion`
- `YMFlow.M2.Proofs.GraphsTorus.Inputs`
- `YMFlow.M2.Proofs.PertStep.Lin`
- `YMFlow.M2.Proofs.ThirdGauge.Near`
- `YMFlow.M2.Proofs.PertStep.Wilson`
- `YMFlow.M2.Proofs.PertStep.Tools`
- `YMFlow.M2.Proofs.Output.Inputs`
- `YMFlow.M2.Proofs.FlowSeries.Cover`
- `YMFlow.M2.Proofs.FlowSeries.Setup`
- `YMFlow.M2.Proofs.PertStep.Step`
- `YMFlow.M2.Proofs.FormalZ.WFin4`
- `YMFlow.M2.Proofs.FormalZ.WLim`
- `YMFlow.M3.Proofs.Colour.Fierz`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- `w = (y₀ + z₀/2) z₁`, the exponent of the covariant form (11:108). -/
def wr (y z : Pt ℤ) : ℝ := ((y 0 : ℝ) + (z 0 : ℝ) / 2) * (z 1 : ℝ)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow

theorem pdist_coarse_ge (L : ℕ) (x y : Pt ℤ) :
    L * pdist x y ≤ pdist (coarseZ L x) (coarseZ L y) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset Dir) Finset.univ_nonempty
    (fun i => CoordAbs.cabs (x i - y i))
  unfold pdist
  rw [hi]
  refine le_trans ?_ (Finset.le_sup (f := fun i => CoordAbs.cabs (coarseZ L x i - coarseZ L y i))
    (Finset.mem_univ i))
  simp only [CoordAbs.cabs, coarseZ]
  rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The pullback of a coefficient function by a kernel from coarse to fine links. -/
def pullC (J : Kern) {l : ℕ} (d : (Fin l → Link ℤ) → (Fin l → Lie N) → ℝ)
    (E : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  ∑' e' : Fin l → Link ℤ, (∏ s, J (e' s) (E s)) * d e' Xs

/-- The basic multilinear map `X ↦ Π_i ⟨u_{α_i}, X_i⟩`. -/
def basM {l : ℕ} (α : Fin l → LieIdx N) : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin l) ℝ).compContinuousLinearMap
    (fun i => innerSL ℝ (lieBasis N (α i)))

/-- The form with the basis values of `d`. -/
def formOf {l : ℕ} (d : (Fin l → Link ℤ) → (Fin l → Lie N) → ℝ) : Form N l := fun es =>
  ∑ α : Fin l → LieIdx N, d es (YMFlow.Lib.Gaussian.bas α) • basM α

theorem formOf_bas {l : ℕ} (d : (Fin l → Link ℤ) → (Fin l → Lie N) → ℝ) (es : Fin l → Link ℤ)
    (β : Fin l → LieIdx N) : formOf d es (YMFlow.Lib.Gaussian.bas β) = d es (YMFlow.Lib.Gaussian.bas β) := by
  classical
  have hon := orthonormal_iff_ite.1 (lieBasis N).orthonormal
  simp only [formOf, basM, sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
    innerSL_apply_apply, smul_eq_mul, YMFlow.Lib.Gaussian.bas, hon]
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hα
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

theorem rowNorm_formOf {l' : ℕ} (d : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ)
    (f : Link ℤ) (D : ℝ) : (formOf d).rowNorm f D = YMFlow.M2.coefRowNorm d f D := by
  unfold Form.rowNorm YMFlow.M2.coefRowNorm
  refine tsum_congr fun es => ?_
  rw [YMFlow.Lib.Gaussian.coordDerivMax_congr (formOf_bas d _)]

theorem formPullK_bas (J : Kern) {l : ℕ} (d : (Fin l → Link ℤ) → (Fin l → Lie N) → ℝ)
    (E : Fin l → Link ℤ) (hs : Summable fun fs : Fin l → Link ℤ => (∏ s, J (fs s) (E s)) • formOf d fs)
    (β : Fin l → LieIdx N) : YMFlow.M2.formPullK J (formOf d) E (YMFlow.Lib.Gaussian.bas β) = pullC J d E (YMFlow.Lib.Gaussian.bas β) := by
  unfold YMFlow.M2.formPullK pullC
  rw [← (ContinuousMultilinearMap.hasSum_eval hs.hasSum (YMFlow.Lib.Gaussian.bas β)).tsum_eq]
  refine tsum_congr fun fs => ?_
  rw [smul_apply, smul_eq_mul, formOf_bas]

/-- The family of forms of `formPullK` is summable where its basis coefficients are. -/
theorem summable_pull_family (J : Kern) {l : ℕ} (d : (Fin l → Link ℤ) → (Fin l → Lie N) → ℝ)
    (E : Fin l → Link ℤ)
    (h : ∀ α : Fin l → LieIdx N, Summable fun fs : Fin l → Link ℤ => (∏ s, J (fs s) (E s)) * d fs (YMFlow.Lib.Gaussian.bas α)) :
    Summable fun fs : Fin l → Link ℤ => (∏ s, J (fs s) (E s)) • formOf d fs := by
  have he : (fun fs : Fin l → Link ℤ => (∏ s, J (fs s) (E s)) • formOf d fs) =
      fun fs => ∑ α : Fin l → LieIdx N, ((∏ s, J (fs s) (E s)) * d fs (YMFlow.Lib.Gaussian.bas α)) • basM α := by
    funext fs
    simp only [formOf, Finset.smul_sum, smul_smul]
  rw [he]
  exact summable_sum fun α _ => (h α).smul_const _

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The sign of a signed link. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem toAdd_list_prod' {G : Type} [AddCommGroup G] :
    ∀ l : List (Multiplicative G), (l.prod).toAdd = (l.map Multiplicative.toAdd).sum
  | [] => rfl
  | a :: l => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons, toAdd_mul]
    rw [toAdd_list_prod' l]

theorem W0_eq_loop (A : Field ℤ (Lie N)) (z : Pt ℤ) (i : Dir) :
    W0 A (z, i) = ((loopL z i).map fun a => sgn a.2 • A a.1).sum := by
  unfold W0
  rw [loopHol_eq_lval, lval, toAdd_list_prod', List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨f, b⟩ := a
  cases b <;> simp [sgn]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open Filter Topology
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `cNorm` is monotone in the order. -/
theorem cNorm_toReal_mono (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) {m j : ℕ} (hmj : m ≤ j) :
    (cNorm (W.a S) S m).toReal ≤ (cNorm (W.a S) S j).toReal := by
  refine ENNReal.toReal_mono (cNorm_ne_top W S j) ?_
  unfold cNorm
  exact biSup_mono fun i hi => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) (by omega))

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ}

/-- `σ ↦ τσ` as an equivalence of the point symmetries. -/
def lmulEquiv (τ : PointSym) : PointSym ≃ PointSym where
  toFun σ := YMFlow.Lib.LatticeSym.mulPS τ σ
  invFun σ := YMFlow.Lib.LatticeSym.mulPS (inversePointSym τ) σ
  left_inv σ := by
    show YMFlow.Lib.LatticeSym.mulPS (inversePointSym τ) (YMFlow.Lib.LatticeSym.mulPS τ σ) = σ
    rw [← YMFlow.Lib.LatticeSym.mulPS_assoc, YMFlow.Lib.LatticeSym.mulPS_inv, YMFlow.Lib.LatticeSym.idPS_mulPS]
  right_inv σ := by
    show YMFlow.Lib.LatticeSym.mulPS τ (YMFlow.Lib.LatticeSym.mulPS (inversePointSym τ) σ) = σ
    rw [← YMFlow.Lib.LatticeSym.mulPS_assoc, YMFlow.Lib.LatticeSym.inv_mulPS, YMFlow.Lib.LatticeSym.idPS_mulPS]

theorem imageSet_inv_mul (τ σ : PointSym) (Y : Finset (Link ℤ)) :
    (inversePointSym σ).imageSet Y = (inversePointSym (YMFlow.Lib.LatticeSym.mulPS τ σ)).imageSet (τ.imageSet Y) := by
  apply (YMFlow.Lib.LatticeSym.setEquiv (YMFlow.Lib.LatticeSym.mulPS τ σ)).injective
  show (YMFlow.Lib.LatticeSym.mulPS τ σ).imageSet _ = (YMFlow.Lib.LatticeSym.mulPS τ σ).imageSet _
  rw [YMFlow.Lib.LatticeSym.imageSet_imageSet_inv, YMFlow.Lib.LatticeSym.imageSet_mul, YMFlow.Lib.LatticeSym.imageSet_imageSet_inv]

/-- The normalized family is invariant under the point symmetries. -/
theorem normalize_pull (b : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (τ : PointSym)
    (Y : Finset (Link ℤ)) (W : Field ℤ (SU N)) :
    normalizeFamily b Y ((τ.toSym : Sym ℤ).pull W) = normalizeFamily b (τ.imageSet Y) W := by
  unfold normalizeFamily
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (lmulEquiv τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  show _ = b ((inversePointSym (YMFlow.Lib.LatticeSym.mulPS τ σ)).imageSet (τ.imageSet Y))
      (((YMFlow.Lib.LatticeSym.mulPS τ σ).toSym : Sym ℤ).pull W) - b ((inversePointSym (YMFlow.Lib.LatticeSym.mulPS τ σ)).imageSet (τ.imageSet Y)) 1
  rw [YMFlow.Lib.LatticeSym.pull_mul, ← imageSet_inv_mul]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

theorem proj_liftPt_add_smul (y : Pt (Torus L)) (w : Pt ℤ) :
    proj L (liftPt y + ((L : ℕ) : ℤ) • w) = y := by
  funext k
  simp [proj, liftPt]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The families of functions `a_X`. -/
abbrev Fam (N : ℕ) : Type := Finset (Link ℤ) → Field ℤ (SU N) → ℝ

/-- The normalization as a linear map. -/
def normL : Fam N →ₗ[ℝ] Fam N where
  toFun := normalizeFamily
  map_add' a b := by
    funext Y U
    simp only [normalizeFamily, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  map_smul' r a := by
    funext Y U
    simp only [normalizeFamily, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring

/-- The families which are functions of their sets and of class `C^l`. -/
def GoodFam (l : ℕ) (a : Fam N) : Prop :=
  (∀ X, DependsOn (a X) (X : Set (Link ℤ))) ∧ ∀ X, IsCk (l : WithTop ℕ∞) (a X) X

theorem goodFam_add {l : ℕ} {a b : Fam N} (ha : GoodFam l a) (hb : GoodFam l b) :
    GoodFam l (a + b) := by
  refine ⟨fun X U U' h => ?_, fun X U => (ha.2 X U).add (hb.2 X U)⟩
  show a X U + b X U = a X U' + b X U'
  rw [ha.1 X U U' h, hb.1 X U U' h]

theorem goodFam_smul {l : ℕ} (r : ℝ) {a : Fam N} (ha : GoodFam l a) : GoodFam l (r • a) := by
  refine ⟨fun X U U' h => ?_, fun X U => (ha.2 X U).const_smul r⟩
  show r * a X U = r * a X U'
  rw [ha.1 X U U' h]

theorem cNorm_add_le {f g : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f X) (hg : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) g X) (j : ℕ) :
    cNorm (fun V => f V + g V) X j ≤ cNorm f X j + cNorm g X j := by
  refine cNorm_le_of_forall _ _ _ _ fun U i hi => ?_
  have e : derivX (fun V => f V + g V) X U i = derivX f X U i + derivX g X U i := by
    unfold derivX
    exact iteratedFDeriv_add_apply (contDiffAt_nat_of_isCk hf U i) (contDiffAt_nat_of_isCk hg U i)
  rw [e]
  calc (‖derivX f X U i + derivX g X U i‖₊ : ℝ≥0∞)
      ≤ ‖derivX f X U i‖₊ + ‖derivX g X U i‖₊ := by
        rw [← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.2 (nnnorm_add_le (derivX f X U i) (derivX g X U i))
    _ ≤ cNorm f X j + cNorm g X j := add_le_add (le_cNorm f X U hi) (le_cNorm g X U hi)

theorem cNorm_zero (X : Finset (Link ℤ)) (j : ℕ) :
    cNorm (fun _ : Field ℤ (SU N) => (0 : ℝ)) X j = 0 := by
  refine le_antisymm (cNorm_le_of_forall _ _ _ _ fun U i _ => ?_) bot_le
  have e : derivX (fun _ : Field ℤ (SU N) => (0 : ℝ)) X U i = 0 := by
    unfold derivX
    have hc : chart (fun _ : Field ℤ (SU N) => (0 : ℝ)) X U = fun _ => 0 := rfl
    rw [hc, iteratedFDeriv_fun_zero]
    rfl
  rw [e, nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin i => (X → Lie N)) ℝ),
    ENNReal.coe_zero]

/-- Point symmetry of a family: `a_Y(U^τ) = a_{τY}(U)`. -/
def PtSym (a : Fam N) : Prop :=
  ∀ (τ : PointSym) (Y : Finset (Link ℤ)) (V : Field ℤ (SU N)),
    a Y ((τ.toSym : Sym ℤ).pull V) = a (τ.imageSet Y) V

theorem ptSym_add {a b : Fam N} (ha : PtSym a) (hb : PtSym b) : PtSym (a + b) := fun τ Y V => by
  show a Y _ + b Y _ = a _ V + b _ V
  rw [ha, hb]

theorem ptSym_normalize (b : Fam N) : PtSym (normalizeFamily b) := fun τ Y V =>
  normalize_pull b τ Y V

/-- A point-symmetric family which vanishes at `1` is its own normalization. -/
theorem normalize_fixed {a : Fam N} (hP : PtSym a) (hflat : ∀ X, a X 1 = 0) :
    normalizeFamily a = a := by
  funext Y U
  unfold normalizeFamily
  have h : ∀ σ : PointSym, a ((inversePointSym σ).imageSet Y) ((σ.toSym : Sym ℤ).pull U) -
      a ((inversePointSym σ).imageSet Y) 1 = a Y U := fun σ => by
    rw [hP, hflat, sub_zero, YMFlow.Lib.LatticeSym.imageSet_imageSet_inv]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by rw [card_pointSym]; norm_num), one_mul]

theorem wnorm_mono_Actions {l : ℕ} (F : Form N l) {ν₁ ν₂ : ℝ} (h : ν₁ ≤ ν₂) : F.wnorm ν₁ ≤ F.wnorm ν₂ :=
  iSup_mono fun _ => iSup_mono fun _ => ENNReal.tsum_le_tsum fun _ => by
    gcongr

theorem wnorm_sub_le {l : ℕ} (F G : Form N l) (ν : ℝ) : (F - G).wnorm ν ≤ F.wnorm ν + G.wnorm ν := by
  unfold Form.wnorm
  refine iSup_le fun e => iSup_le fun i => ?_
  calc ∑' es : {es : Fin l → Link ℤ // es i = e},
        ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖(F - G) es.1‖₊ : ℝ≥0∞)
      ≤ ∑' es : {es : Fin l → Link ℤ // es i = e},
        (ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞) +
          ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖G es.1‖₊ : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [← mul_add, Pi.sub_apply, ← ENNReal.coe_add]
        gcongr
        exact nnnorm_sub_le (F es.1) (G es.1)
    _ = _ := ENNReal.tsum_add
    _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin l) => ∑' es : {es : Fin l → Link ℤ // es i = e},
          ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e i)
        (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin l) => ∑' es : {es : Fin l → Link ℤ // es i = e},
          ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖G es.1‖₊ : ℝ≥0∞)) e i)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal ContDiff
variable {N l : ℕ} [NeZero l]

/-- The tuple translated by `x`. -/
def shiftT (x : Pt ℤ) (ps : Fin l → Plaq ℤ) : Fin l → Plaq ℤ := fun i => (ps i).shift x

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

theorem avgForm_eq {l : ℕ} (F : Form N l) (hF : F.SymInv) : avgForm F = F := by
  have hF' : ∀ σ : PointSym, Form.pull σ F = F := hF
  unfold avgForm
  simp only [hF', Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by rw [card_pointSym]; norm_num),
    one_smul]

theorem avgForm_zero {l : ℕ} : avgForm (0 : Form N l) = 0 := by
  funext es
  rw [avgForm_apply]
  simp [pull_form_eq]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem wnorm_zero {l : ℕ} (ν : ℝ) : (0 : Form N l).wnorm ν = 0 := by
  have h0 : ∀ es : Fin l → Link ℤ, (‖(0 : Form N l) es‖₊ : ℝ≥0∞) = 0 := fun es => by
    rw [show (0 : Form N l) es = 0 from rfl,
      @nnnorm_zero (ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _]
    rfl
  refine ENNReal.iSup_eq_zero.2 fun e => ENNReal.iSup_eq_zero.2 fun i => ?_
  simp only [h0, mul_zero, tsum_zero]

/-- The forms of `GraphsInput`, cut off outside its pairs. -/
def cutG (q n : ℕ) (G : ℕ → (l : ℕ) → Form N l) : ℕ → (l : ℕ) → Form N l := fun h l =>
  if h ≤ q ∧ 2 ≤ l ∧ 1 ≤ l + 2 * h - 2 ∧ l + 2 * h - 2 ≤ n then G h l else 0

theorem seedZ_cutG {ε : ℝ} (K : Construction N ε) (H : HaarChart N) (q n : ℕ) (G : ℕ → (l : ℕ) → Form N l)
    {j d : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : seedZ K H q (cutG q n G) j d = seedZ K H q G j d := by
  funext s
  simp only [seedZ, heatSeed]
  congr 1
  split_ifs with hc
  · have : cutG q n G ((j + 2 - d) / 2) d = G ((j + 2 - d) / 2) d :=
      if_pos ⟨hc.2.2.2, hc.1, by omega, by omega⟩
    rw [this]
  · rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem cNorm_smul_le {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f X) (r : ℝ) (j : ℕ) :
    cNorm (fun V => r * f V) X j ≤ ‖r‖₊ * cNorm f X j := by
  refine cNorm_le_of_forall _ _ _ _ fun U i hi => ?_
  have e : derivX (fun V => r * f V) X U i = r • derivX f X U i := by
    unfold derivX
    have hc : chart (fun V => r * f V) X U = r • chart f X U := rfl
    rw [hc]
    exact iteratedFDeriv_const_smul_apply (contDiffAt_nat_of_isCk hf U i)
  rw [e]
  calc (‖r • derivX f X U i‖₊ : ℝ≥0∞) ≤ ‖r‖₊ * ‖derivX f X U i‖₊ := by
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_le_coe.2 (nnnorm_smul_le r (derivX f X U i))
    _ ≤ ‖r‖₊ * cNorm f X j := by gcongr; exact le_cNorm f X U hi

theorem wnorm_smul_le {l : ℕ} (r : ℝ) (F : Form N l) (ν : ℝ) :
    (r • F).wnorm ν ≤ ‖r‖₊ * F.wnorm ν := by
  unfold Form.wnorm
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun e => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun i => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [mul_left_comm, Pi.smul_apply, ← ENNReal.coe_mul]
  gcongr
  exact nnnorm_smul_le r (F es.1)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- `|A|_{e,D} ≤ K` from `|A_g| ≤ K (1 + |e - g|)^D`. -/
theorem weightedSup_le_of {A : Field ℤ (Lie N)} {e : Link ℤ} {D K : ℝ}
    (h : ∀ g, ‖A g‖ ≤ K * (1 + (ldist e g : ℝ)) ^ D) : weightedSup A e D ≤ ENNReal.ofReal K := by
  refine iSup_le fun g => ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < (1 + (ldist e g : ℝ)) ^ D :=
    Real.rpow_pos_of_pos (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ldist e g)]) _
  rw [div_le_iff₀ hpos]; exact h g

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ}

theorem hol_translate (x : Pt ℤ) (U : Field ℤ (SU N)) (p : Plaq ℤ) :
    hol (translate x U) p = hol U (p.1 + x, p.2) := by
  unfold hol translate
  simp only [add_right_comm _ x]

/-- The plaquettes shifted by `x`. -/
def plaqShift (x : Pt ℤ) : Plaq ℤ ≃ Plaq ℤ := Equiv.prodCongr (Equiv.addRight x) (Equiv.refl _)

theorem wilsonDiff_translate (x : Pt ℤ) (U V : Field ℤ (SU N)) :
    wilsonDiff (translate x U) (translate x V) = wilsonDiff U V := by
  unfold wilsonDiff
  simp only [hol_translate]
  exact (plaqShift x).tsum_eq fun p => rho (hol V p) - rho (hol U p)

theorem ap_add_unit (σ : PointSym) (x : Pt ℤ) (i : Dir) :
    YMFlow.Lib.LatticeSym.ap σ (x + unit i) = YMFlow.Lib.LatticeSym.ap σ x + (if σ.2 (σ.1 i) then -unit (σ.1 i) else unit (σ.1 i)) := by
  rw [YMFlow.Lib.LatticeSym.ap_add, YMFlow.Lib.LatticeSym.ap_unit]
  split_ifs <;> simp

/-- A link at the origin of the plaquette `(0, ij)` has the direction `ij.1` or `ij.2`. -/
theorem dir_of_mem_pl {ij : {ij : Dir × Dir // ij.1 < ij.2}} {k : Dir} (h : ((0 : Pt ℤ), k) ∈ pl ij) :
    k = ij.1.1 ∨ k = ij.1.2 := by
  unfold pl at h
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1 h
  fin_cases m <;> simp [Plaq.links, Prod.ext_iff, YMFlow.Lib.Misc.unit_ne_zero] at hm <;>
    first | exact Or.inl hm.symm | exact Or.inr hm.symm

theorem mem_pl_fst (ij : {ij : Dir × Dir // ij.1 < ij.2}) : ((0 : Pt ℤ), ij.1.1) ∈ pl ij :=
  Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩

theorem mem_pl_snd (ij : {ij : Dir × Dir // ij.1 < ij.2}) : ((0 : Pt ℤ), ij.1.2) ∈ pl ij :=
  Finset.mem_image.2 ⟨3, Finset.mem_univ _, rfl⟩

theorem pl_injective : Function.Injective (pl : {ij : Dir × Dir // ij.1 < ij.2} → Finset (Link ℤ)) := by
  intro ij ij' h
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  obtain ⟨⟨i', j'⟩, hij'⟩ := ij'
  have h1 := dir_of_mem_pl (h ▸ mem_pl_fst ⟨(i, j), hij⟩)
  have h2 := dir_of_mem_pl (h ▸ mem_pl_snd ⟨(i, j), hij⟩)
  simp only at h1 h2 hij hij'
  have hv : i.val = i'.val ∨ i.val = j'.val := h1.imp (congrArg Fin.val) (congrArg Fin.val)
  have hw : j.val = i'.val ∨ j.val = j'.val := h2.imp (congrArg Fin.val) (congrArg Fin.val)
  have hl : i.val < j.val := hij
  have hl' : i'.val < j'.val := hij'
  have key : i.val = i'.val ∧ j.val = j'.val := by omega
  exact Subtype.ext (Prod.ext (Fin.ext key.1) (Fin.ext key.2))

theorem canon_pl (ij : {ij : Dir × Dir // ij.1 < ij.2}) (U : Field ℤ (SU N)) :
    canonicalWilsonTerm (pl ij) U = rho (hol U ((0 : Pt ℤ), ij)) := by
  rw [canon_eq]
  simp only [pl_injective.eq_iff]
  rw [Finset.sum_ite_eq' Finset.univ ij]
  simp [pf, wilsonCoverTerm]

theorem canon_eq_zero {X : Finset (Link ℤ)} (h : ∀ ij, pl ij ≠ X) (U : Field ℤ (SU N)) :
    canonicalWilsonTerm X U = 0 := by
  rw [canon_eq]
  exact Finset.sum_eq_zero fun ij _ => if_neg (h ij)

/-- **The formal differences of the canonical Wilson family are Wilson's.** -/
theorem diff_canon {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (hW : W.a = canonicalWilsonTerm)
    (U V : Field ℤ (SU N)) : W.diff U V = wilsonDiff U V := by
  unfold LocalTerms.diff wilsonDiff
  rw [hW]
  let g : Plaq ℤ → Pt ℤ × Finset (Link ℤ) := fun p => (p.1, pl p.2)
  have hg : Function.Injective g := by
    intro p p' h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext h.1 (pl_injective h.2)
  have hsupp : Function.support (fun t : Pt ℤ × Finset (Link ℤ) =>
      canonicalWilsonTerm t.2 (translate t.1 V) - canonicalWilsonTerm t.2 (translate t.1 U)) ⊆
      Set.range g := by
    intro t ht
    by_contra hr
    apply ht
    have h : ∀ ij, pl ij ≠ t.2 := fun ij hij => hr ⟨(t.1, ij), by simp [g, hij]⟩
    simp only [canon_eq_zero h, sub_self]
  rw [← hg.tsum_eq hsupp]
  refine tsum_congr fun p => ?_
  simp only [g, canon_pl, hol_translate, zero_add]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

theorem toForm_prime_apply (Kp : Kern) (es : Fin 2 → Link ℤ) (Xs : Fin 2 → Lie N) :
    CKern.toForm (primeCoord (N := N) Kp 2) es Xs = Kp (es 0) (es 1) * inner ℝ (Xs 0) (Xs 1) := by
  unfold CKern.toForm
  rw [sum_apply]
  simp only [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_two, innerSL_apply_apply, smul_eq_mul]
  rw [← (piFinTwoEquiv fun _ => LieIdx N).symm.sum_comp, Fintype.sum_prod_type]
  simp only [primeCoord, piFinTwoEquiv_symm_apply, dite_true, Fin.zero_eta, Fin.mk_one,
    Fin.cons_zero, Fin.cons_one]
  have e2 : ∀ x : LieIdx N, ∑ y, Kp (es 0) (es 1) * (if x = y then (1 : ℝ) else 0) *
      (inner ℝ (lieBasis N x) (Xs 0) * inner ℝ (lieBasis N y) (Xs 1)) =
      Kp (es 0) (es 1) * (inner ℝ (Xs 0) (lieBasis N x) * inner ℝ (lieBasis N x) (Xs 1)) := by
    intro x
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [if_neg (Ne.symm hy)]; ring) (by simp),
      if_pos rfl, real_inner_comm (lieBasis N x) (Xs 0)]
    ring
  rw [Finset.sum_congr rfl fun x _ => e2 x, ← Finset.mul_sum, (lieBasis N).sum_inner_mul_inner]

theorem norm_toForm_prime_le (Kp : Kern) (es : Fin 2 → Link ℤ) :
    ‖CKern.toForm (primeCoord (N := N) Kp 2) es‖ ≤ |Kp (es 0) (es 1)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun Xs => ?_
  rw [toForm_prime_apply, Fin.prod_univ_two, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    (abs_nonneg _)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The weighted sum of `D^l` of the functions of local terms is finite (DerivNorm's hypothesis). -/
theorem weight_le_Output (W : LocalTerms N c Cj) (l : ℕ) :
    DerivNorm.weight W.a c l ≤ ENNReal.ofReal (Cj l) := W.summable l

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The uniform bound `‖D^lW(1)‖_{c/2} ≤ B_l` for all local terms with the constants `c`, `C_j`. -/
theorem coverForm_bound (hD : DerivNorm.Stmt N) (hc : 0 < c) (l : ℕ) (hl : 1 ≤ l) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ W : LocalTerms N c Cj, (coverForm W.a l hl).wnorm (c / 2) ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC0, hC⟩ := hD.1 l hl c hc
  refine ⟨max (C * Cj l) 0, le_max_right _ _, fun W => ?_⟩
  have h := (hC W.a W.dep (isCk_of_smooth W l)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (YMFlow.Lib.OneStep.weight_le_Output W l))).2
  refine h.trans ((mul_le_mul_right (YMFlow.Lib.OneStep.weight_le_Output W l) _).trans ?_)
  rw [← ENNReal.ofReal_mul hC0.le]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow Filter Topology
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem coverForm_bound' (hD : DerivNorm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (l : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (hl : 1 ≤ l) (W : LocalTerms N c Cj),
      (coverForm W.a l hl).wnorm (c / 2) ≤ ENNReal.ofReal B := by
  by_cases hl : 1 ≤ l
  · obtain ⟨B, hB0, hB⟩ := coverForm_bound (Cj := Cj) hD hc l hl
    exact ⟨B, hB0, fun _ W => hB W⟩
  · exact ⟨0, le_rfl, fun h => absurd h hl⟩

/-- The forms `D^lW_h(1)` of local actions with the constants `c`, `C_j`, bounded uniformly at the rate `c/2`,
up to the degree `n + 2`. -/
theorem forms_bound (hD : DerivNorm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (W : Fin (q + 1) → LocalAction N c Cj) (h l : ℕ), l ≤ n + 2 →
      (actionForms W h l).wnorm (c / 2) ≤ ENNReal.ofReal B := by
  choose B hB0 hB using fun l => coverForm_bound' (Cj := Cj) hD hc l
  refine ⟨∑ l ∈ Finset.range (n + 3), B l, Finset.sum_nonneg fun l _ => hB0 l, fun W h l hl => ?_⟩
  unfold actionForms
  split_ifs with h1 h2
  · refine (hB l h1 (W ⟨h, h2⟩).toLocalTerms).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Finset.single_le_sum (fun l _ => hB0 l) (Finset.mem_range.2 (by omega))
  · rw [YMFlow.Lib.OneStep.wnorm_zero]; exact zero_le
  · rw [YMFlow.Lib.OneStep.wnorm_zero]; exact zero_le

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem wnorm_cover_ne_top (hD : DerivNorm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (l : ℕ)
    (hl : 1 ≤ l) : (coverForm W.a l hl).wnorm (c / 2) ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := hD.1 l hl c W.c_pos
  have hw : DerivNorm.weight W.a c l ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable l)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw)
    (hC W.a W.dep (fun X U => (W.smooth X U).of_le (by exact_mod_cast le_top)) hw).2

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal NNReal Matrix
open Function MeasureTheory ProbabilityTheory MvPolynomial
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem toZ_degLE {d : ℕ} (P : Poly N d) : (P.toZ).DegLE d := by
  intro l hl
  funext s
  simp only [Poly.toZ, Form.coordZ, P.coef_eq_zero l hl]
  rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal NNReal Matrix Topology
open Function MeasureTheory ProbabilityTheory Filter
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem eval_eq_sum (G : ZPoly N) {d : ℕ} (hG : G.DegLE d) (B : Field ℤ (Lie N)) :
    ZPoly.eval G B = ∑ D ∈ Finset.range (d + 1), ∑' s : Fin D → Link ℤ × LieIdx N,
      G D s * ∏ i, inner ℝ (lieBasis N (s i).2) (B (s i).1) := by
  unfold ZPoly.eval
  refine tsum_eq_sum fun D hD => ?_
  rw [Finset.mem_range, not_lt] at hD
  rw [hG D (by omega)]
  simp

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ}

theorem pull_link (σ : PointSym) (U : Field ℤ (SU N)) (y : Pt ℤ) (k : Dir) :
    (σ.toSym : Sym ℤ).pull U (y, k) =
      if σ.2 (σ.1 k) then (U (YMFlow.Lib.LatticeSym.ap σ y - unit (σ.1 k), σ.1 k))⁻¹ else U (YMFlow.Lib.LatticeSym.ap σ y, σ.1 k) := by
  rw [YMFlow.Lib.LatticeSym.pull_eq, YMFlow.Lib.LatticeSym.sg_def, YMFlow.Lib.Resolvent.lk_eq]
  unfold YMFlow.Lib.Resolvent.fl
  by_cases h : σ.2 (σ.1 k) = true
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [h, hne]
  · simp [h]

/-- The holonomy of the pulled field: the four links of the image plaquette, with base point
`YMFlow.Lib.Resolvent.ub σ x i j`, in the order of the image directions. -/
theorem rho_hol_pull_eq (σ : PointSym) (U : Field ℤ (SU N)) (x : Pt ℤ) (i j : Dir) :
    rho ((σ.toSym : Sym ℤ).pull U (x, i) * (σ.toSym : Sym ℤ).pull U (x + unit i, j) *
        ((σ.toSym : Sym ℤ).pull U (x + unit j, i))⁻¹ * ((σ.toSym : Sym ℤ).pull U (x, j))⁻¹) =
      rho (U (YMFlow.Lib.Resolvent.ub σ x i j, σ.1 i) * U (YMFlow.Lib.Resolvent.ub σ x i j + unit (σ.1 i), σ.1 j) *
        (U (YMFlow.Lib.Resolvent.ub σ x i j + unit (σ.1 j), σ.1 i))⁻¹ * (U (YMFlow.Lib.Resolvent.ub σ x i j, σ.1 j))⁻¹) := by
  simp only [pull_link, ap_add_unit, YMFlow.Lib.Resolvent.ub, YMFlow.Lib.Resolvent.fl]
  generalize YMFlow.Lib.LatticeSym.ap σ x = a
  generalize σ.1 i = I
  generalize σ.1 j = J
  cases σ.2 I <;> cases σ.2 J <;> simp only [Bool.false_eq_true, if_false, if_true,
    sub_zero, inv_inv]
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + unit J := ⟨a - unit J, by abel⟩
    have h1 : b + unit J + unit I - unit J = b + unit I := by abel
    have h2 : b + unit J + -unit J = b := by abel
    have h3 : b + unit J - unit J = b := by abel
    simp only [h1, h2, h3]
    conv_rhs => rw [← YMFlow.Lib.Haar.rho_conj_inv (U (b, J))⁻¹]
    congr 1
    group
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + unit I := ⟨a - unit I, by abel⟩
    have h1 : b + unit I + unit J - unit I = b + unit J := by abel
    have h2 : b + unit I + -unit I = b := by abel
    have h3 : b + unit I - unit I = b := by abel
    simp only [h1, h2, h3]
    conv_rhs => rw [← YMFlow.Lib.Haar.rho_conj_inv (U (b, I))⁻¹]
    congr 1
    group
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + unit I + unit J := ⟨a - unit I - unit J, by abel⟩
    have h1 : b + unit I + unit J - unit I = b + unit J := by abel
    have h2 : b + unit I + unit J + -unit I - unit J = b := by abel
    have h3 : b + unit I + unit J + -unit J - unit I = b := by abel
    have h4 : b + unit I + unit J - unit J = b + unit I := by abel
    simp only [h1, h2, h3, h4]
    conv_rhs => rw [← YMFlow.Lib.Haar.rho_conj (U (b, J) * U (b + unit J, I))⁻¹]
    congr 1
    group

theorem rho_hol_pull (σ : PointSym) (U : Field ℤ (SU N)) (p : Plaq ℤ) :
    rho (hol ((σ.toSym : Sym ℤ).pull U) p) = rho (hol U (YMFlow.Lib.Resolvent.pm σ p)) := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have h := rho_hol_pull_eq σ U x i j
  unfold hol
  simp only at h ⊢
  rw [h]
  by_cases hl : σ.1 i < σ.1 j
  · have hs := YMFlow.Lib.Resolvent.pm_snd_of_lt σ (x, ⟨(i, j), hij⟩) hl
    have hf := YMFlow.Lib.Resolvent.pm_fst σ (x, ⟨(i, j), hij⟩)
    simp only at hs hf
    rw [hf, hs]
  · have hs := YMFlow.Lib.Resolvent.pm_snd_of_not_lt σ (x, ⟨(i, j), hij⟩) hl
    have hf := YMFlow.Lib.Resolvent.pm_fst σ (x, ⟨(i, j), hij⟩)
    simp only at hs hf
    rw [hf, hs, ← YMFlow.Lib.Misc.rho_inv]
    congr 1
    group

theorem wilsonDiff_pull (σ : PointSym) (U V : Field ℤ (SU N)) :
    wilsonDiff ((σ.toSym : Sym ℤ).pull U) ((σ.toSym : Sym ℤ).pull V) = wilsonDiff U V := by
  unfold wilsonDiff
  simp only [rho_hol_pull]
  exact (YMFlow.Lib.Resolvent.pmEquiv σ).tsum_eq fun p => rho (hol V p) - rho (hol U p)

theorem wilsonDiff_sym (Θ : Sym ℤ) (U V : Field ℤ (SU N)) :
    wilsonDiff (Θ.pull U) (Θ.pull V) = wilsonDiff U V := by
  rw [YMFlow.Lib.Misc.sym_pull_eq, YMFlow.Lib.Misc.sym_pull_eq Θ V, wilsonDiff_pull, wilsonDiff_translate]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open Matrix
open YMFlow
variable {N : ℕ}

/-- The matrix of the basis vector `u_β`. -/
abbrev ub (N : ℕ) (β : LieIdx N) : YMFlow.Lib.SUChart.Mat N := (lieBasis N β).mat

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem real_smul_mat (r : ℝ) (M : YMFlow.Lib.SUChart.Mat N) : r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem wnorm_mono_rate {l : ℕ} {ρ ν : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ν) (F : Form N l) : F.wnorm ρ ≤ F.wnorm ν :=
  iSup₂_mono fun _ _ => ENNReal.tsum_le_tsum fun _ =>
    mul_le_mul_left (YMFlow.Lib.Series.ofReal_exp_mono (hρ.trans h) h le_rfl) _

theorem wnorm_cutG_le {q n : ℕ} {η ν ρ : ℝ} (hρ : 0 ≤ ρ) (hρν : ρ ≤ ν) {G : ℕ → (l : ℕ) → Form N l}
    (hG : YMFlow.M2.GraphsInput q n η ν G) (h l : ℕ) : (cutG q n G h l).wnorm ρ ≤ ENNReal.ofReal η⁻¹ := by
  unfold cutG
  split_ifs with hc
  · exact (wnorm_mono_rate hρ hρν _).trans (hG h hc.1 l hc.2.1 hc.2.2.1 hc.2.2.2).2.2
  · rw [wnorm_zero]; exact zero_le

/-- **The seeds are bounded** up to the weight `n`, uniformly in the chart, `q` and the inputs. -/
theorem seed_bound {ε : ℝ} {K : Construction N ε} (hV : YMFlow.M2.Vertices.Stmt N ε K) (n : ℕ) {η ν ρ : ℝ} (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρν : ρ ≤ ν) : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l),
      YMFlow.M2.GraphsInput q n η ν G → ∀ j, 1 ≤ j → j ≤ n → ∀ d,
        YMFlow.M2.kernANorm (YMFlow.M2.posZ K.b) ρ (seedZ K H q G j d) ≤ ENNReal.ofReal M₀ := by
  have hC : ∀ j d : ℕ, ∃ C : ℝ, 1 ≤ j → ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l),
      YMFlow.M2.kernANorm (YMFlow.M2.posZ K.b) ρ (seedZ K H q G j d) ≤
        ENNReal.ofReal C + (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (G ((j + 2 - d) / 2) d).wnorm ρ := by
    intro j d
    by_cases hj : 1 ≤ j
    · obtain ⟨C, hC⟩ := hV.2.2.1 ρ j d hj
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Cf hCf using hC
  set D : ℝ := ((Fintype.card (LieIdx N) : ℕ) : ℝ)
  have hηi : 0 ≤ η⁻¹ := inv_nonneg.2 hη.le
  have hT : ∀ j d, 0 ≤ |Cf j d| + D ^ d * η⁻¹ := fun j d => by positivity
  refine ⟨∑ j ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 3), (|Cf j d| + D ^ d * η⁻¹),
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun d _ => hT j d, ?_⟩
  intro H q G hG j hj hjn d
  by_cases hd : j + 2 < d
  · rw [(hV.1 H q G).1 j hj d (Or.inl hd), YMFlow.Lib.Resolvent.kernANorm_zero]; exact zero_le
  rw [← seedZ_cutG K H q n G hj hjn]
  refine (hCf j d hj H q (cutG q n G)).trans ?_
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (wnorm_cutG_le hρ hρν hG _ _))).trans ?_
  rw [show (Fintype.card (LieIdx N) : ℝ≥0∞) = ENNReal.ofReal D by simp [D], ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hj' : j ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  have hd' : d ∈ Finset.range (n + 3) := Finset.mem_range.2 (by omega)
  exact (Finset.single_le_sum (fun d _ => hT j d) hd').trans
    (Finset.single_le_sum (f := fun j => ∑ d ∈ Finset.range (n + 3), (|Cf j d| + D ^ d * η⁻¹))
      (fun j _ => Finset.sum_nonneg fun d _ => hT j d) hj')

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

theorem tupleDiam_two (es : Fin 2 → Link ℤ) : tupleDiam es ≤ ldist (es 0) (es 1) := by
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  obtain ⟨s, t⟩ := st
  fin_cases s <;> fin_cases t
  · exact (YMFlow.Lib.Misc.ldist_self' _).le.trans (Nat.zero_le _)
  · exact le_rfl
  · exact (YMFlow.Lib.Series.ldist_comm _ _).le
  · exact (YMFlow.Lib.Misc.ldist_self' _).le.trans (Nat.zero_le _)

theorem term_prime_le (Kp : Kern) {ν : ℝ} (hν : 0 ≤ ν) (es : Fin 2 → Link ℤ) :
    ENNReal.ofReal (Real.exp (ν * tupleDiam es)) *
        (‖CKern.toForm (primeCoord (N := N) Kp 2) es‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (ν * ldist (es 0) (es 1))) * (‖Kp (es 0) (es 1)‖₊ : ℝ≥0∞) := by
  have h1 : (‖CKern.toForm (primeCoord (N := N) Kp 2) es‖₊ : ℝ≥0∞) ≤ ‖Kp (es 0) (es 1)‖₊ := by
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs]
    exact norm_toForm_prime_le Kp es
  have h2 : (tupleDiam es : ℝ) ≤ ldist (es 0) (es 1) := by exact_mod_cast tupleDiam_two es
  gcongr

/-- `‖K' ⊗ ⟨,⟩‖_ν ≤ ‖K'‖_ν`. -/
theorem wnorm_toForm_prime_le (Kp : Kern) {ν : ℝ} (hν : 0 ≤ ν) :
    (CKern.toForm (primeCoord (N := N) Kp 2)).wnorm ν ≤ Kp.wnorm ν := by
  unfold Form.wnorm Kern.wnorm
  refine iSup_le fun e => le_iSup_of_le e (iSup_le fun i => ?_)
  fin_cases i
  · refine le_max_of_le_left (le_trans (ENNReal.tsum_le_tsum fun es => ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective
        (g := fun e' => ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Kp e e'‖₊ : ℝ≥0∞))
        (f := fun es : {es : Fin 2 → Link ℤ // es 0 = e} => es.1 1) ?_))
    · have := term_prime_le (N := N) Kp hν es.1
      have h0 : es.1 0 = e := es.2
      rw [h0] at this
      exact this
    · intro x y hxy
      refine Subtype.ext (funext fun j => ?_)
      fin_cases j
      · exact x.2.trans y.2.symm
      · exact hxy
  · refine le_max_of_le_right (le_trans (ENNReal.tsum_le_tsum fun es => ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective
        (g := fun e' => ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖Kp e' e‖₊ : ℝ≥0∞))
        (f := fun es : {es : Fin 2 → Link ℤ // es 1 = e} => es.1 0) ?_))
    · have := term_prime_le (N := N) Kp hν es.1
      have h0 : es.1 1 = e := es.2
      rw [h0] at this
      exact this
    · intro x y hxy
      refine Subtype.ext (funext fun j => ?_)
      fin_cases j
      · exact hxy
      · exact x.2.trans y.2.symm

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem derivForm_add (f g : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) (l : ℕ)
    (es : Fin l → Link ℤ) (hf : ContDiffAt ℝ l (chart f Y 1) 0) (hg : ContDiffAt ℝ l (chart g Y 1) 0) :
    derivForm (fun V => f V + g V) Y l es = derivForm f Y l es + derivForm g Y l es := by
  by_cases h : ∀ i, es i ∈ Y
  · ext Z
    rw [add_apply, YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h,
      YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h, YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    have hc : chart (fun V => f V + g V) Y 1 = chart f Y 1 + chart g Y 1 := rfl
    unfold derivX
    rw [hc, iteratedFDeriv_add_apply hf hg, add_apply]
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h, YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h,
      YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h, add_zero]

theorem derivForm_smul (r : ℝ) (f : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) (l : ℕ)
    (es : Fin l → Link ℤ) (hf : ContDiffAt ℝ l (chart f Y 1) 0) :
    derivForm (fun V => r * f V) Y l es = r • derivForm f Y l es := by
  by_cases h : ∀ i, es i ∈ Y
  · ext Z
    rw [smul_apply, YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h,
      YMFlow.Lib.Taylor.derivForm_apply_mem _ _ _ _ h]
    have hc : chart (fun V => r * f V) Y 1 = r • chart f Y 1 := rfl
    unfold derivX
    rw [hc, iteratedFDeriv_const_smul_apply hf, smul_apply]
  · rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h, YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h, smul_zero]

theorem derivForm_zero (Y : Finset (Link ℤ)) (l : ℕ) (es : Fin l → Link ℤ) :
    derivForm (fun _ : Field ℤ (SU N) => (0 : ℝ)) Y l es = 0 := by
  have h := derivForm_smul 0 (fun _ : Field ℤ (SU N) => (0 : ℝ)) Y l es contDiffAt_const
  simpa using h

theorem sm_zero {l : ℕ} (es : Fin l → Link ℤ) (t : Pt ℤ × Finset (Link ℤ)) :
    sm (0 : Fam N) l es t = 0 :=
  derivForm_zero _ l es

end YMFlow.Lib.OneStep
