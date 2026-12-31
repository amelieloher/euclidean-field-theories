module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02

/-!
# YMFlow.Lib.Resolvent.Resolvent03

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.FlowSeries.Norm`
- `YMFlow.M2.Proofs.HeatGauss.Cov`
- `YMFlow.M2.Proofs.GraphsTorus.Norms`
- `YMFlow.M2.Proofs.PertConv.Comp`
- `YMFlow.M2.Proofs.ThirdStep.Kern`
- `YMFlow.M2.Proofs.KmAll.Kern`
- `YMFlow.M2.Proofs.ThirdStep.Orders`
- `YMFlow.M2.Proofs.ScalingAll.FormPull`
- `YMFlow.M2.Proofs.FormalZ.Bound`
- `YMFlow.M2.Proofs.PertStep.Maxwell`
- `YMFlow.M2.Proofs.ScalingAll.KernF`
- `YMFlow.M2.Proofs.PertStep.Change`
- `YMFlow.M2.Proofs.HSForm.Inv`
- `YMFlow.M2.Proofs.Vertices.PerForm`
- `YMFlow.M2.Proofs.Vertices.NormBasic`
- `YMFlow.M2.Proofs.LaplaceAsymp.Gauge.Inv`
- `YMFlow.M2.Proofs.GraphsTorus.Basic`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open YMFlow Filter Topology
open scoped ENNReal NNReal
variable {N : ℕ}

theorem formKern_sub (G G' : Form N 2) :
    YMFlow.M2.QuadForm.formKern (G - G') = YMFlow.M2.QuadForm.formKern G - YMFlow.M2.QuadForm.formKern G' := by
  funext e e'
  simp [YMFlow.M2.QuadForm.formKern, scalarPart, Finset.sum_sub_distrib, mul_sub]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Matrix MatrixOrder
open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- 4.9(vi): `M^Λ` is positive definite for a kernel of the class. -/
theorem stepMatT_posDef (K : Construction N ε) (hFl : Fluctuation.Stmt N ε K) {Kq : Kern}
    (hK : ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν Kq) {Lc Lf : ℕ+}
    (hL : (Lf : ℕ) = K.b * Lc) : (stepMatT K.params Lc Lf Kq).PosDef := by
  obtain ⟨η, ν, h1, h2, h3, hc⟩ := hK
  obtain ⟨c, C, -, hB⟩ := hFl η ν h1 h2 h3
  exact ((hB Kq hc).2.2.2.2.2 Lc Lf hL).1

/-- `Γ^Λ` is symmetric. -/
theorem gammaT_symm (p : BlockParams) (Lc Lf : ℕ+) (Kq : Kern) (hM : (stepMatT p Lc Lf Kq).PosDef)
    (e e' : Link (Torus Lf)) : gammaT p Lc Lf Kq e e' = gammaT p Lc Lf Kq e' e := by
  have hH := hM.inv.isHermitian
  unfold gammaT
  by_cases h : ¬ inTreeT p.b e ∧ ¬ inTreeT p.b e'
  · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
    have := hH.apply ⟨e, h.1⟩ ⟨e', h.2⟩
    simpa using this.symm
  · rw [dif_neg h, dif_neg fun h' => h ⟨h'.2, h'.1⟩]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co R : Type}

theorem heatU_zero (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j d : ℕ) :
    heatU Γ Y j 0 d = if d = 0 then 0 else (Y j d).sym := by
  rw [heatU]; rfl

theorem heatU_succ (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j k d : ℕ)
    (s : Fin d → MSlot Fi Co N) :
    heatU Γ Y j (k + 1) d s = if d = 0 then 0 else ((k : ℝ) + 1)⁻¹ *
      (MKern.lap Γ (heatU Γ Y j k (d + 2)) s - 2⁻¹ * heatQuad Γ j (fun i _ => heatU Γ Y i) k d s) := by
  rw [heatU]; rfl

theorem heatU_deg_zero (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j k : ℕ) :
    heatU Γ Y j k 0 = 0 := by
  cases k with
  | zero => rw [heatU_zero]; rfl
  | succ k => funext s; rw [heatU_succ]; rfl

theorem heatU_eq_zero_of (hO : YMFlow.M2.HeatOps.Stmt N) (Γ : Fi → Fi → ℝ) {Y : ℕ → (d : ℕ) → MKern Fi Co N d}
    (hY : HeatSeedDeg Y) {j k d : ℕ} (hj : 1 ≤ j) (hd : j + 2 < d) : heatU Γ Y j k d = 0 := by
  by_contra h
  have := (hO.2.2.2.2.1 Fi Co Γ Y hY j k d hj (by omega) h).1
  omega

/-- The bound of the recursion. -/
def bnd (n : ℕ) (g m M₀ : ℝ) : ℕ → ℝ
  | 0 => M₀
  | k + 1 => bnd n g m M₀ k + (((n : ℝ) + 4) ^ 2 * g * bnd n g m M₀ k +
      (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * bnd n g m M₀ k ^ 2))

theorem bnd_nonneg {n : ℕ} {g m M₀ : ℝ} (hg : 0 ≤ g) (hm : 0 ≤ m) (hM : 0 ≤ M₀) :
    ∀ k, 0 ≤ bnd n g m M₀ k
  | 0 => hM
  | k + 1 => by
    have := bnd_nonneg (n := n) hg hm hM k
    simp only [bnd]
    positivity

theorem bnd_mono {n : ℕ} {g m M₀ : ℝ} (hg : 0 ≤ g) (hm : 0 ≤ m) (hM : 0 ≤ M₀) {a k : ℕ} (h : a ≤ k) :
    bnd n g m M₀ a ≤ bnd n g m M₀ k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    have := bnd_nonneg (n := n) hg hm hM k
    simp only [bnd]
    have : 0 ≤ ((n : ℝ) + 4) ^ 2 * g * bnd n g m M₀ k +
        (n : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2 * m * bnd n g m M₀ k ^ 2) := by positivity
    linarith

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co R : Type}
variable [CommRing R] [CoordAbs R]
variable [YMFlow.M2.CoordAbsLaws R]

theorem enorm_inv_le_one {x : ℝ} (hx : 1 ≤ x) : ‖x⁻¹‖ₑ ≤ 1 := by
  rw [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 (by linarith)), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hx)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

theorem cnorm_nonneg {l : ℕ} (x : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) : 0 ≤ ‖x‖ :=
  norm_nonneg (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) x

theorem absConv_add {J : Kern} {l : ℕ} {F G : Form N l} (hF : M2.ScalingAll.AbsConv J F)
    (hG : M2.ScalingAll.AbsConv J G) : M2.ScalingAll.AbsConv J (F + G) := fun fs =>
  Summable.of_nonneg_of_le (fun _ => cnorm_nonneg _) (fun es => by
    show ‖(∏ s, J (es s) (fs s)) • (F es + G es)‖ ≤ _
    rw [smul_add]
    exact norm_add_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _ _)
    ((hF fs).add (hG fs))

theorem absConv_zero {J : Kern} {l : ℕ} : M2.ScalingAll.AbsConv J (0 : Form N l) := fun fs => by
  have : (fun es : Fin l → Link ℤ => ‖(∏ s, J (es s) (fs s)) • (0 : Form N l) es‖) = fun _ => 0 := by
    funext es
    show ‖(∏ s, J (es s) (fs s)) • (0 : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)‖ = 0
    rw [smul_zero, YMFlow.Lib.Laplace.norm_form_zero]
  rw [this]
  exact summable_zero

theorem pull_zero {J : Kern} {l : ℕ} : YMFlow.M2.formPullK J (0 : Form N l) = 0 := by
  funext fs
  show ∑' es : Fin l → Link ℤ, (∏ s, J (es s) (fs s)) •
    (0 : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) = 0
  simp only [smul_zero, tsum_zero]

theorem ofReal_tsum_le_of {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : Summable f) (B : ℝ)
    (h : ∑' i, f i ≤ B) : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact ENNReal.ofReal_le_ofReal h

/-- `Σ_{es : es_0 = e} ‖F es‖ ≤ ‖F‖_0`. -/
theorem fiber_le_wnorm {l : ℕ} (hl : 0 < l) (F : Form N l) (e : Link ℤ) :
    ∑' es : {es : Fin l → Link ℤ // es ⟨0, hl⟩ = e}, (‖F es.1‖₊ : ℝ≥0∞) ≤ F.wnorm 0 := by
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin l) =>
    ∑' es : {es : Fin l → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (0 * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e ⟨0, hl⟩)
  refine tsum_congr fun es => ?_
  simp

/-- The terms of the double sum. -/
def tcomp (A B : Kern) {l : ℕ} (F : Form N l) (fs es gs : Fin l → Link ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ :=
  (∏ s, A (es s) (gs s) * B (gs s) (fs s)) • F es

theorem tcomp_outer {l : ℕ} (A B : Kern) (F : Form N l) (fs : Fin l → Link ℤ) :
    YMFlow.M2.formPullK B (YMFlow.M2.formPullK A F) fs = ∑' gs, ∑' es, tcomp A B F fs es gs := by
  show ∑' gs : Fin l → Link ℤ, (∏ s, B (gs s) (fs s)) • ∑' es : Fin l → Link ℤ,
    (∏ s, A (es s) (gs s)) • F es = _
  refine tsum_congr fun gs => ?_
  rw [← tsum_const_smul'']
  refine tsum_congr fun es => ?_
  unfold tcomp
  rw [smul_smul, ← Finset.prod_mul_distrib]
  simp only [mul_comm]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The decay of a kernel from coarse to fine links (M1 Uniform). -/
def KDecay (J : Kern) (b : ℕ) (c CJ : ℝ) : Prop :=
  ∀ f e : Link ℤ, |J f e| ≤ CJ * Real.exp (-(c * (pdist f.1 (coarseZ b e.1) : ℝ)))

theorem jseq_tree (p : BlockParams) (m : ℕ) {f : Link ℤ} (hf : inTree p.b f) (g : Link ℤ) :
    Jseq p m f g = 0 := by
  simp [Jseq, Kern.jmap, Kern.gamma, hf]

theorem act_jseq_tree (p : BlockParams) (m : ℕ) (B : Field ℤ (Lie N)) {f : Link ℤ}
    (hf : inTree p.b f) : (Jseq p m).act B f = 0 := by
  simp [Kern.act, jseq_tree p m hf]

theorem enorm_act_le (J : Kern) (B : Field ℤ (Lie N)) (f : Link ℤ) :
    ‖J.act B f‖ₑ ≤ ∑' g, ENNReal.ofReal |J f g| * ‖B g‖ₑ := by
  unfold Kern.act
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun g => ?_)
  rw [enorm_smul, Real.enorm_eq_ofReal_abs]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {J : Kern} {b : ℕ} {c CJ : ℝ}

/-- The bound of a field of polynomial growth (`HasPolyGrowth`). -/
theorem polyBd_of {B : Field ℤ (Lie N)} (h : HasPolyGrowth B) :
    ∃ (e0 : Link ℤ) (M D0 : ℝ), 0 ≤ M ∧ 0 ≤ D0 ∧ ∀ g, ‖B g‖ ≤ M * (1 + (ldist e0 g : ℝ)) ^ D0 := by
  obtain ⟨D, e0, hne⟩ := h
  refine ⟨e0, (weightedSup B e0 D).toReal, max D 0, ENNReal.toReal_nonneg, le_max_right _ _,
    fun g => ?_⟩
  have h1 : ENNReal.ofReal (‖B g‖ / (1 + (ldist e0 g : ℝ)) ^ D) ≤ weightedSup B e0 D :=
    le_iSup (fun f => ENNReal.ofReal (‖B f‖ / (1 + (ldist e0 f : ℝ)) ^ D)) g
  have h1' : (1 : ℝ) ≤ 1 + (ldist e0 g : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hpos : 0 < (1 + (ldist e0 g : ℝ)) ^ D := Real.rpow_pos_of_pos (by linarith) _
  have h2 : ‖B g‖ / (1 + (ldist e0 g : ℝ)) ^ D ≤ (weightedSup B e0 D).toReal := by
    have := ENNReal.toReal_mono hne h1
    rwa [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hpos.le)] at this
  rw [div_le_iff₀ hpos] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1'
    (le_max_left _ _)) ENNReal.toReal_nonneg)

/-- A bounded field has `|B|_{e,D} ≤ M` for `D ≥ 0`. -/
theorem weightedSup_le_of_bdd {B : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ g, ‖B g‖ ≤ M) (e : Link ℤ)
    {D : ℝ} (hD : 0 ≤ D) : weightedSup B e D ≤ ENNReal.ofReal M := by
  refine iSup_le fun g => ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ (1 + (ldist e g : ℝ)) ^ D :=
    Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD
  exact (div_le_self (norm_nonneg _) h1).trans (hB g)

/-- The kernel `|J| e^{(c/2)|f - be|}`, with the decay `c/2`. -/
theorem kdecay_half (hJ : KDecay J b c CJ) :
    KDecay (fun f e => |J f e| * Real.exp (c / 2 * (pdist f.1 (coarseZ b e.1) : ℝ))) b (c / 2) CJ := by
  intro f e
  rw [abs_of_nonneg (by positivity)]
  calc |J f e| * Real.exp (c / 2 * (pdist f.1 (coarseZ b e.1) : ℝ))
      ≤ CJ * Real.exp (-(c * (pdist f.1 (coarseZ b e.1) : ℝ))) *
          Real.exp (c / 2 * (pdist f.1 (coarseZ b e.1) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hJ f e) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem tail_term (hc : 0 < c) {D R : ℝ} (x d : ℝ) (hd : 0 ≤ d) :
    (if R < d then ENNReal.ofReal (|x| * (1 + 2 * d) ^ D) else 0) ≤
      ENNReal.ofReal (Real.exp (-(c / 2 * R))) *
        ENNReal.ofReal (|(|x| * Real.exp (c / 2 * d))| * (1 + 2 * d) ^ D) := by
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x| * Real.exp (c / 2 * d))]
    have h1 : 1 ≤ Real.exp (-(c / 2 * R)) * Real.exp (c / 2 * d) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have h2 : 0 ≤ |x| * (1 + 2 * d) ^ D := by positivity
    calc |x| * (1 + 2 * d) ^ D ≤ (Real.exp (-(c / 2 * R)) * Real.exp (c / 2 * d)) *
          (|x| * (1 + 2 * d) ^ D) := le_mul_of_one_le_left h2 h1
      _ = _ := by ring
  · exact zero_le

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow Matrix Filter Topology
open scoped ENNReal NNReal ComplexOrder MatrixOrder

theorem inClass_mono {η η' ν ν' : ℝ} {K : Kern} (h : InClass η ν K) (hη' : 0 < η')
    (hηη : η' ≤ η) (hνν : ν' ≤ ν) : InClass η' ν' K := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hi : η⁻¹ ≤ η'⁻¹ := inv_anti₀ hη' hηη
  refine ⟨h1, h2, (YMFlow.Lib.OneStep.wnorm_mono hνν).trans (h3.trans (ENNReal.ofReal_le_ofReal hi)), fun A => ?_⟩
  obtain ⟨a, b⟩ := h4 A
  exact ⟨(mul_le_mul_of_nonneg_right hηη (curlSq_nonneg A)).trans a,
    b.trans (mul_le_mul_of_nonneg_right hi (curlSq_nonneg A))⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem unif (hU : _root_.YMFlow.Uniform.Stmt N ε K) :
    ∃ c CU : ℝ, 0 < c ∧ 0 < CU ∧ (∀ m, KDecay (Jseq K.params m) K.b c CU) ∧
      ∀ m f e, |Jseq K.params m f e| ≤ CU := by
  obtain ⟨c, CU, hc, hCU, hm⟩ := hU
  refine ⟨c, CU, hc, hCU, fun m => (hm m).2.1, fun m f e => ((hm m).2.1 f e).trans ?_⟩
  refine mul_le_of_le_one_right hCU.le (Real.exp_le_one_iff.2 ?_)
  have : (0 : ℝ) ≤ (pdist f.1 (coarseZ K.b e.1) : ℝ) := Nat.cast_nonneg _
  nlinarith

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML
variable {N : ℕ}

theorem abs_formKern_le (F : Form N 2) (e e' : Link ℤ) :
    |YMFlow.M2.QuadForm.formKern F e e'| ≤ ‖F ![e, e']‖ := by
  unfold YMFlow.M2.QuadForm.formKern scalarPart
  have hterm : ∀ a, |F ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]|
      ≤ ‖F ![e, e']‖ := fun a => by
    have h := (F ![e, e']).le_opNorm ![stdOrthonormalBasis ℝ (Lie N) a,
      stdOrthonormalBasis ℝ (Lie N) a]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs] at h
    exact h
  rw [abs_mul, abs_inv, Nat.abs_cast]
  rcases (Nat.cast_nonneg (Module.finrank ℝ (Lie N)) :
      (0 : ℝ) ≤ ((Module.finrank ℝ (Lie N) : ℕ) : ℝ)).eq_or_lt with h0 | hpos
  · rw [← h0, inv_zero, zero_mul]; exact norm_nonneg (F ![e, e'])
  · rw [inv_mul_le_iff₀ hpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => hterm a).trans (le_of_eq ?_)
    simp

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem kernANorm_mono_FormalZ {X : Type} (pos : X → Pt ℤ) {r r' : ℝ} (h : r ≤ r') {d : ℕ}
    (F : (Fin d → X × LieIdx N) → ℝ) : YMFlow.M2.kernANorm pos r F ≤ YMFlow.M2.kernANorm pos r' F := by
  refine iSup₂_mono fun x i => ENNReal.tsum_le_tsum fun es => mul_le_mul' ?_ le_rfl
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {N : ℕ}

theorem formKern_add (F G : Form N 2) :
    M2.QuadForm.formKern (F + G) = M2.QuadForm.formKern F + M2.QuadForm.formKern G := by
  funext e e'
  simp only [M2.QuadForm.formKern, scalarPart, Pi.add_apply, add_apply, Finset.sum_add_distrib, mul_add]

theorem formKern_smul (r : ℝ) (F : Form N 2) :
    M2.QuadForm.formKern (r • F) = r • M2.QuadForm.formKern F := by
  funext e e'
  simp only [M2.QuadForm.formKern, scalarPart, Pi.smul_apply, smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem formKern_sum {ι : Type} (s : Finset ι) (r : ι → ℝ) (F : ι → Form N 2) :
    M2.QuadForm.formKern (∑ i ∈ s, r i • F i) = ∑ i ∈ s, r i • M2.QuadForm.formKern (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext e e'
    simp [M2.QuadForm.formKern, scalarPart]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, formKern_add, formKern_smul, ih]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow Matrix
variable {N : ℕ}

theorem formKern_transInv {F : Form N 2} (hF : F.TransInv) : (YMFlow.M2.QuadForm.formKern F).TransInv := by
  intro v e e'
  unfold YMFlow.M2.QuadForm.formKern scalarPart
  have h : (![(e.1 + v, e.2), (e'.1 + v, e'.2)] : Fin 2 → Link ℤ) =
      fun i => ((![e, e'] i).1 + v, (![e, e'] i).2) := by
    funext s; fin_cases s <;> rfl
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  show F ![(e.1 + v, e.2), (e'.1 + v, e'.2)] _ = F ![e, e'] _
  rw [h, hF v ![e, e']]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- The kernel of local terms whose second derivative is `Kq ⊗ ⟨,⟩` is `Kq`. -/
theorem kernel_eq_of_hessian (hN : 2 ≤ N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (Kq : Kern)
    (h : ∀ e e' X Y, W.hessian e e' X Y = Kq e e' * inner ℝ X Y) : W.kernel = Kq := by
  unfold LocalTerms.kernel
  have : W.hessian = fun e e' X Y => Kq e e' * inner ℝ X Y := by
    funext e e' X Y
    exact h e e' X Y
  rw [this]
  exact scalarPart_inner hN Kq

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem vNormSq_eq_zero {x : ι → Lie N} (h : HS.vNormSq x = 0) : x = 0 := by
  funext e
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg ‖x e‖)).1 h e
    (Finset.mem_univ e)
  simpa using this

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {Lc Lf : ℕ+}

theorem fineSlots_of_eq_inl {Fi Co : Type} {d : ℕ} (F : (Fin d → Fi × LieIdx N) → ℝ) (t : Fin d → MSlot Fi Co N)
    (ys : Fin d → Fi) (h : ∀ i, (t i).1 = Sum.inl (ys i)) :
    fineSlots (Co := Co) F t = F (fun i => (ys i, (t i).2)) := by
  unfold fineSlots
  rw [dif_pos (fun i => by rw [h i]; rfl)]
  congr 1
  funext i
  congr 1
  exact (Sum.getLeft_eq_iff _).2 (h i)

theorem fineSlots_of_eq_inr {Fi Co : Type} {d : ℕ} (F : (Fin d → Fi × LieIdx N) → ℝ) (t : Fin d → MSlot Fi Co N)
    (i : Fin d) (c : Co) (h : (t i).1 = Sum.inr c) : fineSlots (Co := Co) F t = 0 := by
  unfold fineSlots
  rw [dif_neg]
  intro hall
  have := hall i
  rw [h] at this
  exact Bool.false_ne_true this

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.M2
open scoped ENNReal NNReal
variable {N : ℕ}
variable {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}

theorem kernANorm_mono {F G : (Fin d → X × LieIdx N) → ℝ} (h : ∀ s, ‖F s‖₊ ≤ ‖G s‖₊) :
    YMFlow.M2.kernANorm pos r F ≤ YMFlow.M2.kernANorm pos r G := by
  unfold YMFlow.M2.kernANorm
  refine iSup₂_mono fun x i => ENNReal.tsum_le_tsum fun es => ?_
  gcongr with α
  exact_mod_cast h _

theorem kernANorm_ite (p : Prop) [Decidable p] (F : (Fin d → X × LieIdx N) → ℝ) :
    YMFlow.M2.kernANorm pos r (fun s => if p then F s else 0) ≤ YMFlow.M2.kernANorm pos r F :=
  kernANorm_mono pos r fun s => by
    split_ifs
    · exact le_rfl
    · simp

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow YMFlow.M2
open scoped ENNReal NNReal
variable {N : ℕ}

theorem nnnorm_form_basis_le {d : ℕ} (F : Lie N [×d]→L[ℝ] ℝ) (α : Fin d → LieIdx N) (c : ℝ) (hc : |c| ≤ 1) :
    ‖c * F (fun k => lieBasis N (α k))‖₊ ≤ ‖F‖₊ := by
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, abs_mul]
  have h1 := F.le_opNorm (fun k => lieBasis N (α k))
  simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] at h1
  rw [← Real.norm_eq_abs (F _)]
  calc |c| * ‖F _‖ ≤ 1 * ‖F _‖ := by gcongr
    _ ≤ ‖F‖ := by rw [one_mul]; exact h1

theorem card_mul_le {d : ℕ} (a : (Fin d → LieIdx N) → ℝ≥0) (m : ℝ≥0) (h : ∀ α, a α ≤ m) :
    ∑ α : Fin d → LieIdx N, (a α : ℝ≥0∞) ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * m := by
  calc ∑ α : Fin d → LieIdx N, (a α : ℝ≥0∞) ≤ ∑ _α : Fin d → LieIdx N, (m : ℝ≥0∞) :=
        Finset.sum_le_sum fun α _ => by exact_mod_cast h α
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [Fintype.card_fin]

/-- The part of the input forms: `‖(d!)⁻¹ G‖ ≤ D^d ‖G‖_r` on the fine slots. -/
theorem kernANorm_form (b : ℕ) (r : ℝ) {d : ℕ} (F : Form N d) :
    YMFlow.M2.kernANorm (YMFlow.M2.posZ b) r (fun s : Fin d → MSlot (FineZ b) (Link ℤ) N =>
        (d.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ) (F.fineCoordZ b) s) ≤
      (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * F.wnorm r := by
  have hfac : |((d.factorial : ℝ)⁻¹)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d))
  unfold YMFlow.M2.kernANorm
  refine iSup₂_le fun x i => ?_
  rcases x with x0 | c
  · let φ : {ls : Fin d → FineZ b // ls i = x0} → {es : Fin d → FineZ b ⊕ Link ℤ // es i = Sum.inl x0} :=
      fun ls => ⟨fun k => Sum.inl (ls.1 k), by simp only [ls.2]⟩
    have hφ : Function.Injective φ := by
      intro l1 l2 h
      apply Subtype.ext
      funext k
      have := congrArg (fun es : {es : Fin d → FineZ b ⊕ Link ℤ // es i = Sum.inl x0} => es.1 k) h
      exact Sum.inl_injective this
    let T : {es : Fin d → FineZ b ⊕ Link ℤ // es i = Sum.inl x0} → ℝ≥0∞ := fun es =>
      ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam (YMFlow.M2.posZ b) es.1)) *
        ∑ α : Fin d → LieIdx N, (‖(d.factorial : ℝ)⁻¹ *
          fineSlots (Co := Link ℤ) (F.fineCoordZ b) (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)
    have hsupp : Function.support T ⊆ Set.range φ := by
      intro es hes
      by_contra hn
      apply hes
      have : ∃ k, ∃ c, es.1 k = Sum.inr c := by
        by_contra hall
        push Not at hall
        apply hn
        have hl : ∀ k, ∃ y, es.1 k = Sum.inl y := fun k => by
          rcases h : es.1 k with y | c
          · exact ⟨y, rfl⟩
          · exact absurd h (hall k c)
        choose ys hys using hl
        refine ⟨⟨ys, Sum.inl_injective ((hys i).symm.trans es.2)⟩, Subtype.ext (funext fun k => (hys k).symm)⟩
      obtain ⟨k, c, hc⟩ := this
      simp only [T]
      rw [Finset.sum_eq_zero fun α _ => by rw [fineSlots_of_eq_inr _ _ k c hc, mul_zero]; simp, mul_zero]
    change ∑' es, T es ≤ _
    rw [← hφ.tsum_eq hsupp]
    let h : (Fin d → Link ℤ) → ℝ≥0∞ := fun es =>
      ENNReal.ofReal (Real.exp (r * tupleDiam es)) * (‖F es‖₊ : ℝ≥0∞)
    let ψ : {ls : Fin d → FineZ b // ls i = x0} → {es : Fin d → Link ℤ // es i = x0.1} :=
      fun ls => ⟨fun k => (ls.1 k).1, by simp only [ls.2]⟩
    have hψ : Function.Injective ψ := by
      intro l1 l2 hl
      apply Subtype.ext
      funext k
      exact Subtype.ext (congrArg (fun es : {es : Fin d → Link ℤ // es i = x0.1} => es.1 k) hl)
    calc ∑' ls, T (φ ls) ≤ ∑' ls, (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * h (ψ ls).1 := by
          refine ENNReal.tsum_le_tsum fun ls => ?_
          simp only [T, h]
          rw [mul_left_comm, show YMFlow.M2.posDiam (YMFlow.M2.posZ b) (φ ls).1 = tupleDiam (ψ ls).1 from rfl]
          refine mul_le_mul_right ?_ _
          refine card_mul_le _ _ fun α => ?_
          rw [fineSlots_of_eq_inl _ _ ls.1 fun k => rfl]
          exact nnnorm_form_basis_le _ α _ hfac
      _ = (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * ∑' ls, h (ψ ls).1 := ENNReal.tsum_mul_left
      _ ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * ∑' es : {es : Fin d → Link ℤ // es i = x0.1}, h es.1 := by
          gcongr
          exact ENNReal.tsum_comp_le_tsum_of_injective hψ (fun es => h es.1)
      _ ≤ _ := by
          gcongr
          exact le_iSup₂ (f := fun (e : Link ℤ) (i : Fin d) => ∑' es : {es : Fin d → Link ℤ // es i = e},
            ENNReal.ofReal (Real.exp (r * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) x0.1 i
  · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun es => ?_) zero_le
    rw [Finset.sum_eq_zero fun α _ => by
      show (‖(d.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ) (F.fineCoordZ b) (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞) = 0
      rw [fineSlots_of_eq_inr _ _ i c es.2, mul_zero]; simp, mul_zero]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem absSU_hol_le {R : Type} [CommRing R] (hN : 0 < N) (U : Field R (SU N)) {a : ℝ}
    (hU : ∀ e, absSU (U e) ≤ a) (p : Plaq R) : absSU (hol U p) ≤ 4 * a := by
  simp only [hol]
  have h1 := YMFlow.Lib.Resolvent.absSU_mul hN (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) *
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) (U (p.1, p.2.1.2))⁻¹
  have h2 := YMFlow.Lib.Resolvent.absSU_mul hN (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2))
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
  have h3 := YMFlow.Lib.Resolvent.absSU_mul hN (U (p.1, p.2.1.1)) (U (p.1 + unit p.2.1.1, p.2.1.2))
  rw [YMFlow.Lib.Resolvent.absSU_inv] at h1 h2
  linarith [hU (p.1, p.2.1.1), hU (p.1 + unit p.2.1.1, p.2.1.2), hU (p.1 + unit p.2.1.2, p.2.1.1),
    hU (p.1, p.2.1.2)]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Matrix MatrixOrder
open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- `CovPSDT` for `Γ^Λ`. -/
theorem covPSDT_gammaT (p : BlockParams) (Lc Lf : ℕ+) (Kq : Kern) (hM : (stepMatT p Lc Lf Kq).PosDef) :
    CovPSDT N (gammaT p Lc Lf Kq) := by
  have he : covMatT (N := N) (gammaT p Lc Lf Kq) =
      Matrix.kroneckerMap (· * ·) (Matrix.of (gammaT p Lc Lf Kq))
        (1 : Matrix (LieIdx N) (LieIdx N) ℝ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hab : a = b <;> simp [covMatT, Matrix.kroneckerMap, Matrix.one_apply, hab]
  unfold CovPSDT
  rw [he]
  exact (YMFlow.Lib.Misc.gammaT_posSemidef p Lc Lf Kq hM).kronecker Matrix.PosSemidef.one

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

theorem tcomp_norm (A B : Kern) {l : ℕ} (F : Form N l) (fs es gs : Fin l → Link ℤ) :
    ENNReal.ofReal ‖tcomp A B F fs es gs‖ =
      (∏ s, ENNReal.ofReal (|A (es s) (gs s)| * |B (gs s) (fs s)|)) * (‖F es‖₊ : ℝ≥0∞) := by
  unfold tcomp
  rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs, Finset.abs_prod,
    ENNReal.ofReal_prod_of_nonneg (fun s _ => abs_nonneg _), YMFlow.Lib.Series.coe_nnnorm_real']
  congr 1
  exact Finset.prod_congr rfl fun s _ => by rw [abs_mul]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem kernANorm_zero {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ} :
    YMFlow.M2.kernANorm pos r (0 : (Fin d → X × LieIdx N) → ℝ) = 0 := by
  rw [YMFlow.Lib.Series.kernANorm_eq]
  exact ENNReal.iSup_eq_zero.2 fun x => ENNReal.iSup_eq_zero.2 fun i => by simp [YMFlow.Lib.Series.anch]

/-- A coefficient is bounded by the norm (positive degree, nonnegative rate). -/
theorem enorm_le_kernANorm {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {r : ℝ} (hr : 0 ≤ r)
    {d : ℕ} (hd : 1 ≤ d) (F : (Fin d → X × LieIdx N) → ℝ) (s : Fin d → X × LieIdx N) :
    ‖F s‖ₑ ≤ YMFlow.M2.kernANorm pos r F :=
  (YMFlow.Lib.Series.le_anch pos hr (fun s => ‖F s‖ₑ) s ⟨0, hd⟩).trans (YMFlow.Lib.Series.anch_le_kernANorm pos r F _ _)

/-- A pointwise bound by a combination of two kernels bounds the norm. -/
theorem kernANorm_le_comb {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    {F G H : (Fin d → X × LieIdx N) → ℝ} (a b : ℝ≥0∞) (h : ∀ s, ‖F s‖ₑ ≤ a * ‖G s‖ₑ + b * ‖H s‖ₑ) :
    YMFlow.M2.kernANorm pos r F ≤ a * YMFlow.M2.kernANorm pos r G + b * YMFlow.M2.kernANorm pos r H := by
  rw [YMFlow.Lib.Series.kernANorm_eq pos r F]
  refine iSup₂_le fun x i => (YMFlow.Lib.Series.anch_mono pos r h x i).trans ?_
  have e : YMFlow.Lib.Series.anch pos r (fun s => a * ‖G s‖ₑ + b * ‖H s‖ₑ) x i =
      a * YMFlow.Lib.Series.anch pos r (fun s => ‖G s‖ₑ) x i + b * YMFlow.Lib.Series.anch pos r (fun s => ‖H s‖ₑ) x i := by
    unfold YMFlow.Lib.Series.anch
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun es => ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [e]
  exact add_le_add (mul_le_mul_right (YMFlow.Lib.Series.anch_le_kernANorm pos r G x i) a)
    (mul_le_mul_right (YMFlow.Lib.Series.anch_le_kernANorm pos r H x i) b)

theorem kernANorm_sub_le {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (G H : (Fin d → X × LieIdx N) → ℝ) :
    YMFlow.M2.kernANorm pos r (fun s => G s - H s) ≤ YMFlow.M2.kernANorm pos r G + YMFlow.M2.kernANorm pos r H := by
  have := kernANorm_le_comb pos r (F := fun s => G s - H s) (G := G) (H := H) 1 1
    (fun s => by simpa using enorm_sub_le (a := G s) (b := H s))
  simpa using this

theorem kernANorm_smul_le {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (c : ℝ) (G : (Fin d → X × LieIdx N) → ℝ) :
    YMFlow.M2.kernANorm pos r (fun s => c * G s) ≤ ‖c‖ₑ * YMFlow.M2.kernANorm pos r G := by
  have := kernANorm_le_comb pos r (F := fun s => c * G s) (G := G) (H := G) ‖c‖ₑ 0
    (fun s => by simp [enorm_mul])
  simpa using this

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co R : Type}
variable [CommRing R] [CoordAbs R]

theorem lap_le (hO : YMFlow.M2.HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {ρ g : ℝ} (hρ : 0 ≤ ρ) (Γ : Fi → Fi → ℝ)
    (hΓ : ∀ x y, |Γ x y| ≤ g) {d : ℕ} (F : MKern Fi Co N (d + 2)) {B : ℝ}
    (hF : YMFlow.M2.kernANorm pos ρ F ≤ ENNReal.ofReal B) :
    YMFlow.M2.kernANorm pos ρ (MKern.lap Γ F) ≤ ENNReal.ofReal ((((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) * (g * B)) := by
  refine (kernANorm_smul_le pos ρ _ _).trans ?_
  have hc : 0 ≤ ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 := by positivity
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc]
  refine mul_le_mul' le_rfl ?_ |>.trans (le_of_eq (ENNReal.ofReal_mul hc).symm)
  refine (hO.1 Fi Co R pos ρ g Γ d F hρ hΓ).1.trans ?_
  by_cases hg : 0 ≤ g
  · rw [ENNReal.ofReal_mul hg]; exact mul_le_mul' le_rfl hF
  · push Not at hg
    rw [ENNReal.ofReal_of_nonpos hg.le, zero_mul]; exact zero_le

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co R : Type}
variable [CommRing R] [CoordAbs R]
variable [YMFlow.M2.CoordAbsLaws R]

theorem bilin_le (hO : YMFlow.M2.HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {ρ m : ℝ} (hρ : 0 ≤ ρ) (Γ : Fi → Fi → ℝ)
    (hm : YMFlow.M2.lineNorm (pos ∘ Sum.inl) (pos ∘ Sum.inl) ρ Γ ≤ ENNReal.ofReal m) (hm0 : 0 ≤ m) {p p' d : ℕ}
    (h : p + p' = d) (F : MKern Fi Co N (p + 1)) (G : MKern Fi Co N (p' + 1)) {B : ℝ} (hB0 : 0 ≤ B)
    (hF : YMFlow.M2.kernANorm pos ρ F ≤ ENNReal.ofReal B) (hG : YMFlow.M2.kernANorm pos ρ G ≤ ENNReal.ofReal B) :
    YMFlow.M2.kernANorm pos ρ (MKern.bilin Γ h F G) ≤
      ENNReal.ofReal (((p : ℝ) + 1) * ((p' : ℝ) + 1) * (m * B ^ 2)) := by
  refine (kernANorm_smul_le pos ρ _ _).trans ?_
  have hc : 0 ≤ ((p : ℝ) + 1) * ((p' : ℝ) + 1) := by positivity
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc]
  refine mul_le_mul' le_rfl ?_ |>.trans (le_of_eq (ENNReal.ofReal_mul hc).symm)
  refine (hO.2.2.2.1 Fi Co R pos ρ d _).trans ((hO.2.1 Fi Co R pos ρ Γ p p' d h F G hρ).1.trans ?_)
  rw [sq, ← mul_assoc]
  exact YMFlow.Lib.Misc.ofReal_mul_le (mul_nonneg hm0 hB0) (YMFlow.Lib.Misc.ofReal_mul_le hm0 hm hF) hG

end YMFlow.Lib.Resolvent
