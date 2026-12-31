module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12

/-!
# YMFlow.Lib.Misc.Misc14

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.GraphsTorus`
- `YMFlow.M2.Proofs.HSForm.Hodge`
- `YMFlow.M2.Proofs.ThirdGauge.Arith`
- `YMFlow.M2.Proofs.Covariant.StripInv`
- `YMFlow.M2.Proofs.HSForm.PartD`
- `YMFlow.M2.Proofs.Covariant.InvDecay`
- `YMFlow.M2.Proofs.FormalZ.Fin2`
- `YMFlow.M2.Proofs.PertConv.Good`
- `YMFlow.M2.Proofs.Remainder.EvLocal`
- `YMFlow.M2.Proofs.Covariant.Hol`
- `YMFlow.M2.Proofs.HSForm.Hil`
- `YMFlow.M2.Proofs.PertConv.GoodLim`
- `YMFlow.M2.Proofs.Covariant.InvTI`
- `YMFlow.M2.Proofs.ThirdGauge.Good`
- `YMFlow.M2.Proofs.CovOps.QLog`
- `YMFlow.M2.Proofs.Covariant.InvK`
- `YMFlow.M2.Proofs.FormalZ.Lin2`
- `YMFlow.M2.Proofs.PertConv.JK`
- `YMFlow.M2.Proofs.CovOps.QDer`
- `YMFlow.M2.Proofs.Covariant.TAlg`
- `YMFlow.M2.Proofs.PertStep.Tools`
- `YMFlow.M2.Proofs.TorusMoment.Blocks`
- `YMFlow.M2.Proofs.CovOps.QCov`
- `YMFlow.M2.Proofs.Covariant.TInv`
- `YMFlow.M2.Proofs.CovOps.Ids`
- `YMFlow.M2.Proofs.Covariant.TInvCov`
- `YMFlow.M2.Proofs.CritField.Inst.TMain`
- `YMFlow.M2.Proofs.LaplaceAsymp.Y0`
- `YMFlow.M2.Proofs.PertStep.Step`
- `YMFlow.M2.Proofs.CovOps.Zero`
- `YMFlow.M2.Proofs.Covariant.MagT`
- `YMFlow.M2.Proofs.Remainder.RemG`
- `YMFlow.M2.Proofs.Covariant.RInv`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2

theorem GprimeZ_eq {N : ℕ} {ε : ℝ} {K : Construction N ε} {H : HaarChart N} {q : ℕ} {Kq : Kern}
    {G : ℕ → (l : ℕ) → Form N l} {h l : ℕ} (hl : 1 ≤ l) (h1 : 1 ≤ l + 2 * h - 2) :
    GprimeZ K H q Kq G h l =
      CKern.toForm (heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) (l + 2 * h - 2) l) := by
  unfold GprimeZ
  rw [if_neg (by omega), if_neg (by omega)]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : (ι → SU N) → (ι → Lie N)} {G : (ι → SU N) → HS.TwoForm ι N}

omit [DecidableEq ι] in
theorem twoNormSq_nonneg (G : HS.TwoForm ι N) : 0 ≤ HS.twoNormSq G := by
  unfold HS.twoNormSq; positivity

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ}

/-- `y^x ≤ Cβ^{|x|} β^x` for `β ≤ y ≤ Cβ β`. -/
theorem rpow_between {β y Cb x : ℝ} (hβ : 1 ≤ β) (hy1 : β ≤ y) (hy2 : y ≤ Cb * β) (hC : 1 ≤ Cb) :
    y ^ x ≤ Cb ^ |x| * β ^ x := by
  have hβ0 : 0 < β := by linarith
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, ← Real.mul_rpow (by linarith) hβ0.le]
    exact Real.rpow_le_rpow (by linarith) hy2 hx
  · have h1 : y ^ x ≤ β ^ x := Real.rpow_le_rpow_of_nonpos hβ0 hy1 hx.le
    have h2 : 1 ≤ Cb ^ |x| := Real.one_le_rpow hC (abs_nonneg _)
    have h3 : 0 ≤ β ^ x := Real.rpow_nonneg hβ0.le _
    nlinarith

/-- `C y^C ≤ max C 1 · Y^{max C 1}` for `1 ≤ y ≤ Y`. -/
theorem bound_pow {y Y C : ℝ} (hy : 1 ≤ y) (hyY : y ≤ Y) : C * y ^ C ≤ max C 1 * Y ^ max C 1 := by
  have h1 : y ^ C ≤ y ^ max C 1 := Real.rpow_le_rpow_of_exponent_le hy (le_max_left _ _)
  have h2 : y ^ max C 1 ≤ Y ^ max C 1 :=
    Real.rpow_le_rpow (by linarith) hyY (by have := le_max_right C 1; linarith)
  have h3 : 0 ≤ y ^ C := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt 0 C with hC | hC
  · calc C * y ^ C ≤ max C 1 * y ^ C := mul_le_mul_of_nonneg_right (le_max_left _ _) h3
      _ ≤ max C 1 * Y ^ max C 1 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  · have : 0 ≤ max C 1 * Y ^ max C 1 :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    nlinarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set

/-- The closed box `Re w ∈ [-π, π]⁴`, `|Im w| ≤ r`. -/
def qbox (r : ℝ) : Set (Dir → ℂ) :=
  {w | ∀ α, -Real.pi ≤ (w α).re ∧ (w α).re ≤ Real.pi ∧ |(w α).im| ≤ r}

theorem isCompact_qbox (r : ℝ) : IsCompact (qbox r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : qbox r = ⋂ α, ({w : Dir → ℂ | -Real.pi ≤ (w α).re} ∩ {w | (w α).re ≤ Real.pi} ∩
        {w | |(w α).im| ≤ r}) := by
      ext w; simp [qbox, and_assoc]
    rw [this]
    refine isClosed_iInter fun α => ((isClosed_le continuous_const ?_).inter
      (isClosed_le ?_ continuous_const)).inter (isClosed_le ?_ continuous_const)
    · exact Complex.continuous_re.comp (continuous_apply α)
    · exact Complex.continuous_re.comp (continuous_apply α)
    · exact continuous_abs.comp (Complex.continuous_im.comp (continuous_apply α))
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨Real.pi + |r|, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
    obtain ⟨h1, h2, h3⟩ := hw α
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (h3.trans (le_abs_self r)))
    rw [_root_.abs_le]; exact ⟨h1, h2⟩

theorem mem_qbox_zero {k : Dir → ℝ} (hk : ∀ α, -Real.pi ≤ k α ∧ k α ≤ Real.pi) : realK k ∈ qbox 0 := by
  intro α; simp [realK, hk α]

theorem realK_re_of_qbox {w : Dir → ℂ} {r : ℝ} (hw : w ∈ qbox r) :
    realK (fun α => (w α).re) ∈ qbox 0 := mem_qbox_zero fun α => ⟨(hw α).1, (hw α).2.1⟩

theorem dist_realK_re {w : Dir → ℂ} {r : ℝ} (hr : 0 ≤ r) (hw : ∀ α, |(w α).im| ≤ r) :
    dist w (realK fun α => (w α).re) ≤ r := by
  refine (dist_pi_le_iff hr).2 fun α => ?_
  rw [Complex.dist_eq]
  have e : w α - ((w α).re : ℂ) = ((w α).im : ℂ) * I := by
    apply Complex.ext <;> simp
  simp only [realK]
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hw α

/-- Reduction of real parts to `[-π, π]` by an integer multiple of `2π`. -/
theorem exists_period (w : Dir → ℂ) : ∃ m : Dir → ℤ,
    ∀ α, -Real.pi ≤ (w α + 2 * Real.pi * (m α : ℂ)).re ∧ (w α + 2 * Real.pi * (m α : ℂ)).re ≤ Real.pi := by
  refine ⟨fun α => -round ((w α).re / (2 * Real.pi)), fun α => ?_⟩
  have hpi := Real.pi_pos
  have h := abs_sub_round ((w α).re / (2 * Real.pi))
  rw [_root_.abs_le] at h
  have e : (w α + 2 * Real.pi * ((-round ((w α).re / (2 * Real.pi)) : ℤ) : ℂ)).re =
      2 * Real.pi * ((w α).re / (2 * Real.pi) - round ((w α).re / (2 * Real.pi))) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
    field_simp
    push_cast
    ring
  rw [e]
  constructor <;> nlinarith [h.1, h.2]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set
variable {P : Type} [MetricSpace P] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem contOn_det_adj {c0 : ℝ} (H : P → (Dir → ℂ) → Matrix ι ι ℂ)
    (hc : ∀ i j, ContinuousOn (fun q : P × (Dir → ℂ) => H q.1 q.2 i j) (univ ×ˢ stripS c0)) :
    ContinuousOn (fun q : P × (Dir → ℂ) => (H q.1 q.2).det) (univ ×ˢ stripS c0) ∧
      ∀ i j, ContinuousOn (fun q : P × (Dir → ℂ) => (H q.1 q.2).adjugate i j) (univ ×ˢ stripS c0) := by
  have hR : Continuous fun q : (univ ×ˢ stripS c0 : Set (P × (Dir → ℂ))) => H q.1.1 q.1.2 :=
    continuous_pi fun i => continuous_pi fun j => continuousOn_iff_continuous_restrict.1 (hc i j)
  refine ⟨continuousOn_iff_continuous_restrict.2 hR.matrix_det, fun i j => ?_⟩
  exact continuousOn_iff_continuous_restrict.2
    ((continuous_apply j).comp ((continuous_apply i).comp hR.matrix_adjugate))

omit [DecidableEq ι] in
theorem exists_entry_bound {T : Set (P × (Dir → ℂ))} (hT : IsCompact T)
    (F : P × (Dir → ℂ) → Matrix ι ι ℂ) (hF : ∀ i j, ContinuousOn (fun q => F q i j) T) :
    ∃ B : ℝ, ∀ q ∈ T, ∀ i j, ‖F q i j‖ ≤ B := by
  choose C hC using fun i j => hT.exists_bound_of_continuousOn (hF i j)
  refine ⟨∑ i, ∑ j, |C i j|, fun q hq i j => (hC i j q hq).trans ((le_abs_self _).trans ?_)⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |C i j|) (fun _ _ => by positivity)
    (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-- **Invertibility in a strip, uniformly on a compact set of parameters.** -/
theorem strip_inv {K : Set P} (hK : IsCompact K) {c0 : ℝ} (hc0 : 0 < c0)
    (H : P → (Dir → ℂ) → Matrix ι ι ℂ)
    (hc : ∀ i j, ContinuousOn (fun q : P × (Dir → ℂ) => H q.1 q.2 i j) (univ ×ˢ stripS c0))
    (hper : ∀ p, ∀ w ∈ stripS c0, ∀ m : Dir → ℤ,
      H p (fun α => w α + 2 * Real.pi * (m α : ℂ)) = H p w)
    (hinv : ∀ p ∈ K, ∀ k : Dir → ℝ, (H p (realK k)).det ≠ 0) :
    ∃ s m B : ℝ, 0 < s ∧ s < c0 ∧ 0 < m ∧ ∀ p ∈ K, ∀ w ∈ stripS s,
      m ≤ ‖(H p w).det‖ ∧ ∀ i j, ‖(H p w).adjugate i j‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · exact ⟨c0 / 2, 1, 0, by positivity, by linarith, one_pos, by simp [hKe]⟩
  obtain ⟨hD, hA⟩ := contOn_det_adj H hc
  set T := K ×ˢ qbox (c0 / 2)
  have hTc : IsCompact T := hK.prod (isCompact_qbox _)
  have hTS : T ⊆ univ ×ˢ stripS c0 := fun q hq =>
    ⟨trivial, fun α => lt_of_le_of_lt (hq.2 α).2.2 (by linarith)⟩
  set T0 := K ×ˢ qbox 0
  have hT0 : T0 ⊆ T := fun q hq => ⟨hq.1, fun α => ⟨(hq.2 α).1, (hq.2 α).2.1,
    (hq.2 α).2.2.trans (by positivity)⟩⟩
  have hT0n : T0.Nonempty := ⟨(hKn.some, realK 0), hKn.some_mem,
    mem_qbox_zero fun α => ⟨by simp [Real.pi_pos.le], by simp [Real.pi_pos.le]⟩⟩
  obtain ⟨x0, hx0, hmin⟩ := (hK.prod (isCompact_qbox 0)).exists_isMinOn hT0n
    (continuous_norm.comp_continuousOn ((hD.mono hTS).mono hT0))
  set m0 := ‖(H x0.1 x0.2).det‖
  have hm0 : 0 < m0 := by
    refine norm_pos_iff.2 ?_
    have e : x0.2 = realK fun α => (x0.2 α).re := by
      funext α
      apply Complex.ext
      · simp [realK]
      · have := (hx0.2 α).2.2
        simp only [realK, Complex.ofReal_im]
        exact abs_nonpos_iff.1 this
    rw [e]
    exact hinv _ hx0.1 _
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hTc.uniformContinuousOn_of_continuous (hD.mono hTS)) (m0 / 2) (by positivity)
  obtain ⟨B, hB⟩ := exists_entry_bound hTc (fun q => (H q.1 q.2).adjugate) fun i j => (hA i j).mono hTS
  refine ⟨min (c0 / 4) (δ / 2), m0 / 2, B, by positivity, by
    have := min_le_left (c0 / 4) (δ / 2); linarith, by positivity, fun p hp w hw => ?_⟩
  have hs1 := min_le_left (c0 / 4) (δ / 2)
  have hs2 := min_le_right (c0 / 4) (δ / 2)
  obtain ⟨m, hm⟩ := exists_period w
  set w' : Dir → ℂ := fun α => w α + 2 * Real.pi * (m α : ℂ)
  have hw0 : w ∈ stripS c0 := fun α => (hw α).trans_le (by linarith)
  have hHw : H p w' = H p w := hper p w hw0 m
  have him : ∀ α, |(w' α).im| ≤ min (c0 / 4) (δ / 2) := fun α => by
    simp only [w', Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
    simpa using (hw α).le
  have hxT : (p, w') ∈ T := ⟨hp, fun α => ⟨(hm α).1, (hm α).2, (him α).trans (by linarith)⟩⟩
  have hwq : w' ∈ qbox (c0 / 2) := hxT.2
  have hyT0 : (p, realK fun α => (w' α).re) ∈ T0 := ⟨hp, realK_re_of_qbox hwq⟩
  have hdist : dist (p, w') (p, realK fun α => (w' α).re) < δ := by
    rw [Prod.dist_eq, dist_self]
    refine lt_of_le_of_lt (max_le (by positivity) (dist_realK_re (by positivity) him)) (by linarith)
  have h1 := hU _ hxT _ (hT0 hyT0) hdist
  have h2 := hmin hyT0
  have h2' : m0 ≤ ‖(H p (realK fun α => (w' α).re)).det‖ := h2
  rw [dist_eq_norm] at h1
  have h1' : ‖(H p w').det - (H p (realK fun α => (w' α).re)).det‖ < m0 / 2 := h1
  rw [← hHw]
  refine ⟨?_, fun i j => hB _ hxT i j⟩
  have h3 := norm_sub_norm_le (H p (realK fun α => (w' α).re)).det (H p w').det
  rw [norm_sub_rev] at h1'
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem vNormSq_nonneg (x : ι → Lie N) : 0 ≤ HS.vNormSq x := by
  unfold HS.vNormSq; positivity

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem differentiableAt_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : E → Matrix ι ι ℂ}
    {x : E} (h : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) x) :
    DifferentiableAt ℂ (fun w => (M w).det) x := by
  simp only [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i w => M w (σ i) i)
    fun i _ => (h (σ i) i).hasFDerivAt).differentiableAt

theorem differentiableAt_adj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : E → Matrix ι ι ℂ}
    {x : E} (h : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) x) (i j : ι) :
    DifferentiableAt ℂ (fun w => (M w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine differentiableAt_det fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact h a b

theorem single_period (w : Dir → ℂ) (i : Dir) :
    (fun α => w α + 2 * Real.pi * (((Pi.single i (1 : ℤ) : Dir → ℤ) α : ℤ) : ℂ)) =
      w + Pi.single i (2 * Real.pi : ℂ) := by
  funext α
  by_cases h : α = i
  · subst h; simp
  · simp [h]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2 MeasureTheory
variable {N : ℕ} {Fi Co : Type}
variable [DecidableEq Fi] [DecidableEq Co]
variable {pos : Fi ⊕ Co → Pt ℤ} {Γ : Fi → Fi → ℝ} {J : Fi → Co → ℝ} {G : Fi → Fi → ℝ≥0∞}
  {S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞} {SJ : Fi ⊕ Co → Co → ℝ≥0∞} {g smax sJ M mG : ℝ≥0∞}

theorem one_sub_sq_abs {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) : |1 - ϑ ^ 2| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hϑ
  exact _root_.abs_le.2 ⟨by nlinarith, by nlinarith⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Filter Topology
open YMFlow
variable {N : ℕ}

theorem exp_mono_le {c c' : ℝ} (h : c' ≤ c) (m : ℕ) : Real.exp (-(c * m)) ≤ Real.exp (-(c' * m)) :=
  Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal
open YMFlow
variable {N : ℕ}
variable {c0 : ℝ} {Cj : ℕ → ℝ}

/-- `x ≤ x^C` for `x ≥ 1`, `C ≥ 1`. -/
theorem le_rpow_self {x C : ℝ} (hx : 1 ≤ x) (hC : 1 ≤ C) : x ≤ x ^ C := by
  have := Real.rpow_le_rpow_of_exponent_le hx hC
  rwa [Real.rpow_one] at this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

/-- The holomorphic extension of the symbol. -/
def hol (a : Pt ℤ → Matrix ι ι' ℂ) (w : Dir → ℂ) : Matrix ι ι' ℂ :=
  fun i j => ∑' z, a z i j * Complex.exp (nz z w)

theorem nz_period (z : Pt ℤ) (w : Dir → ℂ) (m : Dir → ℤ) :
    nz z (fun α => w α + 2 * Real.pi * (m α : ℂ)) = nz z w + ((∑ α, z α * m α : ℤ) : ℂ) * (2 * Real.pi * I) := by
  rw [nz_apply, nz_apply]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem hol_period (a : Pt ℤ → Matrix ι ι' ℂ) (w : Dir → ℂ) (m : Dir → ℤ) :
    hol a (fun α => w α + 2 * Real.pi * (m α : ℂ)) = hol a w := by
  ext i j
  simp only [hol, nz_period, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem norm_sq_le_vNormSq (y : ι → Lie N) : ‖y‖ ^ 2 ≤ HS.vNormSq y := by
  have h0 : 0 ≤ HS.vNormSq y := vNormSq_nonneg y
  have : ‖y‖ ≤ Real.sqrt (HS.vNormSq y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun e => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun e => ‖y e‖ ^ 2) (fun e _ => by positivity)
      (Finset.mem_univ e)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (HS.vNormSq y) ^ 2 := by gcongr
    _ = HS.vNormSq y := Real.sq_sqrt h0

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Filter Topology
open YMFlow
variable {N : ℕ}

abbrev CM (N l : ℕ) : Type := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ

/-- Finite parts of a fiber sum are bounded by the norm. -/
theorem finsum_le_wnorm {l : ℕ} (ν : ℝ) (F : Form N l) (e : Link ℤ) (i : Fin l)
    (s : Finset {es : Fin l → Link ℤ // es i = e}) :
    ∑ x ∈ s, ENNReal.ofReal (Real.exp (ν * tupleDiam x.1)) * (‖F x.1‖₊ : ℝ≥0∞) ≤ F.wnorm ν :=
  (ENNReal.sum_le_tsum s).trans (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin l) =>
    ∑' es : {es : Fin l → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e i)

/-- A single coefficient is bounded by the norm. -/
theorem coef_le_of_wnorm {l : ℕ} (hl : 0 < l) {ν B : ℝ} (hB : 0 ≤ B) (F : Form N l)
    (hF : F.wnorm ν ≤ ENNReal.ofReal B)
    (es : Fin l → Link ℤ) : Real.exp (ν * tupleDiam es) * ‖F es‖ ≤ B := by
  have h := (finsum_le_wnorm ν F (es ⟨0, hl⟩) ⟨0, hl⟩ {⟨es, rfl⟩}).trans hF
  rw [Finset.sum_singleton] at h
  have hn : (‖F es‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖F es‖ := by
    rw [← coe_nnnorm (E := CM N l), ENNReal.ofReal_coe_nnreal]
  rw [hn, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h

theorem tendsto_exp_neg {c : ℝ} (hc : 0 < c) (A : ℝ) :
    Tendsto (fun n : ℕ => A * Real.exp (-(c * n))) atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ => Real.exp (-(c * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
  simpa using this.const_mul A

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

/-- The coefficients of the inverse symbol. -/
def icoef [Fintype ι] [DecidableEq ι] (S : (Dir → ℝ) → Matrix ι ι ℂ) (z : Pt ℤ) : Matrix ι ι ℂ :=
  fun i j => ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * ∫ k in kbox, (S k)⁻¹ i j * star (ewave k z)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem icoef_final (z : Pt ℤ) (i j : ι) (x : ℂ) (hx : x = (1 : Matrix ι ι ℂ) i j) :
    ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * (x * (if z = 0 then (((2 * Real.pi) ^ 4 : ℝ) : ℂ) else 0)) =
      (if z = 0 then (1 : Matrix ι ι ℂ) else 0) i j := by
  subst hx
  split_ifs
  · rw [mul_comm ((1 : Matrix ι ι ℂ) i j), ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  · simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem one_le_one_add (d : ℕ) : (1 : ℝ) ≤ 1 + (d : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem hol_gaugeAct_CovOps (g : Gauge ℤ N) (U : Field ℤ (SU N)) (p : Plaq ℤ) :
    YMFlow.hol (gaugeAct g U) p = g p.1 * YMFlow.hol U p * (g p.1)⁻¹ := by
  have e : p.1 + YMFlow.unit p.2.1.1 + YMFlow.unit p.2.1.2 = p.1 + YMFlow.unit p.2.1.2 + YMFlow.unit p.2.1.1 := add_right_comm _ _ _
  simp only [YMFlow.hol, gaugeAct, Link.tgt]
  rw [e]
  group

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

/-- Translation invariance of a kernel. -/
def TI (O : KernelC ι ι') : Prop := ∀ y z, O y (y + z) = O 0 z

/-- The identity kernel. -/
def idK [DecidableEq ι] : KernelC ι ι := fun y y' => if y = y' then 1 else 0

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.TI

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

theorem apply {O : KernelC ι ι'} (h : TI O) (y y' : Pt ℤ) : O y y' = O 0 (y' - y) := by
  have := h y (y' - y)
  rwa [add_sub_cancel] at this

end YMFlow.Lib.Misc.TI

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem toFine_add (b : ℕ) (f g : ZPoly N) : (f + g).toFine b = f.toFine b + g.toFine b := by
  funext d s
  simp only [ZPoly.toFine, fineSlots, Pi.add_apply]
  split_ifs <;> simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem jmulti_mem (p : BlockParams) (i j : ℕ) : Jmulti p i j ∈ M2.ScalingAll.JFam p j :=
  Or.inl ⟨i, rfl⟩

theorem jseq_mem (p : BlockParams) (m : ℕ) : Jseq p m ∈ M2.ScalingAll.JFam p 1 :=
  Or.inl ⟨m, (Jmulti_one p m).symm⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem mem_ball_iff (f : Link ℤ) (i : Dir) (r : ℕ) : ldist f ((0 : Pt ℤ), i) ≤ r ↔ f ∈ ballLinks r := by
  simp only [ldist, YMFlow.Lib.LatticeSym.pdist_le_iff, ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true, Pi.zero_apply, sub_zero]
  refine forall_congr' fun k => ?_
  omega

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}
variable [Fintype ι']

theorem comp_zero_right (K : KernelC ι ι') : K.comp (0 : KernelC ι' ι'') = 0 := by
  funext y y''; simp [KernelC.comp]

theorem zero_comp (L : KernelC ι' ι'') : (0 : KernelC ι ι').comp L = 0 := by
  funext y y''; simp [KernelC.comp]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}
variable [DecidableEq ι]

theorem idK_comp [Fintype ι] (L : KernelC ι ι') : (idK : KernelC ι ι).comp L = L := by
  funext y y''
  simp only [KernelC.comp, idK]
  have e : ∀ u, (if y = u then (1 : Matrix ι ι ℂ) else 0) * L u y'' = if u = y then L y y'' else 0 := by
    intro u; split_ifs with h1 h2 h2 <;> simp_all
  rw [tsum_congr e, tsum_ite_eq]

theorem comp_idK [Fintype ι] (K : KernelC ι' ι) : K.comp (idK : KernelC ι ι) = K := by
  funext y y''
  simp only [KernelC.comp, idK]
  have e : ∀ u, K y u * (if u = y'' then (1 : Matrix ι ι ℂ) else 0) = if u = y'' then K y y'' else 0 := by
    intro u; split_ifs with h1 <;> simp_all
  rw [tsum_congr e, tsum_ite_eq]

theorem KB_idK : KB (idK : KernelC ι ι) := by
  refine ⟨1, 1, 0, one_pos, zero_le_one, fun y y' i j => ?_⟩
  simp only [idK, pow_zero, one_mul]
  split_ifs with h
  · subst h
    simp only [YMFlow.Lib.LatticeSym.pdist_self', CharP.cast_eq_zero, neg_zero, Real.exp_zero]
    rw [Matrix.one_apply]; split_ifs <;> simp
  · simp only [Matrix.zero_apply, norm_zero]; positivity

theorem one_0 : (TKernelC.one : TKernelC ι ι) 0 = idK := by
  funext y y'; simp [TKernelC.one, idK]

theorem one_1 : (TKernelC.one : TKernelC ι ι) 1 = 0 := by
  funext y y'; simp [TKernelC.one]

theorem one_2 : (TKernelC.one : TKernelC ι ι) 2 = 0 := by
  funext y y'; simp [TKernelC.one]

theorem KBt_one : KBt (TKernelC.one : TKernelC ι ι) := by
  intro n
  match n with
  | 0 => rw [one_0]; exact KB_idK
  | 1 => rw [one_1]; exact KB_zero
  | 2 => rw [one_2]; exact KB_zero

theorem cmul_one [Fintype ι] (K : TKernelC ι' ι) : M2.cmul K TKernelC.one = K := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_
  · rw [cmul_0, one_0, comp_idK]
  · rw [cmul_1, one_0, one_1, comp_idK, comp_zero_right, zero_add]
  · rw [cmul_2, one_0, one_1, one_2, comp_idK, comp_zero_right, comp_zero_right, zero_add, zero_add]

theorem one_cmul [Fintype ι] (K : TKernelC ι ι') : M2.cmul TKernelC.one K = K := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_
  · rw [cmul_0, one_0, idK_comp]
  · rw [cmul_1, one_0, one_1, idK_comp, zero_comp, add_zero]
  · rw [cmul_2, one_0, one_1, one_2, idK_comp, zero_comp, zero_comp, add_zero, add_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}
variable [Fintype ι']

theorem cmul_zero_right (K : TKernelC ι ι') : M2.cmul K (0 : TKernelC ι' ι'') = 0 := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_ <;> simp only [cmul_0, cmul_1, cmul_2, Pi.zero_apply, comp_zero_right,
    add_zero]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

theorem kEuc_le_two_norm (k : Dir → ℝ) : kEuc k ≤ 2 * ‖k‖ := by
  unfold kEuc
  have hk : ∀ i, k i ^ 2 ≤ ‖k‖ ^ 2 := fun i => by
    have := norm_le_pi_norm k i
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (k i), sq_abs (k i)]
  have hs : ∑ i, k i ^ 2 ≤ (2 * ‖k‖) ^ 2 := by
    calc ∑ i, k i ^ 2 ≤ ∑ _i : Dir, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ => hk i
      _ = (2 * ‖k‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  calc Real.sqrt (∑ i, k i ^ 2) ≤ Real.sqrt ((2 * ‖k‖) ^ 2) := Real.sqrt_le_sqrt hs
    _ = 2 * ‖k‖ := Real.sqrt_sq (by positivity)

theorem gaugeInvUpTo_congr {n : ℕ} {F F' : (l : ℕ) → Form N l} (hF : GaugeInvUpTo n F)
    (h : ∀ l, 1 ≤ l → l ≤ n → F l = F' l) : GaugeInvUpTo n F' := by
  obtain ⟨h1, h2, h3⟩ := hF
  refine ⟨h1, fun l a b => h l a b ▸ h2 l a b, fun A φ u hu => ?_⟩
  rw [← h3 A φ u hu]
  congr 1
  funext z
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_Icc] at hl
  rw [h l hl.1 hl.2]

/-- A local action with a smaller rate and larger constants. -/
def lowerLA {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj) {c' : ℝ} (Cj' : ℕ → ℝ) (hc' : 0 < c')
    (hle : c' ≤ c) (h : ∀ j, Cj j ≤ Cj' j) : LocalAction N c' Cj' :=
  { lowerLT W.toLocalTerms Cj' hc' hle h with
    flat := W.flat
    symm := W.symm }

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {L : ℕ+}

theorem upd0 {E : Type*} (a b z : E) : Function.update (![a, b] : Fin 2 → E) 0 z = ![z, b] := by
  funext i; fin_cases i <;> simp

theorem upd1 {E : Type*} (a b z : E) : Function.update (![a, b] : Fin 2 → E) 1 z = ![a, z] := by
  funext i; fin_cases i <;> simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem K_b_pos (K : Construction N ε) : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b

theorem K_N_pos (K : Construction N ε) : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_0 (O : TKernelC ι ι) : TKernelC.inv O 0 = KernelC.invTI (O 0) := rfl

theorem inv_1 (O : TKernelC ι ι) :
    TKernelC.inv O 1 = -((KernelC.invTI (O 0)).comp ((O 1).comp (KernelC.invTI (O 0)))) := rfl

theorem inv_2 (O : TKernelC ι ι) :
    TKernelC.inv O 2 = (KernelC.invTI (O 0)).comp ((O 1).comp ((KernelC.invTI (O 0)).comp
      ((O 1).comp (KernelC.invTI (O 0))))) - (KernelC.invTI (O 0)).comp ((O 2).comp (KernelC.invTI (O 0))) :=
  rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The links at a point. -/
def sL (p : Pt ℤ) : Finset (Link ℤ) :=
  Finset.univ.image (fun i : Dir => (p, i)) ∪ Finset.univ.image (fun i : Dir => (p - YMFlow.unit i, i))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

/-- Left multiplication by a constant matrix. -/
def lmulT [Fintype ι] (A : Matrix ι ι ℂ) (K : TKernelC ι ι') : TKernelC ι ι' := fun n y y' => A * K n y y'

/-- Right multiplication by a constant matrix. -/
def rmulT [Fintype ι'] (A : Matrix ι' ι' ℂ) (K : TKernelC ι ι') : TKernelC ι ι' :=
  fun n y y' => K n y y' * A

theorem mul_entry_le_right [Fintype ι'] (M : Matrix ι ι' ℂ) (A : Matrix ι' ι' ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ k l, ‖M k l‖ ≤ B) (i : ι) (j : ι') : ‖(M * A) i j‖ ≤ B * mb A := by
  rw [Matrix.mul_apply]
  calc ‖∑ k, M i k * A k j‖ ≤ ∑ k, ‖M i k * A k j‖ := norm_sum_le _ _
    _ ≤ ∑ k, B * ‖A k j‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM i k) (norm_nonneg _)
    _ = B * ∑ k, ‖A k j‖ := by rw [Finset.mul_sum]
    _ ≤ B * mb A := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        unfold mb
        rw [Finset.sum_comm]
        exact Finset.single_le_sum (f := fun j => ∑ i, ‖A i j‖) (fun _ _ => by positivity)
          (Finset.mem_univ j)

theorem KBt_lmul [Fintype ι] {K : TKernelC ι ι'} (A : Matrix ι ι ℂ) (hK : KBt K) : KBt (lmulT A K) := by
  intro n
  obtain ⟨c, C, p, hc, hC, hb⟩ := hK n
  refine ⟨c, mb A * C, p, hc, by have := mb_nonneg A; positivity, fun y y' i j => ?_⟩
  rw [mul_assoc, mul_assoc]
  have := mul_entry_le A (K n y y') (by positivity) (fun k l => hb y y' k l) i j
  simpa [lmulT, mul_assoc] using this

theorem KBt_rmul [Fintype ι'] {K : TKernelC ι ι'} (A : Matrix ι' ι' ℂ) (hK : KBt K) :
    KBt (rmulT A K) := by
  intro n
  obtain ⟨c, C, p, hc, hC, hb⟩ := hK n
  refine ⟨c, mb A * C, p, hc, by have := mb_nonneg A; positivity, fun y y' i j => ?_⟩
  have := mul_entry_le_right (K n y y') A (by positivity) (fun k l => hb y y' k l) i j
  simp only [rmulT]
  calc _ ≤ _ := this
    _ = _ := by ring

theorem cmul_rmul_left [Fintype ι'] (A : Matrix ι' ι' ℂ) (K : TKernelC ι ι') (L : TKernelC ι' ι'') :
    M2.cmul (rmulT A K) L = M2.cmul K (lmulT A L) := by
  funext n y y''
  simp only [M2.cmul, KernelC.comp, rmulT, lmulT, Matrix.mul_assoc]

theorem lmulT_one [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    lmulT A (TKernelC.one : TKernelC ι ι) = rmulT A TKernelC.one := by
  funext n y y'
  simp only [lmulT, rmulT, TKernelC.one]
  split_ifs <;> simp

theorem intw_eq [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ} {K : TKernelC ι ι'}
    (h : Intw A A' K) : lmulT A K = rmulT A' K := by
  funext n y y'; exact h n y y'

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : YMFlow.Lib.Critical.SUFacts N c₁} {W0 : LocalAction N c Cj} {Lc Lf : ℕ+}
  {η CG cM r ρB : ℝ}
variable {hL : (Lf : ℕ) = K.b * Lc}

theorem ite_inst {p : Prop} (d d' : Decidable p) : @ite ℝ p d 1 0 = @ite ℝ p d' 1 0 := by
  by_cases hp : p <;> simp [hp]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open scoped RealInnerProductSpace
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem triple_comm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ x, ∑ y, ∑ a, F x y a = ∑ a, ∑ x, ∑ y, F x y a :=
  calc _ = ∑ x, ∑ a, ∑ y, F x y a := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem actionForms_eq {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {h l : ℕ}
    (hh : h < q + 1) (hl : 1 ≤ l) : actionForms W h l = coverForm (W ⟨h, hh⟩).a l hl := by
  unfold actionForms
  rw [dif_pos hl, dif_pos hh]

theorem actionForms_symm (hPL : YMFlow.M2.GaugeDiff.PartLocal N) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (h l : ℕ) : (actionForms W h l).IsSymm := by
  unfold actionForms
  split_ifs with hl hh
  · have := (hPL c Cj (W ⟨h, hh⟩).toLocalTerms l hl).2.1 l hl le_rfl
    simp only [dif_pos hl] at this
    exact this
  all_goals exact fun _ _ _ => rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Topology Matrix.Norms.Frobenius
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem link_fst_one (a : CellIdx 1 N) (y : Pt ℤ) : a.link y = (y, a.2.1) := by
  refine Prod.ext ?_ rfl
  funext k
  have : ((a.1 k : ℕ) : ℤ) = 0 := by have := (a.1 k).2; omega
  simp only [CellIdx.link, this]; simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

/-- The magnetic translation. -/
def magT [Fintype ι] (A : Matrix ι ι ℂ) (a : Pt ℤ) (K : TKernelC ι ι') : TKernelC ι ι' :=
  fun n y y' => texp (-(mr a y y' : ℂ)) A (fun m => K m (y + a) (y' + a)) n

theorem magT_shift [Fintype ι] (A : Matrix ι ι ℂ) (a : Pt ℤ) (K : TKernelC ι ι') (y y' : Pt ℤ) :
    (fun n => K n (y + a) (y' + a)) = texp (mr a y y' : ℂ) A (fun n => magT A a K n y y') := by
  simp only [magT]
  rw [texp_texp, add_neg_cancel, texp_zero]

theorem magT_eq_of_magInv [Fintype ι] {A : Matrix ι ι ℂ} {K : TKernelC ι ι'} (h : MagInv A K)
    (a : Pt ℤ) : magT A a K = K := by
  funext n y y'
  simp only [magT]
  rw [h a y y', texp_texp, neg_add_cancel, texp_zero]

theorem magInv_of_magT [Fintype ι] {A : Matrix ι ι ℂ} {K : TKernelC ι ι'}
    (h : ∀ a, magT A a K = K) : MagInv A K := by
  intro a y y'
  rw [magT_shift A a K y y', h a]

theorem term_magT [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
    {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hIK : Intw A A' K) (a y u y'' : Pt ℤ) :
    tprod (fun m => magT A a K m y u) (fun m => magT A' a L m u y'') =
      texp (-(mr a y y'' : ℂ)) A (tprod (fun m => K m (y + a) (u + a)) (fun m => L m (u + a) (y'' + a))) := by
  have e1 : (fun m => magT A a K m y u) = texp (-(mr a y u : ℂ)) A (fun m => K m (y + a) (u + a)) := rfl
  have e2 : (fun m => magT A' a L m u y'') =
      texp (-(mr a u y'' : ℂ)) A' (fun m => L m (u + a) (y'' + a)) := rfl
  rw [e1, e2, tprod_texp_left, tprod_texp_right _ A A' _ (fun m => (hIK m _ _).symm), texp_texp]
  congr 1
  simp only [mr]; push_cast; ring

theorem magT_one [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (a : Pt ℤ) :
    magT A a (TKernelC.one : TKernelC ι ι) = TKernelC.one := by
  funext n y y'
  simp only [magT]
  by_cases h : y = y'
  · subst h
    have : mr a y y = 0 := by simp [mr]
    rw [this]; push_cast; rw [neg_zero, texp_zero]
    simp [TKernelC.one]
  · have h' : y + a ≠ y' + a := fun e => h (add_right_cancel e)
    match n with
    | 0 => simp [texp_0, TKernelC.one, h, h']
    | 1 => simp [texp_1, TKernelC.one, h, h']
    | 2 => simp [texp_2, TKernelC.one, h, h']

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem translate_gaugeAct_Remainder (x : Pt ℤ) (g : Gauge ℤ N) (U : Field ℤ (SU N)) :
    translate x (gaugeAct g U) = gaugeAct (fun y => g (y + x)) (translate x U) := by
  funext ⟨y, i⟩
  simp only [translate, gaugeAct, Link.tgt]
  congr 3
  abel

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

/-- Entrywise complex conjugation of a kernel. -/
def conjK (K : KernelC ι ι') : KernelC ι ι' := fun y y' => (K y y').map (starRingEnd ℂ)

/-- Entrywise complex conjugation of a `t`-kernel. -/
def conjT (K : TKernelC ι ι') : TKernelC ι ι' := fun n => conjK (K n)

theorem KB_conj {K : KernelC ι ι'} (h : KB K) : KB (conjK K) := by
  obtain ⟨c, C, p, hc, hC, hb⟩ := h
  exact ⟨c, C, p, hc, hC, fun y y' i j => by simpa [conjK] using hb y y' i j⟩

theorem KBt_conj {K : TKernelC ι ι'} (h : KBt K) : KBt (conjT K) := fun n => KB_conj (h n)

theorem conjK_add (K L : KernelC ι ι') : conjK (K + L) = conjK K + conjK L := by
  funext y y'; ext i j; simp [conjK]

end YMFlow.Lib.Misc
