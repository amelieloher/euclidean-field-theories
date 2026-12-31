module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Misc.Misc23
public import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.Misc.Misc25
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep07
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Torus.Torus02

/-!
# YMFlow.Lib.Misc.Misc29

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.QuadEven.Grad`
- `YMFlow.M2.Proofs.PertStep.Change`
- `YMFlow.M2.Proofs.Covariant.SpecO`
- `YMFlow.M2.Proofs.Covariant.Decay`
- `YMFlow.M2.Proofs.Covariant.InvDecay`
- `YMFlow.M2.Proofs.Covariant.Hol`
- `YMFlow.M2.Proofs.Covariant.InvK`
- `YMFlow.M2.Proofs.Covariant.TInv`
- `YMFlow.M2.Proofs.Covariant.TInvCov`
- `YMFlow.M2.Proofs.Covariant.MagT`
- `YMFlow.M2.Proofs.Covariant.RInv`
- `YMFlow.M2.Proofs.Covariant.CovInv`
- `YMFlow.M2.Proofs.Covariant.HolU`
- `YMFlow.M2.Proofs.Covariant.Resolv`
- `YMFlow.M2.Proofs.Covariant.ResolvU`
- `YMFlow.M2.Proofs.Covariant.HoloA`
- `YMFlow.M2.Proofs.Covariant.HoloC`
- `YMFlow.M2.Proofs.Covariant.HoloM`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2.QuadEven
variable {N : ℕ}

/-- Step 3: `Σ_z F((0,i),(z,j))[X0,X1] = 0`, from the gradient relation and the first moment. -/
theorem sum_zero (F : Form N 2) (hF : secondMoment F ≠ ⊤) (hV : F.VanishesOnGrad) (i j : Dir)
    (X0 X1 : Lie N) : ∑' z : Pt ℤ, F ![((0 : Pt ℤ), i), (z, j)] ![X0, X1] = 0 := by
  set e : Link ℤ := ((0 : Pt ℤ), i) with he
  set K : ℝ := ‖X0‖ * ‖X1‖ with hK
  set b : Dir → Pt ℤ → ℝ := fun j' z => F ![e, (z, j')] ![X0, X1] with hb
  have hrow : ∀ j', Summable fun z : Pt ℤ => ‖F ![e, (z, j')]‖ * (1 + (pdist (0 : Pt ℤ) z : ℝ)) ^ 2 :=
    fun j' => (summable_row F hF e).comp_injective (fun a c h => by simpa using h)
  have hb1 : ∀ j', Summable (b j') := by
    intro j'
    refine ((hrow j').mul_right K).of_norm_bounded fun z => ?_
    rw [Real.norm_eq_abs]
    refine (abs_apply_le F _ X0 X1).trans ?_
    have : 1 ≤ (1 + (pdist (0 : Pt ℤ) z : ℝ)) ^ 2 := by nlinarith [(pdist (0 : Pt ℤ) z).cast_nonneg (α := ℝ)]
    have hK0 : 0 ≤ K := by positivity
    have hF0 : 0 ≤ ‖F ![e, (z, j')]‖ := ContinuousMultilinearMap.opNorm_nonneg _
    nlinarith [mul_nonneg hF0 hK0]
  have hb2 : ∀ j', Summable fun z : Pt ℤ => (z j : ℝ) * b j' z := by
    intro j'
    refine ((hrow j').mul_right K).of_norm_bounded fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_apply_le F ![e, (z, j')] X0 X1
    have h2 := YMFlow.Lib.Taylor.abs_coord_le_QuadEven z j
    have hd : (0 : ℝ) ≤ (pdist (0 : Pt ℤ) z : ℝ) := Nat.cast_nonneg _
    have h3 : |(z j : ℝ)| ≤ (1 + (pdist (0 : Pt ℤ) z : ℝ)) ^ 2 := by nlinarith
    have hK0 : 0 ≤ K := by positivity
    have hF0 : 0 ≤ ‖F ![e, (z, j')]‖ := ContinuousMultilinearMap.opNorm_nonneg _
    calc |(z j : ℝ)| * |b j' z| ≤ (1 + (pdist (0 : Pt ℤ) z : ℝ)) ^ 2 * (‖F ![e, (z, j')]‖ * K) :=
          mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- the shift `y = z + e_{j'}`
  have hshift : ∀ j', ∑' y : Pt ℤ, (y j : ℝ) * b j' (y - YMFlow.unit j') =
      ∑' z : Pt ℤ, (z j : ℝ) * b j' z + ((YMFlow.unit j' : Pt ℤ) j : ℝ) * ∑' z : Pt ℤ, b j' z := by
    intro j'
    rw [← (Equiv.addRight (YMFlow.unit j' : Pt ℤ)).tsum_eq, ← Summable.tsum_mul_left _ (hb1 j'),
      ← Summable.tsum_add (hb2 j') ((hb1 j').mul_left _)]
    refine tsum_congr fun z => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, Pi.add_apply, Int.cast_add]
    ring
  have hsum3 : ∀ j', Summable fun y : Pt ℤ => (y j : ℝ) * b j' (y - YMFlow.unit j') := by
    intro j'
    rw [← (Equiv.addRight (YMFlow.unit j' : Pt ℤ)).summable_iff]
    refine ((hb2 j').add ((hb1 j').mul_left ((YMFlow.unit j' : Pt ℤ) j : ℝ))).congr fun z => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right, Pi.add_apply,
      Int.cast_add]
    ring
  have hmain : ∑ j' : Dir, ∑' y : Pt ℤ, (y j : ℝ) * b j' (y - YMFlow.unit j') =
      ∑ j' : Dir, ∑' y : Pt ℤ, (y j : ℝ) * b j' y := by
    rw [← Summable.tsum_finsetSum fun j' _ => hsum3 j', ← Summable.tsum_finsetSum fun j' _ => hb2 j']
    refine tsum_congr fun y => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact YMFlow.Lib.Taylor.grad_relation F hV e y X0 X1
  simp only [hshift, Finset.sum_add_distrib, add_eq_left] at hmain
  rw [Finset.sum_eq_single j (fun c _ hc => by simp [YMFlow.unit, Ne.symm hc])
    (by simp)] at hmain
  simpa [YMFlow.unit] using hmain

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem actionForms_one (hD : DerivNorm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (h : ℕ) : actionForms W h 1 = 0 := by
  unfold actionForms
  split_ifs with h1 h2
  · exact YMFlow.Lib.OneStep.coverForm_one hD (W ⟨h, h2⟩).toLocalTerms h1
  all_goals rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.Around

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The interpolating circles between two circles around the interval stay in the good region. -/
theorem circ {lo hi : ℝ} {c0 c1 : ℂ} {R0 R1 : ℝ} (h0 : Around lo hi c0 R0) (h1 : Around lo hi c1 R1) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, YMFlow.Lib.Taylor.circ c0 c1 R0 R1 s θ ∈ goodR lo hi := by
  intro s hs θ
  have hs0 := hs.1
  have hs1 := hs.2
  set cs := c0 + (s : ℂ) * (c1 - c0)
  set Rs := R0 + s * (R1 - R0)
  have hcs : cs = ((1 - s : ℝ) : ℂ) * c0 + (s : ℂ) * c1 := by simp only [cs]; push_cast; ring
  have hRs : Rs = (1 - s) * R0 + s * R1 := by simp only [Rs]; ring
  have hRs0 : 0 ≤ Rs := by rw [hRs]; nlinarith [h0.1, h1.1]
  have hd : ∀ z : ℂ, dist z cs ≤ (1 - s) * dist z c0 + s * dist z c1 := by
    intro z
    rw [dist_eq, dist_eq, dist_eq, hcs]
    have e : z - (((1 - s : ℝ) : ℂ) * c0 + (s : ℂ) * c1) = ((1 - s : ℝ) : ℂ) * (z - c0) + (s : ℂ) * (z - c1) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg hs0]
  have hAs : Around lo hi cs Rs := by
    refine ⟨hRs0, ?_, fun x hx => ?_⟩
    · rw [hcs, hRs]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hs1 with e | e
      · subst e; simpa using h1.2.1
      · nlinarith [mul_pos (sub_pos.2 e) (sub_pos.2 h0.2.1), mul_nonneg hs0 (sub_pos.2 h1.2.1).le]
    · refine (hd x).trans_lt ?_
      rw [hRs]
      have a0 := h0.2.2 x hx
      have a1 := h1.2.2 x hx
      rcases eq_or_lt_of_le hs1 with e | e
      · subst e; simpa using a1
      · nlinarith [mul_pos (sub_pos.2 e) (sub_pos.2 a0), mul_nonneg hs0 (sub_pos.2 a1).le]
  refine hAs.sphere_sub ?_
  rw [mem_sphere]
  rw [dist_eq]
  show ‖circleMap cs Rs θ - cs‖ = Rs
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hRs0]

end YMFlow.Lib.Misc.Around

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory

/-- **Decay of Fourier coefficients** (the contour shift, 11:155). -/
theorem fourier_decay {c B s : ℝ} (G : (Dir → ℂ) → ℂ) (hG : YMFlow.Facts.IsSepHolo G (stripS c))
    (hper : ∀ w ∈ stripS c, ∀ i, G (w + Pi.single i (2 * Real.pi : ℂ)) = G w)
    (hB : ∀ w ∈ stripS c, ‖G w‖ ≤ B) (hs : 0 ≤ s) (hsc : s < c) (z : Pt ℤ) :
    ‖∫ k in kbox, G (realK k) * star (ewave k z)‖ ≤
      (2 * Real.pi) ^ 4 * B * Real.exp (-(s * pdist z 0)) := by
  set f : (Dir → ℂ) → ℂ := fun w => G w * negWave z w with hf
  have hc : 0 < c := hs.trans_lt hsc
  have hfh : YMFlow.Facts.IsSepHolo f {k | ∀ i, |(k i).im| < c} := by
    refine ⟨hG.1.mul (differentiable_negWave z).continuous.continuousOn, fun w hw i => ?_⟩
    exact (hG.2 w hw i).mul ((differentiable_negWave z (Function.update w i (w i))).comp (w i)
      (hasFDerivAt_update (𝕜 := ℂ) w (w i)).differentiableAt)
  have hper' : ∀ k, (∀ i, |(k i).im| < c) → ∀ i, f (k + Pi.single i (2 * Real.pi : ℂ)) = f k := by
    intro k hk i
    simp only [hf]
    rw [hper k hk i, negWave_periodic]
  set a : Dir → ℝ := fun α => if 0 ≤ z α then -s else s with ha
  have hac : ∀ α, |a α| < c := by
    intro α; simp only [ha]; split_ifs <;> simp [abs_of_nonneg hs, hsc]
  have hsh := YMFlow.Lib.Torus.shiftProof c f hc hfh hper' a hac
  have e1 : ∫ k in kbox, G (realK k) * star (ewave k z) = ∫ k in kbox, f (fun i => (k i : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [hf, ← negWave_realK]
    rfl
  rw [e1, ← hsh]
  have hbd : ∀ k ∈ kbox, ‖f (fun i => (k i : ℂ) + (a i : ℂ) * I)‖ ≤
      B * Real.exp (-(s * pdist z 0)) := by
    intro k _
    have hw : (fun i => (k i : ℂ) + (a i : ℂ) * I) ∈ stripS c := by
      intro α; simpa using hac α
    simp only [hf, norm_mul, norm_negWave]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hw)
    exact mul_le_mul (hB _ hw) (Real.exp_le_exp.2 (sum_sign_le z hs)) (by positivity) hB0
  have hfin : volume kbox < ⊤ := by
    rw [kbox, Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  refine (norm_setIntegral_le_of_norm_le_const hfin hbd).trans (le_of_eq ?_)
  rw [measureReal_def, YMFlow.Lib.Resolvent.volume_kbox]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Exponential decay of the coefficients of the inverse symbol**, uniformly on a compact set. -/
theorem inv_coeff_decay {P : Type} [MetricSpace P] {K : Set P} (hK : IsCompact K) {c0 : ℝ}
    (hc0 : 0 < c0) (H : P → (Dir → ℂ) → Matrix ι ι ℂ)
    (hc : ∀ i j, ContinuousOn (fun q : P × (Dir → ℂ) => H q.1 q.2 i j) (univ ×ˢ stripS c0))
    (hper : ∀ p, ∀ w ∈ stripS c0, ∀ m : Dir → ℤ,
      H p (fun α => w α + 2 * Real.pi * (m α : ℂ)) = H p w)
    (hinv : ∀ p ∈ K, ∀ k : Dir → ℝ, (H p (realK k)).det ≠ 0)
    (hholo : ∀ p ∈ K, ∀ i j, DifferentiableOn ℂ (fun w => H p w i j) (stripS c0)) :
    ∃ s C : ℝ, 0 < s ∧ 0 ≤ C ∧ ∀ p ∈ K, ∀ z i j,
      ‖∫ k in kbox, (H p (realK k))⁻¹ i j * star (ewave k z)‖ ≤ C * Real.exp (-(s * pdist z 0)) := by
  obtain ⟨s, m, B, hs, hsc, hm, hb⟩ := strip_inv hK hc0 H hc hper hinv
  refine ⟨s / 2, (2 * Real.pi) ^ 4 * (B / m) ⊔ 0, by positivity, le_sup_right, fun p hp z i j => ?_⟩
  have hsub : stripS s ⊆ stripS c0 := fun w hw α => (hw α).trans hsc
  have hD : ∀ w ∈ stripS s, ∀ a b, DifferentiableAt ℂ (fun w => H p w a b) w := fun w hw a b =>
    (hholo p hp a b).differentiableAt ((isOpen_stripS c0).mem_nhds (hsub hw))
  have hdet : ∀ w ∈ stripS s, (H p w).det ≠ 0 := fun w hw =>
    norm_pos_iff.1 (lt_of_lt_of_le hm (hb p hp w hw).1)
  have hG : ∀ w ∈ stripS s, DifferentiableAt ℂ (fun w => (H p w)⁻¹ i j) w := fun w hw =>
    differentiableAt_inv_entry (hD w hw) (hdet w hw) i j
  have hsep : YMFlow.Facts.IsSepHolo (fun w => (H p w)⁻¹ i j) (stripS s) := by
    refine ⟨fun w hw => (hG w hw).continuousAt.continuousWithinAt, fun w hw a => ?_⟩
    have h1 := hG w hw
    rw [← Function.update_eq_self a w] at h1
    exact h1.comp (w a) (hasFDerivAt_update (𝕜 := ℂ) w (w a)).differentiableAt
  have hper' : ∀ w ∈ stripS s, ∀ a, (H p (w + Pi.single a (2 * Real.pi : ℂ)))⁻¹ i j = (H p w)⁻¹ i j := by
    intro w hw a
    rw [← single_period, hper p w (hsub hw)]
  have hbd : ∀ w ∈ stripS s, ‖(H p w)⁻¹ i j‖ ≤ B / m := by
    intro w hw
    rw [YMFlow.Lib.Series.inv_entry, norm_mul, norm_inv, div_eq_inv_mul]
    obtain ⟨h1, h2⟩ := hb p hp w hw
    have hB : 0 ≤ B := (norm_nonneg _).trans (h2 i j)
    exact mul_le_mul (inv_anti₀ hm h1) (h2 i j) (norm_nonneg _) (by positivity)
  refine (fourier_decay (c := s) (s := s / 2) _ hsep hper' hbd (by positivity) (by linarith) z).trans ?_
  gcongr
  exact le_sup_left

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [DecidableEq ι]

/-- **Coefficients of inverses of an affine family of symbols**, uniformly on a compact set. -/
theorem family_inv_decay {P : Type} [MetricSpace P] {K : Set P} (hK : IsCompact K)
    {g : P → ℂ} (hg : Continuous g) {a : Pt ℤ → Matrix ι ι ℂ} (ha : YMFlow.Lib.Series.ED a)
    (hinv : ∀ p ∈ K, ∀ k : Dir → ℝ, (g p • (1 : Matrix ι ι ℂ) + YMFlow.Lib.Series.sym a k).det ≠ 0) :
    ∃ s C : ℝ, 0 < s ∧ 0 ≤ C ∧ ∀ p ∈ K, ∀ z i j,
      ‖∫ k in kbox, (g p • (1 : Matrix ι ι ℂ) + YMFlow.Lib.Series.sym a k)⁻¹ i j * star (ewave k z)‖ ≤
        C * Real.exp (-(s * pdist z 0)) := by
  obtain ⟨c0, hc0, hd⟩ := hol_holo ha
  have hc : ∀ i j, ContinuousOn (fun q : P × (Dir → ℂ) => (g q.1 • (1 : Matrix ι ι ℂ) + hol a q.2) i j)
      (univ ×ˢ stripS c0) := by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine ((hg.comp continuous_fst).continuousOn.mul continuousOn_const).add ?_
    exact (hd i j).continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2
  have := inv_coeff_decay hK hc0 (fun p w => g p • (1 : Matrix ι ι ℂ) + hol a w) hc
    (fun p w _ m => by simp only [hol_period])
    (fun p hp k => by simpa only [hol_realK] using hinv p hp k)
    (fun p _ i j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (differentiableOn_const _).add (hd i j))
  simpa only [hol_realK] using this

theorem ed_icoef {a : Pt ℤ → Matrix ι ι ℂ} (ha : YMFlow.Lib.Series.ED a) (hS : ∀ k, IsUnit (YMFlow.Lib.Series.sym a k)) :
    YMFlow.Lib.Series.ED (icoef (YMFlow.Lib.Series.sym a)) := by
  obtain ⟨s, C, hs, hC, hb⟩ := family_inv_decay (P := Unit) (K := univ) isCompact_univ
    (g := fun _ => 0) continuous_const ha (fun _ _ k => by
      simpa using ((Matrix.isUnit_iff_isUnit_det _).1 (hS k)).ne_zero)
  refine ⟨s, ((2 * Real.pi) ^ 4)⁻¹ * C, hs, by positivity, fun z i j => ?_⟩
  have := hb () (mem_univ _) z i j
  simp only [zero_smul, zero_add] at this
  simp only [icoef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **`invTI` is a two-sided inverse of a translation invariant kernel with invertible symbol.** -/
theorem comp_invTI {O : KernelC ι ι} (hTI : TI O) (ha : YMFlow.Lib.Series.ED fun z => O 0 z)
    (hS : ∀ k, IsUnit (YMFlow.Lib.Series.sym (fun z => O 0 z) k)) :
    O.comp (KernelC.invTI O) = idK ∧ (KernelC.invTI O).comp O = idK := by
  have hb := ed_icoef ha hS
  constructor
  · funext y y''
    simp only [KernelC.comp, invTI_apply]
    rw [← (Equiv.addRight y).tsum_eq]
    have := conv_icoef ha hS hb (y'' - y)
    simp only [conv] at this
    rw [show (fun v => O y ((Equiv.addRight y) v) * icoef (YMFlow.Lib.Series.sym fun z => O 0 z) (y'' - (Equiv.addRight y) v)) =
      fun v => O 0 v * icoef (YMFlow.Lib.Series.sym fun z => O 0 z) (y'' - y - v) by
        funext v; rw [Equiv.coe_addRight, hTI.apply y (v + y), add_sub_cancel_right, sub_sub, add_comm y v], this]
    simp [idK, sub_eq_zero, eq_comm]
  · funext y y''
    simp only [KernelC.comp, invTI_apply]
    rw [← (Equiv.addRight y).tsum_eq]
    have := icoef_conv ha hS hb (y'' - y)
    simp only [conv] at this
    rw [show (fun v => icoef (YMFlow.Lib.Series.sym fun z => O 0 z) ((Equiv.addRight y) v - y) * O ((Equiv.addRight y) v) y'') =
      fun v => icoef (YMFlow.Lib.Series.sym fun z => O 0 z) v * O 0 (y'' - y - v) by
        funext v; rw [Equiv.coe_addRight, hTI.apply (v + y) y'', add_sub_cancel_right, sub_sub, add_comm y v], this]
    simp [idK, sub_eq_zero, eq_comm]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.InvHyp

open YMFlow Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem kbM {O : TKernelC ι ι} (h : InvHyp O) : KB (KernelC.invTI (O 0)) := by
  refine KB_of_TI (TI_invTI _) ?_
  have e : (fun z => KernelC.invTI (O 0) 0 z) = icoef (YMFlow.Lib.Series.sym fun z => O 0 0 z) := by
    funext z; rw [invTI_apply, sub_zero]
  rw [e]; exact ed_icoef h.ed h.unit

theorem comp_eq {O : TKernelC ι ι} (h : InvHyp O) :
    (O 0).comp (KernelC.invTI (O 0)) = idK ∧ (KernelC.invTI (O 0)).comp (O 0) = idK :=
  comp_invTI h.ti h.ed h.unit

theorem kbt {O : TKernelC ι ι} (h : InvHyp O) : KBt (TKernelC.inv O) := by
  have m := h.kbM
  intro n
  match n with
  | 0 => rw [inv_0]; exact m
  | 1 => rw [inv_1]; exact KB_neg (KB_comp m (KB_comp (h.kb 1) m))
  | 2 => rw [inv_2]; exact KB_sub (KB_comp m (KB_comp (h.kb 1) (KB_comp m (KB_comp (h.kb 1) m))))
          (KB_comp m (KB_comp (h.kb 2) m))

theorem mul_inv {O : TKernelC ι ι} (h : InvHyp O) : M2.cmul O (TKernelC.inv O) = TKernelC.one := by
  have m := h.kbM
  have k0 := h.kb 0
  have k1 := h.kb 1
  have k2 := h.kb 2
  have i1 := h.comp_eq.1
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_
  · rw [cmul_0, inv_0, i1, one_0]
  · rw [cmul_1, inv_0, inv_1, one_1, comp_neg_right k0 (KB_comp m (KB_comp k1 m)),
      ← comp_assoc k0 m (KB_comp k1 m), i1, idK_comp, neg_add_cancel]
  · rw [cmul_2, inv_0, inv_1, inv_2, one_2,
      comp_sub_right k0 (KB_comp m (KB_comp k1 (KB_comp m (KB_comp k1 m)))) (KB_comp m (KB_comp k2 m)),
      comp_neg_right k1 (KB_comp m (KB_comp k1 m)),
      ← comp_assoc k0 m (KB_comp k1 (KB_comp m (KB_comp k1 m))), ← comp_assoc k0 m (KB_comp k2 m),
      i1, idK_comp, idK_comp]
    abel

theorem inv_mul {O : TKernelC ι ι} (h : InvHyp O) : M2.cmul (TKernelC.inv O) O = TKernelC.one := by
  have m := h.kbM
  have k0 := h.kb 0
  have k1 := h.kb 1
  have k2 := h.kb 2
  have i2 := h.comp_eq.2
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_
  · rw [cmul_0, inv_0, i2, one_0]
  · rw [cmul_1, inv_0, inv_1, one_1, comp_neg_left (KB_comp m (KB_comp k1 m)) k0,
      comp_assoc m (KB_comp k1 m) k0, comp_assoc k1 m k0, i2, comp_idK, add_neg_cancel]
  · rw [cmul_2, inv_0, inv_1, inv_2, one_2,
      comp_neg_left (KB_comp m (KB_comp k1 m)) k1,
      comp_sub_left (KB_comp m (KB_comp k1 (KB_comp m (KB_comp k1 m)))) (KB_comp m (KB_comp k2 m)) k0,
      comp_assoc m (KB_comp k1 m) k1, comp_assoc k1 m k1,
      comp_assoc m (KB_comp k1 (KB_comp m (KB_comp k1 m))) k0,
      comp_assoc k1 (KB_comp m (KB_comp k1 m)) k0, comp_assoc m (KB_comp k1 m) k0, comp_assoc k1 m k0,
      comp_assoc m (KB_comp k2 m) k0, comp_assoc k2 m k0, i2, comp_idK, comp_idK]
    abel

end YMFlow.Lib.Misc.InvHyp

namespace YMFlow.Lib.Misc.InvHyp

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem intw {O : TKernelC ι ι} (h : InvHyp O) (hI : Intw A A O) :
    Intw A A (TKernelC.inv O) := by
  have hB := h.kbt
  have hD : M2.cmul O (lmulT A (TKernelC.inv O) - rmulT A (TKernelC.inv O)) = 0 := by
    rw [cmul_sub_right h.kb (KBt_lmul A hB) (KBt_rmul A hB), ← cmul_rmul_left, ← intw_eq hI,
      cmul_lmul_left A h.kb hB, cmul_rmul_right A h.kb hB, h.mul_inv, lmulT_one, sub_self]
  have h0 := eq_zero_of_cmul h.kb hB (KBt_sub (KBt_lmul A hB) (KBt_rmul A hB)) h.inv_mul hD
  intro n y y'
  have := congrFun (congrFun (congrFun h0 n) y) y'
  simpa [lmulT, rmulT, sub_eq_zero] using this

end YMFlow.Lib.Misc.InvHyp

namespace YMFlow.Lib.Misc.InvHyp

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem magInv [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {O : TKernelC ι ι}
    (h : InvHyp O) (hI : Intw A A O) (hM : MagInv A O) : MagInv A (TKernelC.inv O) := by
  apply magInv_of_magT
  intro a
  have e : M2.cmul O (magT A a (TKernelC.inv O)) = TKernelC.one :=
    calc M2.cmul O (magT A a (TKernelC.inv O))
        = M2.cmul (magT A a O) (magT A a (TKernelC.inv O)) := by rw [magT_eq_of_magInv hM a]
      _ = magT A a (M2.cmul O (TKernelC.inv O)) := (magT_cmul h.kb h.kbt hI a).symm
      _ = magT A a TKernelC.one := by rw [h.mul_inv]
      _ = TKernelC.one := magT_one A a
  exact (inv_unique h.kb h.kbt (KBt_magT A h.kbt a) h.inv_mul e).symm

theorem isCovC [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {O : TKernelC ι ι}
    (h : InvHyp O) (hI : Intw A A O) (hM : MagInv A O) :
    IsCovC A A (TKernelC.inv O) (kz0 A (TKernelC.inv O)) :=
  isCovC_of_mag h.kbt (h.intw hI) (h.magInv hI hM)

end YMFlow.Lib.Misc.InvHyp

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι]

theorem inv_real {O : TKernel ι ι} (h : InvHyp O.toC) : (TKernel.inv O).toC = TKernelC.inv O.toC := by
  have hc : conjT (TKernelC.inv O.toC) = TKernelC.inv O.toC := by
    have e := conjT_cmul h.kbt h.kb
    rw [h.inv_mul, conjT_one, conjT_toC] at e
    exact inv_unique h.kb (KBt_conj h.kbt) h.kbt e.symm h.mul_inv
  exact re_toC_of_conj hc

/-- **The inverse of a real covariant `t`-kernel** (Part3, second clause). -/
theorem real_inv {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (h : O.IsCovariantWith adE adE Oz) (hu : ∀ k, IsUnit (tSymbol Oz 0 k)) :
    M2.IsCov adE adE O.inv ∧ O.mul O.inv = TKernel.one ∧ O.inv.mul O = TKernel.one := by
  have hC := cov_toC h
  have hI : InvHyp O.toC := hC.invHyp hu
  have hR := inv_real hI
  have hK : KBt O.inv.toC := by rw [hR]; exact hI.kbt
  refine ⟨⟨_, cov_re (hI.isCovC hC.intw hC.magInv)⟩, toC_injective ?_, toC_injective ?_⟩
  · rw [toC_mul hI.kb hK, hR, hI.mul_inv, one_toC]
  · rw [toC_mul hK hI.kb, hR, hI.inv_mul, one_toC]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- **Covariant inverses** (Part3, first clause). -/
theorem hasCovInv {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} (hA : adE.transpose = -adE)
    (hA' : adE'.transpose = -adE') {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (h : O.IsCovariantWith adE adE' Oz)
    (hu : ∀ k, ∃ M : Matrix ι' ι ℂ, tSymbol Oz 0 k * M = 1 ∧ M * tSymbol Oz 0 k = 1) :
    M2.HasCovInv adE adE' O := by
  have ha := cov_adj_real hA hA' h
  have hG := cov_mul_real ha h
  have hH := cov_mul_real h ha
  have uG : ∀ k, IsUnit (tSymbol (fun z n => cre (kz0 (cC adE') (O.adj.mul O).toC z n)) 0 k) := by
    intro k
    obtain ⟨M, h1, h2⟩ := hu k
    rw [(prod_symbol ha h hG k).1, adj_symbol hA hA' h ha]
    exact (isUnit_of_inv h1 h2).1
  have uH : ∀ k, IsUnit (tSymbol (fun z n => cre (kz0 (cC adE) (O.mul O.adj).toC z n)) 0 k) := by
    intro k
    obtain ⟨M, h1, h2⟩ := hu k
    rw [(prod_symbol h ha hH k).1, adj_symbol hA hA' h ha]
    exact (isUnit_of_inv h1 h2).2
  obtain ⟨⟨Dz, hD⟩, hGD, hDG⟩ := real_inv hG uG
  obtain ⟨⟨Ez, hE⟩, hHE, hEH⟩ := real_inv hH uH
  have kO := kbt_of_cov h
  have ka := kbt_of_cov ha
  have kD := kbt_of_cov hD
  have kE := kbt_of_cov hE
  set B := (O.adj.mul O).inv.mul O.adj
  set C := O.adj.mul (O.mul O.adj).inv
  have hB : B.mul O = TKernel.one := by
    simp only [B]; rw [rmul_assoc kD ka kO, hDG]
  have hC : O.mul C = TKernel.one := by
    simp only [C]; rw [← rmul_assoc kO ka kE, hHE]
  have kB' : KBt B.toC := by simp only [B]; rw [toC_mul kD ka]; exact KBt_cmul kD ka
  have kC' : KBt C.toC := by simp only [C]; rw [toC_mul ka kE]; exact KBt_cmul ka kE
  have hBC : B = C := by
    rw [← rmul_one kB', ← hC, ← rmul_assoc kB' kO kC', hB, rone_mul kC']
  refine ⟨B, ⟨_, cov_mul_real hD ha⟩, ?_, hB⟩
  rw [hBC, hC]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι : Type}
variable [Fintype ι] [DecidableEq ι]

/-- **Coefficients of inverses of a family of symbols**, uniformly on a compact set. -/
theorem family_inv_decay' {P : Type} [MetricSpace P] {K : Set P} (hK : IsCompact K)
    {g : P → ℂ} (hg : ContinuousOn g K) {a : P → Pt ℤ → Matrix ι ι ℂ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ p ∈ K, ∀ w i j, ‖a p w i j‖ ≤ C * Real.exp (-(c * pdist w 0)))
    (hca : ∀ w i j, ContinuousOn (fun p => a p w i j) K)
    (hinv : ∀ p ∈ K, ∀ k : Dir → ℝ, (g p • (1 : Matrix ι ι ℂ) + YMFlow.Lib.Series.sym (a p) k).det ≠ 0) :
    ∃ s C' : ℝ, 0 < s ∧ 0 ≤ C' ∧ ∀ p ∈ K, ∀ z i j,
      ‖∫ k in kbox, (g p • (1 : Matrix ι ι ℂ) + YMFlow.Lib.Series.sym (a p) k)⁻¹ i j * star (ewave k z)‖ ≤
        C' * Real.exp (-(s * pdist z 0)) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let a' : K → Pt ℤ → Matrix ι ι ℂ := fun p => a p.1
  have hb' : ∀ (p : K) w i j, ‖a' p w i j‖ ≤ C * Real.exp (-(c * pdist w 0)) := fun p => hb p.1 p.2
  have hca' : ∀ w i j, Continuous fun p : K => a' p w i j := fun w i j =>
    (continuousOn_iff_continuous_restrict.1 (hca w i j))
  have hg' : Continuous fun p : K => g p.1 := continuousOn_iff_continuous_restrict.1 hg
  have hc8 : 0 < c / 8 := by positivity
  have hcont : ∀ i j, ContinuousOn (fun q : K × (Dir → ℂ) =>
      (g q.1.1 • (1 : Matrix ι ι ℂ) + hol (a' q.1) q.2) i j) (univ ×ˢ stripS (c / 8)) := by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hg'.comp continuous_fst).continuousOn.mul continuousOn_const).add
      (hol_contOn hc hb' hca' i j)
  obtain ⟨s, C', hs, hC', h⟩ := inv_coeff_decay (P := K) isCompact_univ hc8
    (fun p w => g p.1 • (1 : Matrix ι ι ℂ) + hol (a' p) w) hcont
    (fun p w _ m => by simp only [hol_period])
    (fun p _ k => by simpa only [hol_realK] using hinv p.1 p.2 k)
    (fun p _ i j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (differentiableOn_const _).add (hol_strip hc (hb' p) i j))
  refine ⟨s, C', hs, hC', fun p hp z i j => ?_⟩
  have := h ⟨p, hp⟩ (mem_univ _) z i j
  simpa only [hol_realK] using this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem res_isCovC {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} (hQ : IsCovC A A Q Qz) {z : ℂ}
    (hz : Good Q z) : IsCovC A A (res Q z) (kz0 A (res Q z)) :=
  (res_hyp hQ hz).isCovC (hQ.res z).intw (hQ.res z).magInv

theorem sub_inv_eq {X Y : TKernelC ι ι} (hX : InvHyp X) (hY : InvHyp Y) :
    TKernelC.inv X - TKernelC.inv Y = M2.cmul (TKernelC.inv X) (M2.cmul (Y - X) (TKernelC.inv Y)) := by
  have e1 : TKernelC.inv X = M2.cmul (M2.cmul (TKernelC.inv X) Y) (TKernelC.inv Y) := by
    rw [cmul_assoc hX.kbt hY.kb hY.kbt, hY.mul_inv, cmul_one]
  have e2 : TKernelC.inv Y = M2.cmul (M2.cmul (TKernelC.inv X) X) (TKernelC.inv Y) := by
    rw [hX.inv_mul, one_cmul]
  rw [show TKernelC.inv X - TKernelC.inv Y = M2.cmul (M2.cmul (TKernelC.inv X) Y) (TKernelC.inv Y) -
      M2.cmul (M2.cmul (TKernelC.inv X) X) (TKernelC.inv Y) by rw [← e1, ← e2],
    ← cmul_sub_left (KBt_cmul hX.kbt hY.kb) (KBt_cmul hX.kbt hX.kb) hY.kbt,
    ← cmul_sub_right hX.kbt hY.kb hX.kb, cmul_assoc hX.kbt (KBt_sub hY.kb hX.kb) hY.kbt]

/-- **The resolvent identity** `R(z) - R(w) = (w - z) R(z)R(w)`. -/
theorem res_sub {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} (hQ : IsCovC A A Q Qz) {z w : ℂ}
    (hz : Good Q z) (hw : Good Q w) : res Q z - res Q w = (w - z) • M2.cmul (res Q z) (res Q w) := by
  unfold res
  rw [sub_inv_eq (res_hyp hQ hz) (res_hyp hQ hw),
    show w • TKernelC.one - Q - (z • TKernelC.one - Q) = (w - z) • (TKernelC.one : TKernelC ι ι) by
      rw [sub_smul]; abel,
    cmul_smul_left, one_cmul, cmul_smul_right]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- **Uniform bounds of resolvents** for a compact family. -/
theorem inv_unif {P : Type} [MetricSpace P] {K : Set P} (hK : IsCompact K) {g : P → ℂ}
    (hg : ContinuousOn g K) {Q : P → TKernelC ι ι} {Qz : P → Pt ℤ → Fin 3 → Matrix ι ι ℂ}
    {c C : ℝ} {p : ℕ} (hc : 0 < c) (hC : 0 ≤ C)
    (hQ : ∀ q ∈ K, IsCovC A A (Q q) (Qz q)) (hb : ∀ q ∈ K, KBqt c C p (Q q))
    (hcont : ∀ w i j, ContinuousOn (fun q => Q q 0 0 w i j) K)
    (hinv : ∀ q ∈ K, Good (Q q) (g q)) :
    ∃ c' C' : ℝ, ∃ p' : ℕ, 0 < c' ∧ 0 ≤ C' ∧ ∀ q ∈ K, KBqt c' C' p' (res (Q q) (g q)) := by
  have hS : ∀ q ∈ K, ∀ k, YMFlow.Lib.Series.sym (fun w => (g q • TKernelC.one - Q q : TKernelC ι ι) 0 0 w) k =
      g q • (1 : Matrix ι ι ℂ) + YMFlow.Lib.Series.sym (fun w => -(Q q 0 0 w)) k := by
    intro q hq k
    rw [((hQ q hq).res (g q)).row0, sym_res (hQ q hq), sym_neg_fun, sub_eq_add_neg]
  obtain ⟨s, C1, hs, hC1, hdec⟩ := family_inv_decay' hK hg (a := fun q w => -(Q q 0 0 w)) hc (C := C)
    (fun q hq w i j => by
      have := hb q hq 0 0 w i j
      rw [YMFlow.Lib.LatticeSym.pdist_self', YMFlow.Lib.LatticeSym.pdist_comm'] at this
      simpa using this)
    (fun w i j => by simp only [Matrix.neg_apply]; exact (hcont w i j).neg)
    (fun q hq k => by
      rw [sym_neg_fun, ← sub_eq_add_neg]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (hinv q hq k)).ne_zero)
  have h2pi : (0 : ℝ) ≤ ((2 * Real.pi) ^ 4)⁻¹ := by positivity
  set B := ((2 * Real.pi) ^ 4)⁻¹ * C1 with hB
  have hB0 : 0 ≤ B := by positivity
  have hc0 : 0 < min c s := lt_min hc hs
  refine ⟨min c s / 16, invC (Fintype.card ι) (min c s) B C p, 2 * p, by positivity,
    invC_nonneg _ _ hB0 hC _, fun q hq => ?_⟩
  have hX1 : (g q • TKernelC.one - Q q : TKernelC ι ι) 1 = -(Q q 1) := by
    rw [Pi.sub_apply, Pi.smul_apply, one_1, smul_zero, zero_sub]
  have hX2 : (g q • TKernelC.one - Q q : TKernelC ι ι) 2 = -(Q q 2) := by
    rw [Pi.sub_apply, Pi.smul_apply, one_2, smul_zero, zero_sub]
  have h0 : KBq (min c s) B 0 (KernelC.invTI ((g q • TKernelC.one - Q q : TKernelC ι ι) 0)) := by
    intro y y' i j
    rw [invTI_apply]
    simp only [icoef, hS q hq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2pi]
    have := hdec q hq (y' - y) i j
    rw [← YMFlow.Lib.Series.pdist_eq_sub] at this
    calc ((2 * Real.pi) ^ 4)⁻¹ * ‖∫ k in kbox, (g q • (1 : Matrix ι ι ℂ) +
          YMFlow.Lib.Series.sym (fun w => -(Q q 0 0 w)) k)⁻¹ i j * star (ewave k (y' - y))‖
        ≤ ((2 * Real.pi) ^ 4)⁻¹ * (C1 * Real.exp (-(s * pdist y y'))) :=
          mul_le_mul_of_nonneg_left this h2pi
      _ ≤ B * (1 + (pdist y 0 : ℝ)) ^ 0 * Real.exp (-(min c s * pdist y y')) := by
          rw [pow_zero, mul_one, hB, mul_assoc]
          gcongr
          exact min_le_right _ _
  exact inv_kbqt hc0 hB0 hC h0
    (by rw [hX1]; exact (hb q hq 1).neg.mono hC (min_le_left _ _) le_rfl le_rfl)
    (by rw [hX2]; exact (hb q hq 2).neg.mono hC (min_le_left _ _) le_rfl le_rfl)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
variable {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ}

/-- Uniform bounds of the resolvent on a compact set of good points. -/
theorem res_unif (hQ : IsCovC A A Q Qz) {K : Set ℂ} (hK : IsCompact K) (hg : ∀ z ∈ K, Good Q z) :
    ∃ c C : ℝ, ∃ p : ℕ, 0 < c ∧ 0 ≤ C ∧ ∀ z ∈ K, KBqt c C p (res Q z) := by
  obtain ⟨c, C, p, hc, hC, hb⟩ := hQ.kbt.kbqt
  exact inv_unif (Q := fun _ => Q) (Qz := fun _ => Qz) hK continuous_id.continuousOn hc hC
    (fun _ _ => hQ) (fun _ _ => hb) (fun w i j => continuousOn_const) hg

/-- A bound of the products of resolvents near a good point. -/
theorem res_near (hQ : IsCovC A A Q Qz) {V : Set ℂ} (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {w : ℂ}
    (hw : w ∈ V) : ∃ c C : ℝ, ∃ p : ℕ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ z in 𝓝 w, z ∈ V ∧ KBqt c C p (res Q z) := by
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_good hV hw
  obtain ⟨c, C, p, hc, hC, hb⟩ := res_unif hQ (isCompact_closedBall w r) fun z hz => hg z (hsub hz)
  refine ⟨c, C, p, hc, hC, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds w hr] with z hz
  exact ⟨hsub hz, hb z hz⟩

/-- Continuity of the entries of the resolvent. -/
theorem res_tendsto (hQ : IsCovC A A Q Qz) {V : Set ℂ} (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z)
    {w : ℂ} (hw : w ∈ V) (n : Fin 3) (y y' : Pt ℤ) (i j : ι) :
    Tendsto (fun z => res Q z n y y' i j) (𝓝 w) (𝓝 (res Q w n y y' i j)) := by
  obtain ⟨c, C, p, hc, hC, hb⟩ := res_near hQ hV hg hw
  have hw' : KBqt c C p (res Q w) := hb.self_of_nhds.2
  set M := 3 * compC (Fintype.card ι) c C C p * (1 + (pdist y 0 : ℝ)) ^ (p + p) *
    Real.exp (-(c / 2 * pdist y y'))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun z => ‖z - w‖ * M) (𝓝 w) (𝓝 0) := by
    have : Tendsto (fun z => ‖z - w‖) (𝓝 w) (𝓝 0) := by
      have := ((continuous_id.sub (continuous_const (y := w))).norm).tendsto w
      simpa using this
    simpa using this.mul_const M
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ hlim
  filter_upwards [hb] with z hz
  have e := congrFun (congrFun (congrFun (congrFun (congrFun (res_sub hQ (hg z hz.1) (hg w hw)) n) y)
    y') i) j
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e
  rw [e, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (KBqt.cmul hc hC hC hz.2 hw' n y y' i j) (norm_nonneg _)

/-- **The resolvent is holomorphic**, `∂_z (z - Q)⁻¹ = -(z - Q)⁻²`, entrywise. -/
theorem res_hasDerivAt (hQ : IsCovC A A Q Qz) {V : Set ℂ} (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z)
    {w : ℂ} (hw : w ∈ V) (n : Fin 3) (y y' : Pt ℤ) (i j : ι) :
    HasDerivAt (fun z => res Q z n y y' i j) (-(M2.cmul (res Q w) (res Q w) n y y' i j)) w := by
  obtain ⟨c, C, p, hc, hC, hb⟩ := res_near hQ hV hg hw
  have hw' : KBqt c C p (res Q w) := hb.self_of_nhds.2
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun z => -(M2.cmul (res Q z) (res Q w) n y y' i j)) (𝓝 w)
      (𝓝 (-(M2.cmul (res Q w) (res Q w) n y y' i j))) :=
    (tendsto_cmul_apply hc hC hC (hb.mono fun z h => h.2) (Eventually.of_forall fun _ => hw') hw' hw'
      (fun m a b k l => res_tendsto hQ hV hg hw m a b k l) (fun _ _ _ _ _ => tendsto_const_nhds)
      n y y' i j).neg
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with z hz hzw
  have e := congrFun (congrFun (congrFun (congrFun (congrFun (res_sub hQ (hg z hz.1) (hg w hw)) n) y)
    y') i) j
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e
  have hz0 : z - w ≠ 0 := sub_ne_zero.2 hzw
  rw [slope_def_field, e, show w - z = -(z - w) by ring]
  field_simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {Q : TKernelC ι ι}
  {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}

theorem res_contOn (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) (n : Fin 3)
    (y y' : Pt ℤ) (i j : ι) : ContinuousOn (fun z => res Q z n y y' i j) V := fun _ hz =>
  ContinuousAt.continuousWithinAt (res_tendsto hQ hV hg hz n y y' i j)

theorem res_diffOn (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) (n : Fin 3)
    (y y' : Pt ℤ) (i j : ι) : DifferentiableOn ℂ (fun z => res Q z n y y' i j) V := fun _ hz =>
  (res_hasDerivAt hQ hV hg hz n y y' i j).differentiableAt.differentiableWithinAt

theorem kz0_res_contOn (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) (w : Pt ℤ)
    (m : Fin 3) (i j : ι) : ContinuousOn (fun z => kz0 A (res Q z) w m i j) V := by
  simp only [kz0, texp_apply_sum]
  exact continuousOn_finsetSum _ fun q _ => continuousOn_const.mul (res_contOn hQ hV hg _ _ _ _ _)

/-- The function `f(z)(z - Q)⁻¹` is integrable on a circle of good points. -/
theorem circInt_res (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hS : sphere c R ⊆ V) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere c R)) (n : Fin 3)
    (y y' : Pt ℤ) (i j : ι) : CircleIntegrable (fun z => f z * res Q z n y y' i j) c R :=
  (hf.mul ((res_contOn hQ hV hg n y y' i j).mono hS)).circleIntegrable hR

theorem circInt_kz0 (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hS : sphere c R ⊆ V) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere c R)) (w : Pt ℤ)
    (m : Fin 3) (i j : ι) : CircleIntegrable (fun z => f z * kz0 A (res Q z) w m i j) c R :=
  (hf.mul ((kz0_res_contOn hQ hV hg w m i j).mono hS)).circleIntegrable hR

/-- Uniform decay of the coefficients of the resolvent on a compact set of good points. -/
theorem kz0_res_bound (hQ : IsCovC A A Q Qz) {K : Set ℂ} (hK : IsCompact K) (hg : ∀ z ∈ K, Good Q z) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ z ∈ K, ∀ w m i j,
      ‖kz0 A (res Q z) w m i j‖ ≤ C * Real.exp (-(c * pdist w 0)) := by
  obtain ⟨c, C, p, hc, hC, hb⟩ := res_unif hQ hK hg
  refine ⟨c / 2, (1 + mb A) ^ 2 * C * YMFlow.Lib.Series.powA 4 c, by positivity,
    by have := YMFlow.Lib.Series.powA_nonneg 4 hc; have := mb_nonneg A; positivity, fun z hz w m i j => ?_⟩
  have hB : ∀ n k l, ‖res Q z n 0 w k l‖ ≤ C * Real.exp (-(c * pdist w 0)) := by
    intro n k l
    have := hb z hz n 0 w k l
    rw [YMFlow.Lib.LatticeSym.pdist_self', YMFlow.Lib.LatticeSym.pdist_comm'] at this
    simpa using this
  have h1 := texp_entry_le (-(hz2 w : ℂ)) A (fun n => res Q z n 0 w) (by positivity) hB m i j
  have h2 := norm_half_le w
  have h3 := decay_of_poly hc 4 w
  have hA := mb_nonneg A
  refine h1.trans ?_
  calc (1 + ‖-(hz2 w : ℂ)‖) ^ 2 * (1 + mb A) ^ 2 * (C * Real.exp (-(c * pdist w 0)))
      ≤ ((1 + (pdist w 0 : ℝ)) ^ 2) ^ 2 * (1 + mb A) ^ 2 * (C * Real.exp (-(c * pdist w 0))) := by
        gcongr
    _ = (1 + mb A) ^ 2 * C * ((1 + (pdist w 0 : ℝ)) ^ 4 * Real.exp (-(c * pdist w 0))) := by ring
    _ ≤ (1 + mb A) ^ 2 * C * (YMFlow.Lib.Series.powA 4 c * Real.exp (-(c / 2 * pdist w 0))) := by gcongr
    _ = _ := by ring

/-- **`f(Q)` is covariant** (11:155), with the integrated coefficients. -/
theorem holoQ_isCovC (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hS : sphere c R ⊆ V) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere c R)) :
    IsCovC A A (holoQ Q f c R) (holoZ A Q f c R) := by
  have hcov : ∀ z ∈ sphere c R, IsCovC A A (res Q z) (kz0 A (res Q z)) := fun z hz =>
    res_isCovC hQ (hg z (hS hz))
  have hI := circInt_kz0 hQ hV hg hR hS hf
  refine ⟨fun w m => ?_, ?_, fun y w => ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, holoZ]
    have e1 : ∀ a, A i a * ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), f z * kz0 A (res Q z) w m a j) =
        (2 * Real.pi * Complex.I)⁻¹ * (A i a * ∮ z in C(c, R), f z * kz0 A (res Q z) w m a j) :=
      fun a => by ring
    have e2 : ∀ a, (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z * kz0 A (res Q z) w m i a) * A a j =
        (2 * Real.pi * Complex.I)⁻¹ * (A a j * ∮ z in C(c, R), f z * kz0 A (res Q z) w m i a) :=
      fun a => by ring
    simp only [e1, e2, ← Finset.mul_sum]
    congr 1
    rw [← circ_lin _ _ fun a => hI w m a j, ← circ_lin _ _ fun a => hI w m i a]
    refine circleIntegral.integral_congr hR fun z hz => ?_
    have := congrFun (congrFun ((hcov z hz).1 w m) i) j
    simp only [Matrix.mul_apply] at this
    simp only [this, mul_comm (A _ j)]
  · obtain ⟨c1, C1, hc1, hC1, hb1⟩ := kz0_res_bound hQ (isCompact_sphere c R) fun z hz => hg z (hS hz)
    obtain ⟨Mf, hMf⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hf
    have hM0 : 0 ≤ max Mf 0 * C1 := mul_nonneg (le_max_right _ _) hC1
    refine ⟨c1, ‖((2 * Real.pi * Complex.I)⁻¹ : ℂ)‖ * (2 * Real.pi * R * (max Mf 0 * C1)), hc1,
      mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hR) hM0), fun w m i j => ?_⟩
    have hb : ∀ z ∈ sphere c R, ‖f z * kz0 A (res Q z) w m i j‖ ≤
        max Mf 0 * C1 * Real.exp (-(c1 * pdist w 0)) := by
      intro z hz
      rw [norm_mul, mul_assoc]
      exact mul_le_mul ((hMf z hz).trans (le_max_left _ _)) (hb1 z hz w m i j) (norm_nonneg _)
        (le_max_right _ _)
    have h2 := circleIntegral.norm_integral_le_of_norm_le_const hR hb
    calc ‖holoZ A Q f c R w m i j‖ = ‖((2 * Real.pi * Complex.I)⁻¹ : ℂ)‖ *
          ‖∮ z in C(c, R), f z * kz0 A (res Q z) w m i j‖ := by simp only [holoZ, norm_mul]
      _ ≤ ‖((2 * Real.pi * Complex.I)⁻¹ : ℂ)‖ *
          (2 * Real.pi * R * (max Mf 0 * C1 * Real.exp (-(c1 * pdist w 0)))) := by gcongr
      _ = _ := by ring
  · funext n; ext i j
    simp only [holoQ]
    rw [texp_apply_sum]
    have e : (∮ z in C(c, R), f z * res Q z n y (y + w) i j) = ∮ z in C(c, R),
        f z * ∑ q : Fin 3 × ι, tcoef (YMFlow.Lib.OneStep.wr y w : ℂ) A n q.1 i q.2 * kz0 A (res Q z) w q.1 q.2 j := by
      refine circleIntegral.integral_congr hR fun z hz => ?_
      rw [show res Q z n y (y + w) i j = texp (YMFlow.Lib.OneStep.wr y w : ℂ) A (kz0 A (res Q z) w) n i j from
        congrFun (congrFun (congrFun ((hcov z hz).2.2 y w) n) i) j, texp_apply_sum]
    rw [e, circ_lin _ _ fun q : Fin 3 × ι => hI w q.1 q.2 j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by simp only [holoZ]; ring

/-- **Independence of the contour** (Cauchy's theorem, 11:155). -/
theorem holoQ_indep (hQ : IsCovC A A Q Qz) {U : Set ℂ} (hU : IsOpen U) (hgU : ∀ z ∈ U, Good Q z)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c0 c1 : ℂ} {R0 R1 : ℝ}
    (hsub : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, YMFlow.Lib.Taylor.circ c0 c1 R0 R1 s θ ∈ U) :
    holoQ Q f c0 R0 = holoQ Q f c1 R1 := by
  funext n y y' i j
  simp only [holoQ]
  congr 1
  exact YMFlow.Lib.Taylor.circleIntegral_homotopy hU (hf.mul (res_diffOn hQ hU hgU n y y' i j)) hsub

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The resolvent at `z̄` is the conjugate of the resolvent at `z`. -/
theorem conjT_res {O : TKernel ι ι} {z : ℂ} (hz : InvHyp (z • TKernelC.one - O.toC))
    (hz' : InvHyp (starRingEnd ℂ z • TKernelC.one - O.toC)) :
    conjT (res O.toC z) = res O.toC (starRingEnd ℂ z) := by
  have e := conjT_cmul hz.kb hz.kbt
  rw [hz.mul_inv, conjT_one, conjT_sub_smul_one] at e
  exact (inv_unique hz'.kb hz'.kbt (KBt_conj hz.kbt) hz'.inv_mul e.symm).symm

/-- **`f(𝒪)` is real** for `f(z̄) = f(z)‾`, on a circle centred on the real axis. -/
theorem holoQ_conj {A : Matrix ι ι ℂ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℂ}
    (hO : IsCovC A A O.toC Oz) {x R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ z ∈ sphere (x : ℂ) R, Good O.toC z) {f : ℂ → ℂ}
    (hf : ∀ z ∈ sphere (x : ℂ) R, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    conjT (holoQ O.toC f x R) = holoQ O.toC f x R := by
  have hsym : ∀ z ∈ sphere (x : ℂ) R, starRingEnd ℂ z ∈ sphere (x : ℂ) R := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz ⊢
    rw [← hz, ← Complex.norm_conj (z - x), map_sub, Complex.conj_ofReal]
  funext n y y'; ext i j
  simp only [conjT, conjK, Matrix.map_apply, holoQ, map_mul, conj_two_pi_I_inv, circleIntegral_conj]
  rw [neg_mul_neg]
  congr 1
  refine circleIntegral.integral_congr hR fun z hz => ?_
  have hz' := hsym z hz
  have e1 : starRingEnd ℂ (f (starRingEnd ℂ z)) = f z := by
    have := hf _ hz'
    rw [Complex.conj_conj] at this
    exact this.symm
  have e2 := congrFun (congrFun (congrFun (congrFun (congrFun
    (conjT_res (res_hyp hO (hg _ hz')) (by rw [Complex.conj_conj]; exact res_hyp hO (hg z hz))) n) y) y') i) j
  simp only [conjT, conjK, Matrix.map_apply, Complex.conj_conj] at e2
  rw [e1, e2]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {Q : TKernelC ι ι}
  {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} {V : Set ℂ}

/-- Uniform bounds of the resolvents on a circle. -/
theorem res_unif_sphere (hQ : IsCovC A A Q Qz) {c : ℂ} {R : ℝ} (hg : ∀ z ∈ sphere c R, Good Q z) :
    ∃ c' C' : ℝ, ∃ p : ℕ, 0 < c' ∧ 0 ≤ C' ∧ ∀ z ∈ sphere c R, KBqt c' C' p (res Q z) :=
  res_unif hQ (isCompact_sphere c R) hg

/-- `f(Q)` times one resolvent, by the resolvent identity. -/
theorem holoQ_cmul_res (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ}
    {R1 : ℝ} (h1 : 0 ≤ R1) (hS1 : sphere c R1 ⊆ V) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere c R1))
    {w : ℂ} (hw : w ∈ V) (hwS : w ∉ sphere c R1) (n : Fin 3) (y y'' : Pt ℤ) (i k : ι) :
    M2.cmul (holoQ Q f c R1) (res Q w) n y y'' i k =
      ∮ z in C(c, R1), (2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹ *
        (res Q z n y y'' i k - res Q w n y y'' i k) := by
  obtain ⟨c', C', p, hc', hC', hb⟩ := res_unif_sphere hQ fun z hz => hg z (hS1 hz)
  have hfc : ContinuousOn (fun z => (2 * Real.pi * Complex.I)⁻¹ * f z) (sphere c R1) :=
    continuousOn_const.mul hf
  obtain ⟨H, hH, hHb⟩ := exists_bound_sphere hfc
  have hX : KBt (res Q w) := (res_hyp hQ (hg w hw)).kbt
  rw [holoQ_eq', cmul_cint_left h1 hc' hC' hH hX hb hHb
    (fun n y y' i j => (res_contOn hQ hV hg n y y' i j).mono hS1) hfc]
  refine circleIntegral.integral_congr h1 fun z hz => ?_
  have hzw : w - z ≠ 0 := sub_ne_zero.2 fun e => hwS (e ▸ hz)
  have e := res_sub hQ (hg z (hS1 hz)) (hg w hw)
  have e2 : M2.cmul (res Q z) (res Q w) = (w - z)⁻¹ • (res Q z - res Q w) := by
    rw [e, smul_smul, inv_mul_cancel₀ hzw, one_smul]
  simp only [e2, Pi.smul_apply, Pi.sub_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- The inner integral of the product. -/
theorem holoQ_inner (hQ : IsCovC A A Q Qz) (hV : IsOpen V) (hg : ∀ z ∈ V, Good Q z) {c : ℂ}
    {R1 R2 : ℝ} (h1 : 0 ≤ R1) (h12 : R1 < R2) (hS1 : sphere c R1 ⊆ V) (hS2 : sphere c R2 ⊆ V)
    {U : Set ℂ} (hU : IsOpen U) (hB : closedBall c R2 ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {w : ℂ} (hw : w ∈ sphere c R2) (a : ℂ) (n : Fin 3) (y y'' : Pt ℤ) (i k : ι) :
    a * M2.cmul (holoQ Q f c R1) (res Q w) n y y'' i k =
      ∮ z in C(c, R1), a * ((2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹ * res Q z n y y'' i k) := by
  have hs1 : sphere c R1 ⊆ closedBall c R2 :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall h12.le)
  have hfc : ContinuousOn f (sphere c R1) := hf.continuousOn.mono (hs1.trans hB)
  have hwd : R1 < dist w c := by rw [mem_sphere] at hw; linarith
  have hwS : w ∉ sphere c R1 := fun h => by rw [mem_sphere] at h; linarith
  have hne : ∀ z ∈ sphere c R1, w - z ≠ 0 := fun z hz e => hwS (by rw [sub_eq_zero] at e; exact e ▸ hz)
  have ha : ContinuousOn (fun z => (2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹) (sphere c R1) :=
    (continuousOn_const.mul hfc).mul ((continuousOn_const.sub continuousOn_id).inv₀ hne)
  have hr := (res_contOn hQ hV hg n y y'' i k).mono hS1
  rw [holoQ_cmul_res hQ hV hg h1 hS1 hfc (hS2 hw) hwS, ← circleIntegral.integral_const_mul]
  have e0 : (∮ z in C(c, R1), (2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹) = 0 := by
    simp only [mul_assoc, circleIntegral.integral_const_mul]
    rw [circ_div_zero hU hf h1 ((closedBall_subset_closedBall h12.le).trans hB) hwd, mul_zero]
  have e1 : (∮ z in C(c, R1), (2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹ *
      (res Q z n y y'' i k - res Q w n y y'' i k)) =
      ∮ z in C(c, R1), (2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹ * res Q z n y y'' i k := by
    simp only [mul_sub]
    rw [circleIntegral.integral_sub
      (f := fun z => (2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹ * res Q z n y y'' i k)
      (g := fun z => (2 * Real.pi * Complex.I)⁻¹ * f z * (w - z)⁻¹ * res Q w n y y'' i k)
      ((ha.mul hr).circleIntegrable h1)
      ((ha.mul continuousOn_const).circleIntegrable h1)]
    simp only [mul_comm _ (res Q w n y y'' i k), circleIntegral.integral_const_mul, e0, mul_zero, sub_zero]
  rw [circleIntegral.integral_const_mul, e1, circleIntegral.integral_const_mul]

end YMFlow.Lib.Misc
