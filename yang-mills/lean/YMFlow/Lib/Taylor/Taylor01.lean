module

public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07

/-!
# YMFlow.Lib.Taylor.Taylor01

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Grad`
- `YMFlow.M1.Proofs.Byparts.Slices`
- `YMFlow.M1.Proofs.Chessboard.PullComp`
- `YMFlow.M1.Proofs.Data.Local`
- `YMFlow.M1.Proofs.F2_2.Slice`
- `YMFlow.M1.Proofs.F2_5.Ambient`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

theorem logExp_zero {c₁ : ℝ} (hc : LogRadius N c₁) (s : ℝ) (A : Lie N) : YMFlow.Lib.Misc.logExp s A 0 = 0 := by
  unfold YMFlow.Lib.Misc.logExp
  rw [add_zero, YMFlow.Lib.SUChart.expSU_mul_neg, YMFlow.Lib.SUChart.logSU_one_of hc]

/-- `Ad_V` as a linear isometry equivalence of `𝔰𝔲(N)`. -/
def adLI (V : SU N) : Lie N ≃ₗᵢ[ℝ] Lie N where
  toFun := adSU V
  invFun := adSU V⁻¹
  map_add' := YMFlow.Lib.SUChart.adSU_add V
  map_smul' := YMFlow.Lib.SUChart.adSU_smul V
  left_inv := YMFlow.Lib.SUChart.adSU_inv_adSU V
  right_inv := YMFlow.Lib.SUChart.adSU_adSU_inv V
  norm_map' := YMFlow.Lib.SUChart.norm_adSU V

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}
variable {R : Type} [CommRing R] [DecidableEq R]

/-- `g · exp(Ad_{g(x)⁻¹} X at e) U = exp(X at e) · gU`. -/
theorem gaugeAct_expMul_Byparts (g : Gauge R N) (U : Field R (SU N)) (e : Link R) (X : Lie N) :
    gaugeAct g (expMul (atLink e (adSU (g e.1)⁻¹ X)) U) = expMul (atLink e X) (gaugeAct g U) := by
  funext e''
  unfold gaugeAct expMul atLink
  by_cases h : e'' = e
  · subst h
    simp only [Pi.single_eq_same]
    rw [YMFlow.Lib.SUChart.expSU_adSU, inv_inv]
    group
  · simp only [Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.expSU_zero', one_mul]

/-- **A gauge invariant function has gradients of the same norm at `gU` and at `U`**. -/
theorem norm_lieGrad_gaugeAct {G : Field R (SU N) → ℝ} (hG : GaugeInv G) (g : Gauge R N)
    (U : Field R (SU N)) (e : Link R) :
    ‖lieGrad G (gaugeAct g U) e‖ = ‖lieGrad G U e‖ := by
  set L := (adLI (g e.1)⁻¹).toContinuousLinearEquiv with hL
  have key : (fun X : Lie N => G (expMul (atLink e X) (gaugeAct g U))) =
      (fun X : Lie N => G (expMul (atLink e X) U)) ∘ L := by
    funext X
    simp only [Function.comp, hL]
    rw [← YMFlow.Lib.Taylor.gaugeAct_expMul_Byparts g U e X, hG]
    rfl
  unfold lieGrad
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, key,
    ContinuousLinearEquiv.comp_right_fderiv]
  have h0 : L 0 = 0 := map_zero L
  rw [h0]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ (adLI (g e.1)⁻¹)

/-- The additive slice `a ↦ G(U[e := exp(sa)])`. -/
def aslice (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (e : Link R) (s : ℝ) (a : Lie N) : ℝ :=
  G (Function.update U e (expSU (s • a)))

/-- The multiplicative slice `Y ↦ G(exp(Y at e) U)`. -/
def mslice (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (e : Link R) (Y : Lie N) : ℝ :=
  G (expMul (atLink e Y) U)

omit [CommRing R] in
theorem lieGrad_eq (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (e : Link R) :
    lieGrad G U e = (InnerProductSpace.toDual ℝ (Lie N)).symm (fderiv ℝ (mslice G U e) 0) := rfl

omit [CommRing R] in
theorem norm_lieGrad_eq (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (e : Link R) :
    ‖lieGrad G U e‖ = ‖fderiv ℝ (mslice G U e) 0‖ := by
  rw [lieGrad_eq, LinearIsometryEquiv.norm_map]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- `YMFlow.Lib.Misc.logExp s A` is differentiable at `0` with derivative at most `C s` (`Calc.ExpBoundsStmt`, `j = 1`). -/
theorem exists_C_logExp (hE : Facts.Calc.ExpBoundsStmt N) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      DifferentiableAt ℝ (YMFlow.Lib.Misc.logExp s A) 0 ∧ ‖fderiv ℝ (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ C * s := by
  obtain ⟨C, hC0, hC⟩ := (hE.2 1 le_rfl).2
  refine ⟨C, hC0, fun s hs0 hs1 A => ?_⟩
  obtain ⟨h1, h2⟩ := hC s hs0 hs1 A
  refine ⟨h1.differentiableAt one_ne_zero, ?_⟩
  have := h2
  rw [norm_iteratedFDeriv_one, pow_one] at this
  exact this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}
open scoped Matrix.Norms.Frobenius

/-- The projection `skewPart` of the matrices onto `𝔰𝔲(N)`, as a real linear map. -/
def skewLM : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Lie N where
  toFun := skewPart
  map_add' X Y := by
    apply Subtype.ext
    show (2⁻¹ : ℂ) • ((X + Y) - star (X + Y)) -
        ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * ((X + Y) - star (X + Y)).trace)) • 1 =
      ((2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) • 1) +
      ((2⁻¹ : ℂ) • (Y - star Y) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (Y - star Y).trace)) • 1)
    ext i j
    simp only [star_add, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.trace_add,
      Matrix.trace_sub, smul_eq_mul]
    ring
  map_smul' r X := by
    apply Subtype.ext
    show (2⁻¹ : ℂ) • ((r • X) - star (r • X)) -
        ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * ((r • X) - star (r • X)).trace)) • 1 =
      r • ((2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) • 1)
    rw [star_smul, star_trivial]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Complex.real_smul]
    ring

/-- The projection `skewPart` as a continuous linear map (finite dimension). -/
def skewCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Lie N := LinearMap.toContinuousLinearMap skewLM

theorem skewCLM_mat (X : Lie N) : skewCLM X.mat = X :=
  Subtype.ext (skewPart_of_mem (X : ↥(lieSub N)).2)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}
open scoped Matrix.Norms.Frobenius
variable {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] in
/-- `exp(Y at e) U₀ = U[e := exp(Y) V]` for `U₀ = U[e := V]`. -/
theorem expMul_update (U : Field R (SU N)) (e : Link R) (V : SU N) (Y : Lie N) :
    expMul (atLink e Y) (Function.update U e V) = Function.update U e (expSU Y * V) := by
  funext e''
  unfold expMul atLink
  by_cases h : e'' = e
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.expSU_zero']

omit [CommRing R] in
/-- `IsCk k G univ` with `k ≥ 1` makes every multiplicative slice `C¹` at `0`. -/
theorem contDiffAt_mslice_of_isCk [Fintype (Link R)] {k : WithTop ℕ∞} (hk : 1 ≤ k)
    {G : Field R (SU N) → ℝ} (hG : IsCk k G Finset.univ) (U : Field R (SU N)) (e : Link R) :
    ContDiffAt ℝ 1 (mslice G U e) 0 := by
  let restrF : Field R (Lie N) → (↥(Finset.univ : Finset (Link R)) → Lie N) := fun A e => A e.1
  have h2 : ContDiffAt ℝ k (chart G Finset.univ U) (restrF (atLink e (0 : Lie N))) := by
    have : restrF (atLink e (0 : Lie N)) = 0 := by funext f; simp [restrF, atLink]
    rw [this]; exact hG U
  have hr : ContDiff ℝ k (fun Y : Lie N => restrF (atLink e Y)) := by
    refine contDiff_pi.2 fun f => ?_
    by_cases hf : f.1 = e
    · have : (fun Y : Lie N => restrF (atLink e Y) f) = fun Y => Y := by
        funext Y; simp [restrF, atLink, hf]
      rw [this]; exact contDiff_id
    · have : (fun Y : Lie N => restrF (atLink e Y) f) = fun _ => 0 := by
        funext Y; simp [restrF, atLink, hf]
      rw [this]; exact contDiff_const
  have h3 := (h2.comp (0 : Lie N) hr.contDiffAt).of_le hk
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
  simp only [Function.comp, chart, mslice]
  congr 2
  funext f
  simp [extendZero, restrF]

omit [CommRing R] in
/-- For one unit field at a link, the mixed derivative is the derivative of the multiplicative slice. -/
theorem mixedDeriv_atLink_eq {G : Field R (SU N) → ℝ} {U : Field R (SU N)} {e : Link R}
    (hm : DifferentiableAt ℝ (mslice G U e) 0) (X : Lie N) :
    mixedDeriv G (fun _ : Fin 1 => atLink e X) U = fderiv ℝ (mslice G U e) 0 X := by
  apply mixedDeriv_one
  have h1 : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have h2 : HasFDerivAt (mslice G U e) (fderiv ℝ (mslice G U e) 0) ((0 : ℝ) • X) := by
    rw [zero_smul]; exact hm.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have heq : (fun t : ℝ => G (expMul (t • atLink e X) U)) = mslice G U e ∘ fun t : ℝ => t • X := by
    funext t
    simp only [Function.comp, mslice]
    congr 2
    funext f
    by_cases hf : f = e
    · subst hf; simp [atLink]
    · simp [atLink, hf]
  rw [heq]
  exact h3

omit [CommRing R] in
/-- A bound of the mixed derivatives in unit directions bounds the derivative of the slice. -/
theorem norm_fderiv_mslice_le {G : Field R (SU N) → ℝ} {U : Field R (SU N)} {e : Link R}
    (hm : DifferentiableAt ℝ (mslice G U e) 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ X : Lie N, ‖X‖ ≤ 1 → |mixedDeriv G (fun _ : Fin 1 => atLink e X) U| ≤ M) :
    ‖fderiv ℝ (mslice G U e) 0‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun X => ?_
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  have hn : 0 < ‖X‖ := norm_pos_iff.2 hX
  have h1 := hM (‖X‖⁻¹ • X) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [mixedDeriv_atLink_eq hm, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm,
    Real.norm_eq_abs] at *
  calc |fderiv ℝ (mslice G U e) 0 X| = ‖X‖ * (‖X‖⁻¹ * |fderiv ℝ (mslice G U e) 0 X|) := by
        field_simp
    _ ≤ ‖X‖ * M := mul_le_mul_of_nonneg_left h1 hn.le
    _ = M * ‖X‖ := mul_comm _ _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal
open YMFlow
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The slice `a ↦ F(A[e := a])`. -/
def sl (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (e : Link R) (a : Lie N) : ℝ :=
  F (Function.update A e a)

omit [CommRing R] in
theorem update_add_atLink (A : Field R (Lie N)) (e : Link R) (a v : Lie N) (t : ℝ) :
    Function.update A e a + t • atLink e v = Function.update A e (a + t • v) := by
  funext f
  by_cases hf : f = e
  · subst hf; simp [atLink]
  · simp [atLink, hf]

omit [CommRing R] in
theorem fin1_eq {α : Type} (x : α) : (![x] : Fin 1 → α) = fun _ => x := by
  funext i; fin_cases i; rfl

omit [CommRing R] in
/-- The derivative in one direction at one link is the derivative of the slice. -/
theorem dirDeriv_eq_fderiv_sl {F : Field R (Lie N) → ℝ} {A : Field R (Lie N)} {e : Link R}
    {a : Lie N} (hd : DifferentiableAt ℝ (sl F A e) a) (v : Lie N) :
    dirDeriv F (Function.update A e a) ![e] ![v] = fderiv ℝ (sl F A e) a v := by
  rw [fin1_eq, fin1_eq]
  apply dirDeriv_one
  have hl : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hd' : HasFDerivAt (sl F A e) (fderiv ℝ (sl F A e) a) (a + (0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt (0 : ℝ) hl
  have heq : (fun t : ℝ => F (Function.update A e a + t • atLink e v)) =
      (sl F A e) ∘ fun t : ℝ => a + t • v := by
    funext t; simp [sl, update_add_atLink]
  rw [heq]
  exact h

omit [CommRing R] in
theorem sum_smul_atLink {n : ℕ} (e : Link R) (t : Fin n → ℝ) (b : Fin n → Lie N) :
    ∑ i, t i • atLink e (b i) = atLink e (∑ i, t i • b i) := by
  funext f
  by_cases hf : f = e
  · subst hf; simp [atLink, Finset.sum_apply]
  · simp [atLink, Finset.sum_apply, hf]

omit [CommRing R] in
/-- A slice is differentiable at `a` if `F` is `C¹` along the finite slices through `A[e := a]`. -/
theorem differentiableAt_sl {F : Field R (Lie N) → ℝ} {A : Field R (Lie N)} {e : Link R} {a : Lie N}
    (h : ∀ (k : ℕ) (Xs : Fin k → Lie N),
      ContDiffAt ℝ 1 (fun t : Fin k → ℝ =>
        F (Function.update A e a + ∑ i, t i • atLink e (Xs i))) 0) :
    DifferentiableAt ℝ (sl F A e) a := by
  let b := Module.finBasis ℝ (Lie N)
  set n := Module.finrank ℝ (Lie N)
  have hg := (h n (fun i => b i)).differentiableAt one_ne_zero
  let c : Lie N →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have hc : DifferentiableAt ℝ (fun a' : Lie N => c (a' - a)) a :=
    (c.differentiableAt.comp a (differentiableAt_id.sub_const a))
  have h0 : c (a - a) = 0 := by simp
  have hg' : DifferentiableAt ℝ (fun t : Fin n → ℝ =>
      F (Function.update A e a + ∑ i, t i • atLink e (b i))) (c (a - a)) := by rw [h0]; exact hg
  have hcomp := hg'.comp a hc
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a' => ?_)
  simp only [Function.comp_apply, sl]
  rw [sum_smul_atLink]
  congr 1
  have : ∑ i, c (a' - a) i • b i = a' - a := by
    simpa [c] using b.sum_equivFun (a' - a)
  rw [this]
  funext f
  by_cases hf : f = e
  · subst hf; simp [atLink]
  · simp [atLink, hf]

omit [CommRing R] in
/-- A slice is `C¹` at `a` if `F` is `C¹` along the finite slices through `A[e := a]`. -/
theorem contDiffAt_sl {F : Field R (Lie N) → ℝ} {A : Field R (Lie N)} {e : Link R} {a : Lie N}
    (h : ∀ (k : ℕ) (Xs : Fin k → Lie N),
      ContDiffAt ℝ 1 (fun t : Fin k → ℝ =>
        F (Function.update A e a + ∑ i, t i • atLink e (Xs i))) 0) :
    ContDiffAt ℝ 1 (sl F A e) a := by
  let b := Module.finBasis ℝ (Lie N)
  set n := Module.finrank ℝ (Lie N)
  have hg := h n (fun i => b i)
  let c : Lie N →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have hc : ContDiffAt ℝ 1 (fun a' : Lie N => c (a' - a)) a :=
    c.contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const)
  have h0 : c (a - a) = 0 := by simp
  have hg' : ContDiffAt ℝ 1 (fun t : Fin n → ℝ =>
      F (Function.update A e a + ∑ i, t i • atLink e (b i))) (c (a - a)) := by rw [h0]; exact hg
  have hcomp := hg'.comp a hc
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a' => ?_)
  simp only [Function.comp_apply, sl]
  rw [sum_smul_atLink]
  congr 1
  have : ∑ i, c (a' - a) i • b i = a' - a := by
    simpa [c] using b.sum_equivFun (a' - a)
  rw [this]
  funext f
  by_cases hf : f = e
  · subst hf; simp [atLink]
  · simp [atLink, hf]

omit [CommRing R] in
theorem contDiffAt_sl_of_smoothSlices {j : ℕ} (hj : 1 ≤ j) {F : Field R (Lie N) → ℝ}
    (hF : SmoothSlices j F) (A : Field R (Lie N)) (e : Link R) (a : Lie N) :
    ContDiffAt ℝ 1 (sl F A e) a :=
  contDiffAt_sl fun k Xs =>
    ((hF k (Function.update A e a) (fun _ => e) Xs).contDiffAt).of_le (by exact_mod_cast hj)

omit [CommRing R] in
/-- Slices of a function with `C^j`, `j ≥ 1`, finite slices are differentiable. -/
theorem differentiableAt_sl_of_smoothSlices {j : ℕ} (hj : 1 ≤ j) {F : Field R (Lie N) → ℝ}
    (hF : SmoothSlices j F) (A : Field R (Lie N)) (e : Link R) (a : Lie N) :
    DifferentiableAt ℝ (sl F A e) a :=
  differentiableAt_sl fun k Xs =>
    ((hF k (Function.update A e a) (fun _ => e) Xs).contDiffAt).of_le (by exact_mod_cast hj)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal
open YMFlow
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]
variable [CoordAbs R]

omit [CommRing R] [DecidableEq R] [CoordAbs R] in
theorem cons_fin0 {α : Type} (x : α) (es : Fin 0 → α) : (Fin.cons x es : Fin 1 → α) = ![x] := by
  funext i; fin_cases i; rfl

omit [CommRing R] [CoordAbs R] in
/-- One derivative in a unit direction is at most the largest one. -/
theorem enorm_dirDeriv_le_sup (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (e : Link R)
    (es : Fin 0 → Link R) {v : Lie N} (hv : ‖v‖ ≤ 1) :
    ‖dirDeriv F A ![e] ![v]‖ₑ ≤ dirDerivSup F A (Fin.cons e es : Fin 1 → Link R) := by
  rw [cons_fin0]
  unfold dirDerivSup
  refine le_iSup₂_of_le (![v] : Fin 1 → Lie N) (fun i => by fin_cases i; simpa using hv) ?_
  rw [enorm_eq_nnnorm]

omit [CommRing R] [DecidableEq R] [CoordAbs R] in
theorem tsum_fin0 {α : Type} (g : (Fin 0 → α) → ℝ≥0∞) : ∑' es : Fin 0 → α, g es = g Fin.elim0 := by
  rw [tsum_eq_single Fin.elim0 (fun b hb => absurd (Subsingleton.elim b _) hb)]

/-- The norm (e.norm) bounds the first derivatives in the ball of the norm. -/
theorem enorm_dirDeriv_le_normD {F : Field R (Lie N) → ℝ} {β D : ℝ} (hD : 0 ≤ D)
    {A : Field R (Lie N)} (hA : ∀ e, ‖A e‖ ≤ Real.log β ^ D) (e : Link R) {v : Lie N}
    (hv : ‖v‖ ≤ 1) : ‖dirDeriv F A ![e] ![v]‖ₑ ≤ normD F β D := by
  unfold normD normDOf
  refine le_iSup₂_of_le 0 (by simp) (le_iSup₂_of_le A hA (le_iSup_of_le e ?_))
  rw [tsum_fin0]
  refine (enorm_dirDeriv_le_sup F A e Fin.elim0 hv).trans ?_
  conv_lhs => rw [← one_mul (dirDerivSup F A _)]
  gcongr
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow ?_ hD)
  have : (0 : ℝ) ≤ tupleDiam (Fin.cons e Fin.elim0 : Fin (0 + 1) → Link R) := Nat.cast_nonneg _
  linarith

omit [CommRing R] [CoordAbs R] in
/-- A term which does not depend on the link `e` has derivative `0` at `e`. -/
theorem dirDeriv_eq_zero_of_notMem {G : Field R (Lie N) → ℝ} {X : Set (Link R)} (hG : DependsOn G X)
    {e : Link R} (he : e ∉ X) (A : Field R (Lie N)) (v : Lie N) : dirDeriv G A ![e] ![v] = 0 := by
  have hc : (fun t : Fin 1 → ℝ => G (A + ∑ i, t i • atLink (![e] i) (![v] i))) = fun _ => G A := by
    funext t
    refine hG _ _ fun f hf => ?_
    have hfe : f ≠ e := fun h => he (h ▸ hf)
    simp [atLink, hfe]
  unfold dirDeriv
  rw [hc, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero 0)]
  rfl

omit [CommRing R] [CoordAbs R] in
/-- Two fields which agree on the links of `X` give the same derivatives of a function of these links. -/
theorem dirDeriv_congr {G : Field R (Lie N) → ℝ} {X : Set (Link R)} (hG : DependsOn G X)
    {A₁ A₂ : Field R (Lie N)} (h : ∀ f ∈ X, A₁ f = A₂ f) (e : Link R) (v : Lie N) :
    dirDeriv G A₁ ![e] ![v] = dirDeriv G A₂ ![e] ![v] := by
  have hc : (fun t : Fin 1 → ℝ => G (A₁ + ∑ i, t i • atLink (![e] i) (![v] i))) =
      fun t => G (A₂ + ∑ i, t i • atLink (![e] i) (![v] i)) := by
    funext t
    exact hG _ _ fun f hf => by simp [h f hf]
  unfold dirDeriv
  rw [hc]

/-- **Termwise comparison**: two fields which agree on `Y` have termwise derivatives at `e` whose sums
differ by at most the two sums (e.everyfield) over the terms reaching a link outside `Y`, if every link
outside `Y` is at distance at least `R'` from `e`. -/
theorem enorm_formalDeriv_sub_le (d : Decomp R N) {A₁ A₂ : Field R (Lie N)} {Y : Set (Link R)}
    (hY : ∀ f ∈ Y, A₁ f = A₂ f) {e : Link R} {R' : ℝ} (hfar : ∀ f, f ∉ Y → R' ≤ (ldist e f : ℝ))
    {v : Lie N} (hv : ‖v‖ ≤ 1) {z₁ z₂ : ℝ} (h₁ : d.FormalDeriv A₁ ![e] ![v] z₁)
    (h₂ : d.FormalDeriv A₂ ![e] ![v] z₂) :
    ‖z₁ - z₂‖ₑ ≤ everyFieldSum d A₁ e R' 0 + everyFieldSum d A₂ e R' 0 := by
  classical
  set T : d.ι → Prop := fun i => e ∈ d.supp i ∧ ∃ f ∈ d.supp i, R' ≤ (ldist e f : ℝ) with hT
  set δ : d.ι → ℝ := fun i => dirDeriv (d.term i) A₁ ![e] ![v] - dirDeriv (d.term i) A₂ ![e] ![v]
  have hδ : HasSum δ (z₁ - z₂) := h₁.sub h₂
  have h0 : ∀ i, ¬ T i → δ i = 0 := by
    intro i hi
    by_cases he : e ∈ d.supp i
    · have hin : ∀ f ∈ (d.supp i : Set (Link R)), A₁ f = A₂ f := by
        intro f hf
        refine hY f ?_
        by_contra hfY
        exact hi ⟨he, f, hf, hfar f hfY⟩
      simp only [δ, dirDeriv_congr (d.dep i) hin e v, sub_self]
    · simp only [δ, dirDeriv_eq_zero_of_notMem (d.dep i) (by simpa using he), sub_self]
  rw [← hδ.tsum_eq]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  have hsupp : Function.support (fun i => ‖δ i‖ₑ) ⊆ {i | T i} := by
    intro i hi
    by_contra h
    exact hi (by simp [h0 i h])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  unfold everyFieldSum
  simp only [tsum_fin0]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  refine (enorm_sub_le).trans (add_le_add ?_ ?_)
  · exact enorm_dirDeriv_le_sup _ _ e Fin.elim0 hv
  · exact enorm_dirDeriv_le_sup _ _ e Fin.elim0 hv

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {R : Type} [CommRing R]

theorem sgn_true {Φ : Sym R} {j : Dir} (h : Φ.flip j = true) : Φ.sgn j = -1 := by
  simp [Sym.sgn, h]

theorem sgn_false {Φ : Sym R} {j : Dir} (h : Φ.flip j = false) : Φ.sgn j = 1 := by
  simp [Sym.sgn, h]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem exists_open_contDiffOn_Data {f : E → F} {x : E} {n : ℕ} (h : ContDiffAt ℝ n f x) :
    ∃ u : Set E, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ n f u := by
  have h1 : ∀ᶠ y in nhds x, ContDiffAt ℝ n f y := h.eventually (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := eventually_nhds_iff.mp h1
  exact ⟨u, huo, hxu, fun y hy => (hu y hy).contDiffWithinAt⟩

/-- `D^i (f ∘ L)(x) = D^i f(Lx) ∘ L^i` for a continuous linear `L`, when `f` is `C^n` at `Lx` only. -/
theorem iteratedFDeriv_comp_clm_right_of_contDiffAt (L : G →L[ℝ] E) {f : E → F} {x : G} {n : ℕ}
    (hf : ContDiffAt ℝ n f (L x)) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv ℝ i (f ∘ L) x =
      (iteratedFDeriv ℝ i f (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨u, hu, hxu, hfu⟩ := YMFlow.Lib.Taylor.exists_open_contDiffOn_Data hf
  have h1 := L.iteratedFDerivWithin_comp_right (n := n) hfu hu.uniqueDiffOn
    ((hu.preimage L.continuous).uniqueDiffOn) (x := x) hxu (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen _ (hu.preimage L.continuous) (Set.mem_preimage.mpr hxu),
    iteratedFDerivWithin_of_isOpen _ hu hxu] at h1
  exact h1

/-- The bound of `norm_iteratedFDeriv_comp_le`, for functions which are smooth near the point only,
without the value `‖g(h x)‖` (the constant is subtracted). -/
theorem norm_iteratedFDeriv_comp_le_of_contDiffAt {g : F → ℝ} {h : E → F} {x : E} {n : ℕ}
    (hn : 1 ≤ n) (hg : ContDiffAt ℝ n g (h x)) (hh : ContDiffAt ℝ n h x) {C D : ℝ}
    (hC : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g (h x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i h x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ h) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨u, hu, hxu, hgu⟩ := YMFlow.Lib.Taylor.exists_open_contDiffOn_Data hg
  obtain ⟨v, hv, hxv, hhv⟩ := YMFlow.Lib.Taylor.exists_open_contDiffOn_Data hh
  set c : ℝ := g (h x) with hc
  set g' : F → ℝ := fun a => g a - c with hg'
  have hg'u : ContDiffOn ℝ n g' u := hgu.sub contDiffOn_const
  have hs : IsOpen (v ∩ h ⁻¹' u) := hhv.continuousOn.isOpen_inter_preimage hv hu
  have hxs : x ∈ v ∩ h ⁻¹' u := ⟨hxv, hxu⟩
  have hmap : Set.MapsTo h (v ∩ h ⁻¹' u) u := fun y hy => hy.2
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := n) (N := n) hg'u
    (hhv.mono Set.inter_subset_left) le_rfl hu.uniqueDiffOn hs.uniqueDiffOn hmap hxs (C := C) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen _ hu hxu]
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · simp [hg', hc]
        exact le_trans (by simp) (hC 1 le_rfl hn)
      · have : iteratedFDeriv ℝ i g' (h x) = iteratedFDeriv ℝ i g (h x) := by
          have e1 : g' = g - fun _ => c := rfl
          rw [e1, iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast hi)) contDiffAt_const,
            iteratedFDeriv_const_of_ne hi1.ne']
          simp
        rw [this]
        exact hC i hi1 hi)
    (fun i hi1 hin => by
      rw [iteratedFDerivWithin_of_isOpen _ hs hxs]
      have := hD i hi1 hin
      exact this)
  rw [iteratedFDerivWithin_of_isOpen _ hs hxs] at key
  have e : iteratedFDeriv ℝ n (g' ∘ h) x = iteratedFDeriv ℝ n (g ∘ h) x := by
    have e0 : (g' ∘ h) = (g ∘ h) - fun _ => c := rfl
    rw [e0, iteratedFDeriv_sub_apply ((hg.comp x hh).of_le le_rfl) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega)]
    simp
  rw [e] at key
  exact key

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory Set Function Complex

theorem update_add_single_self {d : ℕ} (u : Fin d → ℂ) (j : Fin d) (t h : ℂ) :
    update u j t + Pi.single j h = update u j (t + h) := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

theorem mem_strip_update {c : ℝ} {u : Fin 4 → ℂ} {j : Fin 4} (hu : ∀ i, i ≠ j → |(u i).im| < c)
    {t : ℂ} (ht : |t.im| < c) : ∀ i, |(update u j t i).im| < c := by
  intro i
  by_cases hi : i = j
  · subst hi; simpa using ht
  · rw [update_of_ne hi]; exact hu i hi

/-- The one-variable shift: the integral over `[-π, π]` of the slice does not depend on the height. -/
theorem slice_shift {c : ℝ} {f : (Fin 4 → ℂ) → ℂ}
    (hf : Facts.IsSepHolo f {k | ∀ i, |(k i).im| < c})
    (hper : ∀ k, (∀ i, |(k i).im| < c) → ∀ i, f (k + Pi.single i (2 * Real.pi : ℂ)) = f k)
    (u : Fin 4 → ℂ) (j : Fin 4) (hu : ∀ i, i ≠ j → |(u i).im| < c) {a b : ℝ} (ha : |a| < c)
    (hb : |b| < c) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, f (update u j ((x : ℂ) + (a : ℂ) * I)) =
      ∫ x in Set.Icc (-Real.pi) Real.pi, f (update u j ((x : ℂ) + (b : ℂ) * I)) := by
  set F : ℂ → ℂ := fun t => f (update u j t) with hF
  have hFd : ∀ t : ℂ, |t.im| < c → DifferentiableAt ℂ F t := by
    intro t ht
    have := hf.2 (update u j t) (mem_strip_update hu ht) j
    simpa [hF, update_idem] using this
  have hFp : ∀ t : ℂ, |t.im| < c → F (t + (2 * Real.pi : ℂ)) = F t := by
    intro t ht
    have := hper (update u j t) (mem_strip_update hu ht) j
    rwa [update_add_single_self] at this
  have hrect : DifferentiableOn ℂ F
      (Complex.reProdIm (Set.uIcc (-Real.pi : ℝ) Real.pi) (Set.uIcc a b)) := by
    intro t ht
    have him : t.im ∈ Set.uIcc a b := ht.2
    have : |t.im| < c := by
      rw [abs_lt] at ha hb ⊢
      rcases le_total a b with h | h
      · rw [Set.uIcc_of_le h] at him; constructor <;> linarith [him.1, him.2]
      · rw [Set.uIcc_of_ge h] at him; constructor <;> linarith [him.1, him.2]
    exact (hFd t this).differentiableWithinAt
  have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨-Real.pi, a⟩ ⟨Real.pi, b⟩
    (by simpa using hrect)
  simp only at hz
  have hvert : (∫ y : ℝ in a..b, F ((Real.pi : ℂ) + y * I)) =
      ∫ y : ℝ in a..b, F (((-Real.pi : ℝ) : ℂ) + y * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : |y| < c := by
      rw [abs_lt] at ha hb ⊢
      rcases le_total a b with h | h
      · rw [Set.uIcc_of_le h] at hy; constructor <;> linarith [hy.1, hy.2]
      · rw [Set.uIcc_of_ge h] at hy; constructor <;> linarith [hy.1, hy.2]
    have h1 := hFp (((-Real.pi : ℝ) : ℂ) + y * I) (by simpa using hy')
    simp only
    rw [← h1]
    congr 1
    push_cast
    ring
  rw [hvert] at hz
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
  have : (∫ x : ℝ in (-Real.pi)..Real.pi, F ((x : ℂ) + (a : ℂ) * I)) -
      (∫ x : ℝ in (-Real.pi)..Real.pi, F ((x : ℂ) + (b : ℂ) * I)) = 0 := by
    simpa using hz
  exact sub_eq_zero.1 this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem contDiff_expM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (NormedSpace.exp : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

end YMFlow.Lib.Taylor
