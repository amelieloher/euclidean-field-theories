module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02

/-!
# YMFlow.Lib.Series.Series07

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Pullback.Sums`
- `YMFlow.M1.Proofs.Normal.Conv`
- `YMFlow.M1.Proofs.F2_1`
- `YMFlow.M1.Proofs.Legendre.Fields`
- `YMFlow.M1.Proofs.Legendre.L2Var`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open scoped ENNReal
open YMFlow

/-- `(1+2k)^D e^{-ck} ≤ A e^{-(c/2)k}`. -/
theorem polyexp {c D k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    (1 + 2 * k) ^ D * Real.exp (-(c * k)) ≤ polyA c D * Real.exp (-((c / 2) * k)) := by
  have h1 : (1 + 2 * k) ^ D ≤ (1 + 2 * k) ^ (⌈D⌉₊ + 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    push_cast
    linarith [Nat.le_ceil D]
  have h2 := YMFlow.Lib.Taylor.pow_le_exp (l := ⌈D⌉₊ + 1) (by omega) (ν := c / 4) (by positivity)
    (ρ := 2 * k) (by positivity)
  calc (1 + 2 * k) ^ D * Real.exp (-(c * k))
      ≤ polyA c D * Real.exp (c / 4 * (2 * k)) * Real.exp (-(c * k)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = polyA c D * Real.exp (-((c / 2) * k)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem term_le {J : Kern} {b : ℕ} {c CJ D : ℝ} (hc : 0 < c) (hCJ : 0 ≤ CJ)
    (hJ : ∀ f e : Link ℤ, |J f e| ≤ CJ * Real.exp (-(c * (pdist f.1 (coarseZ b e.1) : ℝ))))
    (f e : Link ℤ) :
    ENNReal.ofReal (|J f e| * (1 + 2 * (pdist f.1 (coarseZ b e.1) : ℝ)) ^ D) ≤
      ENNReal.ofReal (CJ * polyA c D) *
        ENNReal.ofReal (Real.exp (-((c / 2) * (pdist f.1 (coarseZ b e.1) : ℝ)))) := by
  rw [← ENNReal.ofReal_mul (by have := polyA_pos c D; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set d : ℝ := (pdist f.1 (coarseZ b e.1) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hp : 0 ≤ (1 + 2 * d) ^ D := Real.rpow_nonneg (by linarith) _
  calc |J f e| * (1 + 2 * d) ^ D ≤ CJ * Real.exp (-(c * d)) * (1 + 2 * d) ^ D :=
        mul_le_mul_of_nonneg_right (hJ f e) hp
    _ = CJ * ((1 + 2 * d) ^ D * Real.exp (-(c * d))) := by ring
    _ ≤ CJ * (polyA c D * Real.exp (-((c / 2) * d))) :=
        mul_le_mul_of_nonneg_left (polyexp hc hd) hCJ
    _ = _ := by ring

/-- `Σ_e |J(f,e)|(1+2|f-be|)^D ≤ B` for every fine link `f`. -/
theorem row_le {J : Kern} {b : ℕ} (hb : 1 ≤ b) {c CJ D : ℝ} (hc : 0 < c) (hCJ : 0 ≤ CJ)
    (hJ : ∀ f e : Link ℤ, |J f e| ≤ CJ * Real.exp (-(c * (pdist f.1 (coarseZ b e.1) : ℝ))))
    (f : Link ℤ) :
    ∑' e : Link ℤ, ENNReal.ofReal (|J f e| * (1 + 2 * (pdist f.1 (coarseZ b e.1) : ℝ)) ^ D) ≤
      bigB c CJ D := by
  refine (ENNReal.tsum_le_tsum fun e => term_le hc hCJ hJ f e).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (YMFlow.Lib.Series.tsum_coarse_le_Scaling hb _ f.1) _

/-- `Σ_f |J(f,e)|(1+2|f-be|)^D ≤ B` for every coarse link `e`. -/
theorem col_le {J : Kern} {b : ℕ} {c CJ D : ℝ} (hc : 0 < c) (hCJ : 0 ≤ CJ)
    (hJ : ∀ f e : Link ℤ, |J f e| ≤ CJ * Real.exp (-(c * (pdist f.1 (coarseZ b e.1) : ℝ))))
    (e : Link ℤ) :
    ∑' f : Link ℤ, ENNReal.ofReal (|J f e| * (1 + 2 * (pdist f.1 (coarseZ b e.1) : ℝ)) ^ D) ≤
      bigB c CJ D := by
  refine (ENNReal.tsum_le_tsum fun f => term_le hc hCJ hJ f e).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (tsum_fine_le _ _) _

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A term of the second derivative is at most `‖a_X‖_{C^2} ‖X'‖ ‖Y'‖`. -/
theorem norm_hessTerm_le (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N)
    (t : HessIdx e e') :
    ‖W.hessTerm e e' X' Y' t‖ ≤ (cNorm (W.a t.1.2) t.1.2 2).toReal * (‖X'‖ * ‖Y'‖) := by
  have h1 := (derivX (W.a t.1.2) t.1.2 1 2).le_opNorm
    ![Pi.single ⟨(e.1 - t.1.1, e.2), t.2.1⟩ X', Pi.single ⟨(e'.1 - t.1.1, e'.2), t.2.2⟩ Y']
  rw [Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single] at h1
  calc ‖W.hessTerm e e' X' Y' t‖ ≤ ‖derivX (W.a t.1.2) t.1.2 1 2‖ * (‖X'‖ * ‖Y'‖) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right (YMFlow.Lib.Taylor.norm_derivX_le W _ _ le_rfl) (by positivity)

/-- The sum defining `W.hessian e e' X' Y'` converges absolutely. -/
theorem summable_hessian (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N) :
    Summable fun t : HessIdx e e' => ‖W.hessTerm e e' X' Y' t‖ := by
  let ι : HessIdx e e' → (Σ X : Finset (Link ℤ), ↥X) := fun t => ⟨t.1.2, ⟨(e.1 - t.1.1, e.2), t.2.1⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X) → ℝ := fun σ => (cNorm (W.a σ.1) σ.1 2).toReal * (‖X'‖ * ‖Y'‖)
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' y : ↥X, G ⟨X, y⟩ =
        (X.card : ℝ) ^ 1 * (cNorm (W.a X) X 2).toReal * (‖X'‖ * ‖Y'‖) := fun X => by
      rw [tsum_fintype]
      simp [G, Finset.sum_const]
      ring
    simp only [h]
    exact (YMFlow.Lib.Graphs.summable_card_pow_mul W 1 2).mul_right _
  exact Summable.of_nonneg_of_le (f := G ∘ ι) (g := fun t => ‖W.hessTerm e e' X' Y' t‖)
    (fun _ => norm_nonneg _) (fun t => norm_hessTerm_le W e e' X' Y' t)
    (Summable.comp_injective (f := G) (i := ι) hG hι)

/-- `∑_z ∑_{(x,X)} |term|` over a row converges. -/
theorem summable_norm_hessian_row (W : LocalTerms N c Cj) (i i' : Dir)
    (X' Y' : Lie N) :
    Summable fun z : Pt ℤ =>
      ∑' t : HessIdx ((0 : Pt ℤ), i) (z, i'), ‖W.hessTerm (0, i) (z, i') X' Y' t‖ := by
  let F : (Σ z : Pt ℤ, HessIdx ((0 : Pt ℤ), i) (z, i')) → ℝ :=
    fun σ => ‖W.hessTerm (0, i) (σ.1, i') X' Y' σ.2‖
  let ι : (Σ z : Pt ℤ, HessIdx ((0 : Pt ℤ), i) (z, i')) → (Σ X : Finset (Link ℤ), ↥X × ↥X) :=
    fun σ => ⟨σ.2.1.2, (⟨((0 : Pt ℤ) - σ.2.1.1, i), σ.2.2.1⟩, ⟨(σ.1 - σ.2.1.1, i'), σ.2.2.2⟩)⟩
  have hι : Function.Injective ι := by
    rintro ⟨z₁, ⟨⟨x₁, X₁⟩, h₁⟩⟩ ⟨z₂, ⟨⟨x₂, X₂⟩, h₂⟩⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg
      (fun σ : (Σ X : Finset (Link ℤ), ↥X × ↥X) => ((σ.2.1 : Link ℤ), (σ.2.2 : Link ℤ))) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    obtain ⟨rfl, h''⟩ := h'
    simp only [sub_left_inj] at h''
    subst h''
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X × ↥X) → ℝ :=
    fun σ => (cNorm (W.a σ.1) σ.1 2).toReal * (‖X'‖ * ‖Y'‖)
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' y : ↥X × ↥X, G ⟨X, y⟩ =
        (X.card : ℝ) ^ 2 * (cNorm (W.a X) X 2).toReal * (‖X'‖ * ‖Y'‖) := fun X => by
      rw [tsum_fintype]
      simp [G, Finset.sum_const, Finset.card_univ]
      ring
    simp only [h]
    exact (YMFlow.Lib.Graphs.summable_card_pow_mul W 2 2).mul_right _
  have hF : Summable F := Summable.of_nonneg_of_le (f := G ∘ ι) (g := F) (fun _ => norm_nonneg _)
    (fun σ => norm_hessTerm_le W _ _ X' Y' σ.2) (Summable.comp_injective (f := G) (i := ι) hG hι)
  exact ((summable_sigma_of_nonneg fun _ => norm_nonneg _).1 hF).2

/-- Every entry of `W.symbol k` is an absolutely convergent sum over `z`. -/
theorem summable_symbol_row (W : LocalTerms N c Cj) (k : Dir → ℝ) (i i' : Dir) :
    Summable fun z : Pt ℤ =>
      ‖(W.kernel (0, i) (z, i') : ℂ) * Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))‖ := by
  have hexp : ∀ z : Pt ℤ, ‖Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))‖ = 1 := by
    intro z
    rw [Complex.norm_exp]
    simp
  have hh : ∀ X' Y' : Lie N, Summable fun z : Pt ℤ => |W.hessian (0, i) (z, i') X' Y'| :=
    fun X' Y' => Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun z => by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm (summable_hessian W _ _ X' Y'))
      (summable_norm_hessian_row W i i' X' Y')
  have hrow : Summable fun z : Pt ℤ => |W.kernel (0, i) (z, i')| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      ((summable_sum (s := Finset.univ) fun a _ => hh (stdOrthonormalBasis ℝ (Lie N) a)
        (stdOrthonormalBasis ℝ (Lie N) a)).mul_left |(Module.finrank ℝ (Lie N) : ℝ)⁻¹|)
    rw [LocalTerms.kernel, scalarPart, abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
  refine hrow.congr fun z => ?_
  rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open MeasureTheory Complex
attribute [local instance] YMFlow.Lib.Misc.instIsProbabilityMeasureForallDirRealFourierMeasure

theorem l1_block (A : Field ℤ ℝ) (hA : Summable fun e => |A e|) (Y : Kern) (hY : Y.TransInv)
    (hrow : ∀ e, Summable fun f => |Y e f|) (k : Dir → ℝ) (i j : Dir) :
    Summable (fun x : Pt ℤ => (∑' x', (Y (x, i) (x', j) : ℂ) * A (x', j)) * star (ewave k x)) ∧
    ∑' x : Pt ℤ, (∑' x', (Y (x, i) (x', j) : ℂ) * A (x', j)) * star (ewave k x) =
      Y.symbolK k i j * ∑' x', (A (x', j) : ℂ) * star (ewave k x') := by
  set α : Pt ℤ → ℂ := fun z => (Y (0, i) (z, j) : ℂ) * ewave k z with hα
  set β : Pt ℤ → ℂ := fun x' => (A (x', j) : ℂ) * star (ewave k x') with hβ
  have hαs : Summable fun z => ‖α z‖ := by
    simpa [hα, YMFlow.Lib.Misc.norm_wave] using summable_dir (A := Y (0, i)) (hrow (0, i)) j
  have hβs : Summable fun x' => ‖β x'‖ := by simpa [hβ, YMFlow.Lib.Misc.norm_wave] using summable_dir hA j
  have hG : Summable fun q : Pt ℤ × Pt ℤ => α (YMFlow.Lib.Torus.shiftEquiv_F2_1 q).1 * β (YMFlow.Lib.Torus.shiftEquiv_F2_1 q).2 :=
    (YMFlow.Lib.Torus.shiftEquiv_F2_1.summable_iff (f := fun p : Pt ℤ × Pt ℤ => α p.1 * β p.2)).2
      (summable_mul_of_summable_norm hαs hβs)
  have hslice : ∀ x, (∑' x', (Y (x, i) (x', j) : ℂ) * A (x', j)) * star (ewave k x) =
      ∑' z, α (YMFlow.Lib.Torus.shiftEquiv_F2_1 (x, z)).1 * β (YMFlow.Lib.Torus.shiftEquiv_F2_1 (x, z)).2 := by
    intro x
    rw [← (Equiv.addLeft x).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    have h1 : Y (x, i) (x + z, j) = Y (0, i) (z, j) := by simpa [add_comm] using hY x (0, i) (z, j)
    have h2 : ewave k z * star (ewave k (x + z)) = star (ewave k x) := by
      rw [YMFlow.Lib.SUChart.star_ewave, YMFlow.Lib.SUChart.star_ewave, ← ewave_add]; congr 1; abel
    simp only [Equiv.coe_addLeft, YMFlow.Lib.Torus.shiftEquiv_F2_1, Equiv.coe_fn_mk, hα, hβ, h1]
    linear_combination (-((Y (0, i) (z, j) : ℂ) * (A (x + z, j) : ℂ))) * h2
  simp_rw [hslice]
  refine ⟨hG.prod, ?_⟩
  rw [← hG.tsum_prod' (fun b => hG.prod_factor b)]
  refine (YMFlow.Lib.Torus.shiftEquiv_F2_1.tsum_eq (fun p : Pt ℤ × Pt ℤ => α p.1 * β p.2)).trans ?_
  rw [← tsum_mul_tsum_of_summable_norm hαs hβs]
  simp only [Kern.symbolK, Matrix.of_apply, exp_I_sum_eq_ewave, hα]

theorem l1_conv (A : Field ℤ ℝ) (hA : Summable fun e => |A e|) (Y : Kern) (hY : Y.TransInv)
    (hrow : ∀ e, Summable fun f => |Y e f|) (k : Dir → ℝ) :
    fourierField (Y.act A) k = Matrix.mulVec (Y.symbolK k) (fourierField A k) := by
  funext i
  have hS : ∀ e f, ‖(Y e f : ℂ) * A f‖ ≤ |Y e f| * ∑' e, |A e| := fun e f => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hA.le_tsum f (fun _ _ => abs_nonneg _)) (abs_nonneg _)
  have hact : ∀ x, ((Y.act A (x, i) : ℝ) : ℂ) = ∑ j, ∑' x', (Y (x, i) (x', j) : ℂ) * A (x', j) := by
    intro x
    have hs : Summable fun f : Link ℤ => (Y (x, i) f : ℂ) * A f :=
      Summable.of_norm_bounded ((hrow (x, i)).mul_right _) (hS _)
    rw [← tsum_link _ hs]
    simp only [Kern.act, smul_eq_mul, Complex.ofReal_tsum, Complex.ofReal_mul]
  have hb := fun j => l1_block A hA Y hY hrow k i j
  simp only [fourierField, hact, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun j _ => (hb j).1]
  rw [Finset.sum_congr rfl fun j _ => (hb j).2]
  rfl

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Matrix
open scoped ComplexConjugate
open YMFlow

theorem testField_summable_link {f : Field ℤ ℝ} (hf : IsTestField f) :
    Summable fun e : Link ℤ => |f e| :=
  YMFlow.Lib.Torus.summable_link_of_fiber _ (fun _ => abs_nonneg _) (fun i => testField_summable hf i)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
open YMFlow
variable {FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2}

theorem memℓ2_testField {f : Field ℤ ℝ} (hf : IsTestField f) : Memℓ2 f :=
  memℓ2_of_summable (testField_summable_link hf)

end YMFlow.Lib.Series
