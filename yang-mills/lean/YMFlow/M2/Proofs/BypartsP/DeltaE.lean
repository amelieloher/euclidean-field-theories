module

public import YMFlow.M2.Proofs.BypartsP.SDiff
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M2.Statements.Heat
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor01
import YMFlow.Lib.Taylor.Taylor16
import YMFlow.Lib.Torus.Torus08

/-!
# BypartsP, helper: the gradient of `S_m` at two fields which agree near the link

`S = βW̃ + Σ_X E_X`. If `U = V` at the links within distance `R` of `e`, the gradients at `e` differ by at most
`2β Σ_{d(X) ≥ R} |X| ‖a_X‖_{C¹} + 2 Σ_{X ∋ e, diam X ≥ R} ‖D¹E_X‖_∞`, and
`Σ_{d(X) ≥ R} |X|‖a_X‖_{C¹} ≤ K e^{-cR/2} C_1`, `Σ_{X ∋ e, diam X ≥ R}‖D¹E_X‖_∞ ≤ e^{-cR/ℓ²} τ⁻¹ α^{-1-c}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow
open scoped ENNReal

variable {N : ℕ} {L : ℕ+}

/-- The tail of the weights of local terms. -/
theorem exists_tail_bound {c : ℝ} (hc : 0 < c) : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (Cj : ℕ → ℝ) (W : LocalTerms N c Cj)
    (R : ℕ), ∑' X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) *
      (cNorm (W.a X) X 1).toReal ≤ K₁ * (ENNReal.ofReal (Cj 1)).toReal * Real.exp (-(c / 2 * R)) := by
  obtain ⟨K₀, hK₀, hK⟩ := Lib.Graphs.pow_le_mul_exp (half_pos hc) 1
  refine ⟨K₀, hK₀.le, fun Cj W R => ?_⟩
  have hle : ∀ X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) *
      (cNorm (W.a X) X 1).toReal ≤
      K₀ * Real.exp (-(c / 2 * R)) * (Real.exp (c * dOrigin X) * (cNorm (W.a X) X 1).toReal) := by
    intro X
    split_ifs with hR
    · have h1 : (X.card : ℝ) ≤ K₀ * Real.exp (c / 2 * dOrigin X) := by
        refine le_trans ?_ (hK (dOrigin X))
        rw [pow_one]
        exact_mod_cast Lib.Graphs.card_le_dOrigin X
      have h2 : Real.exp (c / 2 * dOrigin X) ≤
          Real.exp (-(c / 2 * R)) * Real.exp (c * dOrigin X) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : (R : ℝ) ≤ dOrigin X := by exact_mod_cast hR
        nlinarith
      calc (X.card : ℝ) * (cNorm (W.a X) X 1).toReal
          ≤ K₀ * (Real.exp (-(c / 2 * R)) * Real.exp (c * dOrigin X)) * (cNorm (W.a X) X 1).toReal :=
            mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hK₀.le))
              ENNReal.toReal_nonneg
        _ = _ := by ring
    · rw [zero_mul]; positivity
  have hs := Lib.OneStep.summable_cNorm_weight W 1
  refine (Summable.tsum_le_tsum hle ?_ (hs.mul_left _)).trans ?_
  · refine Summable.of_nonneg_of_le (fun X => by split_ifs <;> positivity) hle (hs.mul_left _)
  · rw [tsum_mul_left]
    have := Lib.Taylor.tsum_weight_le W 1
    calc K₀ * Real.exp (-(c / 2 * R)) * ∑' X, Real.exp (c * dOrigin X) * (cNorm (W.a X) X 1).toReal
        ≤ K₀ * Real.exp (-(c / 2 * R)) * (ENNReal.ofReal (Cj 1)).toReal :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- The slice of a function of the links of `X` at a link of `X` is its chart along one coordinate. -/
theorem mslice_eq_chart_of_mem {f : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}
    (U : Field (Torus L) (SU N)) {e : Link (Torus L)} (he : e ∈ X) :
    Lib.Taylor.mslice f U e = chart f X U ∘ ContinuousLinearMap.single ℝ (fun _ : X => Lie N) ⟨e, he⟩ := by
  funext Y
  simp only [Lib.Taylor.mslice, chart, Function.comp]
  congr 1
  funext f'
  simp only [expMul, atLink, extendZero]
  by_cases h : f' = e
  · subst h
    simp [dif_pos he]
  · by_cases hf : f' ∈ X
    · have : (⟨f', hf⟩ : X) ≠ ⟨e, he⟩ := fun h' => h (congrArg Subtype.val h')
      simp [dif_pos hf, h, this]
    · simp [dif_neg hf, h]

theorem mslice_const_of_not_mem {f : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}
    (hd : DependsOn f (X : Set (Link (Torus L)))) (U : Field (Torus L) (SU N)) {e : Link (Torus L)}
    (he : e ∉ X) : Lib.Taylor.mslice f U e = fun _ => f U := by
  funext Y
  unfold Lib.Taylor.mslice
  apply hd
  intro f' hf'
  have : f' ≠ e := fun h => he (h ▸ hf')
  simp [expMul, atLink, this, Lib.SUChart.expSU_zero']

theorem mslice_eq_of_agree {f : Field (Torus L) (SU N) → ℝ} {X : Finset (Link (Torus L))}
    (hd : DependsOn f (X : Set (Link (Torus L)))) {U V : Field (Torus L) (SU N)} (e : Link (Torus L))
    (h : ∀ f' ∈ X, U f' = V f') : Lib.Taylor.mslice f U e = Lib.Taylor.mslice f V e := by
  funext Y
  unfold Lib.Taylor.mslice
  apply hd
  intro f' hf'
  simp only [expMul]
  rw [h f' hf']

section Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m)

theorem tau_pos : 0 < (F.adm m hm).τ := by
  have h1 := (F.adm m hm).tau_bounds.1
  have hc := (F.adm m hm).W.c_pos
  have h3 : 0 < F.βs m := by linarith [(F.adm m hm).three_le]
  by_contra hτ
  have : (F.adm m hm).τ * F.βs m ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log (F.βs m)) ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hτ)
      (Real.rpow_nonneg h3.le _)) (Real.exp_pos _).le
  linarith

theorem differentiableAt_mslice_E (X : Finset (Link (Torus (F.side m)))) (U : F.Fine m)
    (e : Link (Torus (F.side m))) : DifferentiableAt ℝ (Lib.Taylor.mslice ((F.adm m hm).E X) U e) 0 :=
  (Lib.Taylor.contDiffAt_mslice_of_isCk (by norm_num) (isCk_E F m hm X) U e).differentiableAt one_ne_zero

/-- One term `E_X` with `e ∈ X`: the gradient is at most `‖D¹E_X‖_∞`. -/
theorem abs_fderiv_mslice_E_le (X : Finset (Link (Torus (F.side m)))) (U : F.Fine m)
    {e : Link (Torus (F.side m))} (he : e ∈ X) (Y : Lie N) :
    |fderiv ℝ (Lib.Taylor.mslice ((F.adm m hm).E X) U e) 0 Y| ≤ (supDeriv ((F.adm m hm).E X) X 1).toReal * ‖Y‖ := by
  have hfin : supDeriv ((F.adm m hm).E X) X 1 ≠ ⊤ := by
    have h1 := (F.adm m hm).E_bound e 1 (by norm_num)
    have h2 : ENNReal.ofReal (Real.exp (K.c * sdiam X / Real.log (F.βs m) ^ 2) * (F.adm m hm).τ ^ 1) *
        supDeriv ((F.adm m hm).E X) X 1 ≤ ENNReal.ofReal (F.βs m ^ (-1 - K.c)) :=
      le_trans (Finset.single_le_sum (f := fun X => ENNReal.ofReal (Real.exp (K.c * sdiam X /
        Real.log (F.βs m) ^ 2) * (F.adm m hm).τ ^ 1) * supDeriv ((F.adm m hm).E X) X 1)
        (fun _ _ => bot_le) (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)) h1
    have hpos : ENNReal.ofReal (Real.exp (K.c * sdiam X / Real.log (F.βs m) ^ 2) *
        (F.adm m hm).τ ^ 1) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (Real.exp_pos _) (pow_pos (tau_pos F m hm) 1)
    intro htop
    rw [htop, ENNReal.mul_top hpos] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)
  have hd : DifferentiableAt ℝ (chart ((F.adm m hm).E X) X U) 0 :=
    ((F.adm m hm).E_smooth X U).differentiableAt (by norm_num)
  rw [mslice_eq_chart_of_mem U he]
  have hd' : DifferentiableAt ℝ (chart ((F.adm m hm).E X) X U)
      ((ContinuousLinearMap.single ℝ (fun _ : X => Lie N) ⟨e, he⟩) 0) := by rw [map_zero]; exact hd
  rw [(hd'.hasFDerivAt.comp (0 : Lie N)
      (ContinuousLinearMap.single ℝ (fun _ : X => Lie N) ⟨e, he⟩).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, map_zero, ← Real.norm_eq_abs]
  set v := ContinuousLinearMap.single ℝ (fun _ : X => Lie N) ⟨e, he⟩ Y with hv
  have h1 : fderiv ℝ (chart ((F.adm m hm).E X) X U) 0 v =
      derivX ((F.adm m hm).E X) X U 1 (fun _ => v) := by
    unfold derivX; rw [iteratedFDeriv_one_apply]
  rw [h1]
  refine ((derivX ((F.adm m hm).E X) X U 1).le_opNorm _).trans
    (mul_le_mul ?_ ?_ (by positivity) ENNReal.toReal_nonneg)
  · have h2 : (‖derivX ((F.adm m hm).E X) X U 1‖₊ : ℝ≥0∞) ≤ supDeriv ((F.adm m hm).E X) X 1 :=
      le_iSup (fun U => (‖derivX ((F.adm m hm).E X) X U 1‖₊ : ℝ≥0∞)) U
    simpa using ENNReal.toReal_mono hfin h2
  · simp [hv, Pi.norm_single]

theorem ldist_le_sdiam {X : Finset (Link (Torus (F.side m)))} {e f : Link (Torus (F.side m))}
    (he : e ∈ X) (hf : f ∈ X) : ldist e f ≤ sdiam X :=
  Finset.le_sup (f := fun ee : Link (Torus (F.side m)) × Link (Torus (F.side m)) => ldist ee.1 ee.2)
    (b := (e, f)) (Finset.mem_product.2 ⟨he, hf⟩)

open Classical in
/-- One term of `E_m`. -/
theorem E_term_diff_le (X : Finset (Link (Torus (F.side m)))) (U V : F.Fine m) (e : Link (Torus (F.side m)))
    (R : ℕ) (hUV : ∀ f, ldist e f < R → U f = V f) (Y : Lie N) :
    |fderiv ℝ (Lib.Taylor.mslice ((F.adm m hm).E X) U e) 0 Y - fderiv ℝ (Lib.Taylor.mslice ((F.adm m hm).E X) V e) 0 Y| ≤
      2 * ((if e ∈ X ∧ R ≤ sdiam X then (1 : ℝ) else 0) * (supDeriv ((F.adm m hm).E X) X 1).toReal) *
        ‖Y‖ := by
  by_cases he : e ∈ X
  · by_cases hR : R ≤ sdiam X
    · rw [if_pos ⟨he, hR⟩, one_mul]
      have h1 := abs_fderiv_mslice_E_le F m hm X U he Y
      have h2 := abs_fderiv_mslice_E_le F m hm X V he Y
      calc _ ≤ |fderiv ℝ (Lib.Taylor.mslice ((F.adm m hm).E X) U e) 0 Y| +
            |fderiv ℝ (Lib.Taylor.mslice ((F.adm m hm).E X) V e) 0 Y| := abs_sub _ _
        _ ≤ _ := by linarith
    · rw [mslice_eq_of_agree ((F.adm m hm).E_dep X) e (fun f hf =>
        hUV f (lt_of_le_of_lt (ldist_le_sdiam F m he hf) (not_le.1 hR)))]
      rw [if_neg (fun h => hR h.2)]
      simp
  · rw [mslice_const_of_not_mem ((F.adm m hm).E_dep X) U he,
      mslice_const_of_not_mem ((F.adm m hm).E_dep X) V he]
    rw [if_neg (fun h => he h.1)]
    simp

/-- **The `E`-part.** -/
theorem Em_diff_le (U V : F.Fine m) (e : Link (Torus (F.side m))) (R : ℕ)
    (hUV : ∀ f, ldist e f < R → U f = V f) (Y : Lie N) :
    |fderiv ℝ (Lib.Taylor.mslice (F.Em m hm) U e) 0 Y - fderiv ℝ (Lib.Taylor.mslice (F.Em m hm) V e) 0 Y| ≤
      2 * (F.βs m ^ (-1 - K.c) /
        (Real.exp (K.c * R / Real.log (F.βs m) ^ 2) * (F.adm m hm).τ)) * ‖Y‖ := by
  classical
  have hrep : ∀ U' : F.Fine m, fderiv ℝ (Lib.Taylor.mslice (F.Em m hm) U' e) 0 Y =
      ∑ X, fderiv ℝ (Lib.Taylor.mslice ((F.adm m hm).E X) U' e) 0 Y := by
    intro U'
    have : Lib.Taylor.mslice (F.Em m hm) U' e = fun Y => ∑ X, Lib.Taylor.mslice ((F.adm m hm).E X) U' e Y := rfl
    rw [this, fderiv_fun_sum fun X _ => differentiableAt_mslice_E F m hm X U' e]
    simp
  rw [hrep U, hrep V, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun X _ =>
    E_term_diff_le F m hm X U V e R hUV Y).trans ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (norm_nonneg _)
  -- the weighted sum
  set τ := (F.adm m hm).τ
  set ℓ2 := Real.log (F.βs m) ^ 2
  have hτ := tau_pos F m hm
  have hc := (F.adm m hm).W.c_pos
  have hw : 0 < Real.exp (K.c * R / ℓ2) * τ := mul_pos (Real.exp_pos _) hτ
  rw [le_div_iff₀ hw]
  have hB := (F.adm m hm).E_bound e 1 (by norm_num)
  have hfin : ∀ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus (F.side m))) => e ∈ X),
      ENNReal.ofReal (Real.exp (K.c * sdiam X / ℓ2) * τ ^ 1) * supDeriv ((F.adm m hm).E X) X 1 ≠ ⊤ :=
    fun X hX => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun X => ENNReal.ofReal (Real.exp (K.c * sdiam X / ℓ2) * τ ^ 1) *
        supDeriv ((F.adm m hm).E X) X 1) (fun _ _ => bot_le) hX).trans hB)
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  rw [ENNReal.toReal_sum hfin, ENNReal.toReal_ofReal (Real.rpow_nonneg (by
    linarith [(F.adm m hm).three_le]) _)] at hR
  refine le_trans ?_ hR
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hX : e ∈ X ∧ R ≤ sdiam X
  · rw [if_pos hX, if_pos hX.1, one_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      pow_one, mul_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hτ.le)
      ENNReal.toReal_nonneg
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hX.2) hc.le
  · rw [if_neg hX, zero_mul, zero_mul]
    split_ifs <;> positivity

/-- **The gradients of `S_m` at two fields which agree near the link.** -/
theorem S_diff_le (U V : F.Fine m) (e : Link (Torus (F.side m))) (R : ℕ)
    (hUV : ∀ f, ldist e f < R → U f = V f) (Y : Lie N) :
    |fderiv ℝ (Lib.Taylor.mslice (F.S m hm) U e) 0 Y - fderiv ℝ (Lib.Taylor.mslice (F.S m hm) V e) 0 Y| ≤
      (F.βs m * (2 * ∑' X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) *
          (cNorm ((F.adm m hm).W.a X) X 1).toReal) +
        2 * (F.βs m ^ (-1 - K.c) / (Real.exp (K.c * R / Real.log (F.βs m) ^ 2) * (F.adm m hm).τ))) *
        ‖Y‖ := by
  have hβ : 0 ≤ F.βs m := by linarith [(F.adm m hm).three_le]
  have hrep : ∀ U' : F.Fine m, fderiv ℝ (Lib.Taylor.mslice (F.S m hm) U' e) 0 Y =
      F.βs m * fderiv ℝ (Lib.Taylor.mslice (torusSum (L := F.side m) (F.adm m hm).W.a) U' e) 0 Y +
        fderiv ℝ (Lib.Taylor.mslice (F.Em m hm) U' e) 0 Y := by
    intro U'
    have hT : DifferentiableAt ℝ (Lib.Taylor.mslice (torusSum (L := F.side m) (F.adm m hm).W.a) U' e) 0 :=
      (Lib.Taylor.contDiffAt_mslice_of_isCk (by exact_mod_cast le_top) (Lib.Torus.isCk_torusSum (F.adm m hm).W) U'
        e).differentiableAt one_ne_zero
    have hE : DifferentiableAt ℝ (Lib.Taylor.mslice (F.Em m hm) U' e) 0 :=
      (Lib.Taylor.contDiffAt_mslice_of_isCk (by norm_num) (isCk_Em F m hm) U' e).differentiableAt one_ne_zero
    have e1 : Lib.Taylor.mslice (F.S m hm) U' e = fun Y => F.βs m *
        (Lib.Taylor.mslice (torusSum (L := F.side m) (F.adm m hm).W.a) U' e Y -
          (F.adm m hm).W.onTorus (1 : F.Fine m)) + Lib.Taylor.mslice (F.Em m hm) U' e Y := rfl
    rw [e1, fderiv_fun_add ((hT.sub_const _).const_mul _) hE, fderiv_const_mul (hT.sub_const _),
      fderiv_sub_const]
    rfl
  rw [hrep U, hrep V]
  have h1 := torusSum_diff_le (F.adm m hm).W U V e R hUV Y
  have h2 := Em_diff_le F m hm U V e R hUV Y
  calc _ = |F.βs m * (fderiv ℝ (Lib.Taylor.mslice (torusSum (L := F.side m) (F.adm m hm).W.a) U e) 0 Y -
          fderiv ℝ (Lib.Taylor.mslice (torusSum (L := F.side m) (F.adm m hm).W.a) V e) 0 Y) +
        (fderiv ℝ (Lib.Taylor.mslice (F.Em m hm) U e) 0 Y - fderiv ℝ (Lib.Taylor.mslice (F.Em m hm) V e) 0 Y)| := by ring_nf
    _ ≤ F.βs m * |fderiv ℝ (Lib.Taylor.mslice (torusSum (L := F.side m) (F.adm m hm).W.a) U e) 0 Y -
          fderiv ℝ (Lib.Taylor.mslice (torusSum (L := F.side m) (F.adm m hm).W.a) V e) 0 Y| +
        |fderiv ℝ (Lib.Taylor.mslice (F.Em m hm) U e) 0 Y - fderiv ℝ (Lib.Taylor.mslice (F.Em m hm) V e) 0 Y| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hβ]
    _ ≤ _ := by
          rw [add_mul]
          refine add_le_add ?_ (h2.trans (le_of_eq (by ring)))
          calc _ ≤ F.βs m * (2 * (∑' X : Finset (Link ℤ), (if R ≤ dOrigin X then (X.card : ℝ) else 0) *
                (cNorm ((F.adm m hm).W.a X) X 1).toReal) * ‖Y‖) := mul_le_mul_of_nonneg_left h1 hβ
            _ = _ := by ring

end Flow

end YMFlow.M2.Proofs.BypartsP
