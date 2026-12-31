module

public import YMFlow.M3.Proofs.Scaling.Cont
public import YMFlow.Paper.Defs.AppBFun
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import YMFlow.Lib.Gaussian.Gaussian04
import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.SUChart.SUChart05

/-!
# x.scaling, helper: the bounds of the class `O_a`

`y ↦ b^{-2j}F(by)` for `F` with the bounds of l.kernels (i) (`IsFundSolBound`): `∂^q` gains `b^q`, `|by|^e = b^e|y|^e`
and `log(2 + b|y|) ≤ (1 + log b / log 2)(log R + log(2+|y|))`, which is at most its power `C ≥ 1` (it is `≥ log 3 ≥ 1`).
`isClassO_assemble` puts the commutation, the long range values and the short range bound together.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

variable {N : ℕ}

theorem one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact Real.exp_one_lt_three.le

theorem base_ge_one {R : ℝ} (hR : 2 ≤ R) {y : Dir → ℝ} (hy : 1 ≤ enorm4 y) :
    1 ≤ Real.log R + Real.log (2 + enorm4 y) := by
  have h1 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have h2 : Real.log 3 ≤ Real.log (2 + enorm4 y) := Real.log_le_log (by norm_num) (by linarith)
  linarith [one_le_log_three]

theorem log_scale_le {c : ℝ} (hc : 1 ≤ c) {R : ℝ} (hR : 2 ≤ R) {r : ℝ} (hr : 0 ≤ r) :
    Real.log (2 + c * r) ≤ (1 + Real.log c / Real.log 2) * (Real.log R + Real.log (2 + r)) := by
  have hl2 := Lib.SUChart.log_two_pos'
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hlR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hl3 : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 + c * r) ≤ Real.log c + Real.log (2 + r) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have h2 : Real.log c ≤ Real.log c / Real.log 2 * Real.log R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlR hlc
  have h3 : 0 ≤ Real.log c / Real.log 2 * (Real.log R + Real.log (2 + r)) :=
    mul_nonneg (div_nonneg hlc hl2.le) (by linarith)
  nlinarith

theorem long_bound_single {a : ℤ} {j : ℕ} {F : (Dir → ℝ) → ℝ} (hF : IsFundSolBound a j F) {b : ℕ} (hb : 1 ≤ b)
    (q : ℕ) : ∃ K : ℝ, ∀ y : Dir → ℝ, 1 ≤ enorm4 y → ∀ R : ℝ, 2 ≤ R → ∀ C : ℝ, 1 ≤ C →
      ‖iteratedFDeriv ℝ q (fun y => Lib.Gaussian.cb b ^ j * F ((b : ℝ) • y)) y‖ ≤
        K * enorm4 y ^ ((a : ℝ) + 2 * j - q) * (Real.log R + Real.log (2 + enorm4 y)) ^ C := by
  obtain ⟨hFs, hFb⟩ := hF
  obtain ⟨C0, hC0⟩ := hFb q
  set c : ℝ := ((b : ℕ) : ℝ) with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; exact_mod_cast hb
  have hc0 : 0 < c := by linarith
  set e : ℝ := (a : ℝ) + 2 * j - q
  set L : (Dir → ℝ) →L[ℝ] (Dir → ℝ) := c • ContinuousLinearMap.id ℝ (Dir → ℝ)
  have hL : ‖L‖ ≤ c := ContinuousLinearMap.opNorm_le_bound _ hc0.le fun x => by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, le_refl]
  set K1 := 1 + Real.log c / Real.log 2
  have hK1 : 0 ≤ K1 := by have := Lib.SUChart.log_two_pos'; have := Real.log_nonneg hc1; positivity
  refine ⟨Lib.Gaussian.cb b ^ j * c ^ q * |C0| * c ^ e * K1, fun y hy R hR C hC => ?_⟩
  have hcb : 0 < Lib.Gaussian.cb b := Lib.Gaussian.cb_pos hb
  have hcomp : iteratedFDeriv ℝ q (fun y => Lib.Gaussian.cb b ^ j * F (c • y)) y =
      Lib.Gaussian.cb b ^ j • (iteratedFDeriv ℝ q F (L y)).compContinuousLinearMap (fun _ => L) := by
    have h1 : (fun y => Lib.Gaussian.cb b ^ j * F (c • y)) = fun y => Lib.Gaussian.cb b ^ j • (F ∘ L) y := by
      funext y
      rfl
    rw [h1, iteratedFDeriv_const_smul_apply' (((hFs.comp L.contDiff).of_le
      (by exact_mod_cast le_top)).contDiffAt), L.iteratedFDeriv_comp_right hFs y (by exact_mod_cast le_top)]
  have hLy : L y = c • y := rfl
  have hny : enorm4 (c • y) = c * enorm4 y := by
    rw [hcdef]
    exact Lib.Misc.enorm4_smul (by positivity) y
  have hy0 : 0 ≤ enorm4 y := Lib.Misc.enorm4_nonneg y
  have hcy : 1 ≤ enorm4 (c • y) := by rw [hny]; nlinarith
  have hD := hC0 (c • y) hcy
  rw [hny] at hD
  have hbase := base_ge_one hR hy
  have hlog : Real.log (2 + c * enorm4 y) ≤ K1 * (Real.log R + Real.log (2 + enorm4 y)) ^ C :=
    (log_scale_le hc1 hR hy0).trans (mul_le_mul_of_nonneg_left (Lib.Misc.le_rpow_self hbase hC) hK1)
  have hpow : (c * enorm4 y) ^ e = c ^ e * enorm4 y ^ e := Real.mul_rpow hc0.le hy0
  have hlog0 : 0 ≤ Real.log (2 + c * enorm4 y) := Real.log_nonneg (by nlinarith)
  rw [hcomp, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hcb j)]
  have hnc := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ q F (L y)) fun _ => L
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnc
  rw [hLy] at hnc
  have hLq : ‖L‖ ^ q ≤ c ^ q := pow_le_pow_left₀ (norm_nonneg _) hL q
  have hD' : ‖iteratedFDeriv ℝ q F (c • y)‖ ≤ |C0| * (c ^ e * enorm4 y ^ e) * Real.log (2 + c * enorm4 y) := by
    rw [← hpow]
    refine hD.trans ?_
    have : 0 ≤ (c * enorm4 y) ^ e * Real.log (2 + c * enorm4 y) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C0) this
  have hey : 0 ≤ enorm4 y ^ e := by positivity
  calc Lib.Gaussian.cb b ^ j * ‖(iteratedFDeriv ℝ q F (c • y)).compContinuousLinearMap fun _ => L‖
      ≤ Lib.Gaussian.cb b ^ j * (‖iteratedFDeriv ℝ q F (c • y)‖ * c ^ q) := by
        refine mul_le_mul_of_nonneg_left (hnc.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hLq (norm_nonneg _)
    _ ≤ Lib.Gaussian.cb b ^ j * ((|C0| * (c ^ e * enorm4 y ^ e) * Real.log (2 + c * enorm4 y)) * c ^ q) := by
        gcongr
    _ ≤ Lib.Gaussian.cb b ^ j * ((|C0| * (c ^ e * enorm4 y ^ e) *
                       (K1 * (Real.log R + Real.log (2 + enorm4 y)) ^ C)) * c ^ q) := by
        gcongr
    _ = Lib.Gaussian.cb b ^ j * c ^ q * |C0| * c ^ e * K1 * enorm4 y ^ e *
                       (Real.log R + Real.log (2 + enorm4 y)) ^ C := by ring

theorem long_bound_family {a a' : ℤ} (ha : (a' : ℝ) = (a : ℝ) - 4) {D : Type} [Fintype D] {b : ℕ} (hb : 1 ≤ b)
    (FG : Fin 3 → D → D → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hFG : ∀ (j : Fin 3) d d' α β, IsFundSolBound a' j (FG j d d' α β)) (q : ℕ) :
    ∃ K : ℝ, ∀ (j : Fin 3) (d d' : D) (α β : LieIdx N) (y : Dir → ℝ), 1 ≤ enorm4 y → ∀ R : ℝ, 2 ≤ R →
      ∀ C : ℝ, 1 ≤ C → ‖iteratedFDeriv ℝ q (fun y => Lib.Gaussian.cb b ^ (j : ℕ) * FG j d d' α β ((b : ℝ) • y)) y‖ ≤
        K * enorm4 y ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) * (Real.log R + Real.log (2 + enorm4 y)) ^ C := by
  obtain ⟨K, hK⟩ := Lib.Misc.uniform_of_fintype (ι := Fin 3 × D × D × LieIdx N × LieIdx N)
    (P := fun i K => ∀ (y : Dir → ℝ), 1 ≤ enorm4 y → ∀ R : ℝ, 2 ≤ R → ∀ C : ℝ, 1 ≤ C →
      ‖iteratedFDeriv ℝ q (fun y => Lib.Gaussian.cb b ^ (i.1 : ℕ) * FG i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 ((b : ℝ) • y)) y‖ ≤
        K * enorm4 y ^ ((a' : ℝ) + 2 * (i.1 : ℕ) - q) * (Real.log R + Real.log (2 + enorm4 y)) ^ C)
    (fun i K K' hKK' h y hy R hR C hC => by
      refine (h y hy R hR C hC).trans ?_
      have h0 : 0 ≤ (Real.log R + Real.log (2 + enorm4 y)) ^ C := by
        have := base_ge_one hR hy
        positivity
      have h1 : 0 ≤ enorm4 y ^ ((a' : ℝ) + 2 * (i.1 : ℕ) - q) := by
        have := Lib.Misc.enorm4_nonneg y
        positivity
      gcongr)
    (fun i => long_bound_single (hFG i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) hb q)
  refine ⟨K, fun j d d' α β y hy R hR C hC => ?_⟩
  have := hK (j, d, d', α, β) y hy R hR C hC
  rw [ha] at this
  exact this

theorem contDiff_scaled {F : (Dir → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (r c : ℝ) :
    ContDiff ℝ ∞ (fun y => r * F (c • y)) :=
  contDiff_const.mul (hF.comp (contDiff_id.const_smul c))

theorem short_to_rpow {x K C R : ℝ} (hR : 2 ≤ R) (hK : K ≤ C) (hC : 1 ≤ C) (h : |x| ≤ K * (1 + Real.log R)) :
    |x| ≤ C * (1 + Real.log R) ^ C := by
  have hl : 1 ≤ 1 + Real.log R := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R); linarith
  calc |x| ≤ K * (1 + Real.log R) := h
    _ ≤ C * (1 + Real.log R) := mul_le_mul_of_nonneg_right hK (by linarith)
    _ ≤ C * (1 + Real.log R) ^ C := mul_le_mul_of_nonneg_left (Lib.Misc.le_rpow_self hl hC) (by linarith)

/-- **Assembly of the class `O_a`.** -/
theorem isClassO_assemble {S S' T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T}
    {typ' : S' → T'} {a : ℤ} {F : ℝ → TKer N S S'}
    (hcomm : ∀ R : ℝ, 2 ≤ R → (F R).CommMagnetic X dS dS' ∧ (F R).CommColourX X)
    (Fn : Fin 3 → T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hsm : ∀ j τ τ' α β, ContDiff ℝ ∞ (Fn j τ τ' α β))
    (hbd : ∀ q : ℕ, ∃ K : ℝ, ∀ (j : Fin 3) τ τ' α β (y : Dir → ℝ), 1 ≤ enorm4 y → ∀ R : ℝ, 2 ≤ R → ∀ C : ℝ, 1 ≤ C →
      ‖iteratedFDeriv ℝ q (Fn j τ τ' α β) y‖ ≤
        K * enorm4 y ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) * (Real.log R + Real.log (2 + enorm4 y)) ^ C)
    (hlong : ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β, 1 ≤ enorm4 (dS.pos s - dS'.pos s') →
      taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β) = Fn j (typ s) (typ' s') α β (dS.pos s - dS'.pos s'))
    (hshort : ∃ K : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β, enorm4 (dS.pos s - dS'.pos s') ≤ 1 →
      |taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β)| ≤ K * (1 + Real.log R)) :
    IsClassO X dS dS' typ typ' a F := by
  obtain ⟨K, hK⟩ := hshort
  choose Kq hKq using hbd
  refine ⟨hcomm, max K 1, Kq, fun _ => Fn, fun R hR j => ⟨fun s s' α β hs => ?_, fun s s' α β hs => ?_,
    fun τ τ' α β => ⟨hsm j τ τ' α β, fun q x hx => hKq q j τ τ' α β x hx R hR _ (le_max_right _ _)⟩⟩⟩
  · exact short_to_rpow hR (le_max_left _ _) (le_max_right _ _) (hK R hR j s s' α β hs)
  · exact hlong R hR j s s' α β hs

end YMFlow.M3.Proofs.Scaling
