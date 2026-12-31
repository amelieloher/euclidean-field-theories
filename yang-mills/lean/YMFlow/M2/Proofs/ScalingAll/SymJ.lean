module

public import YMFlow.M2.Proofs.ScalingAll.PairJ
public import YMFlow.M2.Proofs.ScalingAll.Four.Ext
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus10
import YMFlow.Lib.Haar.Haar03

/-!
# The symbol of the pulled scalar kernel `J^*k`

`J^*k(f,f') = ⟨J1_f, k J1_{f'}⟩` has the coefficients of `M = K̂ᴴ conjSymbol_j(C_mᴴ k̂ C_m) K̂`; if they
are absolutely summable, its symbol equals `M` a.e. on `[-π,π]⁴`, and an a.e. bound on `M` by a
continuous periodic function bounds the symbol everywhere.
-/

public section

noncomputable section

open MeasureTheory Complex Matrix

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- `J^*k(f,f') = ⟨J1_f, k J1_{f'}⟩`. -/
@[expose] def pk (J k : Kern) : Kern := fun f f' => ∑' e, col J f e * k.act (col J f') e

theorem summable_row_dir {k : Kern} (hrow : ∀ e, Summable fun e' => |k e e'|) (i i' : Dir) :
    Summable fun z : Pt ℤ => ‖(k (0, i) (z, i') : ℂ)‖ := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using Lib.Series.summable_dir (hrow (0, i)) i'

theorem continuous_symbolK {k : Kern} (hrow : ∀ e, Summable fun e' => |k e e'|) :
    Continuous k.symbolK := by
  refine continuous_matrix fun i i' => ?_
  simp_rw [Lib.Torus.symbolK_eq_tser]
  exact continuous_tser (summable_row_dir hrow i i')

/-- The pairing in Fourier space is integrable. -/
theorem pair_integrable {k : Kern} (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hproj : ∀ q, hvec q ≠ 0 → k.symbolK q = piK q * k.symbolK q * piK q)
    {u u' : Field ℤ ℝ} (hu : Summable fun e => |u e|) (hu' : Summable fun e => |u' e|)
    {L L' : (Dir → ℝ) → Dir → ℂ} (hL : ∀ᵐ q ∂μk, piK q *ᵥ fourierField u q = L q)
    (hL' : ∀ᵐ q ∂μk, piK q *ᵥ fourierField u' q = L' q) :
    IntegrableOn (fun q => star (L q) ⬝ᵥ (k.symbolK q *ᵥ L' q)) kbox := by
  have h1 : Continuous fun q => fourierField u q :=
    continuous_pi fun i => Lib.Haar.continuous_fourierField u hu i
  have h2 : Continuous fun q => fourierField u' q :=
    continuous_pi fun i => Lib.Haar.continuous_fourierField u' hu' i
  have hc : Continuous fun q => star (fourierField u q) ⬝ᵥ (k.symbolK q *ᵥ fourierField u' q) :=
    h1.star.dotProduct ((continuous_symbolK hrow).matrix_mulVec h2)
  have hi : IntegrableOn (fun q => star (fourierField u q) ⬝ᵥ (k.symbolK q *ᵥ fourierField u' q))
      kbox := hc.continuousOn.integrableOn_compact isCompact_Icc
  refine hi.congr ?_
  filter_upwards [hL, hL', ae_hvec_ne'] with q h1 h2 h3
  rw [← h1, ← h2, star_mulVec, Lib.Misc.piK_herm, ← dotProduct_mulVec]
  conv_lhs => rw [hproj q h3, ← mulVec_mulVec, ← mulVec_mulVec]

/-- **The coefficients of `J^*k`**: `J^*k(f,f') = (2π)⁻⁴ ∫ e^{iu·(y-y')} M(u)_{ii'} du`. -/
theorem coef_pk {p : BlockParams} (hb : Odd p.b) {c C c' ν' C' : ℝ} (hc : 0 < c) {Km Kmj J : Kern}
    {j : ℕ} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hBody : M2.KmAll.Body c' ν' C' Km G)
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) {k : Kern} (hTI : k.TransInv) {R : ℝ} (hk : Lib.Series.ColB k R)
    (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hproj : ∀ q, hvec q ≠ 0 → k.symbolK q = piK q * k.symbolK q * piK q) (f f' : Link ℤ) :
    ((pk J k f f' : ℝ) : ℂ) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ *
      ∫ u in kbox, ewave u (f.1 - f'.1) * Mfun p Km Kmj j k u f.2 f'.2 ∧
    IntegrableOn (fun u => ewave u (f.1 - f'.1) * Mfun p Km Kmj j k u f.2 f'.2) kbox := by
  have hb1 : 1 ≤ p.b := hb.pos
  have hu := summable_col hb1 hc hB f
  have hu' := summable_col hb1 hc hB f'
  have hL := jcore hb1 hc hBody hB f
  have hL' := jcore hb1 hc hBody hB f'
  have hI := pair_integrable hrow hproj hu hu' hL hL'
  have hpe := pair_entry p Km Kmj j k f f'
  have hΦ : IntegrableOn (fun q => ewave (((p.b : ℝ) ^ j) • q) (f.1 - f'.1) *
      ((Lam p Km Kmj j q)ᴴ * k.symbolK q * Lam p Km Kmj j q) f.2 f'.2) kbox :=
    hI.congr (Filter.Eventually.of_forall hpe)
  obtain ⟨h1, h2⟩ := alias_pair hb Km Kmj j k (f.1 - f'.1) f.2 f'.2 hΦ
  refine ⟨?_, h2⟩
  unfold pk
  rw [pair_fourier hTI hk hrow hproj hu hu' hL hL', ← h1]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall hpe)

theorem two_pi_pow_ne : (((2 * Real.pi) ^ 4 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (pow_pos (mul_pos two_pos Real.pi_pos) 4).ne'

/-- **The symbol of `J^*k` is `M` a.e.**, and an a.e. bound on `M` bounds it everywhere. -/
theorem symbol_pk {p : BlockParams} (hb : Odd p.b) {c C c' ν' C' : ℝ} (hc : 0 < c)
    {Km Kmj J : Kern} {j : ℕ} {G : (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hBody : M2.KmAll.Body c' ν' C' Km G) (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) {k : Kern}
    (hTI : k.TransInv) {R : ℝ} (hk : Lib.Series.ColB k R) (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hproj : ∀ q, hvec q ≠ 0 → k.symbolK q = piK q * k.symbolK q * piK q) (i i' : Dir)
    (hsum : Summable fun z : Pt ℤ => |pk J k (0, i) (z, i')|) :
    (∀ᵐ u ∂μk, (pk J k).symbolK u i i' = Mfun p Km Kmj j k u i i') ∧
    ∀ {B : (Dir → ℝ) → ℝ}, Continuous B → (∀ k z, B (Lib.Torus.shiftK k z) = B k) →
      (∀ᵐ u ∂μk, ‖Mfun p Km Kmj j k u i i'‖ ≤ B u) → ∀ u, ‖(pk J k).symbolK u i i'‖ ≤ B u := by
  have hcs : Summable fun z => ‖((pk J k (0, i) (z, i') : ℝ) : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hsum
  have hφ : IntegrableOn (fun u => Mfun p Km Kmj j k u i i') kbox := by
    have := (coef_pk hb hc hBody hB hTI hk hrow hproj (0, i) (0, i')).2
    simpa [ewave, kdot] using this
  have hcoef : ∀ x : Pt ℤ, ∫ u in kbox, ewave u x * Mfun p Km Kmj j k u i i' =
      (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * ((pk J k (0, i) (-x, i') : ℝ) : ℂ) := by
    intro x
    have h := (coef_pk hb hc hBody hB hTI hk hrow hproj (0, i) (-x, i')).1
    simp only [zero_sub, neg_neg] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ two_pi_pow_ne, one_mul]
  refine ⟨?_, fun {B} hB hBp hM u => ?_⟩
  · filter_upwards [tser_ae_eq hcs hφ hcoef] with u hu
    rw [Lib.Torus.symbolK_eq_tser, hu]
  · rw [Lib.Torus.symbolK_eq_tser]
    exact tser_bound hcs hφ hcoef hB hBp hM u

end YMFlow.M2.Proofs.ScalingAll
