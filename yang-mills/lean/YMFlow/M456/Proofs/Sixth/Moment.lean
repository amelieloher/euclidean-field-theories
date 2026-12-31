module

public import YMFlow.M456.Statements.Local
public import YMFlow.M2.Statements.Main
public import YMFlow.M1.Statements.Laws
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.Taylor.Taylor13

/-!
# x.sixth: (e.sixth) `‖|U_m(p)|‖_{L⁶(μ_m)} ≤ Cα^{-1/2}` (13:212-216)

`F(U) = ρ(U(p))³` for the six plaquettes `p = (0,ij)` of `ℤ⁴`: a smooth gauge invariant function of the four
links of `p`, with `F(1) = 0` and `D^kF(1) = 0` for `k ≤ 5` (`h = ρ(U(p)) ≥ 0` vanishes at the flat field with
its first derivative; Leibniz). Proposition p.local with `q = 2` and (e.localleading) give
`E_m[F] ≤ Cβ_m^{-3}`; `|V|⁶ = 8ρ(V)³` gives the `L⁶` bound at `(0,ij)`, and the invariance of `μ_m` under
translations (Hinv) moves it to every plaquette.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.Sixth

open YMFlow YMFlow.M456

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-! ## The function `ρ(U(p))³` and its derivatives at the flat field -/

private def p0 (ij : {ij : Dir × Dir // ij.1 < ij.2}) : Plaq ℤ := ((0 : Pt ℤ), ij)

private def Fcube (ij : {ij : Dir × Dir // ij.1 < ij.2}) (V : Field ℤ (SU N)) : ℝ :=
  wilsonCoverTerm (p0 ij) V ^ 3

private theorem iter_cube_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h0 : h 0 = 0) (h1 : fderiv ℝ h 0 = 0) {k : ℕ}
    (hk : k ≤ 5) : iteratedFDeriv ℝ k (fun a => h a ^ 3) 0 = 0 := by
  have dlow : ∀ i, i ≤ 1 → ‖iteratedFDeriv ℝ i h 0‖ = 0 := by
    intro i hi
    interval_cases i
    · rw [norm_iteratedFDeriv_zero, h0, norm_zero]
    · rw [norm_iteratedFDeriv_one, h1, norm_zero]
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n => by exact_mod_cast le_top
  have hsq : ∀ j, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun a => h a * h a) 0‖ = 0 := by
    intro j hj
    refine le_antisymm ((norm_iteratedFDeriv_mul_le hh hh 0 (hle j)).trans (le_of_eq ?_))
      (norm_nonneg _)
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rcases le_or_gt i 1 with hi1 | hi1
    · rw [dlow i hi1]; ring
    · rw [dlow (j - i) (by omega)]; ring
  have hmul : (fun a => h a ^ 3) = fun a => h a * (h a * h a) := funext fun a => by ring
  rw [hmul, ← norm_eq_zero]
  refine le_antisymm ((norm_iteratedFDeriv_mul_le hh (hh.mul hh) 0 (hle k)).trans (le_of_eq ?_))
    (norm_nonneg _)
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rcases le_or_gt i 1 with hi1 | hi1
  · rw [dlow i hi1]; ring
  · rw [hsq (k - i) (by omega)]; ring

private theorem derivForm_Fcube (hN : 0 < N) (ij : {ij : Dir × Dir // ij.1 < ij.2}) {k : ℕ}
    (hk : k ≤ 5) : derivForm (Fcube (N := N) ij) (YMFlow.Lib.OneStep.linkOf (p0 ij)) k = 0 := by
  have hD : derivX (Fcube (N := N) ij) (YMFlow.Lib.OneStep.linkOf (p0 ij)) 1 k = 0 := by
    have hh := YMFlow.Lib.OneStep.contDiff_chart_wil (N := N) (p0 ij) 1
    set h := chart (wilsonCoverTerm (N := N) (p0 ij)) (YMFlow.Lib.OneStep.linkOf (p0 ij)) 1 with hdef
    have e : chart (Fcube (N := N) ij) (YMFlow.Lib.OneStep.linkOf (p0 ij)) 1 = fun a => h a ^ 3 := rfl
    have hz : h 0 = 0 := by
      rw [hdef, YMFlow.Lib.OneStep.chart_zero', wilsonCoverTerm, YMFlow.Lib.Taylor.hol_one', YMFlow.Lib.Misc.rho_one hN]
    have hnn : ∀ a, 0 ≤ h a := fun a => (YMFlow.Lib.Misc.rho_mem_Icc' _).1
    have hd1 : fderiv ℝ h 0 = 0 :=
      IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun a => hz ▸ hnn a)
    unfold derivX
    rw [e]
    exact iter_cube_zero hh hz hd1 hk
  funext es
  unfold derivForm
  split_ifs
  · rw [hD]
    rfl
  · rfl

private theorem gaussLeading_Fcube (hN : 0 < N) (p : BlockParams) (m : ℕ)
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) {k : ℕ} (hk : k ≤ 5) :
    gaussLeading p m k (Fcube (N := N) ij) (YMFlow.Lib.OneStep.linkOf (p0 ij)) = 0 := by
  simp [gaussLeading, derivForm_Fcube hN ij hk, formGaussExp, gaussTerm]

/-! ## The expectation of `ρ(U(p))³` -/

private theorem moment_ij (hLE : M2.LocalExp.Stmt N ε K) (hN : 0 < N) {θ : ℝ}
    (hθ : K.IsTwoLoopNumber θ) {Cx : ℝ} (hCx : 0 < Cx) (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    ∃ C : ℝ, ∀ βss : ℝ, ExitLevels K θ Cx βss fun Fl m hm =>
      IsProbabilityMeasure (Fl.law m hm) ∧ Integrable (torusObs (Fl.side m) (Fcube ij)) (Fl.law m hm) ∧
        expM Fl m hm (Fcube ij) ≤ C * Fl.βs m ^ (-3 : ℤ) := by
  have hdep : DependsOn (Fcube (N := N) ij) (YMFlow.Lib.OneStep.linkOf (p0 ij) : Set (Link ℤ)) := by
    intro U U' h
    simp only [Fcube]
    rw [YMFlow.Lib.OneStep.dependsOn_wilsonCoverTerm (p0 ij) U U' h]
  have hck : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (Fcube (N := N) ij) (YMFlow.Lib.OneStep.linkOf (p0 ij)) :=
    fun U => ((YMFlow.Lib.OneStep.contDiff_chart_wil (p0 ij) U).pow 3).contDiffAt
  have hgi : GaugeInv (Fcube (N := N) ij) := by
    intro g U
    simp only [Fcube]
    rw [YMFlow.Lib.OneStep.gauge_wilsonCoverTerm (p0 ij) g U]
  obtain ⟨f, -, hf0, hf1, hf2, hb⟩ := hLE.1.2 θ hθ 2 (Fcube ij) _ hdep hck hgi
  obtain ⟨C, hC⟩ := hb Cx hCx
  refine ⟨C, fun βss δ j βbar hex β hβ M hM Fl hFl m hmM => ?_⟩
  obtain ⟨hm, ⟨hP, hI⟩, hE⟩ := hC βss δ j βbar hex β hβ M hM Fl hFl m hmM
  refine ⟨hm, hP, hI, ?_⟩
  have h0 : f m 0 = 0 := by
    rw [hf0, Fcube, wilsonCoverTerm, YMFlow.Lib.Taylor.hol_one', YMFlow.Lib.Misc.rho_one hN]
    norm_num
  have h1 : f m 1 = 0 := by
    rw [hf1 (by norm_num) m]
    exact gaussLeading_Fcube hN _ m ij (by norm_num)
  have h2 : f m 2 = 0 := by
    rw [hf2 le_rfl (fun i _ hi3 => derivForm_Fcube hN ij (by omega)) m]
    exact gaussLeading_Fcube hN _ m ij (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, zero_mul, add_zero,
    sub_zero] at hE
  exact (le_abs_self _).trans (by simpa using hE)

/-! ## From the moment to the `L⁶` norm -/

private theorem lp_of_moment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (v : Ω → SU N)
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hint : Integrable (fun U => rho (v U) ^ 3) μ)
    (hE : ∫ U, rho (v U) ^ 3 ∂μ ≤ C * β ^ (-3 : ℤ)) :
    eLpNorm (fun U => absSU (v U)) 6 μ ≤ ENNReal.ofReal ((8 * C) ^ (1 / 6 : ℝ) * β ^ (-(1 / 2 : ℝ))) := by
  have hρ : ∀ U, 0 ≤ rho (v U) := fun U => (YMFlow.Lib.Misc.rho_mem_Icc' _).1
  have e1 : ∀ U, ‖absSU (v U)‖ₑ ^ ((6 : ENNReal).toReal) = ENNReal.ofReal (8 * rho (v U) ^ 3) := by
    intro U
    have hs : absSU (v U) ^ 2 = 2 * rho (v U) := Real.sq_sqrt (by linarith [hρ U])
    have h0 : 0 ≤ absSU (v U) := Real.sqrt_nonneg _
    rw [Real.enorm_eq_ofReal h0, ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num), ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 1
    rw [show absSU (v U) ^ 6 = (absSU (v U) ^ 2) ^ 3 by ring, hs]
    ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 8)
    (Filter.Eventually.of_forall fun U => by have := hρ U; positivity), integral_const_mul,
    ENNReal.toReal_ofNat]
  have hb : 0 ≤ β ^ (-3 : ℤ) := by positivity
  have hle : 8 * ∫ U, rho (v U) ^ 3 ∂μ ≤ 8 * C * β ^ (-3 : ℤ) := by nlinarith
  calc ENNReal.ofReal (8 * ∫ U, rho (v U) ^ 3 ∂μ) ^ (1 / (6 : ℝ))
      ≤ ENNReal.ofReal (8 * C * β ^ (-3 : ℤ)) ^ (1 / (6 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)
    _ = ENNReal.ofReal ((8 * C) ^ (1 / 6 : ℝ) * β ^ (-(1 / 2 : ℝ))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        rw [Real.mul_rpow (by positivity) hb, ← Real.rpow_intCast, ← Real.rpow_mul hβ.le]
        norm_num

private theorem continuous_absSU_hol {L : ℕ+} (p : Plaq (Torus L)) :
    Continuous fun U : Field (Torus L) (SU N) => absSU (hol U p) :=
  YMFlow.Lib.Misc.continuous_absSU.comp (YMFlow.Lib.Misc.continuous_hol p)

private theorem lp_translate {L : ℕ+} (μ : Measure (Field (Torus L) (SU N)))
    (hinv : ∀ Θ : Sym (Torus L), μ.map (fun U : Field (Torus L) (SU N) => Θ.pull U) = μ)
    (x : Pt (Torus L)) (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    eLpNorm (fun U => absSU (hol U (x, ij))) 6 μ =
      eLpNorm (fun U => absSU (hol U ((0 : Pt (Torus L)), ij))) 6 μ := by
  set Θ : Sym (Torus L) := ⟨1, fun _ => false, x⟩ with hΘdef
  have hΘ : Θ.perm = 1 := rfl
  have ha : Θ.apply 0 = x := by
    funext k
    show Θ.sgn k * (0 : Pt (Torus L)) (Θ.perm.symm k) + Θ.shift k = x k
    simp [hΘdef]
  have hq : YMFlow.Lib.Misc.qPlaq Θ ((0 : Pt (Torus L)), ij) = (x, ij) := by
    have hfl : ∀ i, Θ.flip i = false := fun _ => rfl
    simp only [YMFlow.Lib.Misc.qPlaq, ha, hfl, Bool.false_eq_true, if_false, sub_zero]
  have hf : (fun U : Field (Torus L) (SU N) => absSU (hol U (x, ij))) =
      (fun U => absSU (hol U ((0 : Pt (Torus L)), ij))) ∘ fun U => Θ.pull U := by
    funext U
    simp only [Function.comp]
    rw [YMFlow.Lib.Misc.absSU_hol_pull hΘ, hq]
  rw [hf, ← eLpNorm_map_measure (continuous_absSU_hol _).aestronglyMeasurable
    (YMFlow.Lib.Misc.measurable_pull Θ).aemeasurable, hinv Θ]

private theorem hol_periodic0 {L : ℕ+} (U : Field (Torus L) (SU N))
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    hol (periodic L U) ((0 : Pt ℤ), ij) = hol U ((0 : Pt (Torus L)), ij) := by
  have h0 : proj L (0 : Pt ℤ) = 0 := funext fun i => by simp [proj]
  have h1 : ∀ i : Dir, proj L ((0 : Pt ℤ) + unit i) = (0 : Pt (Torus L)) + unit i := fun i => by
    rw [zero_add, zero_add, YMFlow.Lib.Misc.proj_unit]
  simp only [hol, periodic, projLink, h0, h1]

/-- **(e.sixth)**: one constant `C₀` for the setting of c.exit with `θ` and `C_x`, every plaquette. -/
theorem plaq_bound (hLE : M2.LocalExp.Stmt N ε K) (hH : Hinv.Stmt N ε K) {θ : ℝ}
    (hθ : K.IsTwoLoopNumber θ) {Cx : ℝ} (hCx : 0 < Cx) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ βss : ℝ, ExitLevels K θ Cx βss fun Fl m hm =>
      ∀ p : Plaq (Torus (Fl.side m)),
        LpLe (Fl.law m hm) 6 (fun U => absSU (hol U p)) (C0 * Fl.βs m ^ (-(1 / 2 : ℝ))) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  choose C hC using fun ij => moment_ij hLE hN hθ hCx ij
  set C1 := ∑ ij, |C ij| with hC1
  have hC1n : 0 ≤ C1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(8 * C1) ^ (1 / 6 : ℝ), by positivity, fun βss δ j βbar hex β hβ M hM Fl hFl m hmM => ?_⟩
  obtain ⟨hm, -⟩ := hC ⟨(0, 1), by decide⟩ βss δ j βbar hex β hβ M hM Fl hFl m hmM
  refine ⟨hm, fun p => ⟨(continuous_absSU_hol p).aestronglyMeasurable, ?_⟩⟩
  obtain ⟨_, _, hint, hE⟩ := hC p.2 βss δ j βbar hex β hβ M hM Fl hFl m hmM
  have hpos : 0 < Fl.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm]
  have hfun : torusObs (Fl.side m) (Fcube (N := N) p.2) =
      fun U => rho (hol U ((0 : Pt (Torus (Fl.side m))), p.2)) ^ 3 := funext fun U => by
    simp only [torusObs, Fcube, wilsonCoverTerm, p0, hol_periodic0]
  have hE' : ∫ U, rho (hol U ((0 : Pt (Torus (Fl.side m))), p.2)) ^ 3 ∂(Fl.law m hm) ≤
      C1 * Fl.βs m ^ (-3 : ℤ) := by
    have h1 : expM Fl m hm (Fcube p.2) = ∫ U, torusObs (Fl.side m) (Fcube (N := N) p.2) U ∂(Fl.law m hm) :=
      rfl
    rw [h1, hfun] at hE
    refine hE.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity))
    exact Finset.single_le_sum (f := fun ij => |C ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  rw [hfun] at hint
  rw [show p = (p.1, p.2) from rfl, lp_translate _ (hH.2 Fl m hm).2.1 p.1 p.2]
  exact lp_of_moment _ (fun U => hol U ((0 : Pt (Torus (Fl.side m))), p.2)) hpos hC1n hint hE'

end YMFlow.M456.Proofs.Sixth
