module

public import Phi44.Proofs.S7.Ref.StripPrecision
public import Phi44.Proofs.S7.Ref.Periodization
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S7.Ref.MassDerivative
import Phi44.Proofs.S7.Ref.Stiffness
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exponential bounds for the complex precision kernels

The strip bound and periodization give the entry estimate. Cauchy's
inequality is then applied in the stiffness and mass variables to these
finite Fourier sums.
-/

open Filter Metric Complex MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

/-- The finite Fourier sum of the periodic precision symbol. -/
@[expose] public noncomputable def refPrecisionKernel (s N : ℕ) [NeZero s] [NeZero N]
    (τ ν t : ℂ) (x y : TorusSite N) : ℂ :=
  ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
    periodicRefPrecision s τ ν t (fun k => (torusMomentum j k : ℂ)) *
      exp (wavePhase j x * I) * exp (-(wavePhase j y * I))

private theorem refPrecisionKernel_ofReal (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x y : TorusSite N) :
    refPrecisionKernel (b ^ m) N (tau b m) ν t x y = ((refCov b m N ν t)⁻¹ x y : ℂ) := by
  let A := refCov b m N ν t
  let S (j : TorusSite N) := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hA := (Matrix.isUnit_iff_isUnit_det A).mp
    ((referenceMatricesPosDef N).2 b m ν t hνpos ht.1).2.isUnit
  have hS (j : TorusSite N) : 0 < S j := by
    have hw : 0 < omegaSymbol (torusMomentum j) + t :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.cos_le_one _))) ht.1
    exact (div_pos (by norm_num) hw).trans_le (refCov_symbol_bounds hp hf hb hodd m hν ht j).1
  have hInv (j x : TorusSite N) :
      ∑ y, (A⁻¹ x y : ℂ) * exp (wavePhase j y * I) =
        ((S j)⁻¹ : ℝ) * exp (wavePhase j x * I) := by
    let v (y : TorusSite N) := exp (wavePhase j y * I)
    have hMv : A.map ofRealHom *ᵥ v = (S j : ℂ) • v := funext (ha b hb hodd N hN m ν hν t ht.1 j)
    have hh := congrArg (fun w : TorusSite N → ℂ => A⁻¹.map ofRealHom *ᵥ w) hMv
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := ofRealHom), Matrix.nonsing_inv_mul _ hA,
      Matrix.map_one (ofRealHom : ℝ → ℂ) (map_zero ofRealHom) (map_one ofRealHom),
      Matrix.one_mulVec, Matrix.mulVec_smul] at hh
    have hx := congrFun hh x
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      ofRealHom_eq_coe] at hx
    change _ = _ * v x
    rw [hx, ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr (hS j).ne'), one_mul]
  have hentries := ((hf N).2.2.2 A⁻¹ (fun j => (((S j)⁻¹ : ℝ) : ℂ)) hInv).1 x y
  unfold refPrecisionKernel
  simp only [periodicRefPrecision_ofReal hodd.pow _ ν t hνpos.le ht.1]
  exact hentries.symm

/-- A pointwise strip bound controls the normalized contour integral. -/
public theorem norm_integral_strip_bound (hcontour : ContourShift.periodic.Stmt)
    {ρ : ℝ} (hρ : 0 < ρ) (H : (Fin 4 → ℂ) → ℂ)
    (hH : DifferentiableOn ℂ H (complexStrip (2 * ρ)))
    (hper : ∀ q ∈ complexStrip (2 * ρ), ∀ k, H (Function.update q k (q k + 2 * Real.pi)) = H q)
    {B : ℝ} (hB : ∀ q ∈ complexStrip (2 * ρ), ‖H q‖ ≤ B)
    (q' : Fin 4 → ℝ) (hq' : ∀ k, |q' k| ≤ ρ) :
    (2 * Real.pi)⁻¹ ^ 4 * ∫ q in brillouinZone, ‖H (shiftedMomentum q q')‖ ≤ B := by
  have hi := ((hcontour ρ H hρ hH hper).1 0 q' hq').1
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_mul, exp_zero, mul_one] at hi
  have hfin : volume brillouinZone ≠ ⊤ := by
    unfold brillouinZone
    exact isCompact_Icc.measure_lt_top.ne
  have hvol : volume.real brillouinZone = (2 * Real.pi) ^ 4 := by
    unfold brillouinZone Measure.real
    rw [Real.volume_Icc_pi_toReal (fun _ => neg_le_self Real.pi_pos.le)]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin, two_mul]
  have hb (q : Fin 4 → ℝ) (_ : q ∈ brillouinZone) : ‖H (shiftedMomentum q q')‖ ≤ B := by
    apply hB
    intro k
    simp only [shiftedMomentum, add_im, ofReal_im, mul_im, I_re, I_im, mul_one, mul_zero,
      ofReal_re, add_zero, zero_add]
    linarith only [hq' k, hρ]
  have hle := setIntegral_mono_on hi.norm (integrableOn_const (C := B) hfin) measurableSet_Icc hb
  rw [setIntegral_const, hvol, smul_eq_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ Real.two_pi_pos.ne'), one_mul])

private theorem periodicRefPrecision_update {s : ℕ} [NeZero s] (τ ν t : ℂ)
    (q : Fin 4 → ℂ) (k : Fin 4) :
    periodicRefPrecision s τ ν t (Function.update q k (q k + 2 * Real.pi)) =
      periodicRefPrecision s τ ν t q := by
  classical
  let n : Site := Pi.single k 1
  have he : Function.update q k (q k + 2 * Real.pi) =
      fun j => q j + (n j : ℂ) * (2 * Real.pi) := by
    funext j
    by_cases hj : j = k
    · subst j
      simp only [Function.update_self, n, Pi.single_eq_same, Int.cast_one, one_mul]
    · simp only [Function.update_of_ne hj, n, Pi.single_eq_of_ne hj, Int.cast_zero, zero_mul, add_zero]
  rw [he, periodicRefPrecision_translate]

/-- Joint complex differentiability of the finite kernel, together with a
uniform exponentially decaying bound in a fixed complex parameter neighborhood. -/
private theorem refPrecisionKernel_complex (hpoisson : TorusPoissonSummation.Stmt)
    (hcontour : ContourShift.periodic.Stmt) :
    ∃ r > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (s N : ℕ) [NeZero s] [NeZero N], Odd s →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      ∀ (ν t : ℂ), ‖ν - (ν₀ : ℂ)‖ < 4 * r → ‖t - (t₀ : ℂ)‖ < 4 * r →
        ∀ x y : TorusSite N,
          DifferentiableAt ℂ (fun u : ℂ × ℂ => refPrecisionKernel s N τ u.1 u.2 x y) (ν, t) ∧
          ‖refPrecisionKernel s N τ ν t x y‖ ≤ K * Real.exp (-(r / 2) * torusDist x y) := by
  obtain ⟨δ, hδ, hstrip⟩ := periodicRefPrecision_differentiable_bounded
  let r := δ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨C, hC, hsample⟩ := torus_symbol_decay_of hpoisson hcontour hr
  refine ⟨r, hr, C * 614400, by positivity, ?_⟩
  intro s N _ _ hs τ hτ ν₀ hν₀ t₀ ht₀ ν t hν ht x y
  have hν' : ‖ν - (ν₀ : ℂ)‖ < δ := by dsimp [r] at hν; linarith only [hν]
  have ht' : ‖t - (t₀ : ℂ)‖ < δ := by dsimp [r] at ht; linarith only [ht]
  constructor
  · unfold refPrecisionKernel
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro j _
    have hj : ∀ k, |((torusMomentum j k : ℝ) : ℂ).im| < δ := by
      intro k
      simpa only [ofReal_im, abs_zero] using hδ
    have hd := (hstrip s hs τ hτ ν₀ hν₀ t₀ ht₀ (ν, t, fun k => (torusMomentum j k : ℂ)) hν' ht' hj).1
    have hc := hd.comp (ν, t) (show DifferentiableAt ℂ (fun u : ℂ × ℂ =>
      (u.1, u.2, fun k => (torusMomentum j k : ℂ))) (ν, t) by fun_prop)
    exact (hc.mul_const _).mul_const _
  · let H := periodicRefPrecision s τ ν t
    have hh (q : Fin 4 → ℂ) (hq : q ∈ complexStrip (2 * (r / 1))) :
        DifferentiableAt ℂ H q ∧ ‖H q‖ ≤ 614400 := by
      have hqi (j : Fin 4) : |(q j).im| < δ := by
        have h := hq j
        dsimp only [r] at h
        linarith only [h, hδ]
      have hp := hstrip s hs τ hτ ν₀ hν₀ t₀ ht₀ (ν, t, q) hν' ht' hqi
      have hd := hp.1.comp q (show DifferentiableAt ℂ (fun u : Fin 4 → ℂ => (ν, t, u)) q by fun_prop)
      exact ⟨hd, hp.2⟩
    have hH : DifferentiableOn ℂ H (complexStrip (2 * (r / 1))) :=
      fun q hq => (hh q hq).1.differentiableWithinAt
    have hper (q : Fin 4 → ℂ) (_ : q ∈ complexStrip (2 * (r / 1))) (k : Fin 4) :
        H (Function.update q k (q k + 2 * Real.pi)) = H q :=
      periodicRefPrecision_update τ ν t q k
    have havg := norm_integral_strip_bound hcontour (div_pos hr one_pos) H hH hper (fun q hq => (hh q hq).2)
    have h := hsample N 1 one_pos (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne N))
      H 614400 (by norm_num) hH hper havg x y
    simpa only [refPrecisionKernel, H, mul_one] using h

/-- Cauchy's bound on the derivative of a complex parameter. -/
public theorem parameter_deriv_bound (F : ℂ → ℂ) {z : ℂ} {r K : ℝ} (hr : 0 < r)
    (h : ∀ a ∈ closedBall z r, DifferentiableAt ℂ F a ∧ ‖F a‖ ≤ K) :
    ‖deriv F z‖ ≤ K / r := by
  have hh : DifferentiableOn ℂ F (closedBall z r) :=
    fun a ha => (h a ha).1.differentiableWithinAt
  have hd : DiffContOnCl ℂ F (ball z r) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball z hr.ne']
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (fun a ha => (h a (sphere_subset_closedBall ha)).2)

/-- The precision and its two parameter derivatives have absolute
exponential decay, as in paper equation `e.refdecay`. -/
public theorem refPrecision_decay (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    (hpoisson : TorusPoissonSummation.Stmt) (hcontour : ContourShift.periodic.Stmt) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N],
      3 ≤ b → Odd b → Even N → ∀ m : ℕ,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : TorusSite N,
        |(refCov b m N ν t)⁻¹ x y| + |deriv (fun ν' => (refCov b m N ν' t)⁻¹ x y) ν| +
          |deriv (fun t' => (refCov b m N ν t')⁻¹ x y) t| ≤ C * Real.exp (-c * torusDist x y) := by
  obtain ⟨r, hr, K, hK, hkernel⟩ := refPrecisionKernel_complex hpoisson hcontour
  refine ⟨r / 2, half_pos hr, K + K / r + K / r, by positivity, ?_⟩
  intro b N _ _ hb hodd hN m ν hν t ht x y
  let s := b ^ m
  let τ := tau b m
  let R := Real.exp (-(r / 2) * torusDist x y)
  let F (u : ℂ × ℂ) := refPrecisionKernel s N τ u.1 u.2 x y
  have hτ : τ ∈ Set.Icc (0 : ℝ) 2 := tau_mem_Icc hb m
  have ht₀ : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hν0 : ‖(ν : ℂ) - (ν : ℂ)‖ < 4 * r := by rw [sub_self, norm_zero]; positivity
  have ht0 : ‖(t : ℂ) - (t : ℂ)‖ < 4 * r := by rw [sub_self, norm_zero]; positivity
  have hF (a d : ℂ) (ha' : ‖a - (ν : ℂ)‖ < 4 * r) (hd' : ‖d - (t : ℂ)‖ < 4 * r) :
      DifferentiableAt ℂ F (a, d) ∧ ‖F (a, d)‖ ≤ K * R :=
    hkernel s N hodd.pow τ hτ ν hν t ht₀ a d ha' hd' x y
  have hbase := (hF ν t hν0 ht0).2
  have hreal (a d : ℝ) (ha' : a ∈ Set.Icc (1 / 2 : ℝ) 2) (hd' : d ∈ Set.Ioc (0 : ℝ) 1) :
      (F (a, d)).re = (refCov b m N a d)⁻¹ x y := by
    unfold F
    rw [refPrecisionKernel_ofReal hp ha hf hb hodd hN m ha' hd', ofReal_re]
  have hval : |(refCov b m N ν t)⁻¹ x y| ≤ K * R := by
    rw [← hreal ν t hν ht]
    exact (abs_re_le_norm _).trans hbase
  let Fν (a : ℂ) := F (a, (t : ℂ))
  let Ft (d : ℂ) := F ((ν : ℂ), d)
  have hνball (a : ℂ) (ha' : a ∈ closedBall (ν : ℂ) r) :
      DifferentiableAt ℂ Fν a ∧ ‖Fν a‖ ≤ K * R := by
    have H := hF a t ((mem_closedBall_iff_norm.mp ha').trans_lt (by linarith only [hr])) ht0
    have hd := H.1.comp a (show DifferentiableAt ℂ (fun v : ℂ => (v, (t : ℂ))) a by fun_prop)
    exact ⟨hd, H.2⟩
  have htball (d : ℂ) (hd' : d ∈ closedBall (t : ℂ) r) :
      DifferentiableAt ℂ Ft d ∧ ‖Ft d‖ ≤ K * R := by
    have H := hF ν d hν0 ((mem_closedBall_iff_norm.mp hd').trans_lt (by linarith only [hr]))
    have hd := H.1.comp d (show DifferentiableAt ℂ (fun v : ℂ => ((ν : ℂ), v)) d by fun_prop)
    exact ⟨hd, H.2⟩
  have hνd := parameter_deriv_bound Fν hr hνball
  have htd := parameter_deriv_bound Ft hr htball
  have hνR := ((hνball (ν : ℂ) (mem_closedBall_self hr.le)).1.hasDerivAt.real_of_complex).hasDerivWithinAt
    (s := Set.Icc (1 / 2 : ℝ) 2)
  have htR := ((htball (t : ℂ) (mem_closedBall_self hr.le)).1.hasDerivAt.real_of_complex).hasDerivWithinAt
    (s := Set.Ioc (0 : ℝ) 1)
  have hνdiff := (refPrecision_differentiableAt_stiffness b m N ν t hνpos ht.1 x y).hasDerivAt
  have htdiff := refPrecision_hasDerivAt_mass b m N ν t hνpos ht.1 x y
  have hνeq : deriv (fun a => (refCov b m N a t)⁻¹ x y) ν = (deriv Fν (ν : ℂ)).re := by
    have hu := uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 2) ν hν
    have hh := hνR.congr_of_mem (fun a ha' => (hreal a t ha' ht).symm) hν
    exact (hνdiff.hasDerivWithinAt.derivWithin hu).symm.trans (hh.derivWithin hu)
  have hteq : deriv (fun d => (refCov b m N ν d)⁻¹ x y) t = (deriv Ft (t : ℂ)).re := by
    have hu := uniqueDiffOn_Ioc (0 : ℝ) 1 t ht
    have hh := htR.congr_of_mem (fun d hd' => (hreal ν d hν hd').symm) ht
    exact htdiff.deriv.trans ((htdiff.hasDerivWithinAt.derivWithin hu).symm.trans
      (hh.derivWithin hu))
  rw [hνeq, hteq]
  change |(refCov b m N ν t)⁻¹ x y| + |(deriv Fν (ν : ℂ)).re| + |(deriv Ft (t : ℂ)).re| ≤ _
  exact (add_le_add (add_le_add hval ((abs_re_le_norm _).trans hνd))
    ((abs_re_le_norm _).trans htd)).trans_eq (by
      change K * R + K * R / r + K * R / r = (K + K / r + K / r) * R
      ring)

end Phi44.Proofs
