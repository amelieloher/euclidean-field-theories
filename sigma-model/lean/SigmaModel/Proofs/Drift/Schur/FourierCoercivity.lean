module

public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Bg.Kernels.Strip.PlaneFourier

/-!
# Coercivity of finite restrictions of a convolution

Fourier inversion transfers a real symbol inequality to the quadratic forms
of finite restrictions, for the ellipticity step at L2315 and L2334.
-/

public section

open MeasureTheory
open scoped Matrix Topology

namespace SigmaModel.DriftSchur

open FreeStep

private theorem wave_sub_site (p : Fin 2 → ℂ) (x y : Lattice) :
    Bg.latticeWave p (x - y) = Bg.latticeWave p x * Bg.latticeWave (-p) y := by
  simp only [Bg.latticeWave, Pi.sub_apply, Int.cast_sub, Pi.neg_apply, neg_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_neg]
  rw [← Complex.exp_add, sub_eq_add_neg]

private theorem continuous_real_symbol {a B : ℝ} (ha : 0 < a)
    {f : (Fin 2 → ℂ) → ℂ} (hf : Bg.StripSymbol a B f) :
    Continuous (fun p => f (realMomentum p)) := by
  have ho : IsOpen (Bg.momentumStrip a) := by
    rw [show Bg.momentumStrip a = ⋂ i : Fin 2, {p : Fin 2 → ℂ | |(p i).im| < a} by
      ext p
      simp only [Bg.momentumStrip, Set.mem_ofPred_eq, Set.mem_iInter]]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (Complex.continuous_im.comp (continuous_apply i)).abs continuous_const
  have he : Continuous (fun p => realMomentum p) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hp : realMomentum p ∈ Bg.momentumStrip a := fun i => by
    simpa only [realMomentum, Complex.ofReal_im, abs_zero] using ha
  exact (hf.2.1.continuousOn.continuousAt (ho.mem_nhds hp)).comp he.continuousAt

private theorem wave_quadratic_integrand {S : Finset Lattice} (v : S → ℂ)
    (p : Fin 2 → ℝ) (f : ℂ) :
    (∑ x : S, ∑ y : S, star (v x) * (f * Bg.latticeWave (-realMomentum p) (y - x)) * v y) =
      f * ((‖∑ x : S, v x * Bg.latticeWave (-realMomentum p) x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [map_sum, map_mul, Complex.star_def]
  have hc (x : Lattice) :
      (starRingEnd ℂ) (Bg.latticeWave (-realMomentum p) x) = Bg.latticeWave (realMomentum p) x := by
    have h := congrArg (starRingEnd ℂ) (wave_real_conj p x)
    simpa only [Complex.conj_conj] using h.symm
  simp only [hc, wave_sub_site, neg_neg, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem convolution_nonneg {a B : ℝ} (ha : 0 < a) {κ : Lattice → ℝ}
    (hs : Summable (fun x => Real.exp (a * latticeSize x) * ‖(κ x : ℂ)‖))
    (hb : (∑' x, Real.exp (a * latticeSize x) * ‖(κ x : ℂ)‖) ≤ B)
    (he : ∀ x, κ (-x) = κ x)
    (hpos : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p)
    (S : Finset Lattice) (v : S → ℂ) :
    0 ≤ (∑ x : S, ∑ y : S, star (v x) * (κ (y.val - x.val) : ℂ) * v y).re := by
  obtain ⟨hf, _, hc⟩ := Bg.KernelSymbol.proof a B ha (fun x => (κ x : ℂ)) hs hb
  let f p := waveSymbol κ (realMomentum p)
  let p (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => 2 * Real.pi * u i
  let μ := volume.restrict Bg.unitMomentumCube
  have hf₀ : Bg.StripSymbol a B (waveSymbol κ) := hf
  have hfper (i : Fin 2) (q : Fin 2 → ℝ) :
      f (Function.update q i (q i + 2 * Real.pi)) = f q := by
    have hu : realMomentum (Function.update q i (q i + 2 * Real.pi)) =
        Function.update (realMomentum q) i (realMomentum q i + (2 * Real.pi : ℝ)) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [realMomentum]
      · simp [realMomentum, Function.update_of_ne hj]
    exact (congrArg (waveSymbol κ) hu).trans (hf₀.1 i (realMomentum q))
  have hi := (Bg.PlaneFourier.proof f (continuous_real_symbol ha hf₀) hfper).1
  let F (x y : S) (u : Fin 2 → ℝ) := star (v x) *
    (f (p u) * Bg.latticeWave (-realMomentum (p u)) (y.val - x.val)) * v y
  have hF (x y : S) : Integrable (F x y) μ :=
    ((hi (y.val - x.val)).const_mul (star (v x))).mul_const (v y)
  have hsum : Integrable (fun u => ∑ x : S, ∑ y : S, F x y u) μ :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hF x y
  have heq : (∫ u, (∑ x : S, ∑ y : S, F x y u) ∂μ) =
      ∑ x : S, ∑ y : S, star (v x) * (κ (y.val - x.val) : ℂ) * v y := by
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hF x y)]
    apply Finset.sum_congr rfl
    intro x _
    rw [integral_finsetSum _ (fun y _ => hF x y)]
    apply Finset.sum_congr rfl
    intro y _
    simp only [F, integral_mul_const, integral_const_mul]
    change star (v x) * Bg.planeCoeff f (y.val - x.val) * v y = _
    have hc₀ : Bg.planeCoeff f = fun x => (κ x : ℂ) := hc
    rw [hc₀]
  rw [← heq]
  change 0 ≤ RCLike.re (∫ u, (∑ x : S, ∑ y : S, F x y u) ∂μ)
  rw [← integral_re hsum]
  apply integral_nonneg_of_ae
  have hu : ∀ᵐ u ∂μ, u ∈ Bg.unitMomentumCube := ae_restrict_mem measurableSet_Icc
  filter_upwards [hu] with u hu
  change 0 ≤ (∑ x : S, ∑ y : S, F x y u).re
  have habs : Summable (fun x => |κ x|) := by
    refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hval : f (p u) = (formSymbol κ (p u) : ℂ) := waveSymbol_real he habs _
  have hp (i : Fin 2) : |p u i| ≤ Real.pi := by
    have hlow := hu.1 i
    have hhigh := hu.2 i
    exact abs_le.mpr ⟨by dsimp [p]; nlinarith [Real.pi_pos],
      by dsimp [p]; nlinarith [Real.pi_pos]⟩
  rw [show (∑ x : S, ∑ y : S, F x y u) =
      f (p u) * ((‖∑ x : S, v x * Bg.latticeWave (-realMomentum (p u)) x‖ ^ 2 : ℝ) : ℂ) from
        wave_quadratic_integrand v (p u) (f (p u)), hval, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hpos _ hp) (sq_nonneg _)

theorem convolution_compare {a : ℝ} (ha : 0 < a) {κ κ' : Lattice → ℝ}
    (hs : Summable (fun x => Real.exp (a * latticeSize x) * |κ x|))
    (hs' : Summable (fun x => Real.exp (a * latticeSize x) * |κ' x|))
    (he : ∀ x, κ (-x) = κ x) (he' : ∀ x, κ' (-x) = κ' x)
    (hpos : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → formSymbol κ' p ≤ formSymbol κ p)
    (S : Finset Lattice) (v : S → ℂ) :
    (∑ x : S, ∑ y : S, star (v x) * (κ' (y.val - x.val) : ℂ) * v y).re ≤
    (∑ x : S, ∑ y : S, star (v x) * (κ (y.val - x.val) : ℂ) * v y).re := by
  let δ := κ - κ'
  have hδ : Summable (fun x => Real.exp (a * latticeSize x) * ‖(δ x : ℂ)‖) := by
    refine (hs.add hs').of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    simp only [δ, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le
  have hnorm {k : Lattice → ℝ} (h : Summable (fun x => Real.exp (a * latticeSize x) * |k x|)) :
      Summable (fun x => |k x|) := by
    refine h.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hcos {k : Lattice → ℝ} (h : Summable (fun x => |k x|)) (p : Fin 2 → ℝ) :
      Summable (fun x => k x * Real.cos (∑ i, p i * (x i : ℝ))) := by
    apply Summable.of_norm
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsymbol (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ Real.pi) : 0 ≤ formSymbol δ p := by
    simp only [formSymbol, δ, Pi.sub_apply, sub_mul]
    rw [(hcos (hnorm hs) p).tsum_sub (hcos (hnorm hs') p)]
    exact sub_nonneg.mpr (hpos p hp)
  have h := convolution_nonneg ha hδ le_rfl (fun x => by simp only [δ, Pi.sub_apply, he, he'])
    hsymbol S v
  simp only [δ, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Complex.sub_re] at h
  exact sub_nonneg.mp h

end SigmaModel.DriftSchur
