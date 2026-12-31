module

public import SigmaModel.Proofs.Obs.Isometry.Fourier
public import SigmaModel.Proofs.Obs.Isometry.CurlSymbol
import Mathlib.Tactic.Ring

/-!
# Exponential real coefficients for a curl division of a single row (L990–L993).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift MeasureTheory

private theorem coefficient_integrable {a B : ℝ} {f : Momentum → ℂ}
    (ha : 0 < a) (hf : StripSymbol a B f) (z : Lattice) :
    IntegrableOn (fun u : Fin 2 → ℝ =>
      f (realMomentum (fun i => 2 * Real.pi * u i)) *
        latticeWave (-realMomentum (fun i => 2 * Real.pi * u i)) z) unitMomentumCube :=
  (PlaneFourier.proof _ (continuous_on_real ha hf) (periodic_real hf)).1 z

theorem coefficient_forward {a B : ℝ} {f : Momentum → ℂ} (ha : 0 < a)
    (hf : StripSymbol a B f) (i : Fin 2) (z : Lattice) :
    planeCoeff (fun p => forward (realMomentum p) i * f (realMomentum p)) z =
      planeCoeff (fun p => f (realMomentum p)) (z - unitStep i) -
      planeCoeff (fun p => f (realMomentum p)) z := by
  let p (u : Fin 2 → ℝ) := realMomentum (fun i => 2 * Real.pi * u i)
  let k (z : Lattice) (u : Fin 2 → ℝ) := f (p u) * latticeWave (-p u) z
  have he (u : Fin 2 → ℝ) : forward (p u) i * f (p u) * latticeWave (-p u) z =
      k (z - unitStep i) u - k z u := by
    have hw : latticeWave (-p u) (-unitStep i) = phase (p u) i := by
      rw [← wave_neg, neg_neg, wave_step]
      rfl
    simp only [k, sub_eq_add_neg, wave_add, hw, forward, phase]
    ring
  change (∫ u in unitMomentumCube, forward (p u) i * f (p u) *
    latticeWave (-p u) z) = _
  simp_rw [he]
  exact integral_sub (coefficient_integrable ha hf _) (coefficient_integrable ha hf _)

theorem coefficient_subtract {a B C : ℝ} {f g : Momentum → ℂ} (ha : 0 < a)
    (hf : StripSymbol a B f) (hg : StripSymbol a C g) (z : Lattice) :
    planeCoeff (fun p => f (realMomentum p) - g (realMomentum p)) z =
      planeCoeff (fun p => f (realMomentum p)) z -
      planeCoeff (fun p => g (realMomentum p)) z := by
  unfold planeCoeff
  simp only [sub_mul]
  exact integral_sub (coefficient_integrable ha hf z) (coefficient_integrable ha hg z)

theorem wave_shift (f : Lattice → ℝ) (p : Momentum) (i : Fin 2) :
    waveSymbol (fun z => f (z - unitStep i)) p =
      phase p i * waveSymbol f p := by
  unfold waveSymbol
  rw [← (Equiv.addRight (unitStep i)).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro z
  change (f (z + unitStep i - unitStep i) : ℂ) * latticeWave p (z + unitStep i) = _
  rw [add_sub_cancel_right, wave_add, wave_step, phase]
  ring

private theorem summable_shift {f : Lattice → ℝ} {p : Momentum}
    (h : Summable (fun z => ‖(f z : ℂ) * latticeWave p z‖)) (i : Fin 2) :
    Summable (fun z => (f (z - unitStep i) : ℂ) * latticeWave p z) := by
  apply ((Equiv.addRight (unitStep i)).summable_iff).mp
  have he := h.of_norm.mul_right (phase p i)
  convert he using 1
  funext z
  change (f (z + unitStep i - unitStep i) : ℂ) * latticeWave p (z + unitStep i) = _
  rw [add_sub_cancel_right, wave_add, wave_step, phase, mul_assoc]

/-- Division of the discrete divergence-free row, with the coefficient bounds
and the linear comparison estimate on fixed anchors. -/
theorem row_curl_division (a : ℝ) (ha : 0 < a) :
    ∃ (D : (Lattice → Fin 2 → ℝ) → Lattice → ℝ) (b C : ℝ), 0 < b ∧ 0 < C ∧
      (∀ B (R : Lattice → Fin 2 → ℝ),
        (∀ i, FormDistLe (fun z => R z i) 0 a B) →
        (∀ z, R (z - unitStep 0) 0 - R z 0 +
          R (z - unitStep 1) 1 - R z 1 = 0) →
        FormDistLe (D R) 0 b (C * B) ∧ ∀ z,
          R z 0 = D R z - D R (z - unitStep 1) ∧
          R z 1 = D R (z - unitStep 0) - D R z) ∧
      ∀ B (R R' : Lattice → Fin 2 → ℝ),
        (∃ M, ∀ i, FormDistLe (fun z => R z i) 0 a M) →
        (∃ M, ∀ i, FormDistLe (fun z => R' z i) 0 a M) →
        (∀ i, FormDistLe (fun z => R z i) (fun z => R' z i) a B) →
        FormDistLe (D R) (D R') b (C * B) := by
  let r := a / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hra : r < a / 2 := by dsimp [r]; linarith
  obtain ⟨Q, L, hL, hQ, hdiff⟩ := curl_row_division (a / 2) r hr hra
  let b := r / 2
  have hb : 0 < b := half_pos hr
  have hbr : b < r := by dsimp [b]; linarith
  obtain ⟨K, hK, hdec⟩ := StripCoefficientDecay.proof r b hb.le hbr
  let s (R : Lattice → Fin 2 → ℝ) (i : Fin 2) := waveSymbol (fun z => R z i)
  let D (R : Lattice → Fin 2 → ℝ) (z : Lattice) :=
    (planeCoeff (fun p => Q (s R 1) (realMomentum p)) z).re
  have hcoef {B : ℝ} {f : Momentum → ℂ} (hB : 0 ≤ B) (hf : StripSymbol r B f) :
      FormDistLe (fun z => (planeCoeff (fun p => f (realMomentum p)) z).re)
        0 b (K * B) := by
    intro S
    obtain ⟨_, hs, ht⟩ := hdec B hB f hf
    refine (Finset.sum_le_sum fun z _ => ?_).trans
      ((hs.sum_le_tsum _ (fun _ _ => by positivity)).trans ht)
    simp only [Pi.zero_apply, sub_zero]
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (euclNorm_le_size z) hb.le))
      (Complex.abs_re_le_norm _) (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨D, b, K * L, hb, by positivity, ?_, ?_⟩
  · intro B R hR hzero
    have hB : 0 ≤ B := by simpa using hR 0 ∅
    have hs i := (waveSymbol_weighted ha (hR i)).1
    have hcancel (p : Momentum) (hp : p ∈ momentumStrip (a / 2)) :
        forward p 0 * s R 0 p + forward p 1 * s R 1 p = 0 := by
      have h₀ := (waveSymbol_weighted ha (hR 0)).2.1 p hp
      have h₁ := (waveSymbol_weighted ha (hR 1)).2.1 p hp
      let f₀ := fun z => (R (z - unitStep 0) 0 : ℂ) * latticeWave p z
      let f₁ := fun z => (R (z - unitStep 1) 1 : ℂ) * latticeWave p z
      have h₀' : Summable f₀ := summable_shift h₀ 0
      have h₁' : Summable f₁ := summable_shift h₁ 1
      have hsum : (∑' z, (f₀ z - (R z 0 : ℂ) * latticeWave p z +
          f₁ z - (R z 1 : ℂ) * latticeWave p z)) = 0 := by
        have heq (z : Lattice) : f₀ z - (R z 0 : ℂ) * latticeWave p z +
            f₁ z - (R z 1 : ℂ) * latticeWave p z = 0 := by
          have he := congrArg Complex.ofReal (hzero z)
          push_cast at he
          dsimp only [f₀, f₁]
          linear_combination latticeWave p z * he
        simp only [heq, tsum_zero]
      rw [((h₀'.sub h₀.of_norm).add h₁').tsum_sub h₁.of_norm,
        (h₀'.sub h₀.of_norm).tsum_add h₁', h₀'.tsum_sub h₀.of_norm] at hsum
      change waveSymbol (fun z => R (z - unitStep 0) 0) p - s R 0 p +
        waveSymbol (fun z => R (z - unitStep 1) 1) p - s R 1 p = 0 at hsum
      rw [wave_shift (fun z => R z 0) p 0, wave_shift (fun z => R z 1) p 1] at hsum
      change phase p 0 * s R 0 p - s R 0 p + phase p 1 * s R 1 p - s R 1 p = 0 at hsum
      simp only [forward, phase] at hsum ⊢
      linear_combination hsum
    obtain ⟨hQs, hQe⟩ := hQ B (s R 0) (s R 1) hB (hs 0) (hs 1) hcancel
    refine ⟨by simpa only [D, mul_assoc] using hcoef (mul_nonneg hL.le hB) hQs, ?_⟩
    intro z
    have h₀ : (fun p : Fin 2 → ℝ => s R 0 (realMomentum p)) =
        fun p => -(forward (realMomentum p) 1 * Q (s R 1) (realMomentum p)) := by
      funext p
      simpa only [neg_mul] using (hQe (realMomentum p) (real_mem_strip hr p)).1
    have h₁ : (fun p : Fin 2 → ℝ => s R 1 (realMomentum p)) =
        fun p => forward (realMomentum p) 0 * Q (s R 1) (realMomentum p) :=
      funext fun p => (hQe (realMomentum p) (real_mem_strip hr p)).2
    have hc₀ := congrFun (waveSymbol_weighted ha (hR 0)).2.2 z
    have hc₁ := congrFun (waveSymbol_weighted ha (hR 1)).2.2 z
    change planeCoeff (fun p => s R 0 (realMomentum p)) z = _ at hc₀
    change planeCoeff (fun p => s R 1 (realMomentum p)) z = _ at hc₁
    rw [h₀] at hc₀
    rw [h₁, coefficient_forward hr hQs] at hc₁
    have hn (f : (Fin 2 → ℝ) → ℂ) :
        planeCoeff (fun p => -f p) z = -planeCoeff f z := by
      unfold planeCoeff
      simp only [neg_mul, integral_neg]
    rw [hn, coefficient_forward hr hQs] at hc₀
    exact ⟨by
      have h := congrArg Complex.re hc₀
      simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re] at h
      dsimp [D]; linarith only [h],
      by
        have h := congrArg Complex.re hc₁
        simp only [Complex.sub_re, Complex.ofReal_re] at h
        exact h.symm⟩
  · intro B R R' hR hR' hd
    -- Apply the same linear division to the difference of the two symbols.
    obtain ⟨M, hR⟩ := hR
    obtain ⟨M', hR'⟩ := hR'
    have hM : 0 ≤ M := by simpa using hR 0 ∅
    have hM' : 0 ≤ M' := by simpa using hR' 0 ∅
    have hB : 0 ≤ B := by simpa using hd 0 ∅
    have hs := (waveSymbol_weighted ha (hR 1)).1
    have hs' := (waveSymbol_weighted ha (hR' 1)).1
    have hsd : StripSymbol (a / 2) B (fun p => s R 1 p - s R' 1 p) := by
      have he := strip_sub hs hs'
      refine ⟨he.1, he.2.1, ?_⟩
      intro p hp
      have hf : FormDistLe (fun z => R z 1 - R' z 1) 0 a B := by
        simpa only [FormDistLe, Pi.zero_apply, sub_zero] using hd 1
      have hh : s R 1 p - s R' 1 p = waveSymbol (fun z => R z 1 - R' z 1) p := by
        dsimp [s, waveSymbol]
        simp only [Complex.ofReal_sub, sub_mul]
        exact (((waveSymbol_weighted ha (hR 1)).2.1 p hp).of_norm.tsum_sub
          ((waveSymbol_weighted ha (hR' 1)).2.1 p hp).of_norm).symm
      change ‖s R 1 p - s R' 1 p‖ ≤ B
      rw [hh]
      exact (waveSymbol_weighted ha hf).1.2.2 p hp
    have h := hdiff B _ _ ⟨M, hM, hs⟩ ⟨M', hM', hs'⟩ hB hsd
    have he := hcoef (mul_nonneg hL.le hB) h
    have hq₀ : StripSymbol r (L * M) (Q (s R 1)) := by
      -- Use the difference estimate against the zero symbol.
      have hz : StripSymbol (a / 2) 0 (fun _ => (0 : ℂ)) := by simpa using strip_constant _ 0
      have hqz := (hQ 0 _ _ le_rfl hz hz (fun p hp => by simp)).1
      have hh := hdiff M _ _ ⟨M, hM, hs⟩ ⟨0, le_rfl, hz⟩ hM (by simpa using hs)
      simpa only [sub_add_cancel, mul_zero, add_zero] using strip_add hh hqz
    have hq₁ : StripSymbol r (L * M') (Q (s R' 1)) := by
      have hz : StripSymbol (a / 2) 0 (fun _ => (0 : ℂ)) := by simpa using strip_constant _ 0
      have hqz := (hQ 0 _ _ le_rfl hz hz (fun p hp => by simp)).1
      have hh := hdiff M' _ _ ⟨M', hM', hs'⟩ ⟨0, le_rfl, hz⟩ hM' (by simpa using hs')
      simpa only [sub_add_cancel, mul_zero, add_zero] using strip_add hh hqz
    intro S
    have hS := he S
    simp only [Pi.zero_apply, sub_zero] at hS
    change (∑ z ∈ S, Real.exp (b * euclNorm z) *
      |(planeCoeff (fun p => Q (s R 1) (realMomentum p) - Q (s R' 1) (realMomentum p)) z).re|)
      ≤ K * (L * B) at hS
    simp_rw [coefficient_subtract hr hq₀ hq₁, Complex.sub_re] at hS
    simpa only [D, mul_assoc] using hS

end SigmaModel.ObsIsometry
