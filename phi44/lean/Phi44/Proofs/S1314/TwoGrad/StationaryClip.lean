module

public import Phi44.Defs.S12.Tuned
public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44.Proofs.S1314.TwoGrad.PreparedTest
import Phi44.Proofs.S1314.TwoGrad.StationaryGradient
import Phi44.Proofs.S1314.TwoGrad.RareEventClip
import Phi44.Proofs.S1314.TwoGrad.TransferNorms

/-!
# Uniform clipping of the stationary test

The clipping threshold in line 5258 is the inverse square
of the level torus side times the inverse sixth power of
the running coupling. Translation invariance gives the
volume-independent probability in line 5260.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.TwoGrad

private theorem torus_card_real (L : ℕ) [NeZero L] : (Fintype.card (TorusSite L) : ℝ) = (L : ℝ)^4 := by
  simp [TorusSite, Fintype.card_pi, ZMod.card]

private theorem sq_scaled_norm_le {s V K : ℝ} (hs : 0 ≤ s) (hV : 0 ≤ V)
    (h : Real.sqrt s * Real.sqrt V ≤ K) : s * V ≤ K^2 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rwa [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hV] at hh

/-- The field used in Steps 3–7 is real, smooth and uniformly bounded.
The smoothing tolerance is arbitrary, and the clipped part is
confined to events with the probability in line 5260. -/
public theorem stationary_clipped_test :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {H : TorusField L → ℝ}
    (_hH : Continuous H) (_hSym : IsLatticeSymmetric H) (_hD : HasGibbsDensity H)
    {f : TorusField L → ℂ} {v : TorusField L → TorusSite L → ℂ}
    (_hf : InSector (gibbsLaw H) 0 f) (_hGrad : IsWeakGrad (gibbsLaw H) f v)
    (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (_hU : ∀ i, IsWeakGrad (gibbsLaw H) (fun φ => v φ i) (fun φ x => U φ i x))
    (_hr : ∀ i, ∀ᵐ φ ∂gibbsLaw H, (v φ i).im = 0)
    (_hR : ∀ i x, ∀ᵐ φ ∂gibbsLaw H, (U φ i x).im = 0),
    ∀ {σ gm K B ε : ℝ}, 0 < σ → 0 < gm → 0 < K → 0 < ε →
    let μ := gibbsLaw H
    Real.sqrt σ * Real.sqrt (sqNormField μ v).toReal ≤ K →
    (∑ i, (sqNormField μ (fun φ x => U φ i x)).toReal) ≤ B →
    ∃ (q w : TorusField L → TorusSite L → ℂ) (E : TorusSite L → Set (TorusField L)),
      (∀ i, MeasurableSet (E i)) ∧ (∀ i, MemLp (fun φ => q φ i) 2 μ) ∧
      (∀ i, ContDiff ℝ ∞ (fun φ => w φ i)) ∧
      (∀ i, IsWeakGrad μ (fun φ => w φ i) (classicalGrad fun φ => w φ i)) ∧
      (∀ φ i, (w φ i).im = 0 ∧ ‖w φ i‖ ≤ 2 * gm⁻¹ ^ 6 / (L : ℝ)^2) ∧
      (∀ i φ, φ ∉ E i → q φ i = w φ i) ∧ (∀ i φ, ‖q φ i - w φ i‖ ≤ ‖q φ i‖) ∧
      (∀ i, μ (E i) ≤ ENNReal.ofReal (4 * K^2 * gm^12 / σ)) ∧
      (sqNormField μ (q - v)).toReal ≤ ε ^ 2 ∧
      σ * (sqNormField μ q).toReal ≤ 4 * K ^ 2 ∧
      σ * (sqNormField μ w).toReal ≤ 4 * K ^ 2 ∧
      (∑ i, (sqNormField μ (classicalGrad (fun φ => w φ i))).toReal) ≤ C ^ 2 * (2 * B + 2) := by
  obtain ⟨C,hC,hPrep⟩ := prepare_clipped_test
  refine ⟨C,hC,?_⟩
  intro L _ H hH hSym hD f v hf hGrad U hU hr hR σ gm K B ε hσ hg hK hε μ hv hB
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL
  let a := gm⁻¹ ^ 6 / (L : ℝ)^2
  let s := Real.sqrt σ
  let t := min ε (min 1 (K / s))
  let δ := t / (L : ℝ)^4
  have hs : 0 < s := Real.sqrt_pos.mpr hσ
  have ht₀ : 0 < t := lt_min hε (lt_min zero_lt_one (div_pos hK hs))
  have hδ : 0 < δ := div_pos ht₀ (pow_pos hL₀ _)
  have ht {x : ℝ} : t ≤ x → t^2 ≤ x^2 := fun h => pow_le_pow_left₀ ht₀.le h _
  have hτ : t ≤ K / s := (min_le_right _ _).trans (min_le_right _ _)
  have hts : σ * t ^ 2 ≤ K ^ 2 := by
    have hh := pow_le_pow_left₀ ht₀.le hτ 2
    rw [div_pow, Real.sq_sqrt hσ.le] at hh
    exact (le_div_iff₀' hσ).mp hh
  have hδEq : (L : ℝ)^4 * δ^2 = t^2 / (L : ℝ)^4 := by
    dsimp only [δ]
    field_simp
  have hδ₂ : (L : ℝ)^4 * δ^2 ≤ t^2 := by
    rw [hδEq]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ hL)
  have hδ₁ : δ^2 ≤ t^2 / (L : ℝ)^4 := by
    rw [← hδEq]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hL)
  obtain ⟨q,w,E,hE,hq,hwD,hw,hwr,hqw,hqb,hProb,hApprox,hqN,hwN,hGN⟩ :=
    hPrep hH hD v U hU hr hR (by dsimp only [a]; positivity : 0 < a) hδ
  refine ⟨q,w,E,hE,hq,hwD,hw,?_,hqw,hqb,?_,?_,?_,?_,?_⟩
  · intro φ i
    exact ⟨(hwr φ i).1, (hwr φ i).2.trans_eq (by dsimp only [a]; ring)⟩
  · intro i
    have hcomp := stationary_gradient_component_le hH hSym hD hf hGrad i
    have hV := sq_scaled_norm_le hσ.le ENNReal.toReal_nonneg hv
    have hD' : δ ^ 2 ≤ K ^ 2 / σ / (L : ℝ)^4 :=
      hδ₁.trans (div_le_div_of_nonneg_right ((le_div_iff₀' hσ).mpr hts) (by positivity))
    have hT : (sqNorm μ (fun φ => v φ i)).toReal ≤ K ^ 2 / σ / (L : ℝ)^4 :=
      hcomp.le.trans (div_le_div_of_nonneg_right ((le_div_iff₀' hσ).mpr hV) (by positivity))
    refine (hProb i).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (4 * (K ^ 2 / σ / (L : ℝ)^4)) / a ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hD', hT]) (sq_nonneg _)
      _ = _ := by dsimp only [a]; field_simp
  · rw [torus_card_real] at hApprox
    exact hApprox.trans (hδ₂.trans (ht (min_le_left _ _)))
  · rw [torus_card_real] at hqN
    have hV := sq_scaled_norm_le hσ.le ENNReal.toReal_nonneg hv
    have hh := mul_le_mul_of_nonneg_left hqN hσ.le
    have ht' := mul_le_mul_of_nonneg_left hδ₂ hσ.le
    nlinarith only [hh, hV, ht', hts]
  · have hV := sq_scaled_norm_le hσ.le ENNReal.toReal_nonneg hv
    rw [torus_card_real] at hqN
    have hh := mul_le_mul_of_nonneg_left (hwN.trans hqN) hσ.le
    have ht' := mul_le_mul_of_nonneg_left hδ₂ hσ.le
    nlinarith only [hh, hV, ht', hts]
  · rw [torus_card_real] at hGN
    have hd : (L : ℝ)^4 * (L : ℝ)^4 * δ^2 = t^2 := by
      dsimp only [δ]
      field_simp
    refine hGN.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have ht' := ht ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith only [hB, ht', hd]

end Phi44.Proofs.TwoGrad
