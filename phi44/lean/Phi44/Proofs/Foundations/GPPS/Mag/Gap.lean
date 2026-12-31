module

public import Phi44.Proofs.Foundations.GPPS.Mag.Spins
public import Phi44.Proofs.Foundations.GPPS.Perc.Pairing
import Phi44.Proofs.Foundations.GPPS.Perc.Spins
import Phi44.Proofs.Foundations.GPPS.Limit.Box

/-! # The uniform sourced mass gap in GPPS (6.1) -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSPerc

@[expose] public noncomputable def badPairing (U : Finset Site) (A : Moment Site)
    (q : TangledPair Site) : ℝ≥0∞ := by
  classical
  exact if TangledPairing U false 0 A (uncolouredGraph U true q A 0).adj then 0 else 1

@[expose] public noncomputable def mixedNormalizer (g lam : ℝ) (r : ℕ) : ℝ≥0∞ :=
  let U := box r
  let K := latticeCoupling U (plusBoundary r)
  currentMass g lam U true K 0 * currentMass g lam U false K 0

/-- Normalized version of (6.1), with the ordinary pairing test. -/
public theorem normalized_gap (he : GPPSCurrentExpansion.Stmt) (hs : GPPSTangledSwitching.Stmt)
    {g lam : ℝ} (hg : 0 < g) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {r : ℕ} {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    let A := pairMoment x y
    (tangledSum g lam ρ U U true false K A 0 (badPairing U A) /
      mixedNormalizer g lam r).toReal =
        (∫ φ, φ x * φ y ∂specification g lam 0 U (plusBoundary r)) -
        (∫ φ, φ x * φ y ∂boxGibbs g lam r) := by
  classical
  intro U K A
  have hoff : ∀ z ∉ U, A z = 0 :=
    fun z hz => pairMoment_zero (fun e => hz (e.symm ▸ hx)) (fun e => hz (e.symm ▸ hy))
  have hEven : Even (∑ z ∈ U, A z) := by
    change Even (∑ z ∈ U, pairMoment x y z)
    rw [pairMoment_sum hx hy]
    decide
  have hg' := mixed_mass_gap he hs hg hρ U K A hoff hEven
  dsimp only at hg'
  rw [← plus_current_ratio he hg hx hy, ← free_current_ratio he hg (plusBoundary r) hx hy]
  let a := (currentMass g lam U true K 0).toReal
  let b := (currentMass g lam U false K 0).toReal
  have h0 (ghost : Bool) : 0 < (currentMass g lam U ghost K 0).toReal := by
    have hh := (he g hg lam).2.2.1 Site U ghost K A
    exact ENNReal.toReal_pos hh.2.2.1.ne' hh.2.2.2.1.ne
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, mixedNormalizer, U, K, A] at hg' ⊢
  rw [show (tangledSum g lam ρ (box r) (box r) true false
      (latticeCoupling (box r) (plusBoundary r)) (pairMoment x y) 0
      (badPairing (box r) (pairMoment x y))).toReal = _ from hg']
  change (_ * b - a * _) / (a * b) = _ / a - _ / b
  have ha : a ≠ 0 := (h0 true).ne'
  have hb : b ≠ 0 := (h0 false).ne'
  field_simp [ha, hb]

/-- If the plus/free limiting correlation has a strict gap, the weighted
sourced event in (6.1) has a uniform positive lower bound. -/
public theorem eventual_normalized_gap (he : GPPSCurrentExpansion.Stmt)
    (hs : GPPSTangledSwitching.Stmt) {g lam : ℝ} (hg : 0 < g)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hν : IsFreeState g lam ν) (x y : Site)
    (hGap : (∫ φ, φ x * φ y ∂ν) < ∫ φ, φ x * φ y ∂γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop,
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      let A := pairMoment x y
      c < (tangledSum g lam ρ U U true false K A 0 (badPairing U A) /
        mixedNormalizer g lam r).toReal := by
  let d := (∫ φ, φ x * φ y ∂γ) - (∫ φ, φ x * φ y ∂ν)
  have hd : 0 < d := sub_pos.mpr hGap
  refine ⟨d / 2, by positivity, ?_⟩
  have ht := (two_point_moments hγ x y).2.sub (two_point_moments hν.2 x y).2
  have hb := ht.eventually (lt_mem_nhds (show d / 2 < d by linarith))
  filter_upwards [eventually_mem_box x, eventually_mem_box y, hb] with r hx hy hr
  dsimp only
  rwa [normalized_gap he hs hg hρ hx hy]

end Phi44.Proofs.GPPSMag
