module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.P1.Gibbs
import Phi44.Proofs.S9.Flow.TunedScore
import Phi44.Proofs.S9.Flow.TrialLimits
import Phi44.Proofs.S9.Flow.FittedPassage
import Phi44.Proofs.S9.Flow.CovarianceEntries
import Phi44.Proofs.S7.Convex.Envelope

/-!
# Positive-level coordinate limits

The standing fit assumptions give a positive reference mass on each
finite torus. The score limit and the reference trial limits then give
existence of both coordinate limits at a fixed positive level.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Matrix NNReal Topology

namespace Phi44.Proofs

/-- Steps 2 and 3 of Proposition 9.5 at any fixed positive level, with
the uniform estimates supplied by the tuned window. -/
public theorem criticalFlow_positiveLevel_limit {b Q : ℕ} [NeZero b] [NeZero Q]
    (hb : 3 ≤ b) (ho : Odd b) {θ g : ℝ} (hθ : θ ≤ 1) (hRatio : IsDepthRatio b θ Q)
    (hg : 0 < g) (m : ℕ) (lam ν r g' : ℕ → ℝ)
    (hChain : LevelLawChain.Stmt) (hRef : GaussianReference.Stmt) (hAlias : GaussianReference.alias.Stmt)
    (hTotals : ReferenceTotals.partRef.Stmt) {ρ : Measure Field}
    (hSpin : ConvergesLocallyWithMoments
      (fun M => torusLaw (levelSide Q b M 0) (spinLaw b Q M (lam M) g)) ρ)
    {C R R₄ S : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) (hR : 0 < R) (hR₄ : 0 < R₄)
    (hMom : ∀ M, m + 1 ≤ M → SubGaussianMoments b Q M S (lam M) g M)
    (hData : ∀ M, m + 1 ≤ M →
      let N := levelSide Q b M (m + 1)
      let H := flowEnergy b Q M (lam M) g (m + 1)
      let t := schedAt b M θ (m + 1)
      IsCoords b (m + 1) N θ t H (ν M) (r M) (g' M) ∧
      (∀ z x y, |hessian H z x y| ≤ C * Real.exp (-R * torusDist x y)) ∧
      (∀ i j, ∃ E, ∀ z, |derivEntry 3 H z ![i, j, 0]| ≤ E) ∧
      (∀ z xs, |derivEntry 4 H z xs| ≤ C * env R₄ 1 xs) ∧
      (∀ x ∈ Icc (1 / 2 : ℝ) 2, ∀ y ∈ Icc (1 / 2 : ℝ) 2, x ≤ y →
        (1 / 2 : ℝ) * (y - x) ≤ coordPsi b (m + 1) N t H y - coordPsi b (m + 1) N t H x)) :
    (∃ l : ℝ, Tendsto ν atTop (𝓝 l)) ∧ ∃ l : ℝ, Tendsto g' atTop (𝓝 l) := by
  let : MeasurableSpace (lp (fun _ : Site => ℝ) 1) := borel (lp (fun _ : Site => ℝ) 1)
  let : BorelSpace (lp (fun _ : Site => ℝ) 1) := ⟨rfl⟩
  let D (n : ℕ) := n + (m + 1)
  have hD : Tendsto D atTop atTop := tendsto_add_atTop_nat _
  have hm (n : ℕ) : m + 1 ≤ D n := Nat.le_add_left _ _
  let N (n : ℕ) := levelSide Q b (D n) (m + 1)
  let t (n : ℕ) := schedAt b (D n) θ (m + 1)
  let H (n : ℕ) := flowEnergy b Q (D n) (lam (D n)) g (m + 1)
  have hCoords (n : ℕ) := (hData (D n) (hm n)).1
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < b by omega)).comp ((tendsto_sub_atTop_nat (m + 1)).comp hD))
    exact Nat.le_mul_of_pos_left _ (NeZero.pos Q)
  have hN' : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  have hEven (n : ℕ) : Even (N n) := hRatio.2.2.1.mul_right _
  have ht (n : ℕ) : t n ∈ Ioc (0 : ℝ) 1 :=
    ⟨(hCoords n).1.1.1, (hCoords n).1.1.2.trans hθ⟩
  have hMass (n : ℕ) : 1 ≤ t n * (N n : ℝ) ^ 2 := (hCoords n).1.2.1
  have htlim : Tendsto t atTop (𝓝 0) := by
    have hh := ((tendsto_inv_atTop_zero.comp hN').pow 2).const_mul (θ * (Q : ℝ) ^ 2)
    have h' : Tendsto (fun n => (θ * (Q : ℝ) ^ 2) * (N n : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero] using hh
    refine h'.congr fun n => ?_
    have he := criticalFlow_tuned_mass_identity (b := b) (Q := Q) (hm n) θ
    change (N n : ℝ) ^ 2 * t n = _ at he
    have hne : (N n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos (N n))).ne'
    rw [← he, inv_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hne), one_mul]
  have hZero : Tendsto (fun n => ((N n : ℝ) ^ 4 * t n)⁻¹) atTop (𝓝 0) :=
    (criticalFlow_tuned_zeroMode (Q := Q) (show 1 < b by omega) (m + 1) hRatio.1).comp hD
  have href := hRef
  obtain ⟨α, hα, Cref, hCref, hRD⟩ := href
  let a := min (α / 2) R
  have ha : 0 < a := lt_min (by positivity) hR
  have haα : a < α := (min_le_left _ _).trans_lt (by linarith)
  have haR : a ≤ R := min_le_right _ _
  let K := C.toNNReal
  have hK : (K : ℝ) = C := Real.coe_toNNReal C hC
  have hHess (n : ℕ) (z : TorusField (N n)) (x y : TorusSite (N n)) :
      |hessian (H n) z x y| ≤ C * Real.exp (-R * torusDist x y) :=
    (hData (D n) (hm n)).2.1 z x y
  have hH (n : ℕ) : ContDiff ℝ 8 (H n) := (hCoords n).1.2.2.1
  have hH₄ (n : ℕ) : ContDiff ℝ 4 (H n) := (hH n).of_le (by norm_num)
  obtain ⟨hLip, s, hs, _, hSlim⟩ :=
    criticalFlow_tunedScore_limit (show 1 < b by omega) ho hChain hg lam hSpin m hD hm hS
      (fun n => hMom (D n) (hm n)) ha haR
      (fun n => (hH n).of_le (by norm_num)) (fun n => (hCoords n).1.2.2.2.1)
      (K := K) (fun n z x => by simpa only [hK] using hHess n z x 0)
  let C' := max C Cref
  have hC' : 0 ≤ C' := hC.trans (le_max_left _ _)
  have hS0 (n : ℕ) : sitePartial 0 (H n) 0 = 0 := by
    simpa only [lp.coeFn_zero, Pi.zero_apply, zero_div, Pi.zero_def] using (hLip n).2
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := criticalFlow_fittedCoords_limit (m + 1) t H
    (ν ∘ D) (r ∘ D) (g' ∘ D) hCoords (fun n => (hData (D n) (hm n)).2.2.2.2) (fun V v hV hVlim => by
      have hDecay (n : ℕ) (x y : TorusSite (N n)) :
          |(refCov b (m + 1) (N n) (V n) (t n))⁻¹ x y| ≤ C' * Real.exp (-α * torusDist x y) := by
        have hRD' := ((hRD b hb ho).1 (N n) (hEven n) (m + 1) (V n) (hV n) (t n) (ht n)).2.2.2.2.2.1 x y
        refine (le_trans ?_ hRD').trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
      exact criticalFlow_trialLimits (m + 1) hb ho hRef hAlias hTotals hN hEven hV ht hVlim htlim hMass hZero
        ha haα hR hR₄ hC' hDecay H hH₄
        (fun n z x y => (hHess n z x y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
        (fun n => (hData (D n) (hm n)).2.2.1)
        (fun n z xs => ((hData (D n) (hm n)).2.2.2.1 z xs).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (convex_env_nonneg R₄ xs)))
        (fun n => (hLip n).1) hS0 hs.continuous hSlim)
  exact ⟨⟨v, (tendsto_add_atTop_iff_nat (m + 1)).mp hv⟩,
    ⟨u, (tendsto_add_atTop_iff_nat (m + 1)).mp hu⟩⟩

end Phi44.Proofs
