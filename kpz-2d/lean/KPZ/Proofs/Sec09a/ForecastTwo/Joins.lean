module

public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Sec09a.SampledInterval.Height
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Cuts and joins at the forecast locations

The cut defect at `k, k+3s` is used in Step 2 of the proof of Lemma 9.11.
At the four cuts `k, k+s, k+2s, k+3s` the bridge density cancels the
free heat kernels in the joining bound used in Step 3 of the proof of Lemma 9.11.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- The four cut times around the three pieces of the forecast. -/
@[expose] public noncomputable def forecastTwo_join_times (N k s : ℝ) : Fin 6 → ℝ :=
  ![0, k, k + s, k + 2 * s, k + 3 * s, N]

private theorem join_times_spaced {N k s : ℝ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hN : k + 3 * s + 2 ≤ N) :
    ∀ j : Fin 5, forecastTwo_join_times N k s j.castSucc + 2 ≤
      forecastTwo_join_times N k s j.succ := by
  intro j
  fin_cases j
  · change 0 + 2 ≤ k
    linarith
  · change k + 2 ≤ k + s
    linarith
  · change k + s + 2 ≤ k + 2 * s
    linarith
  · change k + 2 * s + 2 ≤ k + 3 * s
    linarith
  · exact hN

/-- The logarithmic join ratio for the four cuts at the forecast. -/
@[expose] public noncomputable def forecastTwo_logXi {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) (N k s : ℝ) (ω : Ω) : ℝ :=
  twoEndedHeight η d v ξ 0 N 0 0 ω -
    Real.log (cutMass η d v ξ (forecastTwo_join_times N k s) 0 0 ω).toReal

private theorem log_bridge_density {m : ℕ} (r : Fin (m + 2) → ℝ)
    (hr : ∀ j : Fin (m + 1), r j.castSucc + 2 ≤ r j.succ)
    (hz : r 0 + 2 ≤ r (Fin.last (m + 1))) (x y : Plane) (xs : Fin m → Plane) :
    Real.log (bridgeCutDensity r x y xs) =
      (∑ j : Fin (m + 1), Real.log (heatKernel (r j.succ - r j.castSucc)
        (cutPositions x y xs j.succ - cutPositions x y xs j.castSucc))) -
      Real.log (heatKernel (r (Fin.last (m + 1)) - r 0) (y - x)) := by
  have hp (j : Fin (m + 1)) : 0 < heatKernel (r j.succ - r j.castSucc)
      (cutPositions x y xs j.succ - cutPositions x y xs j.castSucc) :=
    KPZ.Foundations.HeightHeat.kernel_pos (by linarith [hr j]) _
  have hq : 0 < heatKernel (r (Fin.last (m + 1)) - r 0) (y - x) :=
    KPZ.Foundations.HeightHeat.kernel_pos (by linarith) _
  rw [bridgeCutDensity, Real.log_div (Finset.prod_ne_zero_iff.mpr fun j _ => (hp j).ne') hq.ne',
    Real.log_prod (fun j _ => (hp j).ne')]

/-- The join at the prescribed endpoints of the exterior and middle pieces. -/
public theorem forecastTwo_join_lower {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v N k s : ℝ} (hd : 0 < d) (hv : 0 < v) (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hN : k + 3 * s + 2 ≤ N) :
    ∀ᵐ ω ∂P, ∀ x p y : Plane,
      freeHeight η d v ξ 0 k 0 x ω + freeHeight η d v ξ k (k + s) x p ω +
        freeHeight η d v ξ (k + s) (k + 2 * s) p p ω +
        freeHeight η d v ξ (k + 2 * s) (k + 3 * s) p y ω +
        freeHeight η d v ξ (k + 3 * s) N y 0 ω - 4 / 6 +
          forecastTwo_logXi η d v ξ N k s ω ≤ freeHeight η d v ξ 0 N 0 0 ω := by
  let r := forecastTwo_join_times N k s
  have hspace := join_times_spaced hk hs hN
  have htotal : r 0 + 2 ≤ r (Fin.last (4 + 1)) := by
    change (0 : ℝ) + 2 ≤ N
    linarith
  have H := (cutsJoins_partIdentity η d v ⊤ hd hv le_top Ω P ξ hξ 4 (by decide)
    r hspace 0 0).2.2.2
  filter_upwards [H] with ω hw x p y
  let xs : Fin 4 → Plane := ![x, p, p, y]
  have h := hw xs
  rw [log_bridge_density r hspace htotal] at h
  have hsum : (∑ j : Fin 5, freeHeight η d v ξ (r j.castSucc) (r j.succ)
      (cutPositions 0 0 xs j.castSucc) (cutPositions 0 0 xs j.succ) ω) - 4 / 6 +
      forecastTwo_logXi η d v ξ N k s ω ≤ freeHeight η d v ξ 0 N 0 0 ω := by
    simp only [freeHeight, Finset.sum_add_distrib]
    change _ ≤ twoEndedHeight η d v ξ (r 0) (r (Fin.last (4 + 1))) 0 0 ω +
      Real.log (heatKernel (r (Fin.last (4 + 1)) - r 0) ((0 : Plane) - 0))
    have he : forecastTwo_logXi η d v ξ N k s ω =
        twoEndedHeight η d v ξ (r 0) (r (Fin.last (4 + 1))) 0 0 ω -
          Real.log (cutMass η d v ξ r 0 0 ω).toReal := rfl
    rw [he]
    simp only [Nat.cast_ofNat] at h
    linarith only [h]
  let hsVec : Fin 5 → ℝ :=
    ![freeHeight η d v ξ 0 k 0 x ω, freeHeight η d v ξ k (k + s) x p ω,
      freeHeight η d v ξ (k + s) (k + 2 * s) p p ω,
      freeHeight η d v ξ (k + 2 * s) (k + 3 * s) p y ω,
      freeHeight η d v ξ (k + 3 * s) N y 0 ω]
  have hvEq (j : Fin 5) : freeHeight η d v ξ (r j.castSucc) (r j.succ)
      (cutPositions 0 0 xs j.castSucc) (cutPositions 0 0 xs j.succ) ω = hsVec j := by
    fin_cases j <;> rfl
  simp_rw [hvEq] at hsum
  simpa [hsVec, Fin.sum_univ_succ, add_assoc] using hsum

/-- The tail of the logarithmic join ratio for the four forecast cuts. -/
public theorem forecastTwo_join_tail (hb : CutsJoins.partBounds.Stmt)
    (η : Mollifier) {Cw : ℝ} (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
    ∀ {N k s : ℝ}, 2 ≤ k → 2 ≤ s → k + 3 * s + 2 ≤ N →
    ∀ z : ℝ, 0 ≤ z →
      P {ω | z < |forecastTwo_logXi η d v ξ N k s ω|} ≤ ENNReal.ofReal (C * Real.exp (-z / 4)) := by
  obtain ⟨C, hC, h⟩ := hb η Cw hCw
  refine ⟨4 * C, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N k s hk hs hN z hz
  have H := (h d v hw.toWindow ⊤ (by norm_num) le_top Ω P ξ hξ 4 (by decide)
    (forecastTwo_join_times N k s) (join_times_spaced hk hs hN) 0 0).2 z hz
  rw [mul_comm 4 C]
  exact H

/-- The expected absolute defect of the sampled pieces at the two exterior cuts. -/
public theorem forecastTwo_sampled_defect (hdc : CutDefect.Stmt)
    (η : Mollifier) {Cw : ℝ} (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
    ∀ {N k l : ℕ}, 64 ≤ N → 2 ≤ k → k + 2 ≤ l → l + 2 ≤ N →
    let μ := heightSampledLaw η d v P ξ N
    let D (p : Ω × Path) := freeHeight η d v ξ 0 N 0 0 p.1 -
      (freeHeight η d v ξ 0 k 0 (p.2 k) p.1 +
       freeHeight η d v ξ k l (p.2 k) (p.2 l) p.1 +
       freeHeight η d v ξ l N (p.2 l) 0 p.1)
    Integrable D μ ∧ (∫ p, |D p| ∂μ) ≤ C * Real.log N := by
  obtain ⟨C, hC, h⟩ := hdc η Cw hCw
  refine ⟨C * 2, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N k l hN hk hl hkN μ D
  let r : Fin 4 → ℝ := ![0, k, l, N]
  have hr (j : Fin 3) : r j.castSucc + 2 ≤ r j.succ := by
    fin_cases j
    · change 0 + 2 ≤ (k : ℝ)
      simpa only [zero_add] using (show (2 : ℝ) ≤ k by exact_mod_cast hk)
    · change (k : ℝ) + 2 ≤ l
      exact_mod_cast hl
    · change (l : ℝ) + 2 ≤ N
      exact_mod_cast hkN
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  obtain ⟨_, hint, hbd⟩ := h Ω P ξ hξ d v hw N hN 2 r rfl rfl hr
  have hpos := SampledIntervalProof.sampled_cut_positions (η := η) (N := (N : ℝ)) hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise r
    rfl rfl (Fin.strictMono_iff_lt_succ.mpr fun j => by linarith [hr j]) hn
  have hpinned : ∀ᵐ p ∂μ, p.2 0 = 0 ∧ p.2 N = 0 := by
    filter_upwards [hpos] with p hp
    exact ⟨(hp 0).symm, (hp (Fin.last 3)).symm⟩
  have heq : D =ᵐ[μ] fun p => freeHeight η d v ξ 0 N 0 0 p.1 -
      ∑ j : Fin 3, freeHeight η d v ξ (r j.castSucc) (r j.succ)
        (p.2 (r j.castSucc)) (p.2 (r j.succ)) p.1 := by
    filter_upwards [hpinned] with p hp
    rw [Fin.sum_univ_three]
    change D p = freeHeight η d v ξ 0 N 0 0 p.1 -
      (freeHeight η d v ξ 0 k (p.2 0) (p.2 k) p.1 +
       freeHeight η d v ξ k l (p.2 k) (p.2 l) p.1 +
       freeHeight η d v ξ l N (p.2 l) (p.2 N) p.1)
    rw [hp.1, hp.2]
  refine ⟨hint.congr heq.symm, ?_⟩
  exact (integral_congr_ae (heq.fun_comp abs)).trans_le hbd

end KPZ
