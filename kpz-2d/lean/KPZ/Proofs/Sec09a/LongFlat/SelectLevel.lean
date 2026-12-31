module

public import KPZ.Proofs.Sec09a.LongFlat.RunTelescope
public import KPZ.Proofs.Sec09a.LongFlat.CandidateFamily
public import KPZ.Proofs.Sec09a.LongFlat.CandidateMeshes
import KPZ.Proofs.Sec09a.LongFlat.Passages
import KPZ.Proofs.Sec09a.LongFlat.LocalMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selection from the retained passage family

The comparison between total available length and total neighbouring information in
Step 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

/-- A common observation with the estimates of Steps 4 and 5 contains a level. -/
theorem selectLevel {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {Cw ε δ H h d v C : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    {T r i₀ n : ℕ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hw : TwoSidedWindow Cw d v) (hT : 64 ≤ T) (hh : 256 ≤ H)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 0 < C) (hsmall : (C + 84) * δ < 0.1 * ε)
    (obs : ObservationBounds η d v P ξ δ (ε / 2) H T r i₀ h) :
    let N := r * T
    let t := levelPassages η d v P ξ r T h
    let S := retainedPassages t n ε
    64 ≤ t 0 → (n : ℝ) ≤ δ * Real.log T →
    0.1 * Real.log T ≤ ∑ j ∈ S, flatPassageLength t j →
    (∀ j ∈ S, IsLevelBase η Cw ε P ξ d v N (t (j + 1)) (t j / 16) (passageHeight h (j + 1))
      (flatPassageLength t j)) →
    (∀ past : Bool,
      (∀ k ∈ Finset.Ico (centralStart N) (centralStart N + centralLength N),
        meshSideInfo η d v P ξ N i₀ past k ≠ ⊤) ∧
      runAverage (centralStart N) (centralLength N) (fun k => (meshSideInfo η d v P ξ N i₀ past k).toReal)
        ≤ 7 * δ * Real.log T) →
    (∀ s a : ℕ, ∀ b ℓ : ℝ, 64 ≤ N → 0 ≤ levelMeshCoarse s b ℓ →
      IsLevelBase η Cw ε P ξ d v N s a b ℓ →
      let Q := heightSampledLaw η d v P ξ N
      let u := levelSbar s ℓ
      let f := levelMeshFine s b
      let c := levelMeshCoarse s b ℓ
      neighbourInfoPast η d v P ξ N u f c + neighbourInfoFuture η d v P ξ N s u f c ≤
        ENNReal.ofReal C + ennRunAverage (centralStart N) (shortLength N) (sideMeshResidual Q ξ N true f c) +
          ennRunAverage (centralStart N + s) (shortLength N) (sideMeshResidual Q ξ N false f c)) →
    ∃ (s a : ℕ) (b ℓ : ℝ), IsLevel η Cw ε P ξ d v N s a b ℓ := by
  intro N t S ht hcard hlen hbase hInfo hNeighbour
  have hN : 64 ≤ N := hT.trans (by
    simpa only [N, one_mul] using Nat.mul_le_mul_right T obs.start_pos)
  have hTlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  let Q := heightSampledLaw η d v P ξ N
  have : IsProbabilityMeasure Q := (heightSampledLawProb (η := η) hw.d_pos hw.v_pos.le hξ
    (by exact_mod_cast (show 2 ≤ N by omega))).1
  let s (j : ℕ) := t (j + 1)
  let a (j : ℕ) := t j / 16
  let b (j : ℕ) := passageHeight h (j + 1)
  let L (j : ℕ) := flatPassageLength t j
  let u (j : ℕ) := levelSbar (s j) (L j)
  let f (j : ℕ) := levelMeshFine (s j) (b j)
  let c (j : ℕ) := levelMeshCoarse (s j) (b j) (L j)
  have hh₀ : 0 < h := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans obs.height_ge)
  have htmono : Monotone t := levelPassages_mono η d v P ξ r T hh₀.le
  have hcap (j : ℕ) : s j ≤ N := (cappedPassage_le_cap _ _ _).trans
    (passageCap_le_time (by omega : 1 ≤ T))
  have hb (j : ℕ) : 16 * h ≤ b j := by
    exact mul_le_mul_of_nonneg_right
      (by simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (by omega : 1 ≤ j + 1)))
      hh₀.le
  have hmesh (j : ℕ) (hj : j ∈ S) : (i₀ : ℤ) ≤ f j ∧ f j ≤ c j := by
    have hlow := observationMesh_le_fine hδ hδ₁ hh obs (hcap j) (hb j) (hbase j hj)
    obtain ⟨_, _, _, _, hs, _, hb₁, hL, _⟩ := hbase j hj
    exact ⟨hlow, meshFine_le_coarse (lt_of_lt_of_le (by decide : 0 < 4) hs)
      (by linarith) ((one_div_pos.mpr hε).le.trans hL)⟩
  have hdisj (i : ℕ) (_hi : i ∈ S) (j : ℕ) (_hj : j ∈ S) (hij : i + 2 ≤ j) :
      c i ≤ f j := candidateMeshes_disjoint htmono (by omega) hh₀ hij
  have hu (j : ℕ) (hj : j ∈ S) : 16 * s j ≤ N := by
    have H := hbase j hj
    obtain ⟨_, _, _, _, _, _, _, hL, _, _, _, _, _, _, hshort, _, _⟩ := H
    have hsu : s j ≤ u j := levelSbar_ge ((one_div_pos.mpr hε).le.trans hL)
    have huR : (u j : ℝ) ≤ (1 / 16 : ℝ) * N :=
      hshort.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    exact (Nat.mul_le_mul_left _ hsu).trans (by
      exact_mod_cast (show 16 * (u j : ℝ) ≤ N by linarith))
  let Z (past : Bool) (j : ℕ) := ennRunAverage
    (centralStart N + (if past then 0 else s j)) (shortLength N)
    (sideMeshResidual Q ξ N past (f j) (c j))
  have hZ (past : Bool) : ∑ j ∈ S, Z past j ≤ ENNReal.ofReal (42 * δ * Real.log T) := by
    obtain ⟨hfinite, hI⟩ := hInfo past
    have hcentral : 0 < centralLength N := by
      have := (centralForecastRun N hN).2.1
      omega
    have hsum := sumShortResiduals hξ.toIsWhiteNoise Q N hN S
      (fun j => if past then 0 else s j) f c i₀ past
      (fun j hj => by cases past <;> first | exact hu j hj | simp) hmesh hdisj
    change ∑ j ∈ S, Z past j ≤ 6 * ennRunAverage (centralStart N) (centralLength N)
      (meshSideInfo η d v P ξ N i₀ past) at hsum
    refine hsum.trans ?_
    rw [ennRunAverage_toReal hcentral hfinite]
    calc
      _ ≤ 6 * ENNReal.ofReal (7 * δ * Real.log T) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hI)
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat (n := 6), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
        congr 1
        ring
  let W (j : ℕ) := neighbourInfoPast η d v P ξ N (u j) (f j) (c j) +
    neighbourInfoFuture η d v P ξ N (s j) (u j) (f j) (c j)
  have hW (j : ℕ) (hj : j ∈ S) : W j ≤ ENNReal.ofReal C + Z true j + Z false j := by
    have hi : 0 ≤ c j := (Int.natCast_nonneg i₀).trans ((hmesh j hj).1.trans (hmesh j hj).2)
    simpa only [W, Z, ↓reduceIte, Nat.add_zero, Bool.false_eq_true] using
      hNeighbour (s j) (a j) (b j) (L j) hN hi (hbase j hj)
  have hScard : (S.card : ℝ) ≤ δ * Real.log T :=
    (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans_eq (Finset.card_range n))).trans hcard
  have hsum : ∑ j ∈ S, W j ≤ ENNReal.ofReal ((C + 84) * δ * Real.log T) := by
    refine (Finset.sum_le_sum hW).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hconst : (S.card : ℝ≥0∞) * ENNReal.ofReal C ≤ ENNReal.ofReal (C * (δ * Real.log T)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_comm C]; gcongr)
    refine (add_le_add (add_le_add hconst (hZ true)) (hZ false)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  by_contra! hnone
  have hbadsum : ENNReal.ofReal (ε * ∑ j ∈ S, L j) ≤ ∑ j ∈ S, W j := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_le_sum
      intro j hj
      exact le_of_not_ge (fun h => hnone (s j) (a j) (b j) (L j) ⟨hbase j hj, h⟩)
    · exact fun j hj => mul_nonneg hε.le ((one_div_pos.mpr hε).le.trans
        (Finset.mem_filter.1 hj).2.2)
  have hlt : (C + 84) * δ * Real.log T < ε * ∑ j ∈ S, L j :=
    (mul_lt_mul_of_pos_right hsmall hTlog).trans_le (by
      have := mul_le_mul_of_nonneg_left hlen hε.le
      linarith)
  have hp : 0 < ε * ∑ j ∈ S, L j := (by positivity : 0 < (C + 84) * δ * Real.log T).trans hlt
  exact ((ENNReal.ofReal_lt_ofReal_iff hp).2 hlt).not_ge (hbadsum.trans hsum)

end KPZ.LongFlat
