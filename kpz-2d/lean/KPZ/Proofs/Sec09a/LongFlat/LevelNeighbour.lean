module

public import KPZ.Proofs.Sec09a.LongFlat.NeighbourCut
public import KPZ.Proofs.Sec09a.LongFlat.LevelRuns
public import KPZ.Proofs.Sec09a.LongFlat.MeshBudget
public import KPZ.Statements.Sec09a.Levels
public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Sec09a.LongFlat.LocalMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaged information at a candidate level

The use of the sampled-interval and displacement estimates in
Step 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

/-- Mesh residual at a cut for either side of the sampled path. -/
@[expose] noncomputable def sideMeshResidual {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure (Ω × Path)) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (N : ℕ) (past : Bool) (fine coarse : ℤ) (k : ℕ) : ℝ≥0∞ :=
  meshResidual Q (pathNoiseSigma ξ (timeSlab (sideStart k past) (sideEnd N k past))) k fine coarse

/-- Short-run information is bounded by the two residual averages and a constant independent
of the candidate's length, height, and dyadic meshes. -/
theorem levelNeighbourInformation (hsample : SampledInterval.partII.Stmt)
    (hdisp : LevelDisplacement.Stmt) (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ ε : ℝ, ε ≤ ε₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ),
      64 ≤ N → 0 ≤ levelMeshCoarse s b ℓ → IsLevelBase η Cw ε P ξ d v N s a b ℓ →
    let Q := heightSampledLaw η d v P ξ N
    let u := levelSbar s ℓ
    let fine := levelMeshFine s b
    let coarse := levelMeshCoarse s b ℓ
    neighbourInfoPast η d v P ξ N u fine coarse + neighbourInfoFuture η d v P ξ N s u fine coarse ≤
      ENNReal.ofReal C +
        ennRunAverage (centralStart N) (shortLength N) (sideMeshResidual Q ξ N true fine coarse) +
        ennRunAverage (centralStart N + s) (shortLength N) (sideMeshResidual Q ξ N false fine coarse) := by
  obtain ⟨B, hB, hsample⟩ := hsample η Cw hCw
  obtain ⟨ε₁, D, hε₁, hD, hdisp⟩ := hdisp η Cw hCw
  obtain ⟨E, hE, hent⟩ := runDisplacementEntropy
  let c₁ := B + Real.log (1 + 4 * D)
  let c₂ := E + Real.log (5 + 8 * D)
  let c₃ := E + Real.log (5 + 2048 * D)
  have hc₁ : 0 ≤ c₁ := add_nonneg hB.le (Real.log_nonneg (by linarith))
  have hc₂ : 0 ≤ c₂ := add_nonneg hE.le (Real.log_nonneg (by linarith))
  have hc₃ : 0 < c₃ := add_pos_of_pos_of_nonneg hE (Real.log_nonneg (by linarith))
  refine ⟨min ε₁ (1 / 2), 2 * c₁ + 2 * c₂ + c₃, lt_min hε₁ (by norm_num), by linarith, ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hN hi base Q u fine coarse
  have hε₁' := hε.trans (min_le_left _ _)
  have hε₂ := hε.trans (min_le_right _ _)
  obtain ⟨hsu, hu, hu16, hbudget, hcmesh, hfmesh⟩ := levelMeshBudget hε₂ base hi
  have hw := base.2.2.1
  have : IsProbabilityMeasure Q := (heightSampledLawProb (η := η) hw.d_pos hw.v_pos.le hξ
    (by exact_mod_cast (show 2 ≤ N by omega))).1
  let z := centralStart N
  let n := shortLength N
  have hn : 0 < n := shortLength_pos hN
  have hs16 : 16 * s ≤ N := (Nat.mul_le_mul_left _ hsu).trans hu16
  obtain ⟨hmid, hleft, _⟩ := shortCutRun hN hu16
  obtain ⟨_, _, hright⟩ := shortCutRun hN hs16
  obtain ⟨ileft, dleft⟩ := hdisp Ω P ξ hξ ε hε₁' d v N s a b ℓ base u (Or.inr rfl) (z - u) n hleft
  obtain ⟨iright, dright⟩ := hdisp Ω P ξ hξ ε hε₁' d v N s a b ℓ base u (Or.inr rfl) (z + s) n hright
  obtain ⟨imid, dmid⟩ := hdisp Ω P ξ hξ ε hε₁' d v N s a b ℓ base s (Or.inl rfl) z n hmid
  let ip := coarse.toNat
  have hip : (ip : ℤ) = coarse := Int.toNat_of_nonneg hi
  have hcmesh' : ((4 : ℝ) ^ ip)⁻¹ * (u * b) ≤ 4 := by rw [← zpow_natCast, hip]; exact hcmesh
  have hcross {x : ℝ} (hx : x ≤ D * u * b)
      (hx₀ : 0 ≤ x) : B + Real.log (1 + ((4 : ℝ) ^ ip)⁻¹ * x) ≤ c₁ := by
    refine add_le_add le_rfl (Real.log_le_log (by positivity) ?_)
    have hx' := mul_le_mul_of_nonneg_left hx (show 0 ≤ ((4 : ℝ) ^ ip)⁻¹ by positivity)
    have hm := mul_le_mul_of_nonneg_left hcmesh' hD.le
    nlinarith only [hx', hm]
  have hmsd₀ (j : ℕ) : 0 ≤ meanSquaredDisplacement η d v P ξ N j n u := by
    unfold meanSquaredDisplacement runAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have crossL : crossingInfoPast η d v P ξ N (z - u) n u coarse ≤ ENNReal.ofReal c₁ := by
    have hh := (hsample Ω P ξ hξ d v hw N (z - u) n hleft u hu hu16 ip hbudget).2.1
    rw [hip] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (hcross dleft (hmsd₀ _)))
  have crossR : crossingInfoFuture η d v P ξ N (z + s) n u coarse ≤ ENNReal.ofReal c₁ := by
    have hh := (hsample Ω P ξ hξ d v hw N (z + s) n hright u hu hu16 ip hbudget).2.2
    rw [hip] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (hcross dright (hmsd₀ _)))
  let DL (j : ℕ) := discreteEntropy Q (fun p => cutIndex j coarse p - cutIndex (j + u) coarse p)
  let DR (j : ℕ) := discreteEntropy Q (fun p => cutIndex (j + u) coarse p - cutIndex j coarse p)
  let DM (j : ℕ) := discreteEntropy Q (fun p => cutIndex j fine p - cutIndex (j + s) fine p)
  have hentBound {i : ℤ} {j w : ℕ} {L : ℝ} (_hL : 0 ≤ L)
      (hm : ((4 : ℝ) ^ i)⁻¹ * (w * b) ≤ L) (forward : Bool)
      (hwint : ∀ k ∈ Finset.Ico j (j + n),
        Integrable (fun p : Ω × Path => ‖p.2 ((k + w : ℕ) : ℝ) - p.2 k‖ ^ 2) Q)
      (hwd : meanSquaredDisplacement η d v P ξ N j n w ≤ D * w * b) :
      ennRunAverage j n (fun k => discreteEntropy Q (fun p =>
        if forward then cutIndex (k + w) i p - cutIndex k i p
        else cutIndex k i p - cutIndex (k + w) i p)) ≤
      ENNReal.ofReal (E + Real.log (5 + 2 * L * D)) := by
    refine (hent Ω Q j n w i hn hwint (D * w * b) hwd forward).trans (ENNReal.ofReal_le_ofReal ?_)
    refine add_le_add le_rfl (Real.log_le_log ?_ ?_)
    · have hbn : 0 ≤ b := by linarith only [base.2.2.2.2.2.2.1]
      positivity
    · have hD' := mul_le_mul_of_nonneg_right hm hD.le
      nlinarith only [hD']
  have entL : ennRunAverage (z - u) n DL ≤ ENNReal.ofReal c₂ := by
    simpa only [DL, c₂, Bool.false_eq_true, ↓reduceIte, show (2 : ℝ) * 4 = 8 by norm_num] using
      hentBound (by norm_num) hcmesh false ileft dleft
  have entR : ennRunAverage (z + s) n DR ≤ ENNReal.ofReal c₂ := by
    simpa only [DR, c₂, ↓reduceIte, show (2 : ℝ) * 4 = 8 by norm_num] using
      hentBound (by norm_num) hcmesh true iright dright
  have entM : ennRunAverage z n DM ≤ ENNReal.ofReal c₃ := by
    simpa only [DM, c₃, Bool.false_eq_true, ↓reduceIte, show (2 : ℝ) * 1024 = 2048 by norm_num] using
      hentBound (by norm_num) hfmesh false imid dmid
  let XL (j : ℕ) := condMutualInfo Q (fun p => (cutIndex j coarse p, cutIndex (j + u) coarse p))
    (pathNoiseSigma ξ (timeSlab j (↑(j + u)))) (pathNoiseSigma ξ (timeSlab 0 j))
  let XR (j : ℕ) := condMutualInfo Q (fun p => (cutIndex j coarse p, cutIndex (j + u) coarse p))
    (pathNoiseSigma ξ (timeSlab j (↑(j + u)))) (pathNoiseSigma ξ (timeSlab (↑(j + u)) N))
  let RL := sideMeshResidual Q ξ N true fine coarse
  let RR := sideMeshResidual Q ξ N false fine coarse
  have hzu : u ≤ z := by unfold z centralStart; omega
  have hleft' : neighbourInfoPast η d v P ξ N u fine coarse ≤
      ennRunAverage (z - u) n XL + ennRunAverage z n RL + ennRunAverage (z - u) n DL := by
    rw [← ennRunAverage_shift_sub n u hzu XL, ← ennRunAverage_shift_sub n u hzu DL,
      ← ennRunAverage_add, ← ennRunAverage_add]
    unfold neighbourInfoPast
    rw [levelRun_eq_Ico, Nat.card_Ico, Nat.add_sub_cancel_left]
    apply ennRunAverage_mono
    intro k hk
    have ⟨_, hku, _⟩ := shortRun_endpoints hN hu16 hsu hk
    simp only [XL, DL, RL, sideMeshResidual, sideStart, sideEnd, ↓reduceIte, cutIndex, Q]
    rw [show (k - u) + u = k by omega]
    exact pastCutInformation Q hξ.toIsWhiteNoise k u fine coarse
  have hright' : neighbourInfoFuture η d v P ξ N s u fine coarse ≤
      ennRunAverage (z + s) n XR + ennRunAverage (z + s) n RR +
      ennRunAverage (z + s) n DR + ennRunAverage z n DM := by
    rw [← ennRunAverage_shift z n s XR, ← ennRunAverage_shift z n s RR, ← ennRunAverage_shift z n s DR,
      ← ennRunAverage_add, ← ennRunAverage_add, ← ennRunAverage_add]
    unfold neighbourInfoFuture
    rw [levelRun_eq_Ico, Nat.card_Ico, Nat.add_sub_cancel_left]
    apply ennRunAverage_mono
    intro k hk
    have ⟨_, _, hkN⟩ := shortRun_endpoints hN hu16 hsu hk
    simpa only [XR, DR, DM, RR, sideMeshResidual, sideStart, sideEnd, Bool.false_eq_true, ↓reduceIte, cutIndex, Q]
      using futureCutInformation Q hξ.toIsWhiteNoise N k s u hkN fine coarse
  have hsum := add_le_add (hleft'.trans (add_le_add (add_le_add crossL le_rfl) entL))
    (hright'.trans (add_le_add (add_le_add (add_le_add crossR le_rfl) entR) entM))
  refine hsum.trans_eq ?_
  rw [two_mul, two_mul, ENNReal.ofReal_add (by linarith : 0 ≤ c₁ + c₁ + (c₂ + c₂)) hc₃.le,
    ENNReal.ofReal_add (add_nonneg hc₁ hc₁) (add_nonneg hc₂ hc₂),
    ENNReal.ofReal_add hc₁ hc₁, ENNReal.ofReal_add hc₂ hc₂]
  ac_rfl

end KPZ.LongFlat
