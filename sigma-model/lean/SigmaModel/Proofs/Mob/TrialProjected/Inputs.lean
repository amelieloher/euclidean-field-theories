module

public import SigmaModel.Proofs.Mob.TrialProjected.Fine
public import SigmaModel.Proofs.Mob.TrialProjected.Envelope
public import SigmaModel.Proofs.Mob.Matrix.Proof
public import SigmaModel.Proofs.Mob.WeakPeriod.Bounds
public import SigmaModel.Proofs.Mob.TrialGradient.Scales
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.WaveScales.Proof
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! MobTrialProjected, L5512 and L5541–L5551. The profile telescope supplies the
difference at twice the moment order; the fine-cell cost uses the matrix estimate. -/

public section

open MeasureTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobTrialProjectedProof

open MobTrialProjectedProof MobTrialGradientProof CostTuples

theorem mean_transfer {n R L j : ℕ} [NeZero R]
    (β : ℝ) (B : ℕ → ℝ) (p : ℝ≥0) (a : Site R R) {C b : ℝ}
    (hC : 0 ≤ C) (hb : 1 ≤ b) (hBj : b ≤ B j)
    (h :
      eLpNorm (fun q : Config (Site R R) n =>
        mobMean (mobAmplitude n β (B j)) (square a (L^j)) q - meanDir q (square a (L^j)))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C/B j) ∧
      eLpNorm (fun q : Config (Site R R) n =>
        meanDir q (square a (L^j)) - mobRightDir a (L^j) q)
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C/Real.sqrt (B j))) :
    eLpNorm (fun q : Config (Site R R) n =>
      mobMean (mobAmplitude n β (B j)) (square a (L^j)) q - meanDir q (square a (L^j)))
      (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (C*mobEpsilon b^2) ∧
    eLpNorm (fun q : Config (Site R R) n =>
      meanDir q (square a (L^j)) - mobRightDir a (L^j) q)
      (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (C*mobEpsilon b) := by
  rw [ENNReal.ofReal_coe_nnreal] at h
  have hsc := finer_error_scales hb hBj
  exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv]; gcongr; exact hsc.1)),
    h.2.trans (ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv]; gcongr; exact hsc.2.1))⟩

theorem profile_sum_le {R S : ℕ} (a : Site R R) (hs : 0 < S) (hR : S ≤ R)
    (b : Site R R → ℂ) {C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ x ∈ square a S, (S : ℝ)*‖b x‖ ≤ C) :
    ∑ x ∈ square a S, ‖b x‖^2 ≤ C^2 := by
  have hS : 0 < (S : ℝ) := by exact_mod_cast hs
  calc
    _ ≤ ∑ _x ∈ square a S, (C/S)^2 := by
      apply Finset.sum_le_sum
      intro x hx
      exact pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ hS).mpr (by
        rw [mul_comm]; exact hb x hx)) 2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, square_card a hR, Nat.cast_pow]
      field_simp

theorem scale_ratio {b b' C β : ℝ} (hβ : 0 < β) (hb : 1 ≤ b) (_hbb : b ≤ b')
    (hC : 0 ≤ C) (hgap : |b'-b| ≤ C*(1+log b)) :
    |(b'/β)/(b/β)-1| ≤ 4*C*mobEpsilon b := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have he : (b'/β)/(b/β)-1 = (b'-b)/b := by field_simp
  rw [he, abs_div, abs_of_pos hb₀]
  have h := (epsilon_bounds hb)
  calc
    _ ≤ C*((1+log b)/b) := by rw [← mul_div_assoc]; gcongr
    _ ≤ 4*C*mobEpsilon b^2 := by nlinarith [mul_le_mul_of_nonneg_left h.2.2.2 hC]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_two]
      exact mul_le_of_le_one_right h.1.le h.2.1

/-- The fine-cell matrix envelope transferred to the stiffness of the wave box. -/
theorem matrix_envelopes (n : ℕ) (hn : 3 ≤ n) :
    ∃ Cmat : ℝ, 0 ≤ Cmat ∧
    ∀ (R L : ℕ) [NeZero R] [NeZero L], 3 ≤ R → ∀ k : ℕ, 2*L^k ≤ R →
    ∀ (ρ : ℝ → ℝ) (c₀ β : ℝ) (B : ℕ → ℝ) (b : ℝ) (a : Site R R)
      (p Ct Cc Cm Cg : ℝ),
    0 < β → 1 ≤ b → b ≤ B k → 2 ≤ p →
    0 ≤ Ct → 0 ≤ Cc → 0 ≤ Cm → 0 ≤ Cg →
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDirection (n := n) (L := L) ρ c₀ B k) →
    (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (MobOffset (L^k)) n),
      mobDirection (L := L) ρ c₀ B k (ambient (rotConfig g q)) =
        g (mobDirection (L := L) ρ c₀ B k (ambient q))) →
    eLpNorm (fun q : Config (Site R R) n =>
      mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a q)) -
        meanDir q (square a (L^k))) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (Cc*(B k)^(-(1:ℝ))) →
    eLpNorm (fun q : Config (Site R R) n =>
      meanDir q (square a (L^k)) - mobRightDir a (L^k) q)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (Cm/Real.sqrt (B k)) →
    eLpNorm (fun q : Config (Site R R) n =>
      mobGram (B k/β) (mobDirection (L := L) ρ c₀ B k) (mobCellSpins a q) -
        mobProjection (mobRightDir a (L^k) q))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (Cg*mobEpsilon (B k)) →
    TraceBound (n := n) β (B k) a (L^k) ((L : ℝ)^k*B k^(-(1:ℝ))) p
      (Ct*mobEpsilon (B k)) →
    MobExteriorBound (n := n) β (square a (L^k)) p
      ((Cmat*(Ct+Cc+Cm+Cg))*mobEpsilon b) fun η E =>
      ∀ A' : Matrix (Fin n) (Fin n) ℝ, A'.transpose = -A' →
        |squareCost β η a (L^k) (β/((L : ℝ)^k*B k^(-(1:ℝ)))^2) A' /
            (B k/β) - ‖Matrix.toEuclideanLin A' (mobRightDir a (L^k) η)‖^2|
            ≤ E*soNormSq A' := by
  obtain ⟨Cmat,hCmat,hmat⟩ := MobMatrix.proof n hn
  refine ⟨Cmat,hCmat,?_⟩
  intro R L _ _ hR k hfit ρ c₀ β B b a' p Ct Cc Cm Cg hβ hb hBk hp hCt hCc hCm hCg
    hy hyrest hcd hcm hcg hct
  have hBkpos : 0 < B k := (zero_lt_one.trans_le hb).trans_le hBk
  have hε := epsilon_bounds hb
  have hsc := finer_error_scales hb hBk
  have hεpos := hε.1
  let δ := (Ct+Cc+Cm+Cg)*mobEpsilon b
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hbound : MobCostDirectionBounds (n := n) (L := L) ρ c₀ β B k a' p δ := by
    refine ⟨hy,hyrest, ?_, ?_⟩
    · have hh := MobWeakPeriod.directionMoment (by linarith : 1 ≤ p)
        (by positivity : 0 ≤ Cc*(B k)^(-(1:ℝ)))
        (by positivity : 0 ≤ Cm/Real.sqrt (B k))
        (fun q : Config (Site R R) n =>
          mobDirection (L := L) ρ c₀ B k (ambient (mobCellSpins a' q)))
        (fun q => meanDir q (square a' (L^k))) (mobRightDir a' (L^k)) hcd hcm
      refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [rpow_neg_one, div_eq_mul_inv]
      have h1 := mul_le_mul_of_nonneg_left hsc.1 hCc
      have h2 := mul_le_mul_of_nonneg_left hsc.2.1 hCm
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hε.2.1 hε.1.le) hCc
      dsimp [δ]
      nlinarith [mul_nonneg hCt hε.1.le, mul_nonneg hCg hε.1.le]
    · refine hcg.trans (ENNReal.ofReal_le_ofReal ?_)
      have := mul_le_mul_of_nonneg_left hsc.2.2 hCg
      dsimp [δ]
      nlinarith [mul_nonneg hCt hε.1.le, mul_nonneg hCc hε.1.le, mul_nonneg hCm hε.1.le]
  let h := (L : ℝ)^k*B k^(-(1:ℝ))
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hh : 0 < h := by dsimp [h]; positivity
  have htrace := MobWeakPeriod.traceEnvelope hn (pow_pos (NeZero.pos L) _) hβ hh a' hct
  have htrδ : MobTraceEnvelope (n := n) β (B k) a' (L^k) h p δ := by
    obtain ⟨G,hm,he,hnorm,ha⟩ := htrace
    refine ⟨G,hm,he,hnorm.trans (ENNReal.ofReal_le_ofReal ?_),ha⟩
    have := mul_le_mul_of_nonneg_left hsc.2.2 hCt
    dsimp [δ]
    nlinarith [mul_nonneg hCc hε.1.le, mul_nonneg hCg hε.1.le, mul_nonneg hCm hε.1.le]
  obtain ⟨G,hm,he,hnorm,ha⟩ := hmat R L hR k hfit ρ c₀ β B a'
    h p δ hβ hBkpos hh hp hδ hbound htrδ
  refine ⟨G,hm,he,hnorm.trans (le_of_eq ?_), ?_⟩
  · congr 1
    dsimp [δ]
    ring
  · filter_upwards [ha] with η he
    exact ⟨he.1,fun A' hA' => he.2 _ (by positivity) le_rfl A' hA'⟩

end SigmaModel.MobTrialProjectedProof

