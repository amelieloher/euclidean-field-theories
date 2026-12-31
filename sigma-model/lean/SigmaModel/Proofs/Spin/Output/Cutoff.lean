module

public import SigmaModel.Statements.Spin.Output
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import SigmaModel.Proofs.Spin.Cutoff.Profile

/-!
# Cutting off the prediction in SpinOutputRegular

Paper 1, L5212 and L5218. The cutoff preserves the bound on values and adds
one product-rule term to the bound on site derivatives.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.SpinOutput

open Bg SpinCutoffBounds

private theorem rotation_preserves_cutoff {S : Finset Lattice} {n : ℕ} (b : ℝ)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config S n) :
    spinChordCutoff (descendingCutoff 1 2) b (ambientConfig (rotConfig R q)) =
      spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) := by
  unfold spinChordCutoff
  apply Finset.prod_congr rfl
  intro e _
  simp only [ambientConfig, rotConfig, rotSpin, Subtype.coe_mk, ← map_sub R,
    LinearIsometryEquiv.norm_map]

open Classical in
/-- Multiply a regular prediction on the good window by the output cutoff. -/
theorem cutoff_prediction {S : Finset Lattice} {n l : ℕ} {b M B : ℝ}
    (hM : 0 ≤ M) (hd : 0 < spinNoise b * Real.log b ^ 2)
    {K : ℝ≥0} (hK : LipschitzWith K (descendingCutoff 1 2))
    (F : (S → Amb n) → Tensor n l) (hF : SpinTestNear b F)
    (heq : ∀ (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config S n), spinGood b 3 q →
      F (ambientConfig (rotConfig R q)) = tensorRot R (F (ambientConfig q)))
    (hnorm : ∀ q : Config S n, spinGood b 3 q → ‖F (ambientConfig q)‖ ≤ M)
    (hderiv : ∀ (q : Config S n), spinGood b 3 q → ∀ (y : S) (v : Amb n),
      ‖v‖ ≤ 1 → inner ℝ (q y : Amb n) v = 0 →
      ‖fderiv ℝ F (ambientConfig q) (Pi.single y v)‖ ≤ B) :
    let χ := descendingCutoff 1 2
    let G := fun p => spinChordCutoff χ b p • F p
    SpinCOne G ∧ SpinTensorEquivariant G ∧
    ∀ q : Config S n,
      G (ambientConfig q) =
        (if spinGood b 3 q then spinChordCutoff χ b (ambientConfig q) • F (ambientConfig q)
          else 0) ∧
      ‖G (ambientConfig q)‖ ≤ M ∧
      ∀ y, spinSiteDeriv G q y ≤
        ENNReal.ofReal (B + 2 * (K : ℝ) * M * (spinBonds S).card /
          (spinNoise b * Real.log b ^ 2)) := by
  classical
  intro χ G
  obtain ⟨_, _, H⟩ := RescaledCutoff.proof 0
  obtain ⟨hχ, hχrange, hχone, hχzero, _⟩ := H 1 2 (by norm_num)
  have hs : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  let c := spinChordCutoff (S := S) (n := n) χ b
  have hc := cutoff_smooth (S := S) (n := n) (b := b) hs hχone
  refine ⟨cutoff_test_smooth hc hχzero hd hF, ?_, ?_⟩
  · intro R q
    change c (ambientConfig (rotConfig R q)) • F (ambientConfig (rotConfig R q)) =
      tensorRot R (c (ambientConfig q) • F (ambientConfig q))
    rw [show c (ambientConfig (rotConfig R q)) = c (ambientConfig q) from
      rotation_preserves_cutoff b R q]
    by_cases hq : spinGood b 3 q
    · rw [heq R q hq]
      ext j
      simp [tensorRot, PiLp.smul_apply, Finset.mul_sum, mul_assoc]
    · simp only [spinGood, not_forall, not_le] at hq
      obtain ⟨e, he, hle⟩ := hq
      have hlt : 2 * (spinNoise b * Real.log b ^ 2) <
          ‖ambientConfig q e.2 - ambientConfig q e.1‖ := by
        change _ < ‖(q e.2 : Amb n) - q e.1‖
        linarith only [hd, hle]
      have hz := (cutoff_eventually_zero hχzero hd he hlt).eq_of_nhds
      rw [show c (ambientConfig q) = 0 from hz, zero_smul, zero_smul]
      change (0 : Tensor n l) = tensorRot R 0
      ext j
      simp [tensorRot]
  · intro q
    by_cases hq : spinGood b 3 q
    · rw [ite_eq_left hq]
      have hr := cutoff_range (b := b) hχrange (ambientConfig q)
      refine ⟨rfl, ?_, ?_⟩
      · rw [show G (ambientConfig q) = c (ambientConfig q) • F (ambientConfig q) by rfl,
          norm_smul, Real.norm_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (hnorm q hq)
      · intro y
        refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
        obtain ⟨U, hU, hF, hmem⟩ := hF
        have hFd := (hF.contDiffAt (hU.mem_nhds (hmem q hq))).differentiableAt (by norm_num)
        have hcd := hc.differentiable (by norm_num) (ambientConfig q)
        rw [fderiv_fun_smul hcd hFd, add_apply,
          smul_apply, ContinuousLinearMap.smulRight_apply]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg hr.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (hderiv q hq y v hv ht)
        · rw [norm_smul]
          have hk := cutoff_differential_le hK hs hχone hχrange hd
            (ambientConfig q) (Pi.single y v)
          rw [Pi.norm_single] at hk
          calc
            _ ≤ ((spinBonds S).card * (2 * (K : ℝ) * ‖v‖ /
                (spinNoise b * Real.log b ^ 2))) * M :=
              mul_le_mul hk (hnorm q hq) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) hd.le))
            _ ≤ _ := by
              rw [show 2 * (K : ℝ) * M * (spinBonds S).card / (spinNoise b * Real.log b ^ 2) =
                  ((spinBonds S).card * (2 * (K : ℝ) * 1 /
                    (spinNoise b * Real.log b ^ 2))) * M by ring]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hv (by positivity)) hd.le) (Nat.cast_nonneg _)) hM
    · rw [ite_eq_right hq]
      simp only [spinGood, not_forall, not_le] at hq
      obtain ⟨e, he, hle⟩ := hq
      have hlt : 2 * (spinNoise b * Real.log b ^ 2) <
          ‖ambientConfig q e.2 - ambientConfig q e.1‖ := by
        change _ < ‖(q e.2 : Amb n) - q e.1‖
        linarith only [hd, hle]
      have hz : c =ᶠ[𝓝 (ambientConfig q)] 0 := cutoff_eventually_zero hχzero hd he hlt
      have hG : G =ᶠ[𝓝 (ambientConfig q)] 0 := hz.mono fun p hp => by
        change c p • F p = 0
        rw [show c p = 0 from hp, zero_smul]
      have hG₀ : G (ambientConfig q) = 0 := hG.eq_of_nhds
      refine ⟨hG₀, ?_, ?_⟩
      · simpa only [hG₀, norm_zero] using hM
      · intro y
        have hG' : fderiv ℝ G (ambientConfig q) = 0 :=
          ((hasFDerivAt_const (0 : Tensor n l) (ambientConfig q)).congr_of_eventuallyEq hG).fderiv
        change spinSiteDeriv G q y ≤ _
        refine iSup_le fun v => iSup_le fun _ => iSup_le fun _ => ?_
        rw [hG']
        simp

end SigmaModel.SpinOutput
