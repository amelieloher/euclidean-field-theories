module

public import SigmaModel.Proofs.Spin.Prediction.Global
public import SigmaModel.Proofs.Spin.Prediction.Recursion

/-!
# Estimates on the constructed tests
L3505–L3514 and L3535. A cutoff continuation satisfies the full global
pointwise clauses for all strengths above one fixed threshold.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction
open scoped ENNReal

theorem test_global (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (J C₀ C₁ a B : ℝ)
    (hJ : 1 ≤ J) (hC₀ : 0 < C₀) (ha : 0 < a) (hB : 0 < B) :
    ∃ A b₀ : ℝ, ∃ K : ℕ, 0 < A ∧ 1 < b₀ ∧
    ∀ b ≥ b₀, ∀ o : Lattice, ∀ p : Lattice → ℝ, StarLe a o p B → HasSum p 1 →
      let S := spinWindow o (spinRadius 1 b)
      ∀ Y : S, Y.1 = o → ∀ R : Remainder (n := n) (l := l) Y b J C₀ C₁,
      let G := spinLinear l (spinSharp Y (spinRadius 1 b) p)
      let F := cutoffTest b G R.val
      (∃ U : Set (S → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
        ∀ q : Config S n, ambientConfig q ∈ U) ∧
      ∀ q : Config S n, ‖F (ambientConfig q)‖ ≤ A ∧
        ∀ y : S, spinSiteDeriv F q y ≤ ENNReal.ofReal (A * spinDecay (euclNorm (y.1-o))) ∧
          spinSiteDeriv (F - G) q y ≤ ENNReal.ofReal (A * spinNoise b^2 * (1+Real.log b)^K) := by
  obtain ⟨C, b₁, K, hC, hb₁, hcut⟩ := cutoff_bounds n l hn hl J C₀ hJ hC₀
  obtain ⟨c, D, b₂, hc, hD, hb₂, hlin⟩ := SpinLinear.proof n l hn hl a B ha hB
  obtain ⟨E, hE, hexp⟩ := decay_exp c hc
  obtain ⟨b₃, hb₃, hdecay⟩ := noise_decay_uniform K
  let A := 1 + C + D*E
  let b₀ := max b₁ (max b₂ b₃)
  have h₀ : 1 < b₀ := hb₁.trans_le (le_max_left _ _)
  refine ⟨A, b₀, K, by dsimp [A]; positivity, h₀, ?_⟩
  intro b hb o p hp hm S Y hY R G F
  obtain ⟨⟨U, hU, hUdiff, hmem⟩, hbnd⟩ :=
    hcut b ((le_max_left _ _).trans hb) o Y hY R.val R.near R.equiv R.aligned R.full
  let Rcut := fun q => spinChordCutoff (descendingCutoff 1 2) b q • R.val q
  have hGc : ContDiff ℝ 1 G := spinLinear_smooth (by omega : 2 ≤ n) _
  have hFc : ContDiffOn ℝ 1 F U := by
    change ContDiffOn ℝ 1 (fun q => G q + spinChordCutoff (descendingCutoff 1 2) b q • R.val q) U
    exact hGc.contDiffOn.add hUdiff
  refine ⟨⟨U, hU, hFc, hmem⟩, fun q => ?_⟩
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hdec := hdecay b ((le_max_right _ _).trans ((le_max_right _ _).trans hb)) o Y
  have hnorm : spinNoise b ^ 2 * (1+Real.log b)^K ≤ 1 := by
    simpa [hY, spinDecay, euclNorm] using hdec
  have hGnorm : ‖G (ambientConfig q)‖ ≤ 1 := by
    unfold G spinLinear
    rw [norm_smul, Real.norm_of_nonneg (SelectorFlatDeriv.proof.2.1 _).1]
    exact (mul_le_mul_of_nonneg_left (norm_harmonic_le _ _) (SelectorFlatDeriv.proof.2.1 _).1).trans
      (by simpa using (SelectorFlatDeriv.proof.2.1 _).2)
  have hrnorm : ‖Rcut (ambientConfig q)‖ ≤ C := by
    refine (hbnd q).1.trans ?_
    dsimp [Rcut]
    have h := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ C*spinNoise b by positivity)
    calc
      _ = C * spinNoise b * (spinNoise b^2 * (1+Real.log b)^K) := by ring
      _ ≤ C * spinNoise b * 1 := h
      _ ≤ C := by simpa using mul_le_mul_of_nonneg_left hg₁ hC.le
  have hnorm' : ‖F (ambientConfig q)‖ ≤ A := by
    change ‖G (ambientConfig q) + Rcut (ambientConfig q)‖ ≤ A
    exact (norm_add_le _ _).trans ((add_le_add hGnorm hrnorm).trans (by
      dsimp [A]
      nlinarith only [mul_nonneg hD.le hE.le]))
  refine ⟨hnorm', ?_⟩
  intro y
  have hsite := (hlin b ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
    o p hp hm Y hY q).1 y
  have hRsite := (hbnd q).2 y
  have hRdec := hdecay b ((le_max_right _ _).trans ((le_max_right _ _).trans hb)) o y
  have hGsite : spinSiteDeriv G q y ≤ ENNReal.ofReal (D*E*spinDecay (euclNorm (y.1-o))) := by
    have hd₀ : 0 ≤ euclNorm (y.1-o) := Real.sqrt_nonneg _
    exact hsite.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (hexp _ hd₀) hD.le).trans_eq (by ring)))
  have hRsite' : spinSiteDeriv Rcut q y ≤ ENNReal.ofReal (C*spinDecay (euclNorm (y.1-o))) := by
    exact hRsite.trans (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRdec hC.le))
  have hFsub : F - G = Rcut := by funext z; dsimp [F, cutoffTest, Rcut]; abel
  constructor
  · refine (site_add_le q G Rcut (hGc.differentiable (by norm_num) _)
      ((hUdiff.contDiffAt (hU.mem_nhds (hmem q))).differentiableAt (by norm_num)) y).trans ?_
    refine (add_le_add hGsite hRsite').trans ?_
    have hdec₀ : 0 ≤ spinDecay (euclNorm (y.1-o)) := by unfold spinDecay; positivity
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hC.le hdec₀)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [A]
    nlinarith only [hdec₀]
  · rw [hFsub]
    exact hRsite.trans (ENNReal.ofReal_le_ofReal (by
      have hCA : C ≤ A := by dsimp [A]; nlinarith [mul_nonneg hD.le hE.le]
      gcongr
      have hlog : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
      positivity))

end SigmaModel.SpinPredictionBounds
