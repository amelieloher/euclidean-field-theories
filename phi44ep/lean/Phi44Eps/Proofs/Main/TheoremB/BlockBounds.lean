module

public import Phi44Eps.Proofs.Main.TheoremB.BlockLower
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Sources.Symmetric
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S8.BlockSpin.Cumulant
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Running.Proof

/-! The block bounds from cutoff removal, comparison and the infrared bound (lines 2705–2716). -/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.TheoremB

open BlockSpin Present

variable {ε : ℝ} {g : ℝ≥0∞} {R r : ℝ}

private theorem cut_variance_le (hp : IsFlowParam ε g (criticalMass ε g)) (hr : 0 < r) :
    ∫ φ, blockSpin ε R φ ^ 2 ∂criticalCutLaw ε g r 0 ≤ ∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hr' := ENNReal.ofReal_pos.2 hr
  let lam := criticalMass ε g
  let b := -lam
  have hJ := Limits.isInteractionKernel_cutInteraction hε lam hr'
  have hJ' := Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top
  have hexp := (freeStateCumulantSigns g b _ hp.2.2 hJ).2.1
  have hexp' := (freeStateCumulantSigns g b _ hp.2.2 hJ').2.1
  change ∫ φ, blockSpin ε R φ ^ 2 ∂cutLaw ε g lam r 0 ≤ ∫ φ, blockSpin ε R φ ^ 2 ∂latticeLaw ε g lam 0 0
  rw [← cutLawTop_ofReal ε g lam hr, ← cutLawTop_top]
  change HasExpMoments (cutLawTop ε g lam (ENNReal.ofReal r) 0) at hexp
  change HasExpMoments (cutLawTop ε g lam ⊤ 0) at hexp'
  rw [block_variance_eq hexp, block_variance_eq hexp']
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h := ((freeLawsIncrease g b b _ _ hp.2.2 hJ hJ' le_rfl fun z => (Interaction.cutInteraction_lt hε lam hr' ENNReal.ofReal_lt_top z).le).1 2 ![x, y]).2.2
  simp only [spinMoment_pair] at h
  exact h

/-- The infrared bound on the second moment of the normalized block. -/
private theorem exists_variance_upper : ∃ U > (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞), IsFlowParam ε g (criticalMass ε g) → ∀ R ≥ 1,
    ∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g ≤ U := by
  obtain ⟨C, hIR⟩ := infraredBoundLattice
  let U := 576 * |C| + 1
  refine ⟨U, by dsimp [U]; positivity, fun ε g hp R hR => ?_⟩
  have hRp := one_pos.trans_le hR
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  let lam := criticalMass ε g
  have hJ := Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top
  have hexp := (freeStateCumulantSigns g (-lam) _ hp.2.2 hJ).2.1
  have hG := (hIR ε hε g lam hp.2.2 (Or.inl le_rfl)).2.2 ⊤ (3 * R) ENNReal.zero_lt_top (by linarith)
  let G := twoPoint (cutLawTop ε g lam ⊤ 0)
  have hG0 (x : Site) : 0 ≤ G x := Sources.pairMoment_freeState_nonneg hp.2.2 hJ 0 x
  let Q := supBall (R / 2)
  have hrow (x : Site) (hx : x ∈ Q) : ∑ y ∈ Q, G (y - x) ≤ |C| * (3 * R) ^ alphaExp ε := by
    have hsub : (↑(Q.image fun y => y - x) : Set Site) ⊆ {z | siteNorm z ≤ 3 * R} := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      have hx' := mem_supBall.1 hx
      have hy' := mem_supBall.1 hy
      refine (siteNorm_le_sup (y - x)).trans ?_
      have hn : siteSupNorm (y - x) ≤ R := by
        change ‖y - x‖ ≤ R
        have hx'' : ‖x‖ ≤ R / 2 := hx'
        have hy'' : ‖y‖ ≤ R / 2 := hy'
        exact (norm_sub_le y x).trans (by linarith)
      linarith
    have hsum : ENNReal.ofReal (∑ y ∈ Q, G (y - x)) ≤ ENNReal.ofReal (|C| * (3 * R) ^ alphaExp ε) := by
      rw [← sum_image (f := G) (g := fun y => y - x) (fun y _ y' _ h => sub_left_injective h), ENNReal.ofReal_sum_of_nonneg (fun z _ => hG0 z), ← Finset.tsum_subtype']
      exact (ENNReal.tsum_mono_subtype (fun z => ENNReal.ofReal (G z)) hsub).trans (hG.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _))))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum
  have hsum : ∑ x ∈ Q, ∑ y ∈ Q, G (y - x) ≤ (Q.card : ℝ) * (|C| * (3 * R) ^ alphaExp ε) := by
    exact (sum_le_sum hrow).trans_eq (by simp)
  have hnorm : (R ^ (-((3 + alphaExp ε) / 2))) ^ 2 = R ^ (-(3 + alphaExp ε)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
    congr 1
    push_cast
    ring
  have hα := alphaExp_bounds hp
  have h3 : (3 : ℝ) ^ alphaExp ε ≤ 9 := by
    calc _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
      _ = _ := by norm_num
  change HasExpMoments (cutLawTop ε g lam ⊤ 0) at hexp
  change ∫ φ, blockSpin ε R φ ^ 2 ∂latticeLaw ε g lam 0 0 ≤ U
  rw [← cutLawTop_top, block_variance_eq hexp, hnorm]
  have he (x y : Site) : pairMoment (cutLawTop ε g lam ⊤ 0) x y = G (y - x) := Sources.pairMoment_freeState_eq hp.2.2 hJ x y
  simp only [he]
  calc _ ≤ R ^ (-(3 + alphaExp ε)) * ((Q.card : ℝ) * (|C| * (3 * R) ^ alphaExp ε)) := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hRp.le _)
    _ ≤ R ^ (-(3 + alphaExp ε)) * (64 * R ^ 3 * (|C| * (3 * R) ^ alphaExp ε)) := by gcongr; exact block_card_upper hR
    _ = 64 * |C| * (3 : ℝ) ^ alphaExp ε := by
      rw [Real.mul_rpow (by norm_num) hRp.le, Real.rpow_neg hRp.le, Real.rpow_add hRp, show R ^ (3 : ℝ) = R ^ (3 : ℕ) from Real.rpow_natCast R 3]
      field_simp
    _ ≤ U := by dsimp [U]; nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg C)]

/-- Uniform block bounds, using the weak-region bounds at `r = R/a` and the cutoff-removal lemma at `R`. -/
theorem exists_block_bounds {P M c₀ : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hc₀ : 0 < c₀) :
    ∃ a c U : ℝ, 4 ≤ a ∧ 0 < c ∧ 0 < U ∧ ∀ (ε : ℝ) (g : ℝ≥0∞), IsFlowParam ε g (criticalMass ε g) → ∀ R ≥ a,
    let r := R / a
    cutSusceptibility ε g (criticalMass ε g) r < ⊤ → c₀ ≤ scaledChi ε g (criticalMass ε g) r →
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε g (criticalMass ε g) r ≤ ENNReal.ofReal P) →
    (∫⁻ z, ENNReal.ofReal (pairDistSum 2 z) ∂runningShape ε g (criticalMass ε g) r 2 ≤ ENNReal.ofReal (M * runningCoupling ε g (criticalMass ε g) r)) →
    runningCoupling ε g (criticalMass ε g) R ≤ (R / r) ^ (1 / 8 : ℝ) * runningCoupling ε g (criticalMass ε g) r →
    c ≤ ∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g ∧ ∫ φ, blockSpin ε R φ ^ 2 ∂criticalLaw ε g ≤ U ∧
      c * runningCoupling ε g (criticalMass ε g) R ≤ blockQuartic ε R (criticalLaw ε g) := by
  obtain ⟨U, hU, hvariance⟩ := exists_variance_upper
  let a := 32 * (P + M) + 4
  have ha : 4 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 < a := by linarith
  have hpa : 32 * P ≤ a ^ 2 := by dsimp [a]; nlinarith [sq_nonneg (P + M)]
  have hma : 32 * M ≤ a ^ 2 := by dsimp [a]; nlinarith [sq_nonneg (P + M)]
  let c := min (c₀ / (128 * a ^ 2)) (3 * c₀ ^ 4 / (64 * a ^ 8))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨a, c, U, ha, hc, hU, ?_⟩
  intro ε g hp R hR r hχ hchi hprof hmoment hslow
  have hR4 := ha.trans hR
  have hRp : 0 < R := by linarith
  have hr : 0 < r := div_pos hRp ha0
  have he : R = a * r := by dsimp [r]; field_simp
  have hs := (runningEquations ε g (criticalMass ε g) r hp hr hχ).1
  have h1 := variance_cut_lower hp hr ha he hR4 hχ hc₀ hpa hchi hprof
  refine ⟨(min_le_left _ _).trans (h1.trans (cut_variance_le hp hr)), hvariance ε g hp R (by linarith), ?_⟩
  have h2 := quartic_cut_lower hp hr ha he hR4 hχ hc₀ hma hchi hmoment
  have h3 := (blockQuartic_limit (R := R) hp hRp).2.1 r hr
  have hratio : R / r = a := by rw [he]; field_simp
  have hpow : a ^ (1 / 8 : ℝ) ≤ a := by
    calc _ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  have hg : runningCoupling ε g (criticalMass ε g) R ≤ a * runningCoupling ε g (criticalMass ε g) r := by
    rw [hratio] at hslow
    exact hslow.trans (mul_le_mul_of_nonneg_right hpow hs.coupling_pos.le)
  calc _ ≤ c * (a * runningCoupling ε g (criticalMass ε g) r) := mul_le_mul_of_nonneg_left hg hc.le
    _ ≤ (3 * c₀ ^ 4 / (64 * a ^ 8)) * (a * runningCoupling ε g (criticalMass ε g) r) := mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg ha0.le hs.coupling_pos.le)
    _ = _ := by field_simp
    _ ≤ blockQuartic ε R (cutLaw ε g (criticalMass ε g) r 0) := h2
    _ ≤ _ := h3

end Phi44Eps.Proofs.TheoremB
