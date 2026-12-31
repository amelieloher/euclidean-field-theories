module

public import SigmaModel.Proofs.Spin.Prediction.RemainderMoments
public import SigmaModel.Proofs.Spin.Prediction.LinearMoments
public import SigmaModel.Proofs.Spin.Prediction.ValueMoments
public import SigmaModel.Proofs.Spin.Prediction.Tail

/-!
# The four local harmonic moments
L3509–L3512 and L3535. The same test supplies the full and longitudinal
estimates at every admissible moment.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory Bg
open scoped ENNReal NNReal

theorem local_moments (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (p q : ℝ≥0) (hp : 1 ≤ p) (hpq : 11*p ≤ q) (hq : 2 < q)
    (a B A W : ℝ) (ha : 0 < a) (hB : 0 < B) (hA : 0 < A) (hW : 0 < W) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ b ≥ b₀, ∀ o : Lattice, ∀ row : Lattice → ℝ, StarLe a o row B → HasSum row 1 →
      let S := spinWindow o (spinRadius 1 b)
      ∀ Y : S, Y.1 = o → ∀ (μ : Measure (Config S n)) [IsProbabilityMeasure μ],
      (∀ y : S, SpinLpLe μ q (fun v => (v y : Amb n) - v Y)
        (W * spinNoise b * euclNorm (y.1-Y.1))) →
      μ {v | ¬ spinGood b 3 v} ^ (p:ℝ)⁻¹ ≤ ENNReal.ofReal (spinNoise b^2) →
      ∀ (F R : (S → Amb n) → Tensor n l),
      (∀ e : Sph n, F (fun _ => e) = harmonic l e) → SpinTestNear b R →
      spinSemi Y b 1 6 R ≤ ENNReal.ofReal (A*spinNoise b^3) →
      spinSemi Y b 1 10 (spinParallel Y R) ≤ ENNReal.ofReal (A*spinNoise b^4) →
      SpinCOne F →
      (∀ v : Config S n, F (ambientConfig v) =
        spinLinear l (spinSharp Y (spinRadius 1 b) row) (ambientConfig v) +
          spinChordCutoff (descendingCutoff 1 2) b (ambientConfig v) • R (ambientConfig v)) →
      let f := fun v : Config S n => F (ambientConfig v)
      let G := fun v : Config S n =>
        spinLinear l (spinSharp Y (spinRadius 1 b) row) (ambientConfig v)
      let E := fun v : Config S n => harmonic l (v Y : Amb n)
      SpinLpLe μ p (f-E) (C*spinNoise b) ∧
      SpinLpLe μ p (fun v => inner ℝ (f v) (E v)-1) (C*spinNoise b^2) ∧
      SpinLpLe μ p (f-G) (C*spinNoise b^3) ∧
      SpinLpLe μ p (fun v => inner ℝ (f v-G v) (E v)) (C*spinNoise b^4) := by
  obtain ⟨D,hD,hcomp⟩ := companion_moment n l hn a B ha hB
  obtain ⟨Cr,br,hCr,hbr,hrem⟩ := remainder_moments n l (by omega) p q hp hpq hq A W hA hW
  obtain ⟨bg,hbg,hunit⟩ := linear_good_unit n l hn hl a B ha hB
  let C := 1 + Cr + D*W + (D*W)^2
  refine ⟨C,max br bg,by dsimp [C]; positivity,hbr.trans_le (le_max_left _ _),?_⟩
  intro b hb o row hrow hmass S Y hY μ _ hch htail F R hFalign hR hR₆ hR₁₀ hF hFR f G E
  have hgb : 1 < b := hbr.trans_le ((le_max_left _ _).trans hb)
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hRalign (e : Sph n) : R (fun _ => e) = 0 := by
    have h := hFR (fun _ => e)
    have he : ambientConfig (fun _ : S => e) = (fun _ : S => (e : Amb n)) := rfl
    rw [he] at h
    rw [hFalign, aligned_linear _ (SpinLinearBounds.sharp_mass _ _ hmass),
      cutoff_aligned,one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hf : StronglyMeasurable f := (continuous_config hF).stronglyMeasurable
  have hGc : ContDiff ℝ 1 (spinLinear (n := n) l (spinSharp Y (spinRadius 1 b) row)) :=
    SpinContraction.spinLinear_smooth (by omega) _
  have hG : StronglyMeasurable G := (continuous_config
    (F := spinLinear l (spinSharp Y (spinRadius 1 b) row))
    ⟨Set.univ,isOpen_univ,hGc.contDiffOn,fun _ => Set.mem_univ _⟩).stronglyMeasurable
  have hE₀ : Measurable (fun v : Config S n => (v Y : Amb n)) :=
    measurable_subtype_coe.comp (measurable_pi_apply Y)
  have hE : StronglyMeasurable E :=
    ((measurable_harmonic (n := n) l).comp hE₀).stronglyMeasurable
  have hRcut : f-G = (fun v => spinChordCutoff (descendingCutoff 1 2) b (ambientConfig v) •
      R (ambientConfig v)) := by
    funext v
    change F (ambientConfig v) - G v = _
    rw [hFR v]
    change G v + _ - G v = _
    abel
  have hRmeas := hf.sub hG
  rw [hRcut] at hRmeas
  have hchNorm (y : S) : SpinLpLe μ q (fun v => ‖(v y : Amb n)-v Y‖)
      (W*spinNoise b*euclNorm (y.1-Y.1)) := by
    refine ⟨(hch y).1.norm,?_⟩
    simpa only [eLpNorm_norm _ (hch y).1.aestronglyMeasurable] using (hch y).2
  obtain ⟨hrem₆,hrem₁₀⟩ := hrem b ((le_max_left _ _).trans hb) o Y hY μ hchNorm
    R hR hRalign hR₆ hR₁₀ hRmeas
  rw [← hRcut] at hrem₆ hrem₁₀
  have hp₂ : 1 ≤ 2*p := one_le_mul_of_one_le_of_one_le (by norm_num) hp
  have h₂q : 2*p ≤ q := (show 2*p ≤ 11*p by gcongr; norm_num).trans hpq
  have hch₂ (y : S) : SpinLpLe μ (2*p) (fun v => (v y : Amb n)-v Y)
      (W*spinNoise b*euclNorm (y.1-Y.1)) :=
    ⟨(hch y).1, (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast h₂q)).trans (hch y).2⟩
  have hGE₂ := hcomp Y (spinRadius 1 b) row (hY.symm ▸ hrow) hmass μ (2*p) hp₂
    (spinNoise b) W hg.le hW.le hch₂
  have hGE : SpinLpLe μ p (G-E) (D*W*spinNoise b) :=
    ⟨hGE₂.1,(eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast
      (le_mul_of_one_le_left (zero_le : 0 ≤ p) (by norm_num : (1:ℝ≥0) ≤ 2)))).trans hGE₂.2⟩
  have hGu (v : Config S n) : ‖G v‖ ≤ 1 := by
    change ‖spinLinear (n := n) l (spinSharp Y (spinRadius 1 b) row) (ambientConfig v)‖ ≤ 1
    unfold spinLinear
    rw [norm_smul,Real.norm_of_nonneg (SelectorFlatDeriv.proof.2.1 _).1]
    exact (mul_le_mul_of_nonneg_left (norm_harmonic_le _ _) (SelectorFlatDeriv.proof.2.1 _).1).trans
      (by simpa using (SelectorFlatDeriv.proof.2.1 _).2)
  have hEu (v : Config S n) : ‖E v‖ = 1 := (HarmonicNorm.proof n l (by omega) hl (v Y)).2
  let bad := {v : Config S n | ¬ spinGood b 3 v}
  have hbad : MeasurableSet bad := (spinGood_measurable b 3).compl
  have hgood (v : Config S n) (hv : v ∉ bad) : ‖G v‖ = 1 :=
    hunit b ((le_max_right _ _).trans hb) o row hrow hmass Y hY v (by simpa [bad] using hv)
  have hGP := projection_moment μ p hp G E hG hE hGu hEu bad hbad hgood
    (D*W*spinNoise b) (spinNoise b^2) (by positivity) (by positivity) hGE₂ htail
  have hh := lp_sub_triangle hp (by positivity : 0 ≤ Cr*spinNoise b^3)
    (by positivity : 0 ≤ D*W*spinNoise b) hrem₆ hGE
  have hpar := lp_sub_triangle hp (by positivity : 0 ≤ Cr*spinNoise b^4)
    (by positivity : 0 ≤ ((D*W*spinNoise b)^2+spinNoise b^2)/2) hrem₁₀ hGP
  have h₃ : spinNoise b^3 ≤ spinNoise b := by
    have hh₁ := mul_nonneg hg.le (sub_nonneg.mpr hg₁)
    have hh₂ := mul_nonneg (sq_nonneg (spinNoise b)) (sub_nonneg.mpr hg₁)
    nlinarith only [hh₁,hh₂]
  have h₄ : spinNoise b^4 ≤ spinNoise b^2 := by
    have h₂ : spinNoise b^2 ≤ 1 := by nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg₁)]
    nlinarith [mul_nonneg (sq_nonneg (spinNoise b)) (sub_nonneg.mpr h₂)]
  have hC : Cr ≤ C := by dsimp [C]; nlinarith
  have hff : (f-G)+(G-E) = f-E := by abel
  rw [hff] at hh
  have hpp : (fun v => inner ℝ ((f-G) v) (E v)) + (fun v => inner ℝ (G v) (E v)-1) =
      fun v => inner ℝ (f v) (E v)-1 := by
    funext v
    simp only [Pi.add_apply,Pi.sub_apply,inner_sub_left]
    ring
  rw [hpp] at hpar
  exact ⟨⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal (by
      dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left h₃ hCr.le]) )⟩,
    ⟨hpar.1,hpar.2.trans (ENNReal.ofReal_le_ofReal (by
      dsimp [C]
      nlinarith only [mul_le_mul_of_nonneg_left h₄ hCr.le,
        mul_nonneg (sq_nonneg (D*W)) (sq_nonneg (spinNoise b)),
        mul_nonneg (mul_nonneg hD.le hW.le) (sq_nonneg (spinNoise b)),
        sq_nonneg (spinNoise b)]) )⟩,
    ⟨hrem₆.1,hrem₆.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC (by positivity)))⟩,
    ⟨hrem₁₀.1,hrem₁₀.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC (by positivity)))⟩⟩

end SigmaModel.SpinPredictionBounds
