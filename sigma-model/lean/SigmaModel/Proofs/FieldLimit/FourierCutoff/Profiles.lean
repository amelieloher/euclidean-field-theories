module

public import SigmaModel.Proofs.FieldLimit.FourierCutoff.Reconstruction
public import SigmaModel.Defs.FieldLimit.Samples
public import SigmaModel.Proofs.Bg.Paths.Bessel.Equivalence
public import SigmaModel.Proofs.Bg.Paths.Fourier.Cutoff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Localized real Fourier profiles (L8299). -/

public section

namespace SigmaModel.FieldFourierCutoff

open Bg
open scoped SchwartzMap

noncomputable section

/-- Choose a square and a real-valued auxiliary cutoff equal to one on an
open neighborhood of the given compact support. -/
theorem auxiliaryCutoff (χ : E2 → ℝ) (hχ : HasCompactSupport χ) :
    ∃ (a : E2) (L A : ℝ) (φ : 𝓢(E2, ℂ)) (O : Set E2),
      0 < L ∧ 0 < A ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ fourierSquareInterior a L ∧
      (∀ x, φ x = ((φ x).re : ℂ)) ∧ IsOpen O ∧ tsupport χ ⊆ O ∧
      Set.EqOn φ (fun _ => 1) O ∧ ∀ x, χ x ≠ 0 → ∀ i, |x i| ≤ A := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E2)).mp
    (show IsCompact (tsupport χ) from hχ).isBounded
  let A := max 1 r + 2
  have hA : 0 < A := by dsimp [A]; linarith [le_max_left 1 r]
  let b : ContDiffBump (0 : E2) :=
    ⟨A, A + 1, hA, by linarith⟩
  let ψ : E2 → ℂ := fun x => (b x : ℂ)
  have hψ : HasCompactSupport ψ :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : ContDiff ℝ (⊤ : ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ := hψ.toSchwartzMap hd
  have hφ (x : E2) : φ x = ψ x := by rfl
  have hs : tsupport φ ⊆ Metric.closedBall 0 (A + 1) := by
    change tsupport ψ ⊆ Metric.closedBall 0 (A + 1)
    have he : Function.support ψ = Function.support (b : E2 → ℝ) := by
      ext x
      simp [ψ, Function.mem_support]
    change closure (Function.support ψ) ⊆ _
    rw [he]
    exact b.tsupport_eq.le
  let a : E2 := WithLp.toLp 2 fun _ => -(A + 2)
  refine ⟨a, 2 * (A + 2), A, φ, Metric.ball 0 A,
    by positivity, hA, hψ, ?_, ?_, Metric.isOpen_ball, ?_, ?_, ?_⟩
  · intro x hx j
    have hn : ‖x‖ ≤ A + 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hs hx
    have hj := (PiLp.norm_apply_le x j).trans hn
    rw [Real.norm_eq_abs] at hj
    change -(A + 2) < x j ∧ x j < -(A + 2) + 2 * (A + 2)
    constructor <;> linarith [(abs_le.mp hj).1, (abs_le.mp hj).2]
  · intro x
    simp [hφ, ψ]
  · intro x hx
    have hn : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr hx
    have hAr : r < A := by dsimp [A]; linarith [le_max_right 1 r]
    simpa [Metric.mem_ball, dist_zero_right] using hn.trans hAr
  · intro x hx
    rw [hφ]
    have hb := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [ψ, hb]
  · intro x hx i
    have hn : ‖x‖ < r := by
      simpa [Metric.mem_ball, dist_zero_right] using hr (subset_tsupport χ hx)
    have hAr : r < A := by dsimp [A]; linarith [le_max_right 1 r]
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans (hn.trans hAr).le

/-- Real or imaginary part of a complex Schwartz function, viewed as a complex test. -/
def realPartTest (z : 𝓢(E2, ℂ)) (hz : HasCompactSupport z) (b : Fin 2) : 𝓢(E2, ℂ) :=
  let p : ℂ →L[ℝ] ℝ := if b = 0 then Complex.reCLM else Complex.imCLM
  (hz.comp_left (g := fun v => (p v : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (p.contDiff.comp (z.smooth ⊤)))

theorem realPartTest_apply (z : 𝓢(E2, ℂ)) (hz : HasCompactSupport z) (b : Fin 2) (x : E2) :
    realPartTest z hz b x = (if b = 0 then (z x).re else (z x).im : ℝ) := by
  change ((if b = 0 then Complex.reCLM else Complex.imCLM) (z x) : ℂ) = _
  split_ifs <;> rfl

theorem realPartTest_combine (z : 𝓢(E2, ℂ)) (hz : HasCompactSupport z) :
    realPartTest z hz 0 + Complex.I • realPartTest z hz 1 = z := by
  ext1 x
  simp only [add_apply, smul_apply, realPartTest_apply, ite_eq_left,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

theorem cutoffSquareMode_compact (a : E2) (L : ℝ) (m : Mode)
    (φ : 𝓢(E2, ℂ)) (hc : HasCompactSupport φ) :
    HasCompactSupport (cutoffSquareMode a L m φ hc) := by
  have h := hc.mul_right (f' := squareMode a L m)
  exact h

/-- The two real tests at a mode. -/
def modeTest (a : E2) (L : ℝ) (φ : 𝓢(E2, ℂ)) (hc : HasCompactSupport φ)
    (m : Mode) (b : Fin 2) : 𝓢(E2, ℂ) :=
  realPartTest (cutoffSquareMode a L (-m) φ hc)
    (cutoffSquareMode_compact a L (-m) φ hc) b

theorem modeTest_combine (a : E2) (L : ℝ) (φ : 𝓢(E2, ℂ)) (hc : HasCompactSupport φ)
    (m : Mode) :
    modeTest a L φ hc m 0 + Complex.I • modeTest a L φ hc m 1 =
      cutoffSquareMode a L (-m) φ hc :=
  realPartTest_combine _ _

theorem modeTest_apply (a : E2) (L : ℝ) (φ : 𝓢(E2, ℂ)) (hc : HasCompactSupport φ)
    (hφ : ∀ x, φ x = ((φ x).re : ℂ)) (m : Mode) (b : Fin 2) (x : E2) :
    modeTest a L φ hc m b x =
      ((φ x).re * (if b = 0 then (squareMode a L (-m) x).re
        else (squareMode a L (-m) x).im) : ℝ) := by
  rw [modeTest, realPartTest_apply, Bessel.cutoffMode_apply, hφ x]
  split_ifs <;> simp [Complex.mul_re, Complex.mul_im]

/-- The cutoff modes satisfy the smooth-profile conditions with one uniform constant. -/
theorem profileFamily (a : E2) (L A : ℝ) (hL : 0 < L)
    (χ : E2 → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hA : ∀ x, χ x ≠ 0 → ∀ i, |x i| ≤ A)
    (φ : 𝓢(E2, ℂ)) (hc : HasCompactSupport φ)
    (hφ : ∀ x, φ x = ((φ x).re : ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ : ℝ), 1 ≤ Λ →
      ∀ (I : Finset Mode), (∀ m ∈ I, modeSq m ≤ Λ ^ 2) →
      ∀ (k : ℕ) (_hk : 1 ≤ k) (e : Fin k ≃ I × Fin 2),
        let g := fun i => modeTest a L φ hc (e i).1 (e i).2
        let f := fun i x => χ x * (g i x).re
        IsFieldProfiles A (C * Λ ^ 10) f ∧
          (∀ i x, (χ x : ℂ) * g i x = (f i x : ℂ)) := by
  let ψ : E2 → ℝ := fun x => χ x * (φ x).re
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hχ.mul (Complex.reCLM.contDiff.comp (φ.smooth ⊤))
  have hψc : HasCompactSupport ψ := hcχ.mul_right
  obtain ⟨D, hD, hb⟩ := CutoffFourierModes.proof.2 a L hL ψ hψ hψc
  refine ⟨max 1 D, le_max_left .., ?_⟩
  intro Λ hΛ I hI k hk e g f
  have hg (i : Fin k) (x : E2) :
      g i x = ((φ x).re * (if (e i).2 = 0 then
        (squareMode a L (-(e i).1.val) x).re
        else (squareMode a L (-(e i).1.val) x).im) : ℝ) :=
    modeTest_apply a L φ hc hφ _ _ _
  have hf (i : Fin k) : f i = fun x => ψ x * (if (e i).2 = 0 then
      (squareMode a L (-(e i).1.val) x).re
      else (squareMode a L (-(e i).1.val) x).im) := by
    funext x
    dsimp [f, ψ]
    rw [hg]
    simp [mul_assoc]
  have hΛp : 1 ≤ Λ ^ 10 := one_le_pow₀ hΛ
  refine ⟨⟨hk, by nlinarith [le_max_left (1 : ℝ) D], ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact hχ.mul (Complex.reCLM.contDiff.comp ((g i).smooth ⊤))
  · intro i x hx
    apply hA x
    intro hzero
    exact hx (by simp [f, hzero])
  · intro i j hj x
    have hm : modeSq (-(e i).1.val) ≤ Λ ^ 2 := by
      simpa [modeSq] using hI (e i).1 (e i).1.property
    have hd := hb Λ hΛ _ hm j hj x
    rw [hf]
    by_cases he : (e i).2 = 0
    · simpa only [he, ite_true] using hd.1.trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity : 0 ≤ Λ ^ 10))
    · simpa only [he, ite_false] using hd.2.trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity : 0 ≤ Λ ^ 10))
  · intro i x
    change (χ x : ℂ) * g i x = ((χ x * (g i x).re : ℝ) : ℂ)
    rw [hg]
    split_ifs <;> push_cast <;> simp

end

end SigmaModel.FieldFourierCutoff


