module

public import SigmaModel.Proofs.Obs.FreeStep.AliasSum
public import Mathlib.Analysis.Complex.Schwarz

/-! The cleared denominator and its uniform lower bound for `FreeStep` (L839–L847, L6690–L6695). -/

public section

open scoped Matrix

namespace SigmaModel.FreeStep

/-- A bound on the regular part of the coarse covariance. -/
@[expose] noncomputable def restBound (A : ℕ → ℝ) : ℝ :=
  1 + 8 * (Real.exp 1 ^ 2 * max (A 0) 0)

/-- A bound on the cleared denominator on the larger box. -/
@[expose] noncomputable def clearedBound (A : ℕ → ℝ) : ℝ :=
  Real.exp 1 ^ 2 + 51 * restBound A

/-- The smaller strip after inversion of the cleared denominator. -/
@[expose] noncomputable def coarseRate (A : ℕ → ℝ) : ℝ :=
  min (1 / 64) (1 / (2048 * clearedBound A))

theorem restBound_pos (A : ℕ → ℝ) : 0 < restBound A := by unfold restBound; positivity

theorem clearedBound_pos (A : ℕ → ℝ) : 0 < clearedBound A := by
  have := restBound_pos A
  unfold clearedBound
  positivity

theorem coarseRate_pos (A : ℕ → ℝ) : 0 < coarseRate A :=
  lt_min (by norm_num) (by have := clearedBound_pos A; positivity)

private theorem inside_large_box {A : ℕ → ℝ} {p : Fin 2 → ℂ}
    (hp : p ∈ momentumBox (7 / 2) (coarseRate A)) :
    p ∈ momentumBox 4 (1 / 16) :=
  ⟨fun i => (hp.1 i).trans (by norm_num),
    fun i => (hp.2 i).trans_le ((min_le_left _ _).trans (by norm_num))⟩

section

variable {A : ℕ → ℝ} {F : FormClass} {g : StepGrid} {κ : Lattice → ℝ} {D : Finset Lattice}

private theorem analytic_cleared (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hside : 1 / F.rate ≤ (g.side : ℝ))
    (hL : ∀ a ∈ D, a ≠ 0 → ∀ p ∈ momentumBox 4 (1 / 16),
      1 / 8 ≤ ‖denominator g κ a p‖) :
    DifferentiableOn ℂ (cleared g κ D) (momentumBox 4 (1 / 16)) := by
  classical
  have hA (a : Lattice) :
      Differentiable ℂ (fun p => amplitudeProduct g (Bg.aliasMomentum g.mat p a)) := by
    have h := amplitude_differentiable g
    unfold amplitudeProduct
    exact (h.comp (alias_differentiable g a)).mul (h.comp (alias_differentiable g a).neg)
  have hD := denominator_differentiable hg.lawful hκ hside
  have hR : DifferentiableOn ℂ (remainder g κ D) (momentumBox 4 (1 / 16)) := by
    unfold remainder
    have h1 : DifferentiableOn ℂ (fun _ : Fin 2 → ℂ => (1 : ℂ)) (momentumBox 4 (1 / 16)) :=
      differentiableOn_const 1
    refine h1.add (DifferentiableOn.fun_sum fun a ha => ?_)
    simp only [div_eq_mul_inv]
    exact (hA a).differentiableOn.mul ((hD a).inv fun p hp =>
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
        (hL a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) p hp)))
  exact (hA 0).differentiableOn.add ((hD 0).mul hR)

private theorem norm_cleared (hg : g.IsRegular A) (hD : Bg.IsDigitSet g.matᵀ D)
    (hL : ∀ a ∈ D, a ≠ 0 → ∀ p ∈ momentumBox 4 (1 / 16),
      1 / 8 ≤ ‖denominator g κ a p‖)
    (hP : ∀ p, ‖p‖ ≤ 5 → ‖denominator g κ 0 p‖ ≤ 51) :
    ∀ p ∈ momentumBox 4 (1 / 16), ‖cleared g κ D p‖ ≤ clearedBound A := by
  intro p hp
  have hA := block_amplitude_bound hg (fun i => (hp.2 i).le) 0
  have hNeg : ‖amplitude g (-Bg.aliasMomentum g.mat p 0)‖ ≤ Real.exp 1 := by
    have h : -Bg.aliasMomentum g.mat p 0 = Bg.aliasMomentum g.mat (-p) 0 := by
      rw [alias_eq hg.lawful, alias_eq hg.lawful]
      funext i
      fin_cases i <;> simp <;> ring
    rw [h]
    exact block_amplitude_bound hg (p := -p) (fun i => by simpa using (hp.2 i).le) 0
  refine (norm_add_le _ _).trans ?_
  rw [amplitudeProduct, norm_mul, norm_mul, clearedBound, pow_two]
  exact add_le_add (mul_le_mul hA hNeg (norm_nonneg _) (Real.exp_pos _).le)
    (mul_le_mul (hP p (norm_le_five hp)) (remainder_bound hg hD hp fun a ha hne => hL a ha hne p hp)
      (norm_nonneg _) (by norm_num))

private theorem waveSymbol_real_nonneg (hκ : IsForm F κ) (x : Fin 2 → ℝ) :
    ∃ u : ℝ, 0 ≤ u ∧ waveSymbol κ (realMomentum x) = (u : ℂ) := by
  obtain ⟨q, n, hq, he⟩ := shift_to_cube (realMomentum x)
  have hqim (i : Fin 2) : (q i).im = 0 := by
    have hi := congrArg Complex.im (congrFun he i)
    simpa [realMomentum, periodShift_im] using hi.symm
  have hqr : q = realMomentum (fun i => (q i).re) := by
    funext i
    exact Complex.ext (by simp) (by simpa using hqim i)
  refine ⟨formSymbol κ (fun i => (q i).re), ?_, ?_⟩
  · have hnon : 0 ≤ latticeSymbol (fun i => (q i).re) :=
      Finset.sum_nonneg fun i _ => by linarith only [Real.cos_le_one (q i).re]
    exact (mul_nonneg F.lower_pos.le hnon).trans (hκ.elliptic _ hq).1
  · rw [he, waveSymbol_shift, hqr, waveSymbol_real (even_of_turn hκ.turn)
      (summable_abs_of_decay F.rate_pos.le hκ.decay)]
    rfl

theorem denominator_real (hg : g.IsLawful) (hκ : IsForm F κ) (x : Fin 2 → ℝ) (a : Lattice) :
    ∃ u : ℝ, 0 ≤ u ∧ denominator g κ a (realMomentum x) = (u : ℂ) := by
  obtain ⟨u, hu, h⟩ := waveSymbol_real_nonneg hκ
    (fun i => (Bg.aliasMomentum g.mat (realMomentum x) a i).re)
  refine ⟨(g.side : ℝ) ^ 2 * u, mul_nonneg (sq_nonneg _) hu, ?_⟩
  rw [denominator, ← alias_real_im_zero hg, h]
  push_cast
  rfl

theorem remainder_real (hg : g.IsLawful) (hκ : IsForm F κ) (x : Fin 2 → ℝ) :
    ∃ u : ℝ, 0 ≤ u ∧ remainder g κ D (realMomentum x) = (u : ℂ) := by
  classical
  let f a := ‖amplitude g (Bg.aliasMomentum g.mat (realMomentum x) a)‖ ^ 2 /
    (denominator g κ a (realMomentum x)).re
  have hf (a : Lattice) : 0 ≤ f a := by
    obtain ⟨u, hu, h⟩ := denominator_real hg hκ x a
    simp only [f, h, Complex.ofReal_re]
    exact div_nonneg (sq_nonneg _) hu
  refine ⟨1 + ∑ a ∈ D.erase 0, f a, add_nonneg zero_le_one (Finset.sum_nonneg fun a _ => hf a), ?_⟩
  rw [remainder, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨u, _, hu⟩ := denominator_real hg hκ x a
  rw [← alias_real_im_zero hg x a, amplitudeProduct_real, alias_real_im_zero hg, hu]
  simp [f, hu]

theorem cleared_real (hg : g.IsRegular A) (hκ : IsForm F κ) (x : Fin 2 → ℝ)
    (hx : ∀ i, |x i| ≤ 4) :
    ∃ u : ℝ, 1 / 16 ≤ u ∧ cleared g κ D (realMomentum x) = (u : ℂ) := by
  obtain ⟨r, hr, hre⟩ := remainder_real (D := D) hg.lawful hκ x
  obtain ⟨d, hd, hde⟩ := denominator_real hg.lawful hκ x 0
  have h : (1 / 4 : ℝ) ≤ ‖amplitude g (Bg.aliasMomentum g.mat (realMomentum x) 0)‖ :=
    principal_amplitude_lower hg x hx
  refine ⟨‖amplitude g (Bg.aliasMomentum g.mat (realMomentum x) 0)‖ ^ 2 + d * r, ?_, ?_⟩
  · have hb := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 4 : ℝ)) h 2
    linarith only [hb, mul_nonneg hd hr]
  · rw [cleared, hre, hde, ← alias_real_im_zero hg.lawful x 0, amplitudeProduct_real,
      alias_real_im_zero hg.lawful, Complex.ofReal_add, Complex.ofReal_mul]

private theorem norm_sub_real_part (p : Fin 2 → ℂ) (b : ℝ)
    (h : ∀ i, |(p i).im| ≤ b) (hb : 0 ≤ b) :
    ‖p - realMomentum (fun i => (p i).re)‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro i
  have he : p i - ((p i).re : ℂ) = ((p i).im : ℂ) * Complex.I := by
    exact Complex.ext (by simp) (by simp)
  rw [Pi.sub_apply, realMomentum, he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact h i

theorem cleared_lower {f : (Fin 2 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (momentumBox 4 (1 / 16)))
    (hB : ∀ p ∈ momentumBox 4 (1 / 16), ‖f p‖ ≤ clearedBound A)
    (hR : ∀ x : Fin 2 → ℝ, (∀ i, |x i| ≤ 4) → 1 / 16 ≤ ‖f (realMomentum x)‖)
    {p : Fin 2 → ℂ} (hp : p ∈ momentumBox (7 / 2) (coarseRate A)) :
    1 / 32 ≤ ‖f p‖ := by
  let c := realMomentum (fun i => (p i).re)
  have hc : c ∈ momentumBox 4 (1 / 16) := by
    refine ⟨fun i => ?_, fun i => by norm_num [c, realMomentum]⟩
    simpa [c, realMomentum] using (hp.1 i).trans (by norm_num : (7 / 2 : ℝ) < 4)
  have hball : Metric.ball c (1 / 32) ⊆ momentumBox 4 (1 / 16) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm_sub] at hz
    have hi (i : Fin 2) := (norm_le_pi_norm (z - c) i).trans_lt hz
    constructor
    · intro i
      have ht := (Complex.abs_re_le_norm ((z - c) i)).trans_lt (hi i)
      simp only [Pi.sub_apply, Complex.sub_re, c, realMomentum, Complex.ofReal_re] at ht
      have he : (z i).re = ((z i).re - (p i).re) + (p i).re := by ring
      rw [he]
      exact (abs_add_le _ _).trans_lt (by linarith only [ht, hp.1 i])
    · intro i
      have ht := (Complex.abs_im_le_norm ((z - c) i)).trans_lt (hi i)
      simp only [Pi.sub_apply, Complex.sub_im, c, realMomentum, Complex.ofReal_im, sub_zero] at ht
      exact ht.trans (by norm_num)
  have hmap :
      Set.MapsTo f (Metric.ball c (1 / 32)) (Metric.closedBall (f c) (2 * clearedBound A)) :=
    fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (by linarith only [hB z (hball hz), hB c hc])
  have hb := norm_sub_real_part p (coarseRate A) (fun i => (hp.2 i).le) (coarseRate_pos A).le
  have hpball : p ∈ Metric.ball c (1 / 32) := by
    rw [Metric.mem_ball, dist_eq_norm_sub]
    exact hb.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hf.mono hball) hmap hpball
  rw [dist_eq_norm_sub, dist_eq_norm_sub] at h
  have hε : ‖f p - f c‖ ≤ 1 / 32 := by
    have hB0 := clearedBound_pos A
    have ha := ((le_div_iff₀ (show 0 < 2048 * clearedBound A by positivity)).mp
      ((show ‖p - c‖ ≤ coarseRate A from hb).trans (min_le_right _ _)))
    nlinarith only [h, ha]
  have hl := hR (fun i => (p i).re) fun i => (inside_large_box hp).1 i |>.le
  have ht := norm_sub_le (f p) (f p - f c)
  rw [sub_sub_cancel] at ht
  linarith only [hl, hε, ht]

theorem quotient_on_box (hg : g.IsRegular A) (hκ : IsForm F κ)
    (hside : 1 / F.rate ≤ (g.side : ℝ)) (hD : Bg.IsDigitSet g.matᵀ D)
    (hL : ∀ a ∈ D, a ≠ 0 → ∀ p ∈ momentumBox 4 (1 / 16),
      1 / 8 ≤ ‖denominator g κ a p‖)
    (hP : ∀ p, ‖p‖ ≤ 5 → ‖denominator g κ 0 p‖ ≤ 51) :
    (∀ p ∈ momentumBox (7 / 2) (coarseRate A), 1 / 32 ≤ ‖cleared g κ D p‖) ∧
    DifferentiableOn ℂ (quotientSymbol g κ D) (momentumBox (7 / 2) (coarseRate A)) ∧
    ∀ p ∈ momentumBox (7 / 2) (coarseRate A), ‖quotientSymbol g κ D p‖ ≤ 1632 := by
  have hH := analytic_cleared hg hκ hside hL
  have hb := norm_cleared hg hD hL hP
  have hl (p : Fin 2 → ℂ) (hp : p ∈ momentumBox (7 / 2) (coarseRate A)) :
      1 / 32 ≤ ‖cleared g κ D p‖ := by
    refine cleared_lower hH hb (fun x hx => ?_) hp
    obtain ⟨u, hu, h⟩ := cleared_real (D := D) hg hκ x hx
    rwa [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hu])]
  refine ⟨hl, ?_, ?_⟩
  · have he : momentumBox (7 / 2) (coarseRate A) ⊆ momentumBox 4 (1 / 16) :=
      fun _ hp => inside_large_box hp
    simp only [div_eq_mul_inv]
    exact ((denominator_differentiable hg.lawful hκ hside 0).mono he).mul
      ((hH.mono he).inv fun p hp => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hl p hp)))
  · intro p hp
    rw [quotientSymbol, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hl p hp))]
    linarith only [hl p hp, hP p (norm_le_five (inside_large_box hp))]

theorem cleared_norm_bound (hg : g.IsRegular A) (hD : Bg.IsDigitSet g.matᵀ D)
    (hL : ∀ a ∈ D, a ≠ 0 → ∀ p ∈ momentumBox 4 (1 / 16),
      1 / 8 ≤ ‖denominator g κ a p‖)
    (hP : ∀ p, ‖p‖ ≤ 5 → ‖denominator g κ 0 p‖ ≤ 51) :
    ∀ p ∈ momentumBox 4 (1 / 16), ‖cleared g κ D p‖ ≤ clearedBound A :=
  norm_cleared hg hD hL hP

end

end SigmaModel.FreeStep
