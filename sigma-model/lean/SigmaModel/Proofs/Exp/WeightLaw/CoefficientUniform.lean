module

public import SigmaModel.Proofs.Exp.WeightLaw.PairEntries
public import SigmaModel.Proofs.Exp.WeightLaw.ReadGeometry
public import SigmaModel.Proofs.Obs.Window.Bounds

/-! Uniform law coefficients at fixed regional geometry (L7073–7085). -/

public section

namespace SigmaModel.WeightLaw

open Matrix Classical
open scoped Matrix Matrix.Norms.Elementwise

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Choose the distance for all the regional covariance and row coefficients at once. -/
theorem coefficient_uniform (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (Cl : StepClass) (hCl : Cl.IsValid) (hg : X₀.g.IsLawful)
    (Kp D c C r₀ : ℝ) (hKp : 1 ≤ Kp) (hc : 0 < c)
    (hd : IsSiteDist X₀.T.dist D)
    (hwin : ∀ (T : Periods G) (P : G → G → ℝ) (r : ℝ), r₀ ≤ r →
      IsWindowPrecision P T.dist Kp⁻¹ Kp Kp⁻¹ r → ∀ E : Finset G,
      (∀ x y, |windowCov P T.dist E r 0 x y| ≤ C) ∧
      ∀ f : G → ℝ, c * ∑ x ∈ E, f x^2 ≤
        ∑ x ∈ E, ∑ y ∈ E, f x*windowCov P T.dist E r 0 x y*f y) :
    ∃ γ K : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ K ∧
      ∀ e > 0, ∃ t > 0, ∀ {L k : ℕ} {σ : ℕ → ℕ → ℝ} {U W Kc P H a : ℝ}
        (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G') (O' : StepOps Lattice Lattice)
        (S' : StepGeometry) (a' : PolyCoef),
        let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
          X.T,X.T',X.F,X.K⟩
        X.g = X₀.g → X.T = X₀.T → X.T' = X₀.T' → X.M = X₀.M →
        X.toStepData.IsRegular Cl n L σ U W Kc P H k →
        Y.toStepData.IsRegular Cl n L σ U W Kc P H k →
        X.toStepData.IsNear Y.toStepData a σ t → 0 ≤ a →
        X.T.IsCoarse X.g X.T' → r₀ ≤ X.range →
        IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range →
        IsWindowPrecision Y.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range →
        LawComparison X Y B m (X₀.free B m) K γ e := by
  have hp : 0 < Kp := zero_lt_one.trans_le hKp
  obtain ⟨K₀,hK₀,hentry⟩ := regular_regional_entries X₀.g hg Cl hCl
  obtain ⟨A,hA,hstep⟩ := regular_step_table_difference Cl hCl
  let K := max K₀ C
  let γ := min 1 c
  refine ⟨γ,K,lt_min zero_lt_one hc,min_le_left _ _,hK₀.trans (le_max_left _ _),?_⟩
  intro e he
  have hdist : ∀ x y, 0 ≤ X₀.T.dist x y := hd.nonneg
  obtain ⟨s,hs,hcov⟩ := covariance_uniform (X₀.free B m) X₀.T.dist X₀.range
    Kp⁻¹ Kp Kp⁻¹ (inv_pos.mpr hp) (inv_nonneg.mpr hp.le) hdist e he
  let t := min (e/4) (s/A)
  refine ⟨t,lt_min (by positivity) (by positivity),?_⟩
  intro L k σ U W Kc P H a 𝕜 _ X O' S' a' Y hG hT hT' hM hX hY hNear ha hco hr hP hP'
  have ht : 0 ≤ t := (lt_min (show 0 < e/4 by positivity)
    (show 0 < s/A by positivity)).le
  have hR : X.range = X₀.range := by unfold StepData.range; rw [hM]
  obtain ⟨_,_,_,hI,_,_⟩ := sampling_sets_eq_of_scales X X₀ hG hT hT' hM B m
  obtain ⟨hw,hq⟩ := hwin X.T X.prec X.range hr hP (X.free B m)
  obtain ⟨hw',hq'⟩ := hwin X.T Y.prec X.range hr hP' (X.free B m)
  have hnear : ∀ x y, ‖X.prec x y-Y.prec x y‖ ≤ A*t :=
    (hstep X.toStepData Y.toStepData ha ht hX hY hNear X.T X.T' hco).2.2.2.2
  have htA : A*t ≤ s := by
    have hh := min_le_right (e/4) (s/A)
    calc
      _ ≤ A*(s/A) := mul_le_mul_of_nonneg_left hh hA.le
      _ = s := by field_simp
  have hcov' : ∀ i j : X₀.free B m, ‖X.covK B m i j-Y.covK B m i j‖ ≤ e := by
    have h := hcov X.prec Y.prec (by simpa only [hT,hR] using hP)
      (by simpa only [hT,hR] using hP') (fun i _ j _ => (hnear i j).trans htA)
    intro i j
    have hij := (Matrix.norm_le_iff he.le).mp h.le i j
    change ‖windowCov X.prec X.T.dist (X.free B m) X.range 0 i j-
      windowCov Y.prec X.T.dist (X.free B m) X.range 0 i j‖ ≤ e
    rw [hI,hT,hR]
    exact hij
  have hentry' (Z : StepOn 𝕜 n G G') (hg' : Z.g = X₀.g)
      (hZ : Z.toStepData.IsRegular Cl n L σ U W Kc P H k) : RegionalEntries Z K := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hentry Z hg' hZ
    exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),
      fun a b => (h₃ a b).trans (le_max_left _ _),
      fun a b => (h₄ a b).trans (le_max_left _ _),
      fun a b => (h₅ a b).trans (le_max_left _ _),
      fun a b => (h₆ a b).trans (le_max_left _ _),
      fun a b => (h₇ a b).trans (le_max_left _ _)⟩
  obtain ⟨hr₁,hr₂,hm,havg,_⟩ := hstep X.toStepData Y.toStepData ha ht hX hY hNear X.T X.T' hco
  have hc₀ : X.S.c₀ = Y.S.c₀ := by
    obtain ⟨ε,ε',c,d,R,hx,hy,_⟩ := hNear.root
    rw [hx,hy]
    rfl
  have he' : t ≤ e := (min_le_left _ _).trans (by linarith)
  exact pair_entries X O' S' a' B m (X₀.free B m) hI K γ C e
    (le_min zero_le_one hc.le) he.le (le_max_right _ _) (hentry' X hG hX) (hentry' Y hG hY) hc₀
    (fun i j => (hr₁ i j).trans (min_le_left _ _)) (fun i j => (hr₂ i j).trans he')
    (fun i j => (hm i j).trans he') havg
    hw hw'
    (fun f => (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hq f))
    (fun f => (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hq' f)) hcov'

end SigmaModel.WeightLaw


