module

public import SigmaModel.Proofs.Exp.WeightFactor.WindowPerturbation
public import SigmaModel.Proofs.Exp.WeightFactor.RegularPrecision
public import SigmaModel.Proofs.Exp.WeightFactor.TailJets
public import SigmaModel.Proofs.Exp.WeightFactor.RealData
import SigmaModel.Proofs.Step.FormalContraction.Adapted

/-! # Precision and plane-root inputs for regular nearby steps (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The window precision's kernel budget also bounds every entry. -/
theorem precision_entry_bound {V : Type} {A d : V → V → ℝ} {c B a r : ℝ}
    (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) (h : IsWindowPrecision A d c B a r)
    (x y : V) : |A x y| ≤ B := by
  exact entry_le_of_row (absolute_row ha hd h.bound x) y

/-- Regular root rows and their distances before folding. -/
theorem regular_plane_rootComparison {X Y : StepOn 𝕜 n G G'}
    {Cl : StepClass} {L k : ℕ} {σ : ℕ → ℕ → ℝ} {U W Kc P H a t : ℝ}
    (hCl : Cl.IsValid) (ha : 0 ≤ a)
    (hX : X.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (hY : Y.toStepData.IsRegular Cl n L σ U W Kc P H k)
    (hNear : X.toStepData.IsNear Y.toStepData a σ t) :
    PlaneRootComparison X Y Cl.B t := by
  obtain ⟨hr,hr'⟩ := root_distance hNear hX hY ha
  obtain ⟨_,_,_,_,hOX,_⟩ := hX.kernels
  obtain ⟨_,_,_,_,hOY,_⟩ := hY.kernels
  refine ⟨?_,?_⟩
  · intro e
    have h₁ := absolute_row hCl.c_pos.le (fun _ _ => Real.sqrt_nonneg _) hOX.bounded.root e
    have h₂ := absolute_row hCl.c_pos.le (fun _ _ => Real.sqrt_nonneg _) hOY.bounded.root e
    exact ⟨h₁.1,h₂.1,h₁.2,h₂.2,(hr e).2⟩
  · intro e
    have h₁ := absolute_row hCl.c_pos.le (fun _ _ => Real.sqrt_nonneg _) hOX.bounded.root' e
    have h₂ := absolute_row hCl.c_pos.le (fun _ _ => Real.sqrt_nonneg _) hOY.bounded.root' e
    exact ⟨h₁.1,h₂.1,h₁.2,h₂.2,(hr' e).2⟩

/-- Plane precision uses the same regular comparison before folding. -/
theorem plane_precision_difference {X Y : StepData}
    {Cl : StepClass} {L k : ℕ} {σ : ℕ → ℕ → ℝ} {U W Kc P H a t : ℝ}
    (hCl : Cl.IsValid) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hX : X.IsRegular Cl n L σ U W Kc P H k)
    (hY : Y.IsRegular Cl n L σ U W Kc P H k) (hNear : X.IsNear Y a σ t)
    (x y : Lattice) :
    |(X.cutO.fold Periods.plane Periods.plane).gram Periods.plane.step X.S.c₀ x y -
      (Y.cutO.fold Periods.plane Periods.plane).gram Periods.plane.step Y.S.c₀ x y| ≤
      2*(4*√Cl.c₀+4*Cl.B)*(4*t) := by
  let A : StepOn ℝ n Lattice Lattice := ⟨X,Periods.plane,Periods.plane,0,0⟩
  let D : StepOn ℝ n Lattice Lattice := ⟨Y,Periods.plane,Periods.plane,0,0⟩
  have hAD : Common A D := common_of_near hNear _ _ _ _
  exact regular_precision_difference hAD hCl ha ht hNear hX hY x y

/-- The covariance comparison on a fixed finite region. -/
theorem regional_covariance_bounds {X Y X₀ : StepOn 𝕜 n G G'} (h : Common X Y)
    (hX₀ : RegionalAgreement X X₀) {B : Finset G'} {m : Finset (Mark G G')}
    {c D a t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hA : IsWindowPrecision X.prec X.T.dist c D a X.range)
    (hD : IsWindowPrecision Y.prec Y.T.dist c D a Y.range)
    (hAD : ∀ i j, |X.prec i j-Y.prec i j| ≤ t) (x y : G) :
    ‖X.covK B m x y‖ ≤ c⁻¹ ∧ ‖Y.covK B m x y‖ ≤ c⁻¹ ∧
      ‖X.covK B m x y-Y.covK B m x y‖ ≤ (X₀.free B m).card^2*(c⁻¹)^2*t := by
  classical
  have hT : Y.T = X.T := by rw [h.same]
  have hr : Y.range = X.range := by rw [h.same]; rfl
  have hD' : IsWindowPrecision Y.prec X.T.dist c D a X.range := by rw [← hT,← hr]; exact hD
  simp only [StepOn.covK,Real.norm_eq_abs]
  rw [← h.free,hT,hr,← hX₀.free]
  simpa only [add_zero] using
    And.intro (windowCov_abs hA hc (X.free B m) 0 le_rfl x y)
      (And.intro (windowCov_abs hD' hc (X.free B m) 0 le_rfl x y)
        (windowCov_difference hA hD' hc ht hAD (X.free B m) 0 le_rfl x y))

end SigmaModel.WeightFactor
