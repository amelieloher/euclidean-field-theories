module

public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Transition
public import SigmaModel.Proofs.FieldLimit.MeshCovariance.Gradient

/-! # Uniform smooth-test transition estimates for FieldMeshCovariance (L8205–L8234). -/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

open Bg FieldReverse

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)
local notation "Ambient" => ι → Amb n

/-- Rotation derivatives in the spin coordinate preserve joint smoothness in a parameter. -/
theorem rotation_family_smooth {F : E × Ambient → ℝ} (hF : Smooth F)
    (x : ι) (A : Amb n →L[ℝ] Amb n) :
    Smooth (fun z : E × Ambient => rotDeriv x A (fun v => F (z.1, v)) z.2) := by
  have he (z : E × Ambient) :
      rotDeriv x A (fun v => F (z.1, v)) z.2 =
        fderiv ℝ F z (0, siteGenerator x A z.2) := by
    have hi : HasFDerivAt (fun v : Ambient => (z.1, v))
        ((0 : Ambient →L[ℝ] E).prod (ContinuousLinearMap.id ℝ Ambient)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hd := (hF.differentiable (by simp) z).hasFDerivAt.comp z.2 hi
    change fderiv ℝ (F ∘ fun v => (z.1, v)) z.2 (siteGenerator x A z.2) = _
    rw [hd.fderiv]
    rfl
  simp_rw [he]
  exact (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    (contDiff_const.prodMk ((siteGenerator x A).contDiff.comp contDiff_snd))

/-- The signed diffusion generator preserves joint smoothness in a parameter. -/
theorem generator_family_smooth {V : Ambient → ℝ} {F : E × Ambient → ℝ}
    (hV : Smooth V) (hF : Smooth F) :
    Smooth (fun z : E × Ambient => spinDiffusionGen V (fun v => F (z.1, v)) z.2) := by
  unfold spinDiffusionGen freeSpinGen
  refine (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_).sub
    (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_)
  · exact rotation_family_smooth (rotation_family_smooth hF x _) x _
  · exact (rotation_family_smooth (hV.comp contDiff_snd) x _).mul
      (rotation_family_smooth hF x _)

variable {R : ℕ} [NeZero R] {β : ℝ}
local notation "State" => Config (Site R R) n
local notation "TorAmbient" => Site R R → Amb n
local notation "π" => torusLaw β R R n

/-- A smooth family and its first two generator images have uniformly bounded
continuous-test norms on a compact parameter set. -/
theorem family_bounds {V : TorAmbient → ℝ} {F : E × TorAmbient → ℝ}
    (hV : Smooth V) (hF : Smooth F) {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ q : State,
      |F (t, ambient q)| ≤ C ∧
      |spinDiffusionGen V (fun v => F (t, v)) (ambient q)| ≤ C ∧
      |spinDiffusionGen V (spinDiffusionGen V (fun v => F (t, v))) (ambient q)| ≤ C := by
  have ha : Continuous (ambient : State → TorAmbient) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hj : Continuous (fun z : E × State => (z.1, ambient z.2)) :=
    continuous_fst.prodMk (ha.comp continuous_snd)
  have h1 := (generator_family_smooth hV hF).continuous
  have h2 := (generator_family_smooth hV (generator_family_smooth hV hF)).continuous
  obtain ⟨B, hB⟩ := (hS.prod isCompact_univ).exists_bound_of_continuousOn
    (hF.continuous.comp hj).continuousOn
  obtain ⟨D, hD⟩ := (hS.prod isCompact_univ).exists_bound_of_continuousOn
    (h1.comp hj).continuousOn
  obtain ⟨A, hA⟩ := (hS.prod isCompact_univ).exists_bound_of_continuousOn
    (h2.comp hj).continuousOn
  refine ⟨max 0 (max B (max D A)), le_max_left _ _, fun t ht q => ?_⟩
  have hmem : (t, q) ∈ S ×ˢ (Set.univ : Set State) := ⟨ht, trivial⟩
  exact ⟨(hB _ hmem).trans (le_max_of_le_right (le_max_left _ _)),
    (hD _ hmem).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    (hA _ hmem).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩

end

end SigmaModel.FieldMeshCovarianceProof
