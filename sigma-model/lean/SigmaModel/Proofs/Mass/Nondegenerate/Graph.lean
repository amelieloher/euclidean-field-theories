module

public import SigmaModel.Defs.Mass.Tests
public import SigmaModel.Proofs.Bg.Forms.Links.SmoothGraph
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame

/-! Smooth real graph trials and their component norms at L6302–L6306, L6349. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MassNondegenerate

open FormCalc Bg.FormLinks Bg.Codifferential

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ} {μ : Measure (Config ι n)}
    [IsFiniteMeasure μ]

/-- Embed a smooth real scalar function into the unit-speed exterior graph. -/
def scalarTrial (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    extGraph ℝ μ (fun _ => 1) 0 := by
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ
    (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  let a : Smooth ℝ ι n 0 := ⟨L ∘ F, L.contDiff.comp hF⟩
  refine ⟨smoothGraphPair μ a, ?_⟩
  change smoothGraphPair μ a ∈ (extGraph ℝ μ (fun _ => 1) 0 : Set _)
  rw [extGraph_eq_closure]
  exact subset_closure (Set.mem_range_self a)

theorem scalarTrial_class (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    IsClass (scalarTrial (μ := μ) F hF).val.fst (fun q _ => F (ambient q)) ∧
      IsClass (scalarTrial (μ := μ) F hF).val.snd (massDifferential F) := by
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ
    (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  let a : Smooth ℝ ι n 0 := ⟨L ∘ F, L.contDiff.comp hF⟩
  obtain ⟨h₁, h₂⟩ := smoothGraphPair_class (ν := μ) a
  change IsClass (smoothGraphPair μ a).fst _ ∧ IsClass (smoothGraphPair μ a).snd _
  refine ⟨h₁, ?_⟩
  convert h₂ using 1
  funext q J
  have hd : fderiv ℝ a.toFun (ambient q) =
      L.comp (fderiv ℝ F (ambient q)) :=
    (L.hasFDerivAt.comp (ambient q)
      (hF.differentiable (by simp) (ambient q)).hasFDerivAt).fderiv
  simp [Smooth.ext, hd, massDifferential, L]

/-- The squared norms of a scalar trial are integrated squares of its components. -/
theorem scalarTrial_norms (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    ‖(scalarTrial (μ := μ) F hF).val.fst‖ ^ 2 = ∫ q, F (ambient q) ^ 2 ∂μ ∧
    ‖(scalarTrial (μ := μ) F hF).val.snd‖ ^ 2 =
      ∫ q, ∑ a : ι × Fin n, (fderiv ℝ F (ambient q) (frame q a)) ^ 2 ∂μ := by
  obtain ⟨h₁, h₂⟩ := scalarTrial_class (μ := μ) F hF
  constructor
  · change ‖(scalarTrial (μ := μ) F hF).val.fst.val‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₁] with q hq
    change _ = arr (fun _ => F (ambient q)) at hq
    rw [hq, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [arr, Real.norm_eq_abs, sq_abs]
  · change ‖(scalarTrial (μ := μ) F hF).val.snd.val‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₂] with q hq
    change _ = arr (massDifferential F q) at hq
    rw [hq, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp only [arr, massDifferential, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
      inv_one, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    norm_num
    exact ((Equiv.funUnique (Fin 1) (ι × Fin n)).sum_comp
      (fun a => (fderiv ℝ F (ambient q) (frame q a)) ^ 2))

/-- The profile action on a smooth graph trial is the directional derivative
along the profile-weighted skew field. -/
theorem scalarTrial_action {R : ℕ} [NeZero R]
    {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]
    (F : (Site R R → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F)
    (o : Site R R) (ℓ M : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ v : Amb n, ⟪v, Matrix.toEuclideanLin A v⟫_ℝ = 0) :
    (fun q => massRotationAction o ℓ M A (scalarTrial (μ := μ) F hF).val.snd q)
      =ᵐ[μ] fun q => fderiv ℝ F (ambient q)
        (fun x => massRotationProfile o ℓ M x • rotField A q x) := by
  classical
  filter_upwards [(scalarTrial_class (μ := μ) F hF).2] with q hq
  change (scalarTrial (μ := μ) F hF).val.snd.val q = arr (massDifferential F q) at hq
  unfold massRotationAction
  rw [hq]
  simp only [arr, massDifferential, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
    inv_one]
  let S (x : Site R R) := ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb n) x
  have hs (x : Site R R) :
      ∑ i : Fin n, rotField A q x i * fderiv ℝ F (ambient q) (frame q (x,i)) =
        fderiv ℝ F (ambient q) (S x (rotField A q x)) := by
    let P : Amb n →L[ℝ] Amb n :=
      ContinuousLinearMap.id ℝ _ - (innerSL ℝ (q x : Amb n)).smulRight (q x : Amb n)
    have h (i : Fin n) : frame q (x,i) = (S x ∘L P) (basisVec i) := by
      simp [frame, ambFrame, S, P, tang, ambient, ContinuousLinearMap.single_apply,
        Pi.single_sub, Pi.single_smul]
      funext z
      by_cases hz : z = x <;> simp [hz]
    simp_rw [h, ← smul_eq_mul, ← map_smul, ← map_sum, Bg.FormClasses.sum_smul_basisVec]
    change fderiv ℝ F (ambient q) (S x (tang (q x) (rotField A q x))) = _
    rw [tang, show ⟪(q x : Amb n), rotField A q x⟫_ℝ = 0 from hA _, zero_smul, sub_zero]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_mul, hs]
  simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ massRotationBox o ℓ M
  · rw [Finset.sum_eq_single_of_mem x hx]
    · simp [S, ContinuousLinearMap.single_apply]
    · intro y _ hy
      simp [S, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hy)]
  · rw [Finset.sum_eq_zero]
    · simp [massRotationProfile, hx]
    · intro y hy
      have hne : x ≠ y := fun he => hx (he ▸ hy)
      simp [S, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hne]

end

end SigmaModel.MassNondegenerate




