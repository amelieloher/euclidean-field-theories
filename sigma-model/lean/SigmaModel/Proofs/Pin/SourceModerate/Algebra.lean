module

public import SigmaModel.Proofs.Pin.SourceModerate.Calculus
public import SigmaModel.Defs.Pin.Local

/-! Algebraic source estimates for L4402–L4409. -/

public section

namespace SigmaModel.PinSourceModerateProof

open Bg LiftFlatScore
open scoped Matrix RealInnerProductSpace

noncomputable section

abbrev PlaneArray (n : ℕ) := RotPlane n → ℝ

private def generatorMap (n : ℕ) : PlaneArray n →L[ℝ] (Amb n →L[ℝ] Amb n) :=
  ∑ a, (ContinuousLinearMap.proj a).smulRight (planeGenerator a)

/-- A local generator has a uniform jet bound, with a constant depending only on n. -/
theorem generator_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {r : ℕ} {p : E} {B : ℝ} (f : E → LiftLabel X n → ℝ) (x : X), 0 ≤ B →
      (∀ a, LiftFlatScore.JetAt r (fun y => f y a) p B) →
      LiftFlatScore.JetAt r (fun y => liftGenerator (f y) x) p (C*B) := by
  refine ⟨max 1 ‖generatorMap n‖, le_max_left _ _, ?_⟩
  intro E X _ _ r p B f x hB hf
  have h := (SpinAuxPotential.jet_pi hB (fun a : RotPlane n => hf (x,a))).map
    (generatorMap n)
  have he : (generatorMap n ∘ fun y a => f y (x,a)) =
      fun y => liftGenerator (f y) x := by
    funext y
    simp [generatorMap, liftGenerator]
  rw [he] at h
  exact h.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

private def planeCoordMap {n : ℕ} (a : RotPlane n) :
    (Amb n →L[ℝ] Amb n) →L[ℝ] ℝ :=
  (EuclideanSpace.proj a.1.2).comp
    (ContinuousLinearMap.apply ℝ (Amb n) (EuclideanSpace.single a.1.1 1))

/-- The Lie bracket is bilinear in the site coefficients. -/
theorem comm_jet (n r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p : E} {B₁ B₂ : ℝ} (f g : E → LiftLabel X n → ℝ), 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ a, LiftFlatScore.JetAt r (fun y => f y a) p B₁) →
      (∀ a, LiftFlatScore.JetAt r (fun y => g y a) p B₂) →
      ∀ a, LiftFlatScore.JetAt r (fun y => pinComm (f y) (g y) a) p (C*B₁*B₂) := by
  obtain ⟨G, hG, hgen⟩ := generator_jet n
  let : NormedAddCommGroup (Amb n →L[ℝ] Amb n) := inferInstance
  let : NormedSpace ℝ (Amb n →L[ℝ] Amb n) := inferInstance
  let P := 1 + ∑ a : RotPlane n, ‖planeCoordMap a‖
  have hP : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let C := P * (2 * 2^r * G^2)
  have hC : 1 ≤ C := by
    dsimp [C]
    exact one_le_mul_of_one_le_of_one_le hP
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ hG))
  refine ⟨C, hC, ?_⟩
  intro E X _ _ p B₁ B₂ f g hB₁ hB₂ hf hg a
  have hfa := hgen f a.1 hB₁ hf
  have hga := hgen g a.1 hB₂ hg
  let M := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  have hM : ‖M‖ ≤ 1 := ContinuousLinearMap.norm_compL_le _ _ _ _
  have hfg := (hfa.bilinear hga M).sub (hga.bilinear hfa M)
  have h := hfg.map (planeCoordMap a.2)
  have h' : LiftFlatScore.JetAt r (fun y => pinComm (f y) (g y) a) p _ := h
  have hp : ‖planeCoordMap a.2‖ ≤ P :=
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a.2)).trans (by
      dsimp [P]; linarith)
  refine h'.mono ?_
  dsimp [C]
  calc
    _ ≤ P * (2^r * 1 * (G*B₁) * (G*B₂) + 2^r * 1 * (G*B₂) * (G*B₁)) := by
      gcongr
    _ = _ := by ring

/-- Basis coefficients have constant jets bounded by one. -/
theorem basis_jet {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (p : E) (a b : LiftLabel X n) :
    LiftFlatScore.JetAt r (fun _ : E => pinBasis a b) p 1 := by
  classical
  apply (LiftFlatScore.JetAt.const r (pinBasis a b) p).mono
  by_cases h : b = a <;> simp [pinBasis, h]

/-- The vertical projection of a unit rotation has uniformly bounded entries. -/
theorem vertical_bound (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : Type) (V : Config X n) (a b : LiftLabel X n), ‖pinVertical V (pinBasis a) b‖ ≤ C := by
  obtain ⟨G, hG, hgen⟩ := generator_jet n
  let C := G + 2 * n * G + 1
  refine ⟨C, by dsimp [C]; linarith [show 0 ≤ 2 * n * G by positivity], ?_⟩
  intro X V a b
  have hgen' := hgen (E := ℝ) (r := 0) (p := 0)
    (fun _ => pinBasis a) b.1 zero_le_one (basis_jet 0 a)
  have hG' : ‖liftGenerator (pinBasis a) b.1‖ ≤ G := by
    simpa [norm_iteratedFDeriv_zero] using hgen'.norm_le 0 le_rfl
  let A := spinMatrix (liftGenerator (pinBasis a) b.1)
  have hA i j : ‖A i j‖ ≤ G := by
    calc
      _ ≤ ‖liftGenerator (pinBasis a) b.1 (EuclideanSpace.single j 1)‖ :=
        PiLp.norm_apply_le _ _
      _ ≤ ‖liftGenerator (pinBasis a) b.1‖ * ‖EuclideanSpace.single j (1:ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ G := by simpa using hG'
  have hV j : ‖(V b.1 : Amb n) j‖ ≤ 1 := (PiLp.norm_apply_le _ _).trans (by simp)
  have hv i : ‖(A *ᵥ (V b.1 : Amb n)) i‖ ≤ n * G := by
    change ‖∑ j, A i j * (V b.1 : Amb n) j‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, G * 1 := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA _ _) (hV _) (norm_nonneg _) (by linarith)
      _ = _ := by simp
  change ‖A b.2.1.2 b.2.1.1 -
    ((A *ᵥ (V b.1 : Amb n)) b.2.1.2 * (V b.1 : Amb n) b.2.1.1 -
     (V b.1 : Amb n) b.2.1.2 * (A *ᵥ (V b.1 : Amb n)) b.2.1.1)‖ ≤ C
  apply (norm_sub_le _ _).trans
  apply le_trans (b := G + 2*n*G)
  · apply add_le_add (hA _ _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (n*G)*1 + 1*(n*G) := by gcongr <;> first | exact hv _ | exact hV _
      _ = 2*n*G := by ring
  · dsimp [C]; linarith

end

end SigmaModel.PinSourceModerateProof
