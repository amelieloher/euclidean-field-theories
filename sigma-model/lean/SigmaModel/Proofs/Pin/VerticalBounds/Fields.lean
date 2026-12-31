module

public import SigmaModel.Proofs.Pin.VerticalBounds.Matrices
public import SigmaModel.Statements.Pin.Growth
public import SigmaModel.Proofs.Lift.Equivariance.Horizontal
public import SigmaModel.Proofs.Lift.Equivariance.Algebra

/-! Linear projection identities and the local tensor divergence for PinVerticalBounds,
L4632–L4635. -/

public section

open scoped Matrix
namespace SigmaModel.PinVerticalProof

open Bg FormCalc CostFixedRotation

noncomputable section

/-- Site extraction as a linear map on lift arrays. -/
def siteRead {G : Type} {n : ℕ} (x : G) :
    (LiftLabel G n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (RotPlane n) :=
  { toFun := fun h => liftAtSite h x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem siteRead_eq {G : Type} {n : ℕ} (x : G) (a : LiftLabel G n → ℝ) :
    siteRead x a = liftAtSite a x := by rfl

theorem pinVertical_linear {G : Type} {n : ℕ} (q : Config G n) :
    ∃ V : (LiftLabel G n → ℝ) →ₗ[ℝ] (LiftLabel G n → ℝ), ∀ a, V a = pinVertical q a := by
  let V : (LiftLabel G n → ℝ) →ₗ[ℝ] (LiftLabel G n → ℝ) :=
    { toFun := pinVertical q
      map_add' := by
        intro a b
        ext ⟨x, τ⟩
        have he := map_add ((projectPlane (q x)).comp (siteRead x)) a b
        simp only [LinearMap.comp_apply, siteRead_eq, ← projectPlane_site] at he
        exact congrArg (fun v : EuclideanSpace ℝ (RotPlane n) => v τ) he
      map_smul' := by
        intro c a
        ext ⟨x, τ⟩
        have he := map_smul ((projectPlane (q x)).comp (siteRead x)) c a
        simp only [LinearMap.comp_apply, siteRead_eq, ← projectPlane_site] at he
        exact congrArg (fun v : EuclideanSpace ℝ (RotPlane n) => v τ) he }
  exact ⟨V, fun _ => rfl⟩

theorem pinLocal_horizontal_smooth {n L : ℕ} [NeZero L] {D : LiftStepData n L}
    {X : TorusChain} {i order : ℕ} (H : PinPatchCoefficients D order X i)
    (V : Config (X.Grp (i + 1)) n)
    (h : LiftLabel (X.Grp (i + 1)) n → ℝ)
    (T : Matrix (LiftLabel (X.Grp (i + 1)) n) (LiftLabel (X.Grp (i + 1)) n) ℝ) :
    let C := fun q => D.pinLocal order X i q V h T
    (∀ q, PinAlternating (C q) ∧ PinHorizontal q (C q)) ∧
      (∀ a b, PinSmooth (fun q => C q a b)) := by
  classical
  intro C
  have halt q S a b := (H S).1 q V |>.1 a b
  have hhor q S a := (H S).1 q V |>.2 a
  refine ⟨fun q => ⟨?_, ?_⟩, ?_⟩
  · intro a b
    change (∑ z, h z * D.pinLocalTensor order X i q V (.inl z) a b) +
        (∑ z, ∑ w, T z w * D.pinLocalTensor order X i q V (.inr (z,w)) a b) / 2 =
      -((∑ z, h z * D.pinLocalTensor order X i q V (.inl z) b a) +
        (∑ z, ∑ w, T z w * D.pinLocalTensor order X i q V (.inr (z,w)) b a) / 2)
    simp_rw [halt q _ a b, mul_neg, Finset.sum_neg_distrib]
    ring
  · intro a
    obtain ⟨P, hP⟩ := pinVertical_linear q
    rw [← hP]
    have he : C q a =
        (∑ z, h z • D.pinLocalTensor order X i q V (.inl z) a) +
          (1/2 : ℝ) • ∑ z, ∑ w, T z w • D.pinLocalTensor order X i q V (.inr (z,w)) a := by
      funext b
      simp [C, LiftStepData.pinLocal, div_eq_mul_inv, mul_comm]
    rw [he, map_add, map_sum, map_smul, map_sum]
    simp_rw [map_sum, map_smul]
    simp [hP, hhor]
  · intro a b
    have hs (S : PinSource (X.Grp (i + 1)) n) :
        PinSmooth (fun q => D.pinLocalTensor order X i q V S a b) := by
      obtain ⟨F, hF, he⟩ := (H S).2 a b |>.1
      let f : (X.Grp i → Amb n) → (X.Grp i ⊕ X.Grp (i + 1) → Amb n) :=
        fun r => Sum.elim r (ambientConfig V)
      have hf : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) f := by
        apply contDiff_pi.mpr
        rintro (x | y)
        · exact contDiff_apply ℝ _ x
        · exact contDiff_const
      refine ⟨F ∘ f, hF.comp hf, fun q => ?_⟩
      let r : Config (X.Grp i ⊕ X.Grp (i + 1)) n := Sum.elim q V
      have hr : f (ambientConfig q) = ambientConfig r := by
        funext z
        cases z <;> rfl
      simpa [Function.comp_def, hr, r] using he r
    choose F hF he using hs
    refine ⟨fun r => (∑ z, h z * F (.inl z) r) +
      (∑ z, ∑ w, T z w * F (.inr (z,w)) r) / 2, ?_, ?_⟩
    · exact (ContDiff.sum fun z _ => contDiff_const.mul (hF (.inl z))).add
        ((ContDiff.sum fun z _ => ContDiff.sum fun w _ =>
          contDiff_const.mul (hF (.inr (z,w)))).div_const 2)
    · intro q
      simp only [he, C, LiftStepData.pinLocal, Matrix.of_apply]

/-- A plane-wise prediction transports the vertical field after projecting at the input.
Horizontal kernel corrections vanish under that projection. -/
theorem kernel_vertical {G Y : Type} [Fintype Y] {n : ℕ}
    (q : Config G n) (k : Matrix (LiftLabel G n) (LiftLabel Y n) ℝ)
    (P : G → Y → ℝ) (a : LiftLabel Y n → ℝ) (x : G)
    (hK : ∀ b, ∃ u : Amb n, inner ℝ (q x : Amb n) u = 0 ∧
      ∀ τ, (k - liftPlaneKernel (n := n) P) (x, τ) b = liftPlaneCoord τ (spinGenerator (q x) u)) :
    liftAtSite (pinVertical q (k *ᵥ a)) x =
      ∑ y, P x y • projectPlane (q x) (liftAtSite a y) := by
  classical
  let Q := liftPlaneKernel (n := n) P
  have hsplit : k *ᵥ a = Q *ᵥ a + (k - Q) *ᵥ a := by
    rw [Matrix.sub_mulVec]
    abel
  have hp : liftAtSite (Q *ᵥ a) x = ∑ y, P x y • liftAtSite a y := by
    apply PiLp.ext
    intro τ
    change (Q *ᵥ a) (x, τ) = (∑ y, P x y • liftAtSite a y).ofLp τ
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact LiftOneProof.plane_apply P a (x, τ)
  have hc : liftAtSite ((k - Q) *ᵥ a) x =
      ∑ b, a b • liftAtSite (fun α => (k - Q) α b) x := by
    apply PiLp.ext
    intro τ
    change ((k - Q) *ᵥ a) (x, τ) = (∑ b, a b • liftAtSite (fun α => (k - Q) α b) x).ofLp τ
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    change ∑ b, (k - Q) (x, τ) b * a b = ∑ b, a b * (k - Q) (x, τ) b
    simp only [mul_comm]
  have hz (b : LiftLabel Y n) :
      projectPlane (q x) (liftAtSite (fun α => (k - Q) α b) x) = 0 := by
    obtain ⟨u, hu, hb⟩ := hK b
    have he : liftAtSite (fun α => (k - Q) α b) x =
        planeVector (spinMatrix (spinGenerator (q x) u)) := by
      apply PiLp.ext
      intro τ
      change (k - Q) (x, τ) b =
        (spinMatrix (spinGenerator (q x) u)) τ.1.2 τ.1.1
      exact hb τ
    rw [he]
    exact projectPlane_horizontal (q x) u hu
  rw [projectPlane_site, hsplit, ← siteRead_eq x, map_add, siteRead_eq, siteRead_eq,
    hp, hc, map_add, map_sum, map_sum]
  simp_rw [map_smul, hz, smul_zero, Finset.sum_const_zero, add_zero]

end
end SigmaModel.PinVerticalProof
