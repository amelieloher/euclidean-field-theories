module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Restriction of a test to the fine field (t.grad.project, P2:L3597)

A function of the fine field and the observation, differentiated in the fine field at a fixed
observation. Its smoothness and its site derivatives are those of the joint function.
-/

public section

open SigmaModel.Compact SigmaModel.Grad

namespace SigmaModel.GradProjectionVariance

variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

/-- The fine velocity as a velocity of the joint field. -/
private def inlCoord : X ⊕ Y → ((X → Amb n) →L[ℝ] Amb n)
  | .inl x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x
  | .inr _ => 0

private def inlCLM : (X → Amb n) →L[ℝ] (X ⊕ Y → Amb n) :=
  ContinuousLinearMap.pi inlCoord

private def joinAmb (V : Config Y n) (v : X → Amb n) : X ⊕ Y → Amb n :=
  Sum.elim v (Bg.ambientConfig V)

omit [Fintype X] [Fintype Y] in
private theorem joinAmb_eq (V : Config Y n) :
    joinAmb (X := X) V = fun v => inlCLM v + Sum.elim (0 : X → Amb n) (Bg.ambientConfig V) := by
  funext v z
  rcases z with x | y <;> simp [joinAmb, inlCLM, inlCoord]

private theorem hasFDerivAt_joinAmb (V : Config Y n) (v : X → Amb n) :
    HasFDerivAt (joinAmb V) (inlCLM (Y := Y)) v := by
  rw [joinAmb_eq]
  exact inlCLM.hasFDerivAt.add_const _

private theorem contDiff_joinAmb (V : Config Y n) :
    ContDiff ℝ (⊤ : ℕ∞) (joinAmb (X := X) V) := by
  rw [joinAmb_eq]
  exact (inlCLM (X := X) (Y := Y) (n := n)).contDiff.add contDiff_const

omit [Fintype X] [Fintype Y] in
private theorem extension_join {E : Type*} [Zero E] (H : Config (X ⊕ Y) n → E) (V : Config Y n)
    {v : X → Amb n} (hv : ∀ x, v x ≠ 0) :
    normalizedExtension (fun q => H (joinState (q, V))) v =
      normalizedExtension H (joinAmb V v) := by
  have hv' : ∀ z, joinAmb V v z ≠ 0 := by
    intro z
    rcases z with x | y
    · exact hv x
    · exact CompactLocalCentres.spin_ne_zero (V y)
  unfold normalizedExtension
  rw [dite_eq_left hv, dite_eq_left hv']
  refine congrArg H (funext fun z => ?_)
  rcases z with x | y
  · rfl
  · exact (CompactLocalCentres.unitSpin_coe (V y) _).symm

private theorem extension_comp {Z : Type*} (A : ℂ →L[ℝ] ℝ) (K : Config Z n → ℂ) :
    normalizedExtension (fun z => A (K z)) = A ∘ normalizedExtension K := by
  funext v
  unfold normalizedExtension
  simp only [Function.comp_apply]
  split_ifs <;> simp

omit [Fintype X] [Fintype Y] in
private theorem joinAmb_ambient (V : Config Y n) (q : Config X n) :
    joinAmb V (Bg.ambientConfig q) = Bg.ambientConfig (joinState (q, V)) := by
  funext z
  rcases z with x | y <;> rfl

omit [Fintype X] in
private theorem ne_zero_of_mem {D : Set (Config X n)} {v : X → Amb n} (hv : v ∈ ambientChart D) :
    ∀ x, v x ≠ 0 :=
  hv.1

/-- The restriction of a smooth joint function is smooth on the fine chart. -/
theorem contDiffOn_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Config (X ⊕ Y) n → E} {D : Set (Config (X ⊕ Y) n)} {D' : Set (Config X n)}
    (V : Config Y n) (hH : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart D))
    (hD : ∀ q ∈ D', joinState (q, V) ∈ D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun q => H (joinState (q, V)))
      (ambientChart D') := by
  have hmaps : Set.MapsTo (joinAmb V) (ambientChart D') (ambientChart D) := by
    rintro v ⟨hv, hm⟩
    have hv' : ∀ z, joinAmb V v z ≠ 0 := by
      intro z
      rcases z with x | y
      · exact hv x
      · exact CompactLocalCentres.spin_ne_zero (V y)
    refine ⟨hv', ?_⟩
    have he : (fun z => unitSpin (joinAmb V v z) (hv' z)) =
        joinState (fun x => unitSpin (v x) (hv x), V) := by
      funext z
      rcases z with x | y
      · rfl
      · exact CompactLocalCentres.unitSpin_coe (V y) _
    rw [he]
    exact hD _ hm
  refine (hH.comp (contDiff_joinAmb V).contDiffOn hmaps).congr fun v hv => ?_
  exact extension_join H V (ne_zero_of_mem hv)

/-- The site derivative at fixed observation is the joint derivative at the fine site. -/
theorem complexSiteSq_restrict [DecidableEq X] [DecidableEq Y] (H : Config (X ⊕ Y) n → ℂ)
    (V : Config Y n) (q : Config X n)
    (hH : DifferentiableAt ℝ (normalizedExtension H) (Bg.ambientConfig (joinState (q, V))))
    (x : X) :
    complexSiteSq (fun q => H (joinState (q, V))) q x =
      complexSiteSq H (joinState (q, V)) (.inl x) := by
  have hder (A : ℂ →L[ℝ] ℝ) (w : Amb n) :
      derivative (fun q => A (H (joinState (q, V)))) q (Pi.single x w) =
        derivative (fun z => A (H z)) (joinState (q, V)) (Pi.single (.inl x) w) := by
    have hnz : ∀ᶠ v in nhds (Bg.ambientConfig q), ∀ y, v y ≠ 0 := by
      rw [Filter.eventually_all]
      intro y
      exact (continuous_apply y).continuousAt.eventually_ne
        (CompactLocalCentres.spin_ne_zero (q y))
    have he : normalizedExtension (fun q => A (H (joinState (q, V)))) =ᶠ[nhds (Bg.ambientConfig q)]
        fun v => A (normalizedExtension H (joinAmb V v)) := by
      filter_upwards [hnz] with v hv
      rw [extension_comp A (fun q => H (joinState (q, V))), Function.comp_apply,
        extension_join H V hv]
    have hH' : HasFDerivAt (normalizedExtension H)
        (fderiv ℝ (normalizedExtension H) (Bg.ambientConfig (joinState (q, V))))
        (joinAmb V (Bg.ambientConfig q)) := by
      rw [joinAmb_ambient]
      exact hH.hasFDerivAt
    have h0 := HasFDerivAt.comp (Bg.ambientConfig q) hH'
      (hasFDerivAt_joinAmb V (Bg.ambientConfig q))
    have h1 : HasFDerivAt (fun v => A (normalizedExtension H (joinAmb V v)))
        (A.comp ((fderiv ℝ (normalizedExtension H) (Bg.ambientConfig (joinState (q, V)))).comp
          (inlCLM (Y := Y)))) (Bg.ambientConfig q) :=
      A.hasFDerivAt.comp (Bg.ambientConfig q) h0
    have h2 : (inlCLM (Y := Y)) (Pi.single x w) = Pi.single (.inl x) w := by
      funext z
      rcases z with y | y
      · rcases eq_or_ne y x with rfl | hy
        · simp [inlCLM, inlCoord]
        · simp [inlCLM, inlCoord, hy]
      · simp [inlCLM, inlCoord]
    unfold derivative
    rw [he.fderiv_eq, h1.fderiv, extension_comp A H, fderiv_comp _ A.differentiableAt hH,
      ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, h2]
  unfold complexSiteSq siteDerivativeSq
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hder Complex.reCLM _)
  · exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hder Complex.imCLM _)

end SigmaModel.GradProjectionVariance

end
