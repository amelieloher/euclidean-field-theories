module

public import SigmaModel.Proofs.Point.FreeHeat.FormLift
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests

/-! Lifting the free gradient graph for PointFreeGenerator, L7458–L7463 and survey §3.3. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FreeHeat

open FormCalc Bg.Penalty ConditionalWave

noncomputable section

variable {n t w : ℕ} (I : Finset (Site t w))

/-- Regard a finite-square cylinder as an ambient cylinder. -/
abbrev liftTest (F : LocalFun I n) : LocalFun (Site t w) n where
  sites := I
  toFun := F.toFun ∘ (ContinuousLinearMap.pi fun y : F.sites =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Amb n) (y : I))
  smooth := F.smooth.comp (ContinuousLinearMap.pi fun y : F.sites =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Amb n) (y : I)).contDiff

theorem liftTest_val (F : LocalFun I n) (q : Config (Site t w) n) :
    (liftTest I F).val q = F.val (I.restrict q) := by
  simp [liftTest, LocalFun.val, Function.comp_def, ContinuousLinearMap.coe_pi']

private theorem liftTest_ambGrad (F : LocalFun I n) (q : Config (Site t w) n)
    (x : I) (i : Fin n) :
    (liftTest I F).ambGrad q x i = F.ambGrad (I.restrict q) x i := by
  classical
  let L : (I → Amb n) →L[ℝ] (F.sites → Amb n) :=
    ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (y : I)
  have hd : fderiv ℝ (liftTest I F).toFun (ambient (I.restrict q)) =
      (fderiv ℝ F.toFun (L (ambient (I.restrict q)))).comp L := by
    exact ((F.smooth.differentiable (by simp) _).hasFDerivAt.comp _
      L.hasFDerivAt).fderiv
  have hx' : (x : Site t w) ∈ (liftTest I F).sites := x.property
  simp only [LocalFun.ambGrad, hx', dite_true]
  have he : (fun y : (liftTest I F).sites => (q y : Amb n)) =
      ambient (I.restrict q) := rfl
  rw [he, hd, ContinuousLinearMap.comp_apply]
  have hx'' : (⟨(x : Site t w), hx'⟩ : (liftTest I F).sites) = x := Subtype.ext rfl
  rw [hx'']
  split_ifs with hx
  · congr 1
    funext y
    by_cases hy : (y : I) = x
    · have hy' : y = ⟨x, hx⟩ := Subtype.ext hy
      subst y
      simp [L]
    · have hne : y ≠ ⟨x, hx⟩ := fun he => hy (congrArg Subtype.val he)
      simp [L, hy, hne]
  · rw [← (fderiv ℝ F.toFun (L (ambient (I.restrict q)))).map_zero]
    congr 1
    funext y
    have hy : (y : I) ≠ x := fun he => hx (he ▸ y.property)
    simp [L, hy]

theorem liftTest_grad (F : LocalFun I n) (q : Config (Site t w) n) (x : Site t w) :
    (liftTest I F).grad q x =
      extendForm I (fun z => F.grad z.1 z.2) (q, x) := by
  classical
  by_cases hx : x ∈ I
  · let y : I := ⟨x, hx⟩
    have h := liftTest_ambGrad I F q y
    ext i
    simp only [extendForm, extendField, hx, dite_true]
    change (liftTest I F).grad q y i = F.grad (I.restrict q) y i
    simp only [LocalFun.grad, WithLp.ofLp_toLp, h]
    rfl
  · ext i
    simp [extendForm, extendField, hx, LocalFun.grad, LocalFun.ambGrad]

variable {μ : Measure (Config (Site t w) n)} [SFinite μ]
    {ν : Measure (Config I n)} {c : ENNReal}

/-- Pullback of scalar classes together with zero extension of their gradients. -/
theorem lift_graph (hc : c ≠ ⊤) (h : μ.map I.restrict ≤ c • ν)
    {f : FunL2 ν} {d : FormL2 ν} (hd : WithLp.toLp 2 (f, d) ∈ gradGraph ν) :
    WithLp.toLp 2 (pullLp (Finset.measurable_restrict I) hc h f,
      formLift I hc h d) ∈ gradGraph μ := by
  let A := pullLp (E := ℂ) (Finset.measurable_restrict I) hc h
  let B := formLift I hc h
  let J := (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
    ((A.prodMap B).comp (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap)
  let G := gradGraph μ
  have hclosed : IsClosed (G.comap J.toLinearMap : Set (RangeState ν)) := by
    change IsClosed (J ⁻¹' (G : Set (RangeState μ)))
    exact (Submodule.isClosed_topologicalClosure _).preimage J.continuous
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hclosed) hd
  rintro p ⟨F, hF, hD⟩
  change J p ∈ gradGraph μ
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨liftTest I F, ?_, ?_⟩
  · change A p.fst =ᵐ[μ] (liftTest I F).val
    have hm : Measure.QuasiMeasurePreserving I.restrict μ ν :=
      ⟨Finset.measurable_restrict I, Measure.absolutelyContinuous_of_le_smul h⟩
    exact (pullLp_ae _ hc h p.fst).trans ((hm.ae_eq_comp hF).trans
      (Filter.Eventually.of_forall fun q => (liftTest_val I F q).symm))
  · change B p.snd =ᵐ[μ.prod Measure.count] _
    exact (formLift_ae I hc h p.snd).trans
      ((extend_ae_eq I h hD).trans (Filter.Eventually.of_forall fun z =>
        (liftTest_grad I F z.1 z.2).symm))

end

end SigmaModel.FreeHeat
