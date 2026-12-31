module

public import SigmaModel.Proofs.Exp.WeightLaw.TestBounds
public import SigmaModel.Proofs.Exp.WeightLaw.OptionalBudget
public import SigmaModel.Proofs.Exp.WeightLaw.MixedOutputLocal
public import SigmaModel.Proofs.Exp.IntegralBase.IntegrandMeas

/-! # Common physical test for the mixed-law integral (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

open IntegralBase ExpComponents ExpRegion ExpMarginals MeasureTheory Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- All properties of the common integrand needed for a change of law. -/
structure TestPackage (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G')) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  output : ∀ A q, DependsOn
    (fun V => X.integrand (X.selections.support C) C V A q) (X.selections.support C : Set G')
  input : ∀ A, (∀ y k, A y = some k → k ∈ X.g.block) → ∀ V,
    DependsOn (X.integrand (X.selections.support C) C V A)
      ((X.sites (X.selections.support C) : Finset G) : Set G)
  measurable : ∀ A, Measurable (fun p : Config G' n × Config G n =>
    X.integrand (X.selections.support C) C p.1 A p.2)
  cap : ∀ A V q, X.integrand (X.selections.support C) C V A q ≠ 0 →
    ∀ i ∈ physicalSites X (X.selections.support C) C,
      X.turnSq V q i ≤ (3*X.Kc*X.u)^2
  value : ∀ A, (∀ y k, A y = some k → k ∈ X.g.block) →
    ∀ V, X.GoodOutput C V → ∀ q, ‖X.integrand (X.selections.support C) C V A q‖ ≤ M
  smooth : (∀ l ∈ C, l.outs = ∅) → ∀ A, (∀ y k, A y = some k → k ∈ X.g.block) →
    ∀ V, X.GoodOutput C V → ∀ q j (D : Fin j → G' → Skew n),
      ContDiffAt ℝ 8 (fun z => X.integrand (X.selections.support C) C (rotateSpins D z V) A
        (X.moveInput (physicalSites X (X.selections.support C) C ∪
          X.fixed (X.selections.support C) (StepOn.patternOf C)) D z q)) 0
  jets : (∀ l ∈ C, l.outs = ∅) → ∀ A, (∀ y k, A y = some k → k ∈ X.g.block) →
    ∀ V, X.GoodOutput C V → ∀ q j (D : Fin j → G' → Skew n), j ≤ 8 →
      (∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ∀ k ≤ 8, ‖iteratedFDeriv ℝ k
        (fun z => X.integrand (X.selections.support C) C (rotateSpins D z V) A
          (X.moveInput (physicalSites X (X.selections.support C) C ∪
            X.fixed (X.selections.support C) (StepOn.patternOf C)) D z q)) 0‖ ≤ M

/-- The local regularity and the independent budgets of the compulsory and optional
factors furnish the test properties of one selection. -/
theorem test_package [NeZero n] (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (hsc : ReadScales X.toStepData) (hu' : 0 < X.u')
    (hm' : (X.g.side : ℝ)*(X.S.rStar*Real.log (2/X.u')) ≤ X.M/8)
    (hM : 2*(cutRange X.M:ℝ)+X.g.side+1 ≤ X.M)
    (hmask : X.S.rStar*Real.log (2/X.u)+1 ≤ X.M)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {δ κ : ℝ} (hF : X.F.IsRegular X.T 8 X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ) (hKc : 0 < X.Kc) (hW : 0 < X.W)
    (D C₀ U M : ℝ) (hC₀ : 1 ≤ C₀) (hU : 0 ≤ U)
    (hvalue : U*C₀^C.card ≤ M) (hjet : C₀^C.card*max 1 (jetScale X C D)^8 ≤ M)
    (hpow : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → 𝕜) (x : E) (p : Fin 3) (w d : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ d →
      ContDiffAt ℝ 8 f x →
      (∀ j ≤ 8, ‖iteratedFDeriv ℝ j f x‖ ≤ w * d ^ j) →
      ContDiffAt ℝ 8 (StepOn.powerPart p ∘ f) x ∧
      ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
        (C₀ * w ^ (p.val + 1)) * (4 * d) ^ j)
    (hcut : ∀ s, CutoffJets X s D)
    (w : TermKind → G' → Finset G' → ℝ)
    (hw : ∀ k, X.KindBound 8 k (w k)) (hw' : ∀ k o P, w k o P ≤ 1)
    (hN : ∀ P J q, ‖X.K P J q‖ ≤ 1)
    (hmarked : ∀ V q act A, (∀ y k, A y = some k → k ∈ X.g.block) →
      |X.marked ⟨X.selections.support C,StepOn.patternOf C,V,q⟩ act A| ≤ U)
    (hmarkjet : (∀ l ∈ C, l.outs = ∅) → ∀ A, (∀ y k, A y = some k → k ∈ X.g.block) →
      ∀ V, X.GoodOutput C V → ∀ q, JetAt 8 X.u' (fun W => X.marked
      ⟨X.selections.support C,StepOn.patternOf C,W,q⟩ (fixedAct X C) A) V 1) :
    TestPackage X C M := by
  let : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let B := X.selections.support C
  let m := StepOn.patternOf C
  have hu := hsc.threshold
  have hR := hsc.radius
  have hD := (hcut ⟨B,m,Classical.choice (inferInstance : Nonempty (Config G' n)),
    Classical.choice (inferInstance : Nonempty (Config G n))⟩).one_le
  have hM₀ : 0 ≤ M := (mul_nonneg hU (pow_nonneg (zero_le_one.trans hC₀) _)).trans hvalue
  refine ⟨hM₀,?_,?_,?_,?_,?_,?_,?_⟩
  · intro A q V W hVW
    exact (show OutputContext X C V W from ⟨hsc,hc,hu',hm',fun y hy => hVW y hy⟩).integrand_eq A q
  · intro A hA V q q' hqq'
    have hctx : ReadContext X B C V q q' :=
      ⟨hg.lawful,hc,hsc.side,Finset.Subset.rfl,hsc.avg,fun x hx =>
        hqq' x (sites_mono X (read_subset_support X hg.lawful hsc.side C) hx)⟩
    exact hctx.integrand_eq A hA hF hK hu hR hsc.mask
  · intro A
    let V₀ : Config G' n := Classical.choice (inferInstance : Nonempty (Config G' n))
    exact MeasFields.integrand X Prod.fst Prod.snd measurable_fst measurable_snd B hu hKc hW
      hF hK (X.parent V₀) (V₀,X.parent V₀) C A
  · intro A V q h
    exact integrand_physical_small X B C V A q hu hKc h
  · intro A hA V hGood q
    let s : StepState n G G' := ⟨B,m,V,q⟩
    have hpow' (p : Fin 3) (z : 𝕜) (hz : ‖z‖ ≤ 1) : ‖StepOn.powerPart p z‖ ≤ C₀ := by
      obtain ⟨_,h⟩ := hpow (fun _ : ℝ => z) 0 p 1 1 zero_le_one le_rfl zero_le_one
        contDiffAt_const (by
          intro j hj
          by_cases h : j = 0
          · subst j; simpa using hz
          · simp [iteratedFDeriv_const_of_ne h])
      simpa only [norm_iteratedFDeriv_zero,one_pow,mul_one,pow_zero,Function.comp_apply]
        using h 0 (by norm_num)
    have hfac (l : StepLabel G G') (hl : l ∈ C) : ‖X.factor s l‖ ≤ C₀ :=
      optional_factor_bound X s C₀ hC₀ hu hKc w hw hw' hN hpow' l
        (fun y hy => Finset.mem_biUnion.mpr ⟨l,hl,hy⟩) (hGood l hl)
    unfold StepOn.integrand
    rw [norm_mul,RCLike.norm_ofReal,norm_prod]
    exact (mul_le_mul (hmarked V q _ A hA)
      ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac).trans_eq (by simp))
      (by positivity) hU).trans hvalue
  · intro hno A hA V hgood q j R
    exact (unmarked_test_jets X C V q A hno hgood hA hg hc hsc.avg hM hR hu hmask hsym hF
      hK hKc hW D C₀ hC₀ hpow hcut w hw hw' hN (hmarkjet hno A hA V hgood q) R).1
  · intro hno A hA V hgood q j R hj hDir k hk
    have hh := (unmarked_test_jets X C V q A hno hgood hA hg hc hsc.avg hM hR hu hmask hsym hF
      hK hKc hW D C₀ hC₀ hpow hcut w hw hw' hN (hmarkjet hno A hA V hgood q) R).2 hj hDir k hk
    have hscale : 1 ≤ jetScale X C D := by
      unfold jetScale
      have h : 0 ≤ (C.card : ℝ)*(D+4)*9*
          ((X.free (X.selections.support C) (StepOn.patternOf C)).card+1) := by positivity
      linarith
    exact hh.trans ((mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hscale hk).trans
        (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _)) (by positivity)).trans hjet)

end SigmaModel.WeightLaw
