module

public import SigmaModel.Statements.Screen.Fixed
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Screen.Fixing.Active
import SigmaModel.Proofs.Screen.Fixing.Approximation
import SigmaModel.Proofs.Screen.Fixing.Pasting
import SigmaModel.Proofs.Screen.Fixing.Scalar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The dual functional after fixing spins
`ScreenFixDual`, L5820–L5822. The conditional scalar suprema are integrated against
the weighted exterior marginal. Measurable finite choices of tests can be
approximated by smooth tests with the same active-coordinate derivatives in the limit.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

namespace SigmaModel

open Bg FormCalc ScreenFixing

namespace ScreenFixing

noncomputable section

variable {n t w : ℕ} {X E : Finset (Site t w)}

private theorem active_glue (η : Config (Site t w) n) (q : Config X n) :
    (X \ E).restrict (glue X q η) = q ∘ activeIncl X E := by
  funext x
  exact glue_of_mem q η (Finset.mem_sdiff.mp x.2).1

private theorem join_fibre {I : Finset (Site t w)} (η q : Config (Site t w) n) (r : Config I n) :
    joinSpins I η (exterior I q, r) = glue I r q := by
  funext x
  by_cases hx : x ∈ I <;> simp [joinSpins, glue, fillInside, exterior, hx]

private theorem integrable_selected {A B κ : Type} [MeasurableSpace A] [MeasurableSpace B]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (μ : Measure (A × B)) {σ : A → κ} (hσ : Measurable σ) {f : κ → A × B → ℝ}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun z => f (σ z.1) z) μ := by
  classical
  have hi (i : κ) : MeasurableSet {z : A × B | σ z.1 = i} :=
    (hσ.comp measurable_fst) (measurableSet_singleton i)
  refine (integrable_finsetSum Finset.univ (fun i _ => (hf i).indicator (hi i))).congr ?_
  exact Eventually.of_forall fun z => by simp [Set.indicator_apply]

private theorem integral_marginal (β : ℝ) (X E : Finset (Site t w))
    (η : Config (Site t w) n) {J : Config (Site t w) n → ℝ} (hJ : Continuous J)
    (hJ₀ : ∀ q, 0 ≤ J q) (hJE : ∀ q q', Set.EqOn q q' E → J q = J q')
    (C : ExteriorSpins (X \ E) n → ℝ)
    (hC : Integrable C ((condUpdate β X η).map (exterior (X \ E)))) :
    let I := X \ E
    let j := fun ξ => J (fillInside I η ξ)
    let m₀ := (condUpdate β X η).map (exterior I)
    let f := fun q : Config X n => J (glue X q η) * C (exterior I (glue X q η))
    Integrable f (condLaw β X η) ∧
      (∫ q, f q ∂condLaw β X η) = ∫ ξ, C ξ ∂m₀.withDensity (fun ξ => ENNReal.ofReal (j ξ)) := by
  dsimp only
  let I := X \ E
  let j := fun ξ => J (fillInside I η ξ)
  let m₀ := (condUpdate β X η).map (exterior I)
  let e := exterior I ∘ fun q => glue X q η
  have he : Measurable e :=
    (measurable_fst.comp (continuous_splitSpins I).measurable).comp (continuous_glue X η).measurable
  have heMap : (condLaw β X η).map e = m₀ :=
    (Measure.map_map (measurable_fst.comp (continuous_splitSpins I).measurable)
      (continuous_glue X η).measurable).symm
  have hcont : Continuous j := hJ.comp (continuous_fillInside I η)
  have hJq (q : Config X n) : J (glue X q η) = j (e q) := by
    apply hJE
    intro x hx
    have hxi : x ∉ I := fun h => (Finset.mem_sdiff.mp h).2 hx
    change _ = fillInside I η (exterior I (glue X q η)) x
    simp [fillInside, exterior, hxi]
  obtain ⟨M, hM⟩ := (isCompact_range hcont.norm).bddAbove
  have hjC : Integrable (fun ξ => j ξ * C ξ) m₀ :=
    hC.bdd_mul hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => hM ⟨ξ, rfl⟩)
  have hjC' : Integrable (fun ξ => j ξ * C ξ) ((condLaw β X η).map e) := heMap ▸ hjC
  have hsm := hjC'.aestronglyMeasurable
  simp_rw [hJq]
  refine ⟨(integrable_map_measure hsm he.aemeasurable).1 hjC', ?_⟩
  change (∫ q, j (e q) * C (e q) ∂condLaw β X η) =
    ∫ ξ, C ξ ∂m₀.withDensity (fun ξ => ENNReal.ofReal (j ξ))
  rw [← integral_map he.aemeasurable hsm, heMap]
  rw [integral_withDensity_eq_integral_toReal_smul hcont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by
    change j ξ * C ξ = (ENNReal.ofReal (j ξ)).toReal • C ξ
    rw [ENNReal.toReal_ofReal (show 0 ≤ j ξ from hJ₀ (fillInside I η ξ)), smul_eq_mul])

private theorem joint_dual_upper (hfix : SmoothFormFix.Stmt)
    (ν : Measure (Config X n)) [IsFiniteMeasure ν]
    (m : Measure (ExteriorSpins (X \ E) n)) [IsFiniteMeasure m]
    (κ : Kernel (ExteriorSpins (X \ E) n) (Config ↥(X \ E) n)) [IsMarkovKernel κ]
    (η : Config (Site t w) n) (d : ℝ) {G : Config (Site t w) n → ℝ} (hG : Continuous G)
    (hm : m.compProd κ = ν.map (splitSpins (X \ E) ∘ fun q => glue X q η))
    (hC : Integrable (fun ξ =>
      minCost (fun _ : ↥(X \ E) => d)
        (funCls (κ ξ) (fun r => G (joinSpins (X \ E) η (ξ, r))))) m)
    (a : Smooth ℝ X n 0) :
    fibreDual ν (activeSpeed X E d) (fun q => funArr (G (glue X q η))) a ≤
      ∫ ξ, minCost (fun _ : ↥(X \ E) => d)
        (funCls (κ ξ) (fun r => G (joinSpins (X \ E) η (ξ, r)))) ∂m := by
  let I := X \ E
  let A := ExteriorSpins I n × Config I n
  let e := splitSpins I ∘ fun q => glue X q η
  let W := G ∘ joinSpins I η
  let k := fun z : A => X.restrict (joinSpins I η z)
  let L := fun z : A => testIntegrand (activeSpeed X E d) (fun _ => W z) a (k z)
  have hW : Continuous W := hG.comp (continuous_joinSpins I η)
  have hk : Continuous k := (X.continuous_restrict (A := fun _ => Sph n)).comp
    (continuous_joinSpins I η)
  have he : Measurable e := ((continuous_splitSpins I).comp (continuous_glue X η)).measurable
  have hL : Continuous L := by
    have ha := (SmoothFormClass.proof ℝ X n 0 a (activeSpeed X E d)).2.1
    have hd : Continuous (a.ext (activeSpeed X E d)) := by
      rw [← Smooth.val_d]
      exact (SmoothFormClass.proof ℝ X n 1 _ (activeSpeed X E d)).2.1
    have hv := ((continuous_apply (default : Idx X n 0)).comp ha).comp hk
    exact (((continuous_const.mul hW).mul hv).sub (hv.pow 2)).sub
      (continuous_finsetSum _ fun D _ => (((continuous_apply D).comp hd).comp hk).pow 2)
  have hLi : Integrable L (m.compProd κ) :=
    hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLmap : Integrable L (ν.map e) := hm ▸ hLi
  have hG' : Continuous (fun q => G (glue X q η)) := hG.comp (continuous_glue X η)
  rw [fibreDual_integral ν _ hG']
  have hLq (q : Config X n) :
      L (e q) = testIntegrand (activeSpeed X E d) (fun r => G (glue X r η)) a q := by
    have hjoin : joinSpins I η (e q) = glue X q η := joinSpins_splitSpins I η _
    have hq : X.restrict (glue X q η) = q := funext fun x => glue_of_mem q η x.2
    simp only [L, W, k, Function.comp_apply, hjoin, hq, testIntegrand]
  change (∫ q, testIntegrand (activeSpeed X E d) (fun r => G (glue X r η)) a q ∂ν) ≤ _
  simp_rw [← hLq]
  rw [← integral_map he.aemeasurable hLmap.aestronglyMeasurable, ← hm,
    Measure.integral_compProd hLi]
  refine integral_mono hLi.integral_compProd hC fun ξ => ?_
  let eξ := fun r : Config I n => k (ξ, r)
  let ζ := X.restrict (fillInside I η ξ)
  have heξ (r : Config I n) (x : I) : eξ r (activeIncl X E x) = r x :=
    glue_of_mem r (fillInside I η ξ) x.2
  have heξ' (r : Config I n) (x : X) (hx : x ∉ Set.range (activeIncl X E)) :
      eξ r x = ζ x := by
    have hxi : (x : Site t w) ∉ I := fun hi => hx ⟨⟨x, hi⟩, Subtype.ext rfl⟩
    exact glue_of_notMem r (fillInside I η ξ) hxi
  obtain ⟨b, hb⟩ := active_test hfix d ζ eξ heξ heξ' a (fun r => W (ξ, r))
  have hB : Continuous (fun r : Config I n => W (ξ, r)) :=
    hW.comp (continuous_const.prodMk continuous_id)
  have htest (r : Config I n) : L (ξ, r) = testIntegrand (fun _ => d) (fun u => W (ξ, u)) b r :=
    hb r
  simp_rw [htest]
  exact (fibreDual_integral (κ ξ) (fun _ => d) hB b).symm ▸
    fibreDual_le_minCost (κ ξ) (fun _ => d) (fun r => W (ξ, r)) b

private theorem joint_dual_lower
    (ν : Measure (Config X n)) [IsFiniteMeasure ν]
    (m : Measure (ExteriorSpins (X \ E) n)) [IsFiniteMeasure m]
    (κ : Kernel (ExteriorSpins (X \ E) n) (Config ↥(X \ E) n)) [IsMarkovKernel κ]
    (η : Config (Site t w) n) (d : ℝ) {G : Config (Site t w) n → ℝ} (hG : Continuous G)
    (hm : m.compProd κ = ν.map (splitSpins (X \ E) ∘ fun q => glue X q η))
    {N : ℕ} (a : Fin (N + 1) → Smooth ℝ ↥(X \ E) n 0) (σ : ExteriorSpins (X \ E) n → Fin (N + 1))
    (hσ : Measurable σ) (c : ℝ)
    (hc : ∀ A : Smooth ℝ X n 0,
      fibreDual ν (activeSpeed X E d) (fun q => funArr (G (glue X q η))) A ≤ c) :
    (∫ ξ, fibreDual (κ ξ) (fun _ => d)
      (fun q => funArr (G (joinSpins (X \ E) η (ξ, q)))) (a (σ ξ)) ∂m) ≤ c := by
  let I := X \ E
  let V := fun q : Config X n => G (glue X q η)
  let e := splitSpins I ∘ fun q => glue X q η
  let W := G ∘ joinSpins I η
  let b := fun i => liftTest (activeIncl X E) (a i)
  let σ' := fun q => σ ((e q).1)
  let L (z : ExteriorSpins I n × Config I n) :=
    testIntegrand (fun _ => d) (fun r => W (z.1, r)) (a (σ z.1)) z.2
  have hW : Continuous W := hG.comp (continuous_joinSpins I η)
  have he : Measurable e := ((continuous_splitSpins I).comp (continuous_glue X η)).measurable
  have hLi : Integrable L (m.compProd κ) := by
    apply integrable_selected (m.compProd κ) hσ
      (f := fun i z => testIntegrand (fun _ => d) (fun r => W (z.1, r)) (a i) z.2)
    intro i
    have hsnd : Continuous (Prod.snd : ExteriorSpins I n × Config I n → Config I n) :=
      continuous_snd
    have ha := (SmoothFormClass.proof ℝ I n 0 (a i) (fun _ => d)).2.1.comp hsnd
    have hd : Continuous (fun z : ExteriorSpins I n × Config I n =>
        (a i).ext (fun _ => d) z.2) := by
      simp_rw [← Smooth.val_d]
      exact (SmoothFormClass.proof ℝ I n 1 _ (fun _ => d)).2.1.comp hsnd
    have hv := (continuous_apply (default : Idx I n 0)).comp ha
    exact ((((continuous_const.mul hW).mul hv).sub (hv.pow 2)).sub
      (continuous_finsetSum _ fun D _ => ((continuous_apply D).comp hd).pow 2)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLq (q : Config X n) :
      L (e q) = testIntegrand (activeSpeed X E d) V (b (σ' q)) q := by
    have hjoin : joinSpins I η (e q) = glue X q η := joinSpins_splitSpins I η _
    have hv : W ((e q).1, (e q).2) = V q := congrArg G hjoin
    have hid := lift_active_test d (a (σ' q)) q (V q)
    rw [← active_glue (E := E) η q] at hid
    change testIntegrand (fun _ => d) (fun r => W ((e q).1, r)) (a (σ' q)) (e q).2 = _
    have hrest : (e q).2 = I.restrict (glue X q η) := rfl
    have hv' : W ((e q).1, I.restrict (glue X q η)) = V q := hv
    simpa only [testIntegrand, hrest, hv', b] using hid.symm
  have hf ξ :
      fibreDual (κ ξ) (fun _ => d) (fun r => funArr (W (ξ, r))) (a (σ ξ)) =
        ∫ r, L (ξ, r) ∂κ ξ :=
    fibreDual_integral _ _ (hW.comp (continuous_const.prodMk continuous_id)) _
  change (∫ ξ, fibreDual (κ ξ) (fun _ => d) (fun r => funArr (W (ξ, r))) (a (σ ξ)) ∂m) ≤ c
  simp_rw [hf]
  rw [← Measure.integral_compProd hLi, hm,
    integral_map he.aemeasurable (hm ▸ hLi).aestronglyMeasurable]
  simp_rw [hLq]
  have happ (i : Fin (N + 1)) :=
    approximate_exterior_indicator ν I η {ξ | σ ξ = i} (hσ (measurableSet_singleton i))
  choose B hB hbound hzero hconv using happ
  refine pasted_dual_le ν (activeSpeed X E d) (hG.comp (continuous_glue X η)) b σ'
    (fun k i => B i k) (fun k i => hB i k) (fun k i => hbound i k)
    ?_ ?_ c hc
  · intro k i q D hD
    have hx : ((D 0).1 : Site t w) ∉ E := by
      intro hx
      exact hD (by simp [activeSpeed, hx])
    exact hzero i k q (D 0).1 (Finset.mem_sdiff.mpr ⟨(D 0).1.2, hx⟩) (D 0).2
  · filter_upwards [ae_all_iff.2 hconv] with q hq
    intro i
    change Tendsto (fun k => B i k (ambient q)) atTop
      (𝓝 (if i = σ (exterior I (glue X q η)) then 1 else 0))
    by_cases hi : σ (exterior I (glue X q η)) = i
    · simpa [Set.indicator_apply, hi, eq_comm] using hq i
    · have hi' : i ≠ σ (exterior I (glue X q η)) := Ne.symm hi
      simpa [Set.indicator_apply, hi, hi'] using hq i

end

end ScreenFixing

theorem ScreenFixDual.proof_of (hFib : FibreDual.Stmt) (hFix : SmoothFormFix.Stmt) :
    ScreenFixDual.Stmt := by
  intro n t w β h εloc X E hn _ _ _ _ _ η J G hJ hJ₀ hG hJE
  let I := X \ E
  let j := fun ξ => J (fillInside I η ξ)
  let ν := screenWeightedLaw β X η J
  let μ := condUpdate β X η
  let m₀ := μ.map (exterior I)
  let m := m₀.withDensity fun ξ => ENNReal.ofReal (j ξ)
  let s := activeSpeed X E (h / √β)
  let d := h / √β
  let W := G ∘ joinSpins I η
  let g := fun z : ExteriorSpins I n × Config I n => (funArr (W z) : Idx I n 0 → ℝ)
  have hn' : 0 < n := by omega
  let : IsProbabilityMeasure (condLaw β X η) := isProbabilityMeasure_condLaw hn' β X η
  let : IsFiniteMeasure ν := finite_withDensity _ (hJ.comp (continuous_glue X η))
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure m₀ := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure m := finite_withDensity _ (hJ.comp (continuous_fillInside I η))
  obtain ⟨κ, hκ, hκe, _, hm⟩ := fixing_jointLaw hn' β X E η hJ hJE
  let C := fun ξ => minCost (fun _ : I => d) (funCls (κ ξ) (fun r => W (ξ, r)))
  have hW : Continuous W := hG.comp (continuous_joinSpins I η)
  have hg : Measurable g := measurable_pi_iff.mpr fun _ => hW.measurable
  have hgint (ρ : Measure (ExteriorSpins I n)) [IsFiniteMeasure ρ] :
      Integrable (fun z => ∑ D, ‖g z D‖ ^ 2) (ρ.compProd κ) := by
    have hW₂ : Continuous (fun z => ‖W z‖ ^ 2) := hW.norm.pow 2
    simpa only [Fintype.sum_unique, g, funArr] using
      hW₂.integrable_of_hasCompactSupport (μ := ρ.compProd κ)
        (HasCompactSupport.of_compactSpace _)
  have hC₀ : Integrable C m₀ :=
    (hFib ℝ I n 0 (ExteriorSpins I n) κ m₀ (fun _ => d) g hg (hgint m₀)).1
  obtain ⟨hC, _, hlub⟩ := hFib ℝ I n 0 (ExteriorSpins I n) κ m (fun _ => d) g hg (hgint m)
  change Integrable C m at hC
  obtain ⟨hint, heq⟩ := integral_marginal β X E η hJ hJ₀ hJE C hC₀
  have hf (q : Config X n) : C (exterior I (glue X q η)) =
      screenScalarInverse β I (glue X q η) (fun _ => 1) G (fun _ => h) := by
    have hk : κ (exterior I (glue X q η)) = condLaw β I (glue X q η) := hκe _
    have h₁ : (fun _ : Config I n => ENNReal.ofReal 1) = 1 :=
      funext fun _ => ENNReal.ofReal_one
    have hw : screenWeightedLaw β I (glue X q η) (fun _ => 1) =
        κ (exterior I (glue X q η)) := by
      change (condLaw β I (glue X q η)).withDensity
        (fun _ : Config I n => ENNReal.ofReal 1) = _
      rw [h₁, withDensity_one, hk]
    simp only [C, W, Function.comp_apply, join_fibre, screenScalarInverse, d]
    rw [hw]
  change Integrable (fun q : Config X n => J (glue X q η) * C (exterior I (glue X q η)))
    (condLaw β X η) at hint
  change (∫ q : Config X n, J (glue X q η) * C (exterior I (glue X q η))
        ∂condLaw β X η) = ∫ ξ, C ξ ∂m at heq
  simp_rw [hf] at hint heq
  refine ⟨hint, ?_⟩
  change IsLUB (Set.range fun a : Smooth ℝ X n 0 =>
    fibreDual ν s (fun q => funArr (G (glue X q η))) a) _
  rw [heq]
  constructor
  · rintro _ ⟨a, rfl⟩
    exact joint_dual_upper hFix ν m κ η d hG hm hC a
  · intro c hc
    apply hlub.2
    rintro _ ⟨N, a, σ, hσ, rfl⟩
    exact joint_dual_lower ν m κ η d hG hm a σ hσ c (fun A => hc ⟨A, rfl⟩)

end SigmaModel
