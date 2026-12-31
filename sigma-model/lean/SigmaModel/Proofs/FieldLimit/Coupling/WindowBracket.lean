module

public import SigmaModel.Proofs.FieldLimit.Coupling.BracketEstimate
public import SigmaModel.Proofs.FieldLimit.Coupling.WindowTests
public import SigmaModel.Proofs.FieldLimit.Coupling.StoppedNoise
public import SigmaModel.Proofs.FieldLimit.Coupling.StoppedIntegrable
public import SigmaModel.Proofs.FieldLimit.Coupling.CompleteTests
import all SigmaModel.Proofs.FieldLimit.Coupling.SmoothMesh
import all SigmaModel.Proofs.FieldLimit.Coupling.GradientNorm
import all SigmaModel.Proofs.FieldLimit.Coupling.CovarianceWindow
import all SigmaModel.Proofs.FieldLimit.Coupling.StoppedNoise
import all SigmaModel.Proofs.FieldLimit.Coupling.WindowTests

/-! # Uniform mean bracket error of the selected joint smooth window tests,
L8205–L8223. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix.Norms.Frobenius InnerProductSpace

namespace SigmaModel.FieldCouplingProof

variable {R n J : ℕ} [NeZero R]

theorem timedGram_eq_inner (θ : ℝ) (hθ : 0 ≤ θ)
    (G : ℝ × (Site R R → Amb n) → Amb (J * n))
    (t : ℝ) (q : Config (Site R R) n) (i j : Fin (J * n)) :
    (2 * θ * ∑ x : Site R R, ∑ a : Fin n,
      fieldGradient (fun w => G (t, w) i) q (fun _ => (x, a)) *
      fieldGradient (fun w => G (t, w) j) q (fun _ => (x, a))) =
    2 * inner ℝ (Real.sqrt θ • realGradientArray (fun w => G (t, w) i) q)
      (Real.sqrt θ • realGradientArray (fun w => G (t, w) j) q) := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc (Real.sqrt θ),
    ← pow_two, Real.sq_sqrt hθ, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [realGradientArray, fieldGradient, FormCalc.oneArr, WithLp.ofLp_toLp,
    dotProduct, star_trivial, Fintype.sum_prod_type]
  rw [mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The variance estimate at the uncorrected test bounds the L² gradient norm
with the same scaling as the mesh bracket. -/
theorem window_gradient_bound (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (θ : ℝ) (hθ : 0 ≤ θ) (Y : (Site R R → Amb n) → Amb n) (hY : ContDiff ℝ 1 Y)
    (v : Config (Site R R) n → Amb n) (hv : Measurable v) (hvnorm : ∀ q, ‖v q‖ ≤ 1)
    (I C : ℝ) (hI : 0 ≤ I) (hC : 0 ≤ C)
    (he : eLpNorm (fun q => fieldGamma θ Y Y q - I • mobProjection (v q)) 2 μ ≤
      ENNReal.ofReal C) (j : Fin n) :
    eLpNorm (Real.sqrt θ • realGradientArray (fun w => Y w j)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (I + C)) := by
  have hYj : ContDiff ℝ 1 (fun w => Y w j) :=
    (EuclideanSpace.proj j : Amb n →L[ℝ] ℝ).contDiff.comp hY
  have hm := ((continuous_realGradientArray hYj).const_smul (Real.sqrt θ)).measurable
  apply gradient_norm_of_diag μ _ hm (fieldGamma θ Y Y) (fieldGamma_measurable θ hθ Y Y hY hY)
    v hv (ae_of_all _ hvnorm) j I C hI hC
  · intro q
    rw [fieldGamma_eq_inner Y Y (hY.differentiable (by norm_num))
      (hY.differentiable (by norm_num)) q θ hθ j j, real_inner_self_eq_norm_sq]
    rfl
  · exact gamma_HS_pushforward μ μ id (MeasurePreserving.id μ) (fieldGamma θ Y Y)
      (fieldGamma_measurable θ hθ Y Y hY hY) v hv I C he

/-- On every released coordinate the strong approximation bounds transfer from
the stationary one-time law to the path space. -/
theorem window_gradient_transfer {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (q : Ω → Config (Site R R) n) (hq : MeasurePreserving q P μ)
    (θ : ℝ) (F G : (Site R R → Amb n) → ℝ)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (D B : ℝ)
    (hd : eLpNorm (Real.sqrt θ • (realGradientArray F - realGradientArray G)) 2 μ ≤
      ENNReal.ofReal D)
    (hb : eLpNorm (Real.sqrt θ • realGradientArray G) 2 μ ≤ ENNReal.ofReal B) :
    let F' := (Real.sqrt θ • realGradientArray F) ∘ q
    let G' := (Real.sqrt θ • realGradientArray G) ∘ q
    MemLp F' 2 P ∧ MemLp G' 2 P ∧ eLpNorm (F' - G') 2 P ≤ ENNReal.ofReal D ∧
      eLpNorm G' 2 P ≤ ENNReal.ofReal B := by
  have hf := realGradientArray_memLp μ F hF θ
  have hg := realGradientArray_memLp μ G hG θ
  refine ⟨hf.comp_measurePreserving hq, hg.comp_measurePreserving hq, ?_, ?_⟩
  · change eLpNorm (((Real.sqrt θ • realGradientArray F) -
      (Real.sqrt θ • realGradientArray G)) ∘ q) 2 P ≤ _
    rw [eLpNorm_comp_measurePreserving (hf.sub hg).aestronglyMeasurable hq, ← smul_sub]
    exact hd
  · rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hq]
    exact hb

/-- The mean HS budget for the stopped bracket, given the stationary
uncorrected Gram and direction estimates at this time. -/
theorem window_bracket_budget {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] (q : ℝ≥0 → Ω → Config (Site R R) n)
    (hq : ∀ s, Measurable (q s)) (hqcont : ∀ o, Continuous (fun s => q s o))
    (θ : ℝ) (hθ : 0 ≤ θ) (v : Config (Site R R) n → Amb n) (hv : Measurable v)
    (hvn : ∀ q, ‖v q‖ ≤ 1) (E : Ω → Amb n) (hE : Measurable E)
    (hEn : ∀ᵐ o ∂P, ‖E o‖ = 1) (Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n)
    (hY : ∀ f, ContDiff ℝ 1 (Y f)) (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ)
    {V : (Site R R → Amb n) → ℝ} {A B D : ℝ} (hD : 0 ≤ D)
    (tests : SmoothWindowTests μ V θ A B D τ Y f)
    (t Q C U : ℝ) (ht : 0 ≤ t) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hm : MeasurePreserving (q ((θ * t).toNNReal)) P μ)
    (hdir : eLpNorm (fun o => v (q ((θ * t).toNNReal) o) - E o) 2 P ≤ ENNReal.ofReal U)
    (hI : ∀ i j, t ≤ min (τ i) (τ j) →
      |∫ x, backwardProfile (τ i) (f i) t x * backwardProfile (τ j) (f j) t x| ≤ Q)
    (hΓ : ∀ i j, t ≤ min (τ i) (τ j) →
      eLpNorm (fun x => fieldGamma θ (Y (backwardProfile (τ i) (f i) t))
        (Y (backwardProfile (τ j) (f j) t)) x -
        (∫ x, backwardProfile (τ i) (f i) t x * backwardProfile (τ j) (f j) t x) •
          mobProjection (v x)) 2 μ ≤ ENNReal.ofReal C) :
    (∫ o, Bg.completionHS
      (stoppedBracket θ (coordinateRelease τ) tests.G q t o -
        noiseBracket (fun i => stoppedHeatProfile (τ i) (f i)) (E o) t) ∂P) ≤
      ((J * n : ℕ) : ℝ) ^ 2 *
        (2 * (D * (Real.sqrt (Q + C) + D) + Real.sqrt (Q + C) * D) + 2 * C +
          4 * Real.sqrt n * Q * U) := by
  let qt := q ((θ * t).toNNReal)
  let g := fun i => backwardProfile (τ i) (f i) t
  let a := fun i => stoppedHeatProfile (τ i) (f i)
  let M := fun o => stoppedBracket θ (coordinateRelease τ) tests.G q t o -
    noiseBracket a (E o) t
  have hM : Measurable M := by
    apply Matrix.measurable_iff.mpr
    intro k l
    have h₀ : Measurable (fun o => stoppedBracket θ (coordinateRelease τ) tests.G q t o) :=
      (measurable_stoppedBracket q hq hqcont θ (coordinateRelease τ) tests.G
        (tests.smooth.of_le (by simp))).comp (measurable_const.prodMk measurable_id)
    have h₁ := Matrix.measurable_iff.mp h₀ k l
    change Measurable (fun o => stoppedBracket θ (coordinateRelease τ) tests.G q t o k l -
      noiseBracket a (E o) t k l)
    apply h₁.sub
    simp only [noiseBracket, Matrix.of_apply, mobProjection, Matrix.sub_apply,
      Matrix.vecMulVec_apply]
    fun_prop
  apply mean_HS_le_entries P M hM _ (by positivity)
  intro k l
  let i : Fin J × Fin n := finProdFinEquiv.symm k
  let j : Fin J × Fin n := finProdFinEquiv.symm l
  have hk : finProdFinEquiv i = k := Equiv.apply_symm_apply _ _
  have hl : finProdFinEquiv j = l := Equiv.apply_symm_apply _ _
  by_cases hstop : t ≤ min (τ i.1) (τ j.1)
  · have hit : t ∈ Icc 0 (τ i.1) := ⟨ht, hstop.trans (min_le_left _ _)⟩
    have hjt : t ∈ Icc 0 (τ j.1) := ⟨ht, hstop.trans (min_le_right _ _)⟩
    let F := fun w => tests.G (t, w) k
    let F' := fun w => Y (g i.1) w i.2
    let G := fun w => tests.G (t, w) l
    let G' := fun w => Y (g j.1) w j.2
    have hF : ContDiff ℝ 1 F := (EuclideanSpace.proj k : Amb (J * n) →L[ℝ] ℝ).contDiff.comp
      ((tests.smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id))
    have hG : ContDiff ℝ 1 G := (EuclideanSpace.proj l : Amb (J * n) →L[ℝ] ℝ).contDiff.comp
      ((tests.smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id))
    have hF' : ContDiff ℝ 1 F' :=
      (EuclideanSpace.proj i.2 : Amb n →L[ℝ] ℝ).contDiff.comp (hY _)
    have hG' : ContDiff ℝ 1 G' :=
      (EuclideanSpace.proj j.2 : Amb n →L[ℝ] ℝ).contDiff.comp (hY _)
    have horig (ij : Fin J × Fin n) (hij : t ∈ Icc 0 (τ ij.1)) :
        eLpNorm (Real.sqrt θ • realGradientArray (fun w => Y (g ij.1) w ij.2)) 2 μ ≤
          ENNReal.ofReal (Real.sqrt (Q + C)) := by
      have hi : 0 ≤ ∫ x, g ij.1 x * g ij.1 x := integral_nonneg fun x => mul_self_nonneg _
      have hself : t ≤ min (τ ij.1) (τ ij.1) := by simpa using hij.2
      apply (window_gradient_bound μ θ hθ (Y (g ij.1)) (hY _) v hv hvn _ C hi hC
        (hΓ _ _ hself) ij.2).trans
      apply ENNReal.ofReal_le_ofReal
      apply Real.sqrt_le_sqrt
      exact add_le_add ((le_abs_self _).trans (hI _ _ hself)) le_rfl
    obtain ⟨hf, hf', hff, hf₀⟩ := window_gradient_transfer P μ qt hm θ F F' hF hF' D _
      (by simpa only [F, F', g, hk] using tests.gradient i.1 i.2 t hit) (horig i hit)
    obtain ⟨hg, hg', hgg, hg₀⟩ := window_gradient_transfer P μ qt hm θ G G' hG hG' D _
      (by simpa only [G, G', g, hl] using tests.gradient j.1 j.2 t hjt) (horig j hjt)
    let Γ := fun o => fieldGamma θ (Y (g i.1)) (Y (g j.1)) (qt o)
    let I := ∫ x, g i.1 x * g j.1 x
    have hΓm := fieldGamma_measurable θ hθ (Y (g i.1)) (Y (g j.1)) (hY _) (hY _)
    have hγ := gamma_HS_pushforward P μ qt hm _ hΓm v hv I C (hΓ i.1 j.1 hstop)
    have he (o : Ω) : Γ o i.2 j.2 =
        inner ℝ (((Real.sqrt θ • realGradientArray F') ∘ qt) o)
          (((Real.sqrt θ • realGradientArray G') ∘ qt) o) :=
      fieldGamma_eq_inner _ _ ((hY _).differentiable (by norm_num))
        ((hY _).differentiable (by norm_num)) _ θ hθ _ _
    have hbound := corrected_gram_entry P _ _ _ _ hf hf' hg hg' D (Real.sqrt (Q + C))
      hD (Real.sqrt_nonneg _) hff hgg hf₀ hg₀ (v ∘ qt) E (hv.comp hm.measurable) hE
      (hEn.mono fun o ho => ⟨hvn _, ho⟩) Γ (hΓm.comp hm.measurable)
      i.2 j.2 I C U hC hU he hγ hdir
    have hEq (o : Ω) : M o k l =
        2 * inner ℝ (((Real.sqrt θ • realGradientArray F) ∘ qt) o)
          (((Real.sqrt θ • realGradientArray G) ∘ qt) o) - 2 * I * mobProjection (E o) i.2 j.2 := by
      have hs : stoppedBracket θ (coordinateRelease τ) tests.G q t o k l =
          2 * inner ℝ (((Real.sqrt θ • realGradientArray F) ∘ qt) o)
            (((Real.sqrt θ • realGradientArray G) ∘ qt) o) := by
        unfold stoppedBracket
        rw [Matrix.of_apply, ite_eq_left (show t ≤ min
          (coordinateRelease τ k) (coordinateRelease τ l) from hstop), timedGram_eq_inner θ hθ]
        rfl
      have hn : noiseBracket a (E o) t k l = 2 * I * mobProjection (E o) i.2 j.2 := by
        change 2 * mobProjection (E o) i.2 j.2 * (∫ x, a i.1 (t, x) * a j.1 (t, x)) = _
        have h₁ (x : E2) : a i.1 (t, x) = g i.1 x := by
          change (if t ∈ Icc 0 (τ i.1) then g i.1 x else 0) = _
          rw [ite_eq_left hit]
        have h₂ (x : E2) : a j.1 (t, x) = g j.1 x := by
          change (if t ∈ Icc 0 (τ j.1) then g j.1 x else 0) = _
          rw [ite_eq_left hjt]
        simp_rw [h₁, h₂]
        change 2 * mobProjection (E o) i.2 j.2 * I = _
        ring
      change stoppedBracket θ (coordinateRelease τ) tests.G q t o k l -
        noiseBracket a (E o) t k l = _
      rw [hs, hn]
    simp_rw [hEq]
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact hI i.1 j.1 hstop
  · have hzero (o : Ω) : M o k l = 0 := by
      have hs : stoppedBracket θ (coordinateRelease τ) tests.G q t o k l = 0 := by
        unfold stoppedBracket
        rw [Matrix.of_apply, ite_eq_right (show ¬t ≤ min
          (coordinateRelease τ k) (coordinateRelease τ l) from hstop)]
      have hn : noiseBracket a (E o) t k l = 0 := by
        change 2 * mobProjection (E o) i.2 j.2 * (∫ x, a i.1 (t, x) * a j.1 (t, x)) = 0
        have hnot : ¬t ≤ τ i.1 ∨ ¬t ≤ τ j.1 := by
          by_contra h
          push Not at h
          exact hstop (le_min h.1 h.2)
        rcases hnot with hi | hj
        · have hzero (x : E2) : a i.1 (t, x) = 0 := by
            change (if t ∈ Icc 0 (τ i.1) then g i.1 x else 0) = _
            rw [ite_eq_right (fun ht => hi ht.2)]
          simp [hzero]
        · have hzero (x : E2) : a j.1 (t, x) = 0 := by
            change (if t ∈ Icc 0 (τ j.1) then g j.1 x else 0) = _
            rw [ite_eq_right (fun ht => hj ht.2)]
          simp [hzero]
      change stoppedBracket θ (coordinateRelease τ) tests.G q t o k l -
        noiseBracket a (E o) t k l = 0
      rw [hs, hn, sub_zero]
    simp [hzero]

/-- Apply Gaussian completion to the smooth window tests using their
stationary Gram and strong-correction estimates. -/
theorem window_completion {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (q : ℝ≥0 → Ω → Config (Site R R) n) {β θ T : ℝ} (hq : IsLangevin β R P q)
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) (hθ : 0 ≤ θ) (hT : 0 ≤ T)
    (hterminal : FieldMeshTerminal.Stmt) (hcov : FieldMeshCovariance.Stmt)
    (V : (Site R R → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hVe : ∀ x, V (ambient x) = torusEnergy β x)
    (v : Config (Site R R) n → Amb n) (hv : Measurable v) (hvn : ∀ q, ‖v q‖ ≤ 1)
    (E : Ω → Amb n) (E' : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n)
    (hE : Measurable E) (hd : IsLimitData P' E' W) (hEunit : ∀ᵐ o ∂P, ‖E o‖ = 1)
    (hdir : P.map E = P'.map E')
    (hE₀ : ∀ m, @Measurable Ω (Amb n)
      (fieldMeshFiltration q hq.measurable θ T hθ hT m 0) _ E)
    (Y : (E2 → ℝ) → (Site R R → Amb n) → Amb n) (hY : ∀ f, ContDiff ℝ 1 (Y f))
    (f : Fin J → E2 → ℝ) (hf : ∀ i, Integrable (f i)) (hf₂ : ∀ i, MemLp (f i) 2 volume)
    (τ : Fin J → ℝ) (hτ : ∀ i, τ i ∈ Icc 0 T)
    {A B D : ℝ} (hD : 0 ≤ D) (tests : SmoothWindowTests μ V θ A B D τ Y f)
    (Q C U : ℝ) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hm : ∀ t ∈ Icc 0 T, MeasurePreserving (q ((θ * t).toNNReal)) P μ)
    (hclose : ∀ t ∈ Icc 0 T, eLpNorm (fun o => v (q ((θ * t).toNNReal) o) - E o) 2 P ≤
      ENNReal.ofReal U)
    (htrace : ∀ i, (∫ x, f i x ^ 2) ≤ Q)
    (hI : ∀ t ∈ Icc 0 T, ∀ i j, t ≤ min (τ i) (τ j) →
      |∫ x, backwardProfile (τ i) (f i) t x * backwardProfile (τ j) (f j) t x| ≤ Q)
    (hΓ : ∀ t ∈ Icc 0 T, ∀ i j, t ≤ min (τ i) (τ j) →
      eLpNorm (fun x => fieldGamma θ (Y (backwardProfile (τ i) (f i) t))
        (Y (backwardProfile (τ j) (f j) t)) x -
        (∫ x, backwardProfile (τ i) (f i) t x * backwardProfile (τ j) (f j) t x) •
          mobProjection (v x)) 2 μ ≤ ENNReal.ofReal C) :
    let Λ := 2 * (D * (Real.sqrt (Q + C) + D) + Real.sqrt (Q + C) * D) + 2 * C +
      4 * Real.sqrt n * Q * U
    CoupledWithin
      (P.map fun o => (E o, (fieldSampleReindex J n).symm
        (fieldMeshTerminal θ T (coordinateRelease τ) V tests.G q o)))
      (P'.map fun o => (E' o, packedProjectedNoise E' W
        (fun i => stoppedHeatProfile (τ i) (f i)) o))
      (Real.sqrt (Real.sqrt (J * n : ℕ) * (((J * n : ℕ) : ℝ) ^ 2 * Λ * T))) := by
  let a := fun i => stoppedHeatProfile (τ i) (f i)
  let Λ := 2 * (D * (Real.sqrt (Q + C) + D) + Real.sqrt (Q + C) * D) + 2 * C +
    4 * Real.sqrt n * Q * U
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have ha (i : Fin J) : MemLp (a i) 2 volume := stoppedHeatProfile_memLp _ _ (hf i) (hf₂ i)
  have hh := complete_noise_tests P P' q hq hterminal hcov hn hR hβ hθ hT V tests.G
    (coordinateRelease τ) hV hVe tests.smooth (fun i => hτ (finProdFinEquiv.symm i).1)
    E E' W hE hd hdir hEunit hE₀ a ha Q (((J * n : ℕ) : ℝ) ^ 2 * Λ) hQ (by positivity)
    (fun i t _ => (stoppedHeatProfile_square_le _ _ (hf i) (hf₂ i) t).trans (htrace i))
    (stoppedBracket_integrable P q hq.measurable hq.continuous θ T (coordinateRelease τ)
      tests.G (tests.smooth.of_le (by simp)))
    (noiseBracket_integrable_prod P E hE (hEunit.mono fun _ h => h.le) a ha T)
    (fun t ht => window_bracket_budget P μ q hq.measurable hq.continuous θ hθ v hv hvn
      E hE hEunit Y hY f τ hD tests t Q C U ht.1 hQ hC hU (hm t ht)
      (hclose t ht) (hI t ht) (hΓ t ht))
  have he : (fun i => windowProfile (Icc 0 T) (a i)) = a := by
    funext i
    exact window_stoppedHeatProfile_eq (hτ i).2 (f i)
  rw [he] at hh
  exact hh

end SigmaModel.FieldCouplingProof
