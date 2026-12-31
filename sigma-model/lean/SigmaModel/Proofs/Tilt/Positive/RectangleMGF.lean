module

public import SigmaModel.Proofs.Tilt.Positive.RectangleLaw
public import SigmaModel.Proofs.Tilt.Positive.TileComparison

/-!
# The lower bound on the MGF of one selected test per rectangle (P2:L5355–5361)
-/

public section

open Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltPositive

open Compact Stiff Cal Tilt Gap

theorem log_mgf_given_rectangles {X I : Type} [MeasurableSpace X] [Fintype I]
    [DecidableEq I] {v : VertexLaw X} (hB : GapAnnulus.Bounded v)
    (R : I → v.Sites) (fixed : v.Array) (ρT : Measure v.Array)
    [IsProbabilityMeasure ρT] (hkl : klDiv ρT v.law ≠ ∞)
    (a : ℝ) (F : Finset I) (f : ∀ i, (R i → X) → ℝ)
    (hf : ∀ i ∈ F, Measurable (f i)) (M : ℝ) (hM : ∀ i ∈ F, ∀ x, |f i x| ≤ M)
    (hdom : ∀ w : v.Array,
      let W := univ \ univ.biUnion R
      (Measure.pi fun i => (v.given (univ \ R i) (probPatch W w fixed)).map (R i).restrict) ≤
        ENNReal.ofReal (Real.exp a) • (v.given W w).map (fun y i => (R i).restrict y)) :
    let W := univ \ univ.biUnion R
    (∑ i ∈ F, ∫ w,
        logMGF (v.given (univ \ R i) (probPatch W w fixed)) (f i ∘ (R i).restrict) 1 ∂ρT) ≤
      logMGF v.law (fun y => ∑ i ∈ F, f i ((R i).restrict y)) 1 + (klDiv ρT v.law).toReal + a := by
  have := hB.isProbability_law
  intro W
  let read : v.Array → ∀ i, R i → X := fun y i => (R i).restrict y
  have hr (i : I) := TiltRectangleMoments.measurable_read (v := v) (R i)
  have hread : Measurable read := measurable_pi_iff.mpr hr
  let K := exteriorKernel hB W
  let π i := (completionKernel hB W (univ \ R i) fixed).map ((R i).restrict)
  have hπ (i : I) : IsMarkovKernel (π i) := Kernel.IsMarkovKernel.map _ (hr i)
  have hπw (i : I) (w : v.Array) :
      π i w = (v.given (univ \ R i) (probPatch W w fixed)).map (R i).restrict :=
    Kernel.map_apply _ (hr i) w
  have hd (w : v.Array) :
      Measure.pi (fun i => π i w) ≤ ENNReal.ofReal (Real.exp a) • (K w).map read := by
    simp only [hπw]
    exact hdom w
  let f' (i : I) (x : R i → X) := if i ∈ F then f i x else 0
  have hf' (i : I) : Measurable (f' i) := by
    by_cases hi : i ∈ F
    · simpa [f', hi] using hf i hi
    · simp [f', hi]
  have hM' (i : I) (x : R i → X) : |f' i x| ≤ max M 0 := by
    by_cases hi : i ∈ F
    · rw [show f' i x = f i x by simp [f', hi]]
      exact (hM i hi x).trans (le_max_left _ _)
    · simp [f', hi]
  have h := sum_log_mgf_le_of_domination v.law ρT hkl K
    (exteriorKernel_preserves hB W fixed) π read hread a hd f' hf' (fun _ => max M 0) hM'
  have hl (i : I) : (∫ w, Real.log (∫ x, Real.exp (f' i x) ∂π i w) ∂ρT) =
      if i ∈ F then
        ∫ w, logMGF (v.given (univ \ R i) (probPatch W w fixed)) (f i ∘ (R i).restrict) 1 ∂ρT
      else 0 := by
    by_cases hi : i ∈ F
    · rw [ite_eq_left hi]
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      have hmap := integral_map (f := fun x => Real.exp (f i x)) (hr i).aemeasurable
        (hf i hi).exp.aestronglyMeasurable (μ := v.given (univ \ R i) (probPatch W w fixed))
      simp only [hπw, logMGF, one_mul, f', hi, ite_true]
      rw [hmap]
      rfl
    · have hp (w : v.Array) : IsProbabilityMeasure (π i w) := inferInstance
      simp [f', hi]
  simp_rw [hl] at h
  rw [← sum_filter, filter_mem_eq_inter, univ_inter] at h
  have hrhs (y : v.Array) : (∑ i, f' i (read y i)) = ∑ i ∈ F, f i ((R i).restrict y) := by
    simp only [f', read, ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [hrhs] at h
  simpa [logMGF] using h


variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

theorem log_mgf_vertexTest_le (hE : E.Valid r) (i : Fin (s.J+1)) (j : ℕ) (hj : j ≤ s.J)
    (hij : i ≤ levelAt s j hj) (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    {I : Type*} (F : Finset I) (x : I → s.LevelSite true (Fin.last s.J)) (t : ℝ)
    (ht : 0 ≤ t) :
    logMGF (E.P.map (Run.ωApp i)) (fun z => ∑ a ∈ F, vertexTest E i j hj A u (x a) z) t ≤
      logMGF E.P (fun z => ∑ a ∈ F, runTest hs j hj A u (x a) z) t := by
  have := hE.2.2.2.1.1
  let Z := fun z : Run s true => t * ∑ a ∈ F, runTest hs j hj A u (x a) z
  let Y := fun V : Level s true i => t * ∑ a ∈ F, outputTest E i j hj A u (x a) V
  let B := (∑ a, |u a|) * s.β ^ spinNu s.n 1
  have ho := output_measurable hE i
  have hω := TiltRectangleMoments.measurable_omegaApp (s := s) i
  have hM : Measurable (Run.M E.samplers i) := ho.comp hω
  have hZ (a : I) := measurable_runTest hs j hj A u (x a)
  have hY (a : I) := measurable_outputTest hE i j hj A u (x a)
  have hZ₁ : Measurable Z := (measurable_sum _ fun a _ => hZ a).const_mul t
  have hY₁ : Measurable Y := (measurable_sum _ fun a _ => hY a).const_mul t
  have hZB z : |Z z| ≤ t*(F.card*B) := by
    dsimp [Z]
    rw [abs_mul, abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) ht
    simpa using sum_le_sum (s := F) (fun a _ => abs_runTest_bound (hs := hs) j hj A u (x a) z)
  have hYB z : |Y z| ≤ t*(F.card*B) := by
    dsimp [Y]
    rw [abs_mul, abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) ht
    simpa using sum_le_sum (s := F) (fun a _ => abs_outputTest_bound hE i j hj A u (x a) z)
  have hpost (W : Set (Level s true i)) (hW : MeasurableSet W) :
      (∫ z in Run.M E.samplers i ⁻¹' W, Y (z.M E.samplers i) ∂E.P) =
        ∫ z in Run.M E.samplers i ⁻¹' W, Z z ∂E.P := by
    simp only [Z, Y, integral_const_mul]
    rw [integral_finsetSum _ (fun a _ => ?_), integral_finsetSum _ (fun a _ => ?_)]
    · congr 1
      exact sum_congr rfl (fun a _ => setIntegral_outputTest hE i j hj hij A u (x a) W hW)
    · exact (EntropyKL.integrable_bounded E.P (hZ a)
        (abs_runTest_bound (hs := hs) j hj A u (x a))).integrableOn
    · exact (EntropyKL.integrable_bounded E.P ((hY a).comp hM)
        (fun z => abs_outputTest_bound hE i j hj A u (x a) (z.M E.samplers i))).integrableOn
  have h := integral_exp_posterior_le E.P hM hZ₁ hY₁ _ _ hZB hYB hpost
  have hmap : (∫ z, Real.exp (Y (Cal.output E.samplers z)) ∂E.P.map (Run.ωApp i)) =
      ∫ z, Real.exp (Y (z.M E.samplers i)) ∂E.P :=
    integral_map hω.aemeasurable (hY₁.exp.comp ho).aestronglyMeasurable
  change Real.log (∫ z, Real.exp (Y (Cal.output E.samplers z)) ∂E.P.map (Run.ωApp i)) ≤
    Real.log (∫ z, Real.exp (Z z) ∂E.P)
  rw [hmap]
  exact Real.log_le_log (exp_integral_pos E.P (hY₁.comp hM)
    (fun z => (le_abs_self _).trans (hYB (z.M E.samplers i)))) h


/-- The common posterior can be localized separately on each of the chosen rectangles. -/
theorem log_mgf_localTests_le (hE : E.Valid r) (i : Fin (s.J+1))
    [NeZero (s.sideAt true i / s.mesh)] (j : ℕ) (hj : j ≤ s.J) (hij : i ≤ levelAt s j hj)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    {I : Type} [Fintype I] [DecidableEq I]
    (R : I → Finset (Site (s.sideAt true i/s.mesh) (s.sideAt true i/s.mesh)))
    (fixed : VArray s true i) (ρT : Measure (VArray s true i)) [IsProbabilityMeasure ρT]
    (hkl : klDiv ρT (E.P.map (Run.ωApp i)) ≠ ∞) (F : Finset I)
    (x : I → s.LevelSite true (Fin.last s.J)) (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    {ℓ a : ℝ} (hℓ : 0 ≤ ℓ)
    (hlocal : ∀ b ∈ F, ∀ z, |vertexTest E i j hj A u (x b) z -
      localTest E r i (R b) (vertexTest E i j hj A u (x b)) z| ≤ ℓ)
    (hm : Measurable (energy (K := s.mesh) E.samplers (E.W r.t i) r.a₂ r.cut))
    (hB : GapAnnulus.Bounded (TiltRectangleMoments.vertexData r E i hm))
    (hdom : ∀ w : VArray s true i,
      let W := univ \ univ.biUnion R
      (Measure.pi fun b => (vertexGiven E r i (univ \ R b) (probPatch W w fixed)).map
        (R b).restrict) ≤
        ENNReal.ofReal (Real.exp a) • (vertexGiven E r i W w).map (fun y b => (R b).restrict y)) :
    let W := univ \ univ.biUnion R
    (∑ b ∈ F, ∫ w, logMGF (vertexGiven E r i (univ \ R b) (probPatch W w fixed))
        (localTest E r i (R b) (vertexTest E i j hj A u (x b))) t ∂ρT) ≤
      logMGF E.P (fun z => ∑ b ∈ F, runTest hs j hj A u (x b) z) t +
        (klDiv ρT (E.P.map (Run.ωApp i))).toReal + a + Fintype.card I * ℓ := by
  classical
  intro W
  let v := TiltRectangleMoments.vertexData r E i hm
  let Z := fun b => vertexTest E i j hj A u (x b)
  let Y := fun b => localTest E r i (R b) (Z b)
  let M := (∑ a, |u a|) * s.β ^ spinNu s.n 1
  have hZ (b : I) : Measurable (Z b) :=
    (measurable_outputTest hE i j hj A u (x b)).comp (output_measurable hE i)
  have hbZ (b : I) (z : VArray s true i) : |Z b z| ≤ M :=
    abs_outputTest_bound hE i j hj A u (x b) (Cal.output E.samplers z)
  have hfac (b : I) := integral_given_test_factors hB (R b) fixed (hZ b) M (hbZ b)
  choose y hy hyB hY using hfac
  have he (b : I) : Y b = y b ∘ (R b).restrict := by
    funext z
    change Y b z = y b ((R b).restrict z)
    rw [← hY b z]
    unfold Y localTest
    rw [TiltRectangleMoments.vertexData_given r E i hm]
  let f (b : I) (w : R b → Vertex s.n) := t*y b w
  have hρ : v.law = E.P.map (Run.ωApp i) :=
    (TiltRectangleMoments.vertexData_law r E i hm).trans
      (TiltRectangleMoments.map_omegaApp r E hE i).symm
  have hdom' : ∀ w : v.Array,
      (Measure.pi fun b => (v.given (univ \ R b) (probPatch W w fixed)).map (R b).restrict) ≤
        ENNReal.ofReal (Real.exp a) • (v.given W w).map (fun y b => (R b).restrict y) := by
    intro w
    dsimp only [v]
    simp_rw [TiltRectangleMoments.vertexData_given r E i hm]
    exact hdom w
  have hprod := log_mgf_given_rectangles hB R fixed ρT (hρ.symm ▸ hkl) a F f
    (fun b _ => (hy b).const_mul t) (t*M)
    (fun b _ w => by dsimp [f]; rw [abs_mul, abs_of_nonneg ht]; gcongr; exact hyB b w) hdom'
  have hrel : (∑ b ∈ F, ∫ w, logMGF (vertexGiven E r i (univ \ R b) (probPatch W w fixed))
        (Y b) t ∂ρT) ≤
      logMGF v.law (fun z => ∑ b ∈ F, Y b z) t + (klDiv ρT v.law).toReal + a := by
    simp_rw [TiltRectangleMoments.vertexData_given r E i hm, logMGF, one_mul, f] at hprod
    simp_rw [logMGF, he, Function.comp_apply, mul_sum]
    exact hprod
  have := hE.2.2.2.1.1
  have : IsProbabilityMeasure v.law := hB.isProbability_law
  have hYm (b : I) : Measurable (Y b) := by
    rw [he]
    exact (hy b).comp (TiltRectangleMoments.measurable_read (v := v) (R b))
  have hsumY : Measurable (fun z => t * ∑ b ∈ F, Y b z) :=
    (measurable_sum _ fun b _ => hYm b).const_mul t
  have hsumZ : Measurable (fun z => t * ∑ b ∈ F, Z b z) :=
    (measurable_sum _ fun b _ => hZ b).const_mul t
  have hside (z : v.Array) :
      t * (∑ b ∈ F, Y b z) ≤ t * (∑ b ∈ F, Z b z) + (Fintype.card I : ℝ) * ℓ := by
    have hb (b : I) (hb : b ∈ F) : Y b z ≤ Z b z + ℓ := by
      linarith only [(abs_le.mp (hlocal b hb z)).1]
    have h := sum_le_sum hb
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
    have hcard : (F.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ (s := F)
    have hle : t*(F.card*ℓ) ≤ Fintype.card I*ℓ :=
      (mul_le_of_le_one_left (by positivity) ht₁).trans (mul_le_mul_of_nonneg_right hcard hℓ)
    linarith only [mul_le_mul_of_nonneg_left h ht, hle]
  have hbound (f : I → v.Array → ℝ) (hf : ∀ b z, |f b z| ≤ M) (z : v.Array) :
      t*(∑ b ∈ F, f b z) ≤ t*(F.card*M) :=
    mul_le_mul_of_nonneg_left (by
      simpa using sum_le_sum (s := F) (fun b _ => (le_abs_self _).trans (hf b z))) ht
  have htY : ∀ b z, |Y b z| ≤ M := fun b z => by rw [he]; exact hyB b _
  have hlip := log_mgf_le_add_of_pointwise v.law hsumY hsumZ (hbound Y htY) (hbound Z hbZ) _ hside
  change logMGF v.law (fun z => ∑ b ∈ F, Y b z) t ≤ _ at hlip
  have hJ := log_mgf_vertexTest_le hE i j hj hij A u F x t ht
  rw [hρ] at hrel hlip
  change logMGF (E.P.map (Run.ωApp i)) (fun z => ∑ b ∈ F, Z b z) t ≤ _ at hJ
  change logMGF (E.P.map (Run.ωApp i)) (fun z => ∑ b ∈ F, Y b z) t ≤
    logMGF (E.P.map (Run.ωApp i)) (fun z => ∑ b ∈ F, Z b z) t + _ at hlip
  linarith only [hrel, hlip, hJ]

end SigmaModel.TiltPositive
