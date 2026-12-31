module

public import SigmaModel.Statements.Screen.Grid
public import SigmaModel.Proofs.Screen.GridRotation.Density
public import SigmaModel.Proofs.Screen.GridRotation.Path
public import Mathlib.Algebra.Order.Chebyshev

/-! ScreenGridRotation, l.scr.grid, L6086–L6093 and L6114–L6120. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenGridRotation

open Bg FormCalc

noncomputable section

variable {n t w : ℕ}

private theorem continuous_gridRead (X G : Finset (Site t w)) :
    Continuous (fun p : Config (Site t w) n × Config G n =>
      (exteriorField X p.1, ambientConfig p.2)) :=
  ((continuous_exteriorField X).comp continuous_fst).prodMk
    (continuous_ambient.comp continuous_snd)

private theorem continuous_restrict (G : Finset (Site t w)) :
    Continuous (G.restrict : Config (Site t w) n → Config G n) :=
  continuous_pi fun x => continuous_apply x.val

private theorem continuous_test {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrating a grid test against its density and the exterior law gives the Gibbs expectation. -/
theorem averaged_grid (hn : 3 ≤ n) (β : ℝ) {X G : Finset (Site t w)} (hG : G ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (H : (X → Amb n) × (G → Amb n) → ℝ) (hH : Continuous H) :
    (∫ z : Config (Site t w) n × Config G n,
      density β X G (exteriorField X z.1) (ambientConfig z.2) *
        H (exteriorField X z.1, ambientConfig z.2) ∂μ.prod (productUnif G n)) =
      ∫ q, H (exteriorField X q, ambientConfig (G.restrict q)) ∂μ := by
  have hn' : 0 < n := by omega
  let := isProbabilityMeasure_sphUnif hn'
  let : IsProbabilityMeasure (productUnif G n) := by unfold productUnif; infer_instance
  let F (q : Config (Site t w) n) := H (exteriorField X q, ambientConfig (G.restrict q))
  have hf : Continuous F := hH.comp ((continuous_exteriorField X).prodMk
    (continuous_ambient.comp (continuous_restrict G)))
  have hI : Integrable (fun z : Config (Site t w) n × Config G n =>
      density β X G (exteriorField X z.1) (ambientConfig z.2) *
        H (exteriorField X z.1, ambientConfig z.2)) (μ.prod (productUnif G n)) := by
    apply continuous_test
    have hd : Continuous (fun p : (X → Amb n) × (G → Amb n) => density β X G p.1 p.2) :=
      (density_smooth hn' β X G).continuous
    exact (hd.comp (continuous_gridRead X G)).mul (hH.comp (continuous_gridRead X G))
  rw [integral_prod _ hI]
  obtain ⟨_, _, hF⟩ := CondLawFubini.proof n t w hn' β μ X hμ ℝ F (continuous_test μ hf)
  change _ = ∫ q, F q ∂μ
  rw [← hF]
  apply integral_congr_ae
  filter_upwards [] with η
  let J (σ : Config G n) := H (exteriorField X η, ambientConfig σ)
  have hJ : Continuous J := hH.comp
    ((continuous_const : Continuous (fun _ : Config G n => exteriorField X η)).prodMk
      continuous_ambient)
  let T (q : Config X n) := G.restrict (glue X q η)
  have hT : Continuous T := (continuous_restrict G).comp (continuous_glue X η)
  have he (q : Config X n) : F (glue X q η) = J (T q) := by
    unfold F J T
    rw [exteriorField_glue (Finset.Subset.refl X)]
  simp_rw [he]
  rw [← integral_map hT.measurable.aemeasurable hJ.aestronglyMeasurable]
  rw [(ScreenGridMarginal.proof n t w hn β X G hG).2 η |>.2.2]
  have hMeas : Measurable (fun σ : Config G n =>
      ENNReal.ofReal (screenGridDensity β X G η σ)) := by
    exact ((continuous_gridDensity hn' β hG).comp
      ((continuous_const : Continuous (fun _ : Config G n => η)).prodMk
        continuous_id)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hMeas
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with σ
  rw [density_eq hn' β hG η σ, ENNReal.toReal_ofReal (density_pos hn' β X G _ _).le,
    smul_eq_mul]

private theorem continuous_rotated_ambient {G : Finset (Site t w)}
    (R : G → Amb n ≃ₗᵢ[ℝ] Amb n) :
    Continuous (fun σ : Config G n => fun x => R x (σ x : Amb n)) :=
  continuous_pi fun x => (R x).continuous.comp
    (continuous_subtype_val.comp (continuous_apply x))

theorem averaged_grid_rotated (hn : 3 ≤ n) (β : ℝ) {X G : Finset (Site t w)} (hG : G ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) (R : G → Amb n ≃ₗᵢ[ℝ] Amb n)
    (H : (X → Amb n) × (G → Amb n) → ℝ) (hH : Continuous H) :
    (∫ z : Config (Site t w) n × Config G n,
      density β X G (exteriorField X z.1) (fun x => R x (z.2 x : Amb n)) *
        H (exteriorField X z.1, fun x => R x (z.2 x : Amb n)) ∂μ.prod (productUnif G n)) =
      ∫ q, H (exteriorField X q, ambientConfig (G.restrict q)) ∂μ := by
  have hn' : 0 < n := by omega
  let := isProbabilityMeasure_sphUnif hn'
  let : IsProbabilityMeasure (productUnif G n) := by unfold productUnif; infer_instance
  let D (p : (X → Amb n) × (G → Amb n)) := density β X G p.1 p.2 * H p
  have hD : Continuous D := (density_smooth hn' β X G).continuous.mul hH
  have h₁ : Continuous (fun z : Config (Site t w) n × Config G n =>
      D (exteriorField X z.1, fun x => R x (z.2 x : Amb n))) :=
    hD.comp (((continuous_exteriorField X).comp continuous_fst).prodMk
      ((continuous_rotated_ambient R).comp continuous_snd))
  have h₂ : Continuous (fun z : Config (Site t w) n × Config G n =>
      D (exteriorField X z.1, ambientConfig z.2)) := hD.comp (continuous_gridRead X G)
  change (∫ z, D (exteriorField X z.1, fun x => R x (z.2 x : Amb n))
    ∂μ.prod (productUnif G n)) = _
  rw [← averaged_grid hn β hG μ hμ H hH]
  change _ = ∫ z, D (exteriorField X z.1, ambientConfig z.2) ∂μ.prod (productUnif G n)
  rw [integral_prod _ (continuous_test _ h₁), integral_prod _ (continuous_test _ h₂)]
  apply integral_congr_ae
  filter_upwards [] with η
  let f (σ : Config G n) := D (exteriorField X η, ambientConfig σ)
  have hf : Continuous f := hD.comp
    ((continuous_const : Continuous (fun _ : Config G n => exteriorField X η)).prodMk
      continuous_ambient)
  have hR := ProductRotation.proof n R
  change (∫ σ, f (siteRot R σ) ∂productUnif G n) = ∫ σ, f σ ∂productUnif G n
  rw [← integral_map hR.measurable.aemeasurable hf.aestronglyMeasurable, hR.map_eq]

private theorem rotScore_scale {ι : Type*} [Fintype ι] (β κ : ℝ) (c : ι → ι → ℝ)
    (g : ι → Amb n) (f : ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (u : ι → Amb n) :
    rotScore β c g (fun x => κ * f x) A u = κ * rotScore β c g f A u := by
  unfold rotScore
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have h (x y : ι) : c x y * (κ * f x - κ * f y) *
      inner ℝ (Matrix.toEuclideanLin A (u x)) (u y) =
      κ * (c x y * (f x - f y) * inner ℝ (Matrix.toEuclideanLin A (u x)) (u y)) := by
    ring
  simp_rw [h, mul_assoc κ, ← Finset.mul_sum]
  ring

theorem meanScore_scale_at (hn : 0 < n) (β κ : ℝ) {X G : Finset (Site t w)}
    (hG : G ⊆ X) (q : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (f : Site t w → ℝ) :
    meanScore β X G (exteriorField X q) (ambientConfig (G.restrict q)) A
      (fun x => κ * f x) =
      κ * (∫ r, screenBoxScore β X A f (glue (X \ G) r q) ∂condLaw β (X \ G) q) := by
  rw [meanScore_eq hn β hG q (G.restrict q) A (fun x => κ * f x)]
  have he : glue G (G.restrict q) q = q := by
    funext x
    by_cases hx : x ∈ G <;> simp [glue, hx]
  rw [he]
  unfold screenBoxScore
  simp_rw [rotScore_scale, integral_const_mul]

private theorem profile_bound (S : ℕ) (Kmot : ℝ) (hKmot : 0 ≤ Kmot)
    (X : Finset (Site t w)) (V : Site t w → SpinMap n)
    (hboundary : ∀ x ∈ screenInnerBoundary X, V x = 0)
    (hinc : ∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → ‖V x - V y‖ ≤ Kmot / S)
    (p : Fin n × Fin n) :
    let f := fun x => spinMatrix (V x) p.1 p.2 / (Kmot + 1)
    (∀ x ∈ screenInnerBoundary X, f x = 0) ∧
    (∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |f x - f y| ≤ (S : ℝ)⁻¹) := by
  intro f
  have hκ : 0 < Kmot + 1 := by linarith
  constructor
  · intro x hx
    simp [f, hboundary x hx, spinMatrix]
  · intro x hx y hy hxy
    change |spinMatrix (V x) p.1 p.2 / (Kmot + 1) -
      spinMatrix (V y) p.1 p.2 / (Kmot + 1)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hκ, ← spinMatrix_sub]
    calc
      _ ≤ ‖V x - V y‖ / (Kmot + 1) :=
        div_le_div_of_nonneg_right (spinMatrix_entry_le _ _ _) hκ.le
      _ ≤ (Kmot / S) / (Kmot + 1) :=
        div_le_div_of_nonneg_right (hinc x hx y hy hxy) hκ.le
      _ ≤ (S : ℝ)⁻¹ := by
        rw [div_le_iff₀ hκ, div_eq_mul_inv, mul_comm ((S : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by positivity))

abbrev GridSample (n t w : ℕ) (G : Finset (Site t w)) :=
  Config (Site t w) n × Config G n

def rootPath (β : ℝ) (X G : Finset (Site t w))
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n) (s : ℝ) (z : GridSample n t w G) : ℝ :=
  Real.sqrt (density β X G (exteriorField X z.1) (fun x => R s x (z.2 x : Amb n)))

def scoreSlope (β : ℝ) (X G : Finset (Site t w))
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n) (A : X → SpinMap n)
    (s : ℝ) (z : GridSample n t w G) : ℝ :=
  -rootPath β X G R s z / 2 * ∑ p ∈ planes n,
    meanScore β X G (exteriorField X z.1) (fun x => R s x (z.2 x : Amb n))
      (planeGen p.1 p.2) (fun x => spinMatrix (A x) p.1 p.2)

private theorem continuous_rootPath (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n) (s : ℝ) :
    Continuous (rootPath β X G R s) :=
  Real.continuous_sqrt.comp ((density_smooth hn β X G).continuous.comp
    (((continuous_exteriorField X).comp continuous_fst).prodMk
      ((continuous_rotated_ambient (R s)).comp continuous_snd)))

private theorem continuous_scoreSlope (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n) (A : X → SpinMap n) (s : ℝ) :
    Continuous (scoreSlope β X G R A s) := by
  unfold scoreSlope
  apply Continuous.mul (Continuous.div_const (continuous_rootPath hn β X G R s).neg 2)
  apply continuous_finsetSum
  intro p _
  exact (continuous_meanScore hn β X G (planeGen p.1 p.2)
    (fun x => spinMatrix (A x) p.1 p.2)).comp
      (((continuous_exteriorField X).comp continuous_fst).prodMk
        ((continuous_rotated_ambient (R s)).comp continuous_snd))

private def rootMap (β : ℝ) (X G : Finset (Site t w))
    (p : (G → SpinMap n) × ((X → Amb n) × (G → Amb n))) : ℝ :=
  Real.sqrt (density β X G p.2.1 (fun x => p.1 x (p.2.2 x)))

private theorem rootMap_smooth (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w)) :
    ContDiff ℝ (⊤ : ℕ∞) (rootMap (n := n) β X G) := by
  let E := (G → SpinMap n) × ((X → Amb n) × (G → Amb n))
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => fun x => p.1 x (p.2.2 x)) := by
    apply contDiff_pi.mpr
    intro x
    have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => p.1 x) :=
      (contDiff_apply ℝ (SpinMap n) x).comp contDiff_fst
    have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => p.2.2 x) :=
      (contDiff_apply ℝ (Amb n) x).comp (contDiff_snd.comp contDiff_snd)
    exact h₁.clm_apply h₂
  exact ((density_smooth hn β X G).comp ((contDiff_fst.comp contDiff_snd).prodMk h)).sqrt
    (fun p => (density_pos hn β X G p.2.1 _).ne')

private def pairingMap (β : ℝ) (X G : Finset (Site t w))
    (p : (G → SpinMap n) × (((X → Amb n) × (G → Amb n)) × ℝ)) : ℝ :=
  p.2.2 * rootMap β X G (p.1, p.2.1)

private theorem pairingMap_smooth (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w)) :
    ContDiff ℝ (⊤ : ℕ∞) (pairingMap (n := n) β X G) :=
  (contDiff_snd.comp contDiff_snd).mul
    ((rootMap_smooth hn β X G).comp (contDiff_fst.prodMk
      (contDiff_fst.comp contDiff_snd)))

private theorem pairing_hasDerivAt (hn : 0 < n) (β : ℝ) {X G : Finset (Site t w)}
    (hG : G ⊆ X) (ν : Measure (GridSample n t w G)) [IsFiniteMeasure ν]
    (test : GridSample n t w G → ℝ) (htest : Continuous test)
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n) (A : X → SpinMap n) (hA : ∀ x, SpinSkew (A x))
    (τ : ℝ)
    (hR : ∀ x : G, HasDerivAt (fun s => (R s x).toContinuousLinearEquiv.toContinuousLinearMap)
      ((A ⟨x, hG x.property⟩).comp ((R τ x).toContinuousLinearEquiv.toContinuousLinearMap)) τ) :
    HasDerivAt (fun s => ∫ z, test z * rootPath β X G R s z ∂ν)
      (∫ z, test z * scoreSlope β X G R A τ z ∂ν) τ := by
  let m (s : ℝ) : G → SpinMap n := fun x => (R s x).toContinuousLinearEquiv.toContinuousLinearMap
  let v : G → SpinMap n := fun x => (A ⟨x, hG x.property⟩).comp (m τ x)
  let g (z : GridSample n t w G) := ((exteriorField X z.1, ambientConfig z.2), test z)
  have hg : Continuous g := (continuous_gridRead X G).prodMk htest
  have hm : HasDerivAt m v τ := hasDerivAt_pi.mpr hR
  have hd := compact_integral_hasDerivAt ν (pairingMap_smooth hn β X G) hg hm
  have he (z : GridSample n t w G) :
      fderiv ℝ (fun M => pairingMap β X G (M, g z)) (m τ) v =
        test z * scoreSlope β X G R A τ z := by
    have h := (sqrt_density_hasDerivAt hn β X G (exteriorField X z.1)
      (ambientConfig z.2) hG R A hA τ hR).const_mul (test z)
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun M => pairingMap β X G (M, g z)) :=
      (pairingMap_smooth hn β X G).comp (contDiff_id.prodMk contDiff_const)
    exact ((hs.differentiable (by simp) (m τ)).hasFDerivAt.comp_hasDerivAt τ hm).unique h
  simp_rw [he] at hd
  exact hd

private theorem pairing_continuousOn (hn : 0 < n) (β : ℝ) (X G : Finset (Site t w))
    (ν : Measure (GridSample n t w G)) [IsFiniteMeasure ν]
    (test : GridSample n t w G → ℝ) (htest : Continuous test)
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR : ∀ x : G, ContinuousOn (fun s =>
      (R s x).toContinuousLinearEquiv.toContinuousLinearMap) (Set.Icc 0 1)) :
    ContinuousOn (fun s => ∫ z, test z * rootPath β X G R s z ∂ν) (Set.Icc 0 1) := by
  let m (s : ℝ) : G → SpinMap n := fun x => (R s x).toContinuousLinearEquiv.toContinuousLinearMap
  let g (z : GridSample n t w G) := ((exteriorField X z.1, ambientConfig z.2), test z)
  have hg : Continuous g := (continuous_gridRead X G).prodMk htest
  have hm : ContinuousOn m (Set.Icc 0 1) := continuousOn_pi.mpr hR
  have h := (LocDerivative.compact_integral ν (pairingMap_smooth hn β X G) hg).1.continuous
  exact h.comp_continuousOn hm

/-- The squared Hellinger distance is bounded by a uniform mean-square score slope. -/
theorem hellinger_path (hn : 0 < n) (β : ℝ) {X G : Finset (Site t w)} (hG : G ⊆ X)
    (ν : Measure (GridSample n t w G)) [IsFiniteMeasure ν]
    (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n)
    (A : ℝ → X → SpinMap n) (breaks : Finset ℝ)
    (hcont : ∀ x : G, ContinuousOn (fun s => (R s x).toContinuousLinearEquiv.toContinuousLinearMap)
      (Set.Icc 0 1))
    (hskew : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x, SpinSkew (A τ x))
    (hderiv : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, τ ∉ breaks → ∀ x : G,
      HasDerivAt (fun s => (R s x).toContinuousLinearEquiv.toContinuousLinearMap)
        ((A τ ⟨x, hG x.property⟩).comp ((R τ x).toContinuousLinearEquiv.toContinuousLinearMap)) τ)
    {D : ℝ} (hD : 0 ≤ D)
    (hslope : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, τ ∉ breaks →
      (∫ z, scoreSlope β X G R (A τ) τ z ^ 2 ∂ν) ≤ D) :
    (∫ z, (rootPath β X G R 1 z - rootPath β X G R 0 z) ^ 2 ∂ν) ≤ D := by
  let test (z : GridSample n t w G) := rootPath β X G R 1 z - rootPath β X G R 0 z
  have ht : Continuous test := (continuous_rootPath hn β X G R 1).sub
    (continuous_rootPath hn β X G R 0)
  let F (s : ℝ) := ∫ z, test z * rootPath β X G R s z ∂ν
  let E := ∫ z, test z ^ 2 ∂ν
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hf : ContinuousOn F (Set.Icc 0 1) := pairing_continuousOn hn β X G ν test ht R hcont
  have hd (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hb : s ∉ breaks) :
      DifferentiableAt ℝ F s ∧ |deriv F s| ≤ Real.sqrt E * Real.sqrt D := by
    have h := pairing_hasDerivAt hn β hG ν test ht R (A s) (hskew s hs) s (hderiv s hs hb)
    refine ⟨h.differentiableAt, ?_⟩
    rw [show deriv F s = _ from h.deriv]
    exact (abs_integral_mul_le_sqrt ν ht (continuous_scoreSlope hn β X G R (A s) s)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hslope s hs hb)) (Real.sqrt_nonneg _))
  have hb := abs_sub_le_of_piecewise_deriv breaks (by norm_num : (0 : ℝ) ≤ 1) hf hd
  have hEq : F 1 - F 0 = E := by
    unfold F E
    have h1 : Integrable (fun z => test z * rootPath β X G R 1 z) ν :=
      continuous_test ν (ht.mul (continuous_rootPath hn β X G R 1))
    have h0 : Integrable (fun z => test z * rootPath β X G R 0 z) ν :=
      continuous_test ν (ht.mul (continuous_rootPath hn β X G R 0))
    rw [← integral_sub h1 h0]
    apply integral_congr_ae
    filter_upwards [] with z
    change _ = (rootPath β X G R 1 z - rootPath β X G R 0 z) ^ 2
    unfold test
    ring
  rw [hEq, abs_of_nonneg hE, sub_zero, mul_one] at hb
  change E ≤ D
  by_cases h0 : E = 0
  · simpa [h0] using hD
  have hpos : 0 < Real.sqrt E := Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm h0))
  have hsq := Real.sq_sqrt hE
  have hsqD := Real.sq_sqrt hD
  have hle : Real.sqrt E ≤ Real.sqrt D := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith
  nlinarith [sq_nonneg (Real.sqrt D - Real.sqrt E)]

private theorem scoreSlope_energy (hn : 3 ≤ n) (β : ℝ) {X G : Finset (Site t w)}
    (hG : G ⊆ X) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n)
    (A : X → SpinMap n) (τ : ℝ) (B : ℝ)
    (hB : ∀ p ∈ planes n, (∫ q, meanScore β X G (exteriorField X q)
      (ambientConfig (G.restrict q)) (planeGen p.1 p.2)
      (fun x => spinMatrix (A x) p.1 p.2) ^ 2 ∂μ) ≤ B) :
    (∫ z, scoreSlope β X G R A τ z ^ 2 ∂μ.prod (productUnif G n)) ≤
      ((planes n).card : ℝ) ^ 2 * B := by
  classical
  have hn' : 0 < n := by omega
  let := isProbabilityMeasure_sphUnif hn'
  let : IsProbabilityMeasure (productUnif G n) := by unfold productUnif; infer_instance
  let J (p : Fin n × Fin n) (z : (X → Amb n) × (G → Amb n)) :=
    meanScore β X G z.1 z.2 (planeGen p.1 p.2) (fun x => spinMatrix (A x) p.1 p.2)
  let H (z : (X → Amb n) × (G → Amb n)) := (∑ p ∈ planes n, J p z) ^ 2 / 4
  have hJ (p : Fin n × Fin n) : Continuous (J p) := continuous_meanScore hn' β X G _ _
  have hH : Continuous H :=
    ((continuous_finsetSum _ fun p _ => hJ p).pow 2).div_const 4
  have he (z : GridSample n t w G) :
      scoreSlope β X G R A τ z ^ 2 =
        density β X G (exteriorField X z.1) (fun x => R τ x (z.2 x : Amb n)) *
          H (exteriorField X z.1, fun x => R τ x (z.2 x : Amb n)) := by
    unfold scoreSlope rootPath H J
    rw [mul_pow, div_pow, neg_sq, Real.sq_sqrt (density_pos hn' β X G _ _).le]
    ring
  simp_rw [he]
  rw [averaged_grid_rotated hn β hG μ hμ (R τ) H hH]
  let g (q : Config (Site t w) n) := (exteriorField X q, ambientConfig (G.restrict q))
  have hg : Continuous g := (continuous_exteriorField X).prodMk
    (continuous_ambient.comp (continuous_restrict G))
  have hj (p : Fin n × Fin n) : Continuous (fun q => J p (g q) ^ 2) :=
    ((hJ p).comp hg).pow 2
  change (∫ q, H (g q) ∂μ) ≤ _
  calc
    _ ≤ ∫ q, ((planes n).card : ℝ) * ∑ p ∈ planes n, J p (g q) ^ 2 ∂μ := by
      apply integral_mono (continuous_test μ (hH.comp hg))
        (continuous_test μ (continuous_const.mul (continuous_finsetSum _ fun p _ => hj p)))
      intro q
      unfold H
      exact (div_le_self (sq_nonneg _) (by norm_num)).trans sq_sum_le_card_mul_sum_sq
    _ = ((planes n).card : ℝ) * ∑ p ∈ planes n, ∫ q, J p (g q) ^ 2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun p _ => continuous_test μ (hj p))]
    _ ≤ ((planes n).card : ℝ) * ∑ _p ∈ planes n, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => hB p hp)) (by positivity)
    _ = _ := by simp; ring

private theorem logRatio_hellinger {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (h : ε < |Real.log b - Real.log a|) :
    (1 - Real.exp (-ε / 2)) ^ 2 * a ≤ (Real.sqrt b - Real.sqrt a) ^ 2 := by
  let δ := 1 - Real.exp (-ε / 2)
  have hδ : 0 < δ := by
    have := Real.exp_lt_one_iff.mpr (show -ε / 2 < 0 by linarith)
    dsimp [δ]; linarith
  have hA := Real.sqrt_pos.2 ha
  have hB := Real.sqrt_pos.2 hb
  have hexp := Real.exp_pos (-ε / 2)
  have hsmall : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : δ * Real.sqrt a ≤ |Real.sqrt b - Real.sqrt a| := by
    by_cases hsign : 0 ≤ Real.log b - Real.log a
    · rw [abs_of_nonneg hsign] at h
      have hl : Real.log (Real.sqrt a) < -ε / 2 + Real.log (Real.sqrt b) := by
        rw [Real.log_sqrt ha.le, Real.log_sqrt hb.le]
        linarith
      have hh := Real.exp_lt_exp.mpr hl
      rw [Real.exp_log hA, Real.exp_add, Real.exp_log hB] at hh
      have hab : Real.sqrt a ≤ Real.sqrt b :=
        hh.le.trans (mul_le_of_le_one_left hB.le hsmall.le)
      calc
        _ ≤ δ * Real.sqrt b := mul_le_mul_of_nonneg_left hab hδ.le
        _ ≤ _ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab)]
          unfold δ
          linarith
    · rw [abs_of_neg (lt_of_not_ge hsign)] at h
      have hl : Real.log (Real.sqrt b) < -ε / 2 + Real.log (Real.sqrt a) := by
        rw [Real.log_sqrt ha.le, Real.log_sqrt hb.le]
        linarith
      have hh := Real.exp_lt_exp.mpr hl
      rw [Real.exp_log hB, Real.exp_add, Real.exp_log hA] at hh
      have hba : Real.sqrt b ≤ Real.sqrt a :=
        hh.le.trans (mul_le_of_le_one_left hA.le hsmall.le)
      rw [abs_of_nonpos (sub_nonpos.mpr hba)]
      unfold δ
      linarith
  have hh := (sq_le_sq₀ (mul_nonneg hδ.le hA.le) (abs_nonneg _)).mpr he
  rw [mul_pow, Real.sq_sqrt ha.le, sq_abs] at hh
  exact hh

private theorem probability_bound (hn : 3 ≤ n) (β ε : ℝ) (hε : 0 < ε)
    {X G : Finset (Site t w)} (hG : G ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) (R : ℝ → G → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hR0 : ∀ x, R 0 x = LinearIsometryEquiv.refl ℝ _)
    (D : ℝ)
    (hD : (∫ z, (rootPath β X G R 1 z - rootPath β X G R 0 z) ^ 2
      ∂μ.prod (productUnif G n)) ≤ D) :
    let A := {q : Config (Site t w) n |
      ε < |Real.log (screenGridDensity β X G q (siteRot (R 1) (G.restrict q))) -
        Real.log (screenGridDensity β X G q (G.restrict q))|}
    MeasurableSet A ∧ μ A ≤ ENNReal.ofReal (D / (1 - Real.exp (-ε / 2)) ^ 2) := by
  intro A
  have hn' : 0 < n := by omega
  let P (z : (X → Amb n) × (G → Amb n)) := density β X G z.1 z.2
  let Q (z : (X → Amb n) × (G → Amb n)) :=
    density β X G z.1 (fun x => R 1 x (z.2 x))
  let H (z : (X → Amb n) × (G → Amb n)) := (Real.sqrt (Q z) - Real.sqrt (P z)) ^ 2 / P z
  have hP : Continuous P := (density_smooth hn' β X G).continuous
  have hPpos (z : (X → Amb n) × (G → Amb n)) : 0 < P z := density_pos hn' β X G _ _
  have hQpos (z : (X → Amb n) × (G → Amb n)) : 0 < Q z := density_pos hn' β X G _ _
  have hQ : Continuous Q := hP.comp
    (continuous_fst.prodMk (continuous_pi fun x =>
      (R 1 x).continuous.comp ((continuous_apply x).comp continuous_snd)))
  have hH : Continuous H := (((Real.continuous_sqrt.comp hQ).sub
    (Real.continuous_sqrt.comp hP)).pow 2).div hP (fun z => (hPpos z).ne')
  let g (q : Config (Site t w) n) := (exteriorField X q, ambientConfig (G.restrict q))
  have hg : Continuous g := (continuous_exteriorField X).prodMk
    (continuous_ambient.comp (continuous_restrict G))
  have hAeq : A = {q | ε < |Real.log (Q (g q)) - Real.log (P (g q))|} := by
    ext q
    change (ε < |Real.log (screenGridDensity β X G q (siteRot (R 1) (G.restrict q))) -
      Real.log (screenGridDensity β X G q (G.restrict q))|) ↔ _
    rw [density_eq hn' β hG, density_eq hn' β hG]
    rfl
  have hA : MeasurableSet A := by
    rw [hAeq]
    have hlogQ := hQ.log (fun z => (hQpos z).ne')
    have hlogP := hP.log (fun z => (hPpos z).ne')
    exact measurableSet_lt measurable_const
      (((hlogQ.comp hg).sub (hlogP.comp hg)).abs.measurable)
  have hη : (∫ q, H (g q) ∂μ) ≤ D := by
    rw [← averaged_grid hn β hG μ hμ H hH]
    apply le_trans _ hD
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [] with z
    have hp := hPpos (exteriorField X z.1, ambientConfig z.2)
    change P (exteriorField X z.1, ambientConfig z.2) *
      H (exteriorField X z.1, ambientConfig z.2) = _
    unfold H
    rw [mul_div_cancel₀ _ hp.ne']
    have he : (fun x : G => R 0 x (z.2 x : Amb n)) = ambientConfig z.2 := by
      funext x
      rw [hR0 x]
      rfl
    unfold rootPath
    rw [he]
    rfl
  let c := (1 - Real.exp (-ε / 2)) ^ 2
  have hc : 0 < c := by
    have h := Real.exp_lt_one_iff.mpr (show -ε / 2 < 0 by linarith)
    unfold c
    positivity
  have hpt (q : Config (Site t w) n) :
      A.indicator (fun _ => (1 : ℝ)) q ≤ H (g q) / c := by
    by_cases hq : q ∈ A
    · rw [Set.indicator_of_mem hq]
      rw [hAeq] at hq
      have h := logRatio_hellinger (hPpos (g q)) (hQpos (g q)) hε hq
      rw [le_div_iff₀ hc, one_mul]
      unfold H
      exact (le_div_iff₀ (hPpos (g q))).mpr h
    · rw [Set.indicator_of_notMem hq]
      exact div_nonneg (div_nonneg (sq_nonneg _) (hPpos (g q)).le) hc.le
  have hi : Integrable (fun q => H (g q) / c) μ :=
    continuous_test μ ((hH.comp hg).div_const c)
  have hi' : Integrable (A.indicator (fun _ : Config (Site t w) n => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  have h := integral_mono hi' hi hpt
  change (∫ q, A.indicator (fun _ => (1 : ℝ)) q ∂μ) ≤ _ at h
  rw [show (fun q => A.indicator (fun _ => (1 : ℝ)) q) = A.indicator 1 from rfl,
    integral_indicator_one hA, integral_div] at h
  refine ⟨hA, ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal (h.trans (div_le_div_of_nonneg_right hη hc.le))

end

end SigmaModel.ScreenGridRotation

namespace SigmaModel

open Bg ScreenGridRotation

/-- Grid rotations, using the projected score estimate as the remaining open input. -/
theorem ScreenGridRotation.proof_of (hScore : ScreenGridProjectedScore.Stmt) :
    ScreenGridRotation.Stmt := by
  intro n L hn hL K Kmot ε hK hKmot hε
  obtain ⟨C, hC, hScore⟩ := hScore n L hn hL K hK
  let κ := Kmot + 1
  let c := (1 - Real.exp (-ε / 2)) ^ 2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hc : 0 < c := by
    have h := Real.exp_lt_one_iff.mpr (show -ε / 2 < 0 by linarith)
    unfold c
    positivity
  let C' := ((planes n).card : ℝ) ^ 2 * κ ^ 2 * C / c + 1
  refine ⟨C', by unfold C'; positivity, ?_⟩
  intro β B J hData t w k r₀ S hBox ht hw a o X G R V hR0 hcont hderiv hskew hboundary hinc
    μ _ hμ M hM
  have hn' : 0 < n := by omega
  have hr₀ : 0 < r₀ := Nat.pow_pos (by omega)
  have hS : 0 < S := Nat.mul_pos (Nat.pow_pos (by omega)) hr₀
  have hratio : 1 ≤ (S : ℝ) / r₀ := by
    rw [le_div_iff₀ (by exact_mod_cast hr₀), one_mul]
    have h : r₀ ≤ S := by
      change r₀ ≤ L ^ k * r₀
      have hp : 1 ≤ L ^ k := Nat.pow_pos (by omega)
      simpa only [one_mul] using Nat.mul_le_mul_right r₀ hp
    exact_mod_cast h
  let d := 1 + Real.log ((S : ℝ) / r₀)
  have hd : 0 < d := by dsimp [d]; linarith [Real.log_nonneg hratio]
  have hG : G ⊆ X := Finset.filter_subset _ _
  let R' (τ : ℝ) (x : G) := R τ x
  let V' (τ : ℝ) (x : X) := V τ x
  let D := ((planes n).card : ℝ) ^ 2 * (κ ^ 2 * C * M.toReal / d)
  have hD : 0 ≤ D := by unfold D; positivity
  let := isProbabilityMeasure_sphUnif hn'
  let : IsProbabilityMeasure (productUnif G n) := by unfold productUnif; infer_instance
  obtain ⟨breaks, hderiv⟩ := hderiv
  have hSlope (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 1) :
      (∫ z, scoreSlope β X G R' (V' τ) τ z ^ 2 ∂μ.prod (productUnif G n)) ≤ D := by
    apply scoreSlope_energy hn β hG μ hμ R' (V' τ) τ (κ ^ 2 * C * M.toReal / d)
    intro p hp
    let f (x : Site t w) := spinMatrix (V τ x) p.1 p.2 / κ
    obtain ⟨hfbd, hfinc⟩ := profile_bound S Kmot hKmot X (V τ)
      (hboundary τ hτ) (hinc τ hτ) p
    have hb := hScore β B J hData t w k hBox ht hw a o f hfbd hfinc p hp μ hμ hM
    have hfEq : (fun x : X => κ * f x) = fun x : X => spinMatrix (V' τ x) p.1 p.2 := by
      funext x
      dsimp [f, V']
      field_simp [hκ.ne']
    have he (q : Config (Site t w) n) :
        meanScore β X G (exteriorField X q) (ambientConfig (G.restrict q)) (planeGen p.1 p.2)
          (fun x => spinMatrix (V' τ x) p.1 p.2) ^ 2 =
        κ ^ 2 * (∫ r, screenBoxScore β X (planeGen p.1 p.2) f (glue (X \ G) r q)
          ∂condLaw β (X \ G) q) ^ 2 := by
      rw [← hfEq, meanScore_scale_at hn' β κ hG q (planeGen p.1 p.2) f, mul_pow]
    simp_rw [he, integral_const_mul]
    calc
      _ ≤ κ ^ 2 * (C * M.toReal / d) := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg κ)
      _ = _ := by ring
  have hHell := hellinger_path hn' β hG (μ.prod (productUnif G n)) R' V' breaks
    (fun x => hcont x x.property)
    (fun τ hτ x => hskew τ hτ x x.property)
    (fun τ hτ hb x => hderiv τ hτ hb x x.property)
    hD (fun τ hτ _ => hSlope τ hτ)
  obtain ⟨hA, hprob⟩ := probability_bound hn β ε hε hG μ hμ R'
    (fun x => hR0 x x.property) D hHell
  refine ⟨hA, hprob.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  change D / c ≤ C' * M.toReal / d
  unfold D C'
  have hh : 0 ≤ M.toReal / d := div_nonneg ENNReal.toReal_nonneg hd.le
  calc
    _ = (((planes n).card : ℝ) ^ 2 * κ ^ 2 * C / c) * (M.toReal / d) := by ring
    _ ≤ (((planes n).card : ℝ) ^ 2 * κ ^ 2 * C / c + 1) * (M.toReal / d) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh
    _ = _ := by ring

end SigmaModel
