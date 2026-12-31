module

public import SigmaModel.Proofs.Bg.Sphere.Zonal.Cap
public import SigmaModel.Proofs.Bg.Sphere.Zonal.Kernel
public import SigmaModel.Proofs.Bg.Sphere.Zonal.Integral
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Smooth extension and support-size-independent derivative bounds at L3280. -/

public section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped BigOperators

namespace SigmaModel.Bg.Zonal

noncomputable section

private theorem integrable_weight {β V : Type*} [TopologicalSpace β] [CompactSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : β → V} (hF : StronglyMeasurable F)
    {M : ℝ} (hM : ∀ v, ‖F v‖ ≤ M) {K : β → ℝ} (hK : Continuous K) :
    Integrable (fun v => K v • F v) μ := by
  apply ((hK.norm.mul continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mono'
  · exact hK.stronglyMeasurable.aestronglyMeasurable.smul hF.aestronglyMeasurable
  · exact ae_of_all _ fun v => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hM v) (norm_nonneg _))

section Parameters

variable {X P β E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace β] [CompactSpace β] [SecondCountableTopology β]
  [MeasurableSpace β] [OpensMeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure β} [IsFiniteMeasure μ]

omit [FiniteDimensional ℝ X] in
private theorem smooth_slice {K : X × P → ℝ} (hK : ContDiff ℝ smoothOrder K) (v : P) :
    ContDiff ℝ smoothOrder (fun x => K (x, v)) :=
  hK.comp (contDiff_id.prodMk contDiff_const)

omit [FiniteDimensional ℝ X] in
private theorem continuous_partialJet {K : X × P → ℝ} (hK : ContDiff ℝ smoothOrder K) (j : ℕ) :
    Continuous (fun p : X × P => iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1) := by
  let L := ContinuousLinearMap.inl ℝ X P
  have he (p : X × P) :
      iteratedFDeriv ℝ j (fun x => K (x, p.2)) p.1 =
        (iteratedFDeriv ℝ j K p).compContinuousLinearMap (fun _ => L) := by
    have ht : ContDiff ℝ smoothOrder (fun a => K (a + (0, p.2))) :=
      hK.comp (contDiff_id.add contDiff_const)
    simpa only [L, inl_apply, Function.comp_def, Prod.mk_add_mk, add_zero, zero_add,
      iteratedFDeriv_comp_add_right'] using
      L.iteratedFDeriv_comp_right ht p.1 (i := j) (by simp)
  simp_rw [he]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)).continuous.comp
    (hK.continuous_iteratedFDeriv (by simp))

private theorem smooth_weightedIntegral {K : X × P → ℝ} (hK : ContDiff ℝ smoothOrder K)
    {b : β → P} (hb : Continuous b) {F : β → E} (hF : StronglyMeasurable F)
    {M : ℝ} (hM : ∀ v, ‖F v‖ ≤ M) :
    ContDiff ℝ smoothOrder (fun x => ∫ v, K (x, b v) • F v ∂μ) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro r _
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let J := fun (j : ℕ) (p : X × β) => iteratedFDeriv ℝ j (fun y => K (y, b p.2)) p.1
  have hJ (j : ℕ) : Continuous (J j) :=
    (continuous_partialJet hK j).comp (continuous_fst.prodMk (hb.comp continuous_snd))
  have hj (j : ℕ) (y : X) (v : β) :
      iteratedFDeriv ℝ j (fun z => K (z, b v) • F v) y = (J j (y, v)).smulRight (F v) := by
    rw [iteratedFDeriv_smul_const_apply ((smooth_slice hK (b v)).of_le (by simp)).contDiffAt]
    rfl
  choose C hC using fun j : ℕ => exists_local_bound
    (fun p => ‖J j p‖ * M) ((hJ j).norm.mul continuous_const) x
  let B := ∑ j ∈ Finset.range (r + 1), max 0 (C j)
  have hterm (j : ℕ) (hj' : j ≤ r) : C j ≤ B :=
    (le_max_right _ _).trans (Finset.single_le_sum (fun i _ => le_max_left 0 (C i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')))
  have hs := (ParametricIntegralJet.proof (𝕜 := ℝ) μ r (ball x 1)
    (fun y v => K (y, b v) • F v) (fun _ => B) isOpen_ball (integrable_const B)
    (fun y _ j _ => by
      simp_rw [hj]
      let S := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j => X) E
      have hc : Continuous (fun p : (X [×j]→L[ℝ] ℝ) × E => S p.1 p.2) :=
        (S.continuous.comp continuous_fst).clm_apply continuous_snd
      exact hc.comp_aestronglyMeasurable
        (((hJ j).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
          hF.aestronglyMeasurable))
    (ae_of_all _ fun v => ⟨
      (((smooth_slice hK (b v)).smul contDiff_const).of_le (by simp)).contDiffOn,
      fun y hy j hj' => by
        rw [hj, ContinuousMultilinearMap.norm_smulRight]
        exact (mul_le_mul_of_nonneg_left (hM v) (norm_nonneg _)).trans
          ((hC j y (ball_subset_closedBall hy) v).trans (hterm j hj'))⟩)).1
  exact hs.contDiffAt (ball_mem_nhds x zero_lt_one)

omit [SecondCountableTopology β] in
private theorem fderiv_weightedIntegral {K : X × P → ℝ} (hK : ContDiff ℝ smoothOrder K)
    {b : β → P} (hb : Continuous b) {F : β → E} (hF : StronglyMeasurable F)
    {M : ℝ} (hM : ∀ v, ‖F v‖ ≤ M) (x d : X) :
    fderiv ℝ (fun y => ∫ v, K (y, b v) • F v ∂μ) x d =
      ∫ v, fderiv ℝ (fun y => K (y, b v)) x d • F v ∂μ := by
  let J := fun p : X × β => fderiv ℝ (fun y => K (y, b p.2)) p.1
  have hJ : Continuous J := by
    let L := ContinuousLinearMap.inl ℝ X P
    have he (p : X × β) : J p = (fderiv ℝ K (p.1, b p.2)).comp L := by
      have h₀ : HasFDerivAt (fun y : X => (y, b p.2)) L p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const (b p.2) p.1)
      have h₁ := (hK.differentiable (by simp) (p.1, b p.2)).hasFDerivAt
      exact (h₁.comp p.1 h₀).fderiv
    change Continuous (fun p => J p)
    simp_rw [he]
    exact ((ContinuousLinearMap.compL ℝ X (X × P) ℝ).flip L).continuous.comp
      ((hK.continuous_fderiv (by simp)).comp (continuous_fst.prodMk (hb.comp continuous_snd)))
  let D := fun y v => (J (y, v)).smulRight (F v)
  have hD (y : X) : AEStronglyMeasurable (D y) μ := by
    let S := ContinuousLinearMap.smulRightL ℝ X E
    have hc : Continuous (fun p : (X →L[ℝ] ℝ) × E => S p.1 p.2) :=
      (S.continuous.comp continuous_fst).clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable
      ((hJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.prodMk
        hF.aestronglyMeasurable)
  have hbound (y : X) (v : β) : ‖D y v‖ ≤ ‖J (y, v)‖ * M := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_left (hM v) (norm_nonneg _)
  have hInt : Integrable (D x) μ :=
    ((hJ.comp (continuous_const.prodMk continuous_id)).norm.mul continuous_const
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
        (hD x) (ae_of_all _ (hbound x))
  have h := hasFDerivAt_compactIntegral
    (fun y => integrable_weight hF hM (hK.continuous.comp (continuous_const.prodMk hb)))
    hD (fun y v => ((smooth_slice hK (b v)).differentiable (by simp) y).hasFDerivAt.smul_const
      (F v)) (fun p => ‖J p‖ * M) (hJ.norm.mul continuous_const) hbound x
  have heq : fderiv ℝ (fun y => ∫ v, K (y, b v) • F v ∂μ) x = ∫ v, D x v ∂μ := h.fderiv
  rw [heq]
  exact (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℝ E d) hInt).symm

end Parameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private def atSite (i : ι) : List (ι × SpinMap n) → List (SpinMap n)
  | [] => []
  | a :: w => if i = a.1 then a.2 :: atSite i w else atSite i w

omit [Fintype ι] in
private theorem mem_atSite {i : ι} (w : List (ι × SpinMap n)) {A : SpinMap n}
    (hA : A ∈ atSite i w) : (i, A) ∈ w := by
  induction w with
  | nil => simp [atSite] at hA
  | cons a w ih =>
    by_cases hi : i = a.1
    · rcases a with ⟨j, B⟩
      change i = j at hi
      subst j
      simp only [atSite, ite_true, List.mem_cons] at hA ⊢
      rcases hA with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (ih h)
    · exact List.mem_cons_of_mem _ (ih (by simpa [atSite, hi] using hA))

private theorem length_atSite_sum (w : List (ι × SpinMap n)) :
    ∑ i, (atSite i w).length = w.length := by
  induction w with
  | nil => simp [atSite]
  | cons a w ih =>
    have hp (i : ι) : (atSite i (a :: w)).length =
        (atSite i w).length + if i = a.1 then 1 else 0 := by
      by_cases h : i = a.1 <;> simp [atSite, h]
    simp_rw [hp]
    rw [Finset.sum_add_distrib, ih]
    simp

private def kernelProduct (ε N : ℝ) (w : List (ι × SpinMap n))
    (p : (ι → Amb n) × (ι → Amb n)) : ℝ :=
  ∏ i, oneSiteJet ε N (atSite i w) (p.1 i, p.2 i)

private theorem smooth_kernelProduct (ε N : ℝ) (w : List (ι × SpinMap n)) :
    ContDiff ℝ smoothOrder (kernelProduct ε N w) := by
  apply contDiff_prod
  intro i _
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) i
  exact (smooth_oneSiteJet ε N (atSite i w)).comp
    ((L.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd))

private theorem rotDeriv_kernelProduct {ε : ℝ} (hε : 0 < ε) (N : ℝ)
    (a : ι × SpinMap n) (w : List (ι × SpinMap n)) (p v : ι → Amb n) :
    rotDeriv a.1 a.2 (fun q => kernelProduct ε N w (q, v)) p =
      kernelProduct ε N (a :: w) (p, v) := by
  let f := fun i (u : Amb n) => oneSiteJet ε N (atSite i w) (u, v i)
  have hf (i : ι) : DifferentiableAt ℝ (f i) (p i) :=
    ((smooth_oneSiteJet ε N (atSite i w)).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) (p i)
  let L := fun i : ι => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) i
  have h (i : ι) : HasFDerivAt (fun q => f i (q i))
      ((fderiv ℝ (f i) (p i)).comp (L i)) p := by
    have hi := (hf i).hasFDerivAt.comp p (L i).hasFDerivAt
    simpa only [Function.comp_def, L, ContinuousLinearMap.proj_apply] using hi
  have hd := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => h i)
  change fderiv ℝ (fun q => ∏ i, f i (q i)) p (siteGenerator a.1 a.2 p) = _
  rw [hd.fderiv]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _) (fun i _ hi => by
    simp [siteGenerator, Pi.single_eq_of_ne hi])]
  have ha : siteGenerator a.1 a.2 p a.1 = a.2 (p a.1) := by simp [siteGenerator]
  rw [ha]
  change (∏ j ∈ Finset.univ.erase a.1, f j (p j)) *
      fderiv ℝ (f a.1) (p a.1) (a.2 (p a.1)) = _
  have hder := oneSiteJet_cons hε N a.2 (atSite a.1 w) (p a.1) (v a.1)
  change fderiv ℝ (f a.1) (p a.1) (a.2 (p a.1)) = _ at hder
  rw [hder, mul_comm, kernelProduct, ← Finset.mul_prod_erase
    _ _ (Finset.mem_univ a.1)]
  congr 1
  · simp [atSite]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [f, atSite, (Finset.mem_erase.mp hi).1]

private theorem rotWord_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsFiniteMeasure (productUnif ι n)]
    {ε : ℝ} (hε : 0 < ε) (N M : ℝ) (F : Config ι n → E)
    (hF : StronglyMeasurable F) (hM : ∀ v, ‖F v‖ ≤ M) (w : List (ι × SpinMap n))
    (p : ι → Amb n) :
    rotWord w (fun q => ∫ v, kernelProduct ε N [] (q, ambientConfig v) • F v
      ∂productUnif ι n) p =
      ∫ v, kernelProduct ε N w (p, ambientConfig v) • F v ∂productUnif ι n := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    change fderiv ℝ (rotWord w _) p (siteGenerator a.1 a.2 p) = _
    have hc : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    rw [funext ih, fderiv_weightedIntegral (μ := productUnif ι n)
      (smooth_kernelProduct ε N w) hc hF hM]
    apply integral_congr_ae
    exact ae_of_all _ fun v => congrArg (fun z : ℝ => z • F v)
      (rotDeriv_kernelProduct hε N a w p (ambientConfig v))

private theorem integral_oneSiteJet_bound (n : ℕ) (hn : 0 < n) :
    ∃ B : ℕ → ℝ, (∀ r, 0 < B r) ∧
      ∀ (w : List (SpinMap n)), (∀ A ∈ w, ‖A‖ ≤ 1) →
        ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 → ∀ o e : Sph n,
          (∫ v : Sph n, ‖oneSiteJet ε (∫ u, zonalProfile ε o u ∂sphUnif n) w (e, v)‖
            ∂sphUnif n) ≤ B w.length / ε ^ w.length := by
  choose B hB hb using oneSiteJet_pointwise n
  obtain ⟨R, hR, hr⟩ := support_mass_le_normalizer n hn
  refine ⟨fun r => R * B r, fun r => mul_pos hR (hB r), fun w hA ε hε hε' o e => ?_⟩
  let N := ∫ u, zonalProfile ε o u ∂sphUnif n
  have hN : 0 < N := normalizer_pos ε o
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have hc : Continuous (fun v : Sph n => ‖oneSiteJet ε N w (e, v)‖) :=
    ((smooth_oneSiteJet ε N w).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).norm
  let c := B w.length / ε ^ w.length / N
  calc
    _ ≤ ∫ v : Sph n, (closedBall e (2 * ε)).indicator (fun _ => c) v ∂sphUnif n :=
      integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((integrable_const c).indicator measurableSet_closedBall)
        (hb w.length w rfl hA ε hε hε' N hN e)
    _ = (sphUnif n).real (closedBall e (2 * ε)) * c := by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    _ ≤ (R * N) * c := by
      apply mul_le_mul_of_nonneg_right _ ((div_pos (div_pos (hB _) (pow_pos hε _)) hN).le)
      dsimp only [N]
      rw [normalizer_eq ε o e]
      exact hr e ε hε hε'
    _ = (R * B w.length) / ε ^ w.length := by
      dsimp [c]
      field_simp

private theorem integral_kernelProduct_bound (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (o : Sph n) (q : Config ι n)
    (w : List (ι × SpinMap n)) (hA : ∀ a ∈ w, ‖a.2‖ ≤ 1) {B : ℕ → ℝ}
    (hB : ∀ (w : List (SpinMap n)), (∀ A ∈ w, ‖A‖ ≤ 1) →
      ∀ e : Sph n,
        (∫ v : Sph n, ‖oneSiteJet ε (∫ u, zonalProfile ε o u ∂sphUnif n) w (e, v)‖
          ∂sphUnif n) ≤ B w.length / ε ^ w.length)
    (D : ℝ) (hD : 1 ≤ D) (hDB : ∀ r ≤ w.length, B r ≤ D) :
    (∫ v, ‖kernelProduct ε (∫ u, zonalProfile ε o u ∂sphUnif n) w
      (ambientConfig q, ambientConfig v)‖ ∂productUnif ι n) ≤
      D ^ w.length / ε ^ w.length := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let N := ∫ u, zonalProfile ε o u ∂sphUnif n
  let k := fun i (v : Sph n) => ‖oneSiteJet ε N (atSite i w) (q i, v)‖
  have hfact (i : ι) : (∫ v, k i v ∂sphUnif n) ≤ (D / ε) ^ (atSite i w).length := by
    by_cases hw : atSite i w = []
    · have hd := ZonalDensity.proof n hn ε hε hε' (q i)
      have hnorm (v : Sph n) : ‖zonalDensity ε (q i) v‖ = zonalDensity ε (q i) v :=
        Real.norm_of_nonneg ((hd.2.2.2 v).1)
      simp only [k, hw, List.length_nil, pow_zero, N, oneSiteJet_nil hε, hnorm]
      exact hd.2.2.1.le
    · have hpos : 1 ≤ (atSite i w).length := by
        cases h : atSite i w with
        | nil => exact (hw h).elim
        | cons a l => simp
      have hlen : (atSite i w).length ≤ w.length := by
        rw [← length_atSite_sum w]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (atSite j w).length)
          (Finset.mem_univ i)
      calc
        _ ≤ B (atSite i w).length / ε ^ (atSite i w).length :=
          hB _ (fun A h => hA (i, A) (mem_atSite w h)) (q i)
        _ ≤ _ := by
          rw [div_pow]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact (hDB _ hlen).trans (le_self_pow₀ hD (by omega))
  unfold kernelProduct productUnif
  simp_rw [norm_prod]
  change (∫ v, ∏ i, k i (v i) ∂Measure.pi (fun _ => sphUnif n)) ≤ _
  rw [integral_fintype_prod_eq_prod k, ← div_pow, ← length_atSite_sum w,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun i _ => hfact i)

end

end SigmaModel.Bg.Zonal

namespace SigmaModel.Bg

open Zonal

theorem ZonalSmoothing.proof : ZonalSmoothing.Stmt := by
  intro n hn
  obtain ⟨B, _, hB⟩ := integral_oneSiteJet_bound n hn
  let D := fun r : ℕ => 1 + ∑ j ∈ Finset.range (r + 1), max 0 (B j)
  have hD (r : ℕ) : 1 ≤ D r := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => le_max_left 0 (B j))
  have hDB (r j : ℕ) (h : j ≤ r) : B j ≤ D r :=
    ((le_max_right _ _).trans (Finset.single_le_sum (fun i _ => le_max_left 0 (B i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨fun r => D r ^ r, fun r => pow_pos (zero_lt_one.trans_le (hD r)) _, ?_⟩
  intro ι E _ _ _ _ _ ε M F hε hε' hM hF hFM
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif; infer_instance
  let o : Sph n := ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1, by
    simp⟩
  let N := ∫ u, zonalProfile ε o u ∂sphUnif n
  have hc : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let G := fun p => ∫ v, kernelProduct ε N [] (p, ambientConfig v) • F v ∂productUnif ι n
  refine ⟨G, smooth_weightedIntegral (smooth_kernelProduct ε N []) hc hF hFM, ?_, ?_⟩
  · intro q
    unfold G kernelProduct zonalAverage
    simp only [atSite, ambientConfig, N, oneSiteJet_nil hε]
  · intro w hw q
    rw [rotWord_average hε N M F hF hFM]
    let K := fun v => kernelProduct ε N w (ambientConfig q, ambientConfig v)
    have hK : Continuous K := (smooth_kernelProduct ε N w).continuous.comp
      (continuous_const.prodMk hc)
    have hb := integral_kernelProduct_bound hn hε hε' o q w (fun a ha => (hw a ha).2)
      (fun l hl e => hB l hl ε hε hε' o e) (D w.length) (hD _) (hDB _)
    calc
      _ ≤ ∫ v, ‖K v • F v‖ ∂productUnif ι n := norm_integral_le_integral_norm _
      _ ≤ ∫ v, ‖K v‖ * M ∂productUnif ι n :=
        integral_mono (integrable_weight hF hFM hK).norm
          ((hK.norm.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (fun v => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hFM v) (norm_nonneg _)))
      _ ≤ D w.length ^ w.length * M / ε ^ w.length := by
        rw [integral_mul_const, ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hb hM

end SigmaModel.Bg
