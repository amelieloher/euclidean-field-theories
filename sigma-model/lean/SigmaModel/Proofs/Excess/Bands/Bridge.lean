module

public import SigmaModel.Proofs.Excess.Bands.Path
import all SigmaModel.Proofs.Excess.Bands.Path
public import SigmaModel.Proofs.Excess.Replacement.CountReplace
import all SigmaModel.Proofs.Excess.Replacement.CountReplace
import all SigmaModel.Proofs.Excess.HilbertSchmidt.PathMarginal

/-! Endpoint integrals, the product law and the second replacement at L7336–L7340. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CountBands

open ExcessHilbertSchmidt ExcessReplacement

noncomputable section

variable {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)
  [IsProbabilityMeasure (productUnif (Fin w) n)]

omit [IsProbabilityMeasure (productUnif (Fin w) n)] in
private theorem kernel_one_swap (x y : Row n w) :
    D.kernel 1 x y = D.kernel 1 y x := by
  simp only [CountSpectrum.kernel, Bg.kernelPow, rowTransferKernel, Complex.ofReal_re]
  congr 3
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_sub_rev]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm]

private theorem kernel_swap (j : ℕ) (x y : Row n w) :
    D.kernel (j + 1) x y = D.kernel (j + 1) y x := by
  induction j generalizing x y with
  | zero => exact kernel_one_swap D x y
  | succ j ih =>
    have h₁ := congrFun (kernel_succ_right D j) (x, y)
    have h₂ := congrFun (kernel_succ_left D j) (y, x)
    rw [h₁, ← h₂]
    unfold composeRows
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change D.kernel (j + 1) x z * D.kernel 1 z y =
        D.kernel 1 y z * D.kernel (j + 1) z x
      rw [ih x z, kernel_one_swap D z y, mul_comm]

omit [IsProbabilityMeasure (productUnif (Fin w) n)] in
private theorem integral_oneRow (f : Row n w → ℝ) :
    (∫ q : Fin 1 → Row n w, f (q 0) ∂Measure.pi (fun _ => productUnif (Fin w) n)) =
      ∫ x, f x ∂productUnif (Fin w) n := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Row n w)
  exact (measurePreserving_piUnique (fun _ : Fin 1 => productUnif (Fin w) n)).integral_comp
    e.measurableEmbedding f

private theorem integral_endpoint_first {ψ : C(Row n w, ℝ)} (hψ : D.IsGroundState ψ)
    (a : ℕ) {f : Row n w → ℝ} (hf : Continuous f) :
    (∫ q : Fin (a + 1) → Row n w, pathWeight (fun p => D.kernel 1 p.1 p.2) q *
        (f (q 0) * ψ (q (Fin.last a))) ∂Measure.pi (fun _ => productUnif (Fin w) n)) =
      ∫ x, f x * ψ x ∂productUnif (Fin w) n := by
  cases a with
  | zero =>
    simp only [pathWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact integral_oneRow (fun x => f x * ψ x)
  | succ a =>
    let l (p : Row n w × Row n w) := f p.2 * ψ p.1
    have hl : Continuous l := by unfold l; fun_prop
    change (∫ q, D.stripWeight (a := a + 1) (fun x y => l (x, y)) q
      ∂Measure.pi (fun _ => productUnif (Fin w) n)) = _
    rw [integral_stripWeight D a l hl]
    have hc : Continuous (fun p : Row n w × Row n w =>
        D.kernel (a + 1) p.1 p.2 * l (p.2, p.1)) :=
      (continuous_kernel D (by omega)).mul (hl.comp continuous_swap)
    rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    apply integral_congr_ae
    filter_upwards [(groundState_integrals D hψ (j := a + 1) (by omega)).2] with x hx
    simp only [l, show ∀ y, D.kernel (a + 1) x y * (f x * ψ y) =
      f x * (D.kernel (a + 1) x y * ψ y) by intro; ring, integral_const_mul, hx]

private theorem integral_endpoint_last {ψ : C(Row n w, ℝ)} (hψ : D.IsGroundState ψ)
    (a : ℕ) {f : Row n w → ℝ} (hf : Continuous f) :
    (∫ q : Fin (a + 1) → Row n w, pathWeight (fun p => D.kernel 1 p.1 p.2) q *
        (ψ (q 0) * f (q (Fin.last a))) ∂Measure.pi (fun _ => productUnif (Fin w) n)) =
      ∫ x, ψ x * f x ∂productUnif (Fin w) n := by
  cases a with
  | zero =>
    simp only [pathWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact integral_oneRow (fun x => ψ x * f x)
  | succ a =>
    let l (p : Row n w × Row n w) := ψ p.2 * f p.1
    have hl : Continuous l := by unfold l; fun_prop
    change (∫ q, D.stripWeight (a := a + 1) (fun x y => l (x, y)) q
      ∂Measure.pi (fun _ => productUnif (Fin w) n)) = _
    rw [integral_stripWeight D a l hl]
    have hc : Continuous (fun p : Row n w × Row n w =>
        D.kernel (a + 1) p.1 p.2 * l (p.2, p.1)) :=
      (continuous_kernel D (by omega)).mul (hl.comp continuous_swap)
    rw [integral_prod_symm _ (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    apply integral_congr_ae
    filter_upwards [(groundState_integrals D hψ (j := a + 1) (by omega)).2] with y hy
    simp only [l, show ∀ x, D.kernel (a + 1) x y * (ψ x * f y) =
      (D.kernel (a + 1) y x * ψ x) * f y by intro x; rw [kernel_swap D a x y]; ring,
      integral_mul_const, hy]

/-- The endpoint pairing of two strips after their exterior endpoints are weighted by ψ. -/
theorem integral_bridgeWeight {ψ : C(Row n w, ℝ)} (hψ : D.IsGroundState ψ)
    (a b : ℕ) {l : Row n w × Row n w → ℝ} (hl : Continuous l) :
    let μ := productUnif (Fin w) n
    (∫ p, bridgeWeight (a := a) (b := b) (fun p => D.kernel 1 p.1 p.2) l ψ p
      ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) =
      ∫ p, ψ p.1 * l p * ψ p.2 ∂μ.prod μ := by
  dsimp only
  let μ := productUnif (Fin w) n
  let k (p : Row n w × Row n w) := D.kernel 1 p.1 p.2
  have hk : Continuous k := continuous_kernel D le_rfl
  have hc := continuous_bridgeWeight (a := a) (b := b) hk hl ψ.continuous
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let F (x : Row n w) := ∫ y, l (x, y) * ψ y ∂μ
  have hF : Continuous F := by
    have h : Continuous (Function.uncurry fun (x y : Row n w) => l (x, y) * ψ y) := by
      fun_prop
    simpa only [F, Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ
  have hinner (u : Fin (a + 1) → Row n w) :
      (∫ v : Fin (b + 1) → Row n w, bridgeWeight k l ψ (u, v)
        ∂Measure.pi (fun _ => μ)) = pathWeight k u * (ψ (u 0) * F (u (Fin.last a))) := by
    have he : Continuous (fun y => l (u (Fin.last a), y)) := by fun_prop
    simp only [bridgeWeight, show ∀ v : Fin (b + 1) → Row n w,
      pathWeight k u * pathWeight k v *
        (ψ (u 0) * l (u (Fin.last a), v 0) * ψ (v (Fin.last b))) =
        (pathWeight k u * ψ (u 0)) *
          (pathWeight k v * (l (u (Fin.last a), v 0) * ψ (v (Fin.last b)))) by
        intro; ring, integral_const_mul]
    rw [integral_endpoint_first D hψ b he]
    change _ * F (u (Fin.last a)) = _
    ring
  calc
    _ = ∫ u : Fin (a + 1) → Row n w, pathWeight k u *
        (ψ (u 0) * F (u (Fin.last a))) ∂Measure.pi (fun _ => μ) :=
      integral_congr_ae (ae_of_all _ hinner)
    _ = ∫ x, ψ x * F x ∂μ := integral_endpoint_last D hψ a hF
    _ = _ := by
      have h : Continuous (fun p : Row n w × Row n w => ψ p.1 * l p * ψ p.2) := by
        fun_prop
      rw [integral_prod _ (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [F, ← integral_const_mul, mul_assoc]
        rfl

theorem openStrip_probability {ψ : C(Row n w, ℝ)} (hψ : D.IsGroundState ψ) (a : ℕ) :
    IsProbabilityMeasure (D.openStrip a ψ) := by
  cases a with
  | zero =>
    constructor
    rw [CountSpectrum.openStrip, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    let f (q : Fin 1 → Row n w) := ψ (q 0) ^ 2
    have hf : Continuous f := by unfold f; fun_prop
    have he (q : Fin 1 → Row n w) : D.stripWeight (fun x y => ψ x * ψ y) q = f q := by
      simp [CountSpectrum.stripWeight, f, pow_two]
    simp only [he]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun _ => sq_nonneg _)]
    change ENNReal.ofReal (∫ q : Fin 1 → Row n w, ψ (q 0) ^ 2
      ∂Measure.pi (fun _ => productUnif (Fin w) n)) = 1
    rw [integral_oneRow (fun x : Row n w => ψ x ^ 2),
      (groundState_integrals D hψ (j := 1) le_rfl).1, ENNReal.ofReal_one]
  | succ a => exact ⟨openStrip_mass D hψ (by omega)⟩

/-- The density after integrating a gap, with an arbitrary kernel across the gap. -/
def bridgeLaw (a b : ℕ) (l : Row n w × Row n w → ℝ) (ψ : C(Row n w, ℝ)) :
    Measure ((Fin (a + 1) → Row n w) × (Fin (b + 1) → Row n w)) :=
  let μ := productUnif (Fin w) n
  ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)).withDensity
    (fun p => ENNReal.ofReal (bridgeWeight (fun p => D.kernel 1 p.1 p.2) l ψ p))

theorem bridge_rankOne (a b : ℕ) (ψ : C(Row n w, ℝ)) (hψ : D.IsGroundState ψ) :
    bridgeLaw D a b (fun p => ψ p.1 * ψ p.2) ψ =
      (D.openStrip a ψ).prod (D.openStrip b ψ) := by
  let k (p : Row n w × Row n w) := D.kernel 1 p.1 p.2
  let P (p : Row n w × Row n w) := ψ p.1 * ψ p.2
  have hP : Continuous P := by unfold P; fun_prop
  have hk : Continuous k := continuous_kernel D le_rfl
  change _ = ((Measure.pi fun _ : Fin (a + 1) => productUnif (Fin w) n).withDensity
    (fun q => ENNReal.ofReal (closedPath k P q))).prod
      ((Measure.pi fun _ : Fin (b + 1) => productUnif (Fin w) n).withDensity
        (fun q => ENNReal.ofReal (closedPath k P q)))
  rw [MeasureTheory.prod_withDensity
    (continuous_closedPath (a := a) hk hP).measurable.ennreal_ofReal
    (continuous_closedPath (a := b) hk hP).measurable.ennreal_ofReal]
  unfold bridgeLaw
  dsimp only
  apply congrArg (Measure.withDensity ((Measure.pi fun _ : Fin (a + 1) =>
    productUnif (Fin w) n).prod (Measure.pi fun _ : Fin (b + 1) => productUnif (Fin w) n)))
  funext p
  change ENNReal.ofReal (bridgeWeight k P ψ p) =
    ENNReal.ofReal (closedPath k P p.1) * ENNReal.ofReal (closedPath k P p.2)
  rw [← ENNReal.ofReal_mul (closedPath_nonneg (kernel_nonneg D 0)
    (fun p => mul_nonneg (hψ.1 p.1).le (hψ.1 p.2).le) p.1)]
  congr 1
  unfold bridgeWeight pathWeight closedPath P
  ring

private theorem bridge_diff_integral {ψ : C(Row n w, ℝ)} (hψ : D.IsGroundState ψ)
    (a b j : ℕ) (hj : 1 ≤ j)
    (hsq : (∫ p, (D.kernel j p.1 p.2 - ψ p.1 * ψ p.2) ^ 2
      ∂(productUnif (Fin w) n).prod (productUnif (Fin w) n)) = D.excited (2 * (j : ℝ))) :
    let μ := productUnif (Fin w) n
    let k (p : Row n w × Row n w) := D.kernel 1 p.1 p.2
    let l (p : Row n w × Row n w) := D.kernel j p.1 p.2
    let P (p : Row n w × Row n w) := ψ p.1 * ψ p.2
    (∫ p, |bridgeWeight (a := a) (b := b) k l ψ p - bridgeWeight k P ψ p|
      ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ≤
      Real.sqrt (D.excited (2 * (j : ℝ))) := by
  dsimp only
  let μ := productUnif (Fin w) n
  let k (p : Row n w × Row n w) := D.kernel 1 p.1 p.2
  let l (p : Row n w × Row n w) := D.kernel j p.1 p.2
  let P (p : Row n w × Row n w) := ψ p.1 * ψ p.2
  have hk₀ : ∀ p, 0 ≤ k p := kernel_nonneg D 0
  have hP : Continuous P := by unfold P; fun_prop
  have hl : Continuous l := continuous_kernel D hj
  let E (p : Row n w × Row n w) := |l p - P p|
  have hE : Continuous E := (hl.sub hP).abs
  have hdiff (p : (Fin (a + 1) → Row n w) × (Fin (b + 1) → Row n w)) :
      |bridgeWeight k l ψ p - bridgeWeight k P ψ p| = bridgeWeight k E ψ p := by
    have h₁ : 0 ≤ pathWeight k p.1 := Finset.prod_nonneg fun _ _ => hk₀ _
    have h₂ : 0 ≤ pathWeight k p.2 := Finset.prod_nonneg fun _ _ => hk₀ _
    unfold bridgeWeight E
    rw [← mul_sub, ← sub_mul, ← mul_sub]
    simp only [abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg (hψ.1 _).le]
  change (∫ p, |bridgeWeight (a := a) (b := b) k l ψ p - bridgeWeight k P ψ p|
    ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ≤ _
  simp only [hdiff]
  have hbridge := integral_bridgeWeight D hψ a b hE
  change (∫ p, bridgeWeight k E ψ p ∂(Measure.pi fun _ : Fin (a + 1) => μ).prod
    (Measure.pi fun _ : Fin (b + 1) => μ)) = ∫ p, ψ p.1 * E p * ψ p.2 ∂μ.prod μ at hbridge
  rw [hbridge]
  have hPnorm : (∫ p, P p ^ 2 ∂μ.prod μ) = 1 := by
    rw [integral_prod (fun p => P p ^ 2)
      ((hP.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [P, mul_pow, integral_const_mul]
    have hnorm : (∫ x : Row n w, ψ x ^ 2 ∂μ) = 1 :=
      (groundState_integrals D hψ (j := 1) le_rfl).1
    rw [hnorm]
    simp only [mul_one, hnorm]
  have hCs := integral_kernel_abs_mul_le (ν := μ) hP (hl.sub hP)
    (fun p => mul_nonneg (hψ.1 p.1).le (hψ.1 p.2).le)
  change (∫ p, P p * |l (p.2, p.1) - P (p.2, p.1)| ∂μ.prod μ) ≤
    Real.sqrt ((∫ p, (l p - P p) ^ 2 ∂μ.prod μ) * (∫ p, P p ^ 2 ∂μ.prod μ)) at hCs
  rw [hPnorm, hsq, mul_one] at hCs
  refine le_trans ?_ hCs
  apply le_of_eq
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [E, P, l, kernel_swap D m p.2 p.1, mul_comm (ψ p.2) (ψ p.1)]
    ring

theorem bridge_tv {ψ : C(Row n w, ℝ)} (hψ : D.IsGroundState ψ)
    (a b j : ℕ) (hj : 1 ≤ j)
    (hsq : (∫ p, (D.kernel j p.1 p.2 - ψ p.1 * ψ p.2) ^ 2
      ∂(productUnif (Fin w) n).prod (productUnif (Fin w) n)) = D.excited (2 * (j : ℝ)))
    (hprob : IsProbabilityMeasure (bridgeLaw D a b (fun p => D.kernel j p.1 p.2) ψ)) :
    Bg.tv (bridgeLaw D a b (fun p => D.kernel j p.1 p.2) ψ)
      ((D.openStrip a ψ).prod (D.openStrip b ψ)) ≤
      ENNReal.ofReal (Real.sqrt (D.excited (2 * (j : ℝ)))) := by
  let μ := productUnif (Fin w) n
  let U := (Fin (a + 1) → Row n w) × (Fin (b + 1) → Row n w)
  let ν : Measure U := (Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)
  let k (p : Row n w × Row n w) := D.kernel 1 p.1 p.2
  let l (p : Row n w × Row n w) := D.kernel j p.1 p.2
  let P (p : Row n w × Row n w) := ψ p.1 * ψ p.2
  let f (p : U) := bridgeWeight k l ψ p
  let g (p : U) := bridgeWeight k P ψ p
  have hf : Continuous f :=
    continuous_bridgeWeight (continuous_kernel D le_rfl) (continuous_kernel D hj) ψ.continuous
  have hg : Continuous g := continuous_bridgeWeight (continuous_kernel D le_rfl)
    ((ψ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)) ψ.continuous
  have hf₀ : ∀ p, 0 ≤ f p := bridgeWeight_nonneg (kernel_nonneg D 0)
    (kernel_power_nonneg D hj) (fun x => (hψ.1 x).le)
  have hg₀ : ∀ p, 0 ≤ g p := bridgeWeight_nonneg (kernel_nonneg D 0)
    (fun p => mul_nonneg (hψ.1 p.1).le (hψ.1 p.2).le) (fun x => (hψ.1 x).le)
  have hmassf : (∫⁻ p, ENNReal.ofReal (f p) ∂ν) = 1 := by
    have h := hprob.measure_univ
    change (ν.withDensity (fun p => ENNReal.ofReal (f p))) Set.univ = 1 at h
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have := openStrip_probability D hψ a
  have := openStrip_probability D hψ b
  have hmassg : (∫⁻ p, ENNReal.ofReal (g p) ∂ν) = 1 := by
    have h := bridge_rankOne D a b ψ hψ
    change ν.withDensity (fun p => ENNReal.ofReal (g p)) = _ at h
    rw [← Measure.restrict_univ (μ := ν), ← withDensity_apply _ MeasurableSet.univ,
      h, measure_univ]
  have htv := (Bg.TotalVariationDensity.proof U ν _ _ hf.measurable.ennreal_ofReal
    hg.measurable.ennreal_ofReal 1 hmassf one_ne_zero ENNReal.one_ne_top hmassg).1 rfl
  rw [← bridge_rankOne D a b ψ hψ]
  change Bg.tv (ν.withDensity (fun p => ENNReal.ofReal (f p)))
    (ν.withDensity (fun p => ENNReal.ofReal (g p))) ≤ _
  rw [htv, Bg.DensityL1Real.proof U ν f g
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hf₀ hg₀]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (bridge_diff_integral D hψ a b j hj hsq))
  calc
    _ ≤ ENNReal.ofReal (∫ p, |f p - g p| ∂ν) / 1 :=
      ENNReal.div_le_div_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) _
    _ = _ := div_one _

/-- Retain two bands with d omitted rows between them. -/
def bandRows {X : Type*} [MeasurableSpace X] (a b d : ℕ)
    (q : Fin (a + d + 1 + b + 1) → X) :
    (Fin (a + 1) → X) × (Fin (b + 1) → X) :=
  Prod.map (prefixRows (a := a) (by omega)) id (splitPath (a + d + 1) (b + 1) q)

theorem measurable_bandRows {X : Type*} [MeasurableSpace X] (a b d : ℕ) :
    Measurable (bandRows (X := X) a b d) :=
  ((measurable_prefixRows _).prodMap measurable_id).comp (splitPath _ _).measurable

theorem bandRows_apply {X : Type*} [MeasurableSpace X] (a b d : ℕ)
    (q : Fin (a + d + 1 + b + 1) → X) :
    bandRows a b d q =
      (fun i => q ⟨i.val, by omega⟩, fun i => q ⟨a + d + 1 + i.val, by omega⟩) := by
  simp only [bandRows, splitPath_apply, Prod.map, id_eq]
  rfl

theorem map_openStrip_bands {ψ : C(Row n w, ℝ)} (hψ : D.IsGroundState ψ) (a b d : ℕ) :
    (D.openStrip (a + d + 1 + b) ψ).map (bandRows a b d) =
      bridgeLaw D a b (fun p => D.kernel (d + 1) p.1 p.2) ψ := by
  let μ := productUnif (Fin w) n
  let k (j : ℕ) (p : Row n w × Row n w) := D.kernel (j + 1) p.1 p.2
  let P (p : Row n w × Row n w) := ψ p.1 * ψ p.2
  change Measure.map (Prod.map (prefixRows (a := a) (t := a + d + 1) (by omega)) id ∘
    splitPath (a + d + 1) (b + 1))
    ((Measure.pi fun _ : Fin (a + d + 1 + b + 1) => μ).withDensity
      (fun q => ENNReal.ofReal (closedPath (k 0) P q))) = _
  rw [← Measure.map_map ((measurable_prefixRows _).prodMap measurable_id)
    (splitPath _ _).measurable]
  have hsplit := map_closedPath_split (a := a + d) (b := b) μ (continuous_kernel D le_rfl)
    ψ.continuous
  change Measure.map (splitPath (a + d + 1) (b + 1))
    ((Measure.pi fun _ : Fin (a + d + 1 + b + 1) => μ).withDensity
      (fun q => ENNReal.ofReal (closedPath (k 0) P q))) =
    ((Measure.pi fun _ : Fin (a + d + 1) => μ).prod
      (Measure.pi fun _ : Fin (b + 1) => μ)).withDensity
        (fun p => ENNReal.ofReal (bridgeWeight (k 0) (k 0) ψ p)) at hsplit
  rw [hsplit]
  have h := map_bridge_prefix (μ := μ) k (fun j => continuous_kernel D (by omega))
    (kernel_nonneg D) (kernel_succ_left D) ψ.continuous (fun x => (hψ.1 x).le) a b d 0
  rw [Nat.zero_add] at h
  exact h

end

end SigmaModel.CountBands


