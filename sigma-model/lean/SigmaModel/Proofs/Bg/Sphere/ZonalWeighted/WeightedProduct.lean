module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.WeightedJets
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.WeightedIntegral
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationPath
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.KernelMass

/-!
# Rotation derivatives of the zonal product kernel (L3280–L3282)
-/

public section

open MeasureTheory Set Metric ContinuousLinearMap
open scoped Topology

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev KernelLetter (ι : Type*) (n : ℕ) := ι × (Amb n →L[ℝ] Amb n)

def siteLetters (x : ι) : List (KernelLetter ι n) → List (Amb n →L[ℝ] Amb n)
  | [] => []
  | (y, A) :: w => if y = x then A :: siteLetters x w else siteLetters x w

omit [Fintype ι] in
theorem siteLetters_mem {x : ι} {w : List (KernelLetter ι n)} {A : Amb n →L[ℝ] Amb n}
    (h : A ∈ siteLetters x w) : (x, A) ∈ w := by
  induction w with
  | nil => simp [siteLetters] at h
  | cons a w ih =>
    rcases a with ⟨y, B⟩
    by_cases hy : y = x
    · subst y
      rcases List.mem_cons.mp (by simpa [siteLetters] using h) with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih (by simpa only [siteLetters, ite_eq_right hy] using h))

theorem siteLetters_length_sum (w : List (KernelLetter ι n)) :
    (∑ x : ι, (siteLetters x w).length) = w.length := by
  induction w with
  | nil => simp [siteLetters]
  | cons a w ih =>
    rcases a with ⟨y, A⟩
    have he (x : ι) :
        (siteLetters x ((y, A) :: w)).length =
          (siteLetters x w).length + if y = x then 1 else 0 := by
      by_cases h : y = x <;> simp [siteLetters, h]
    simp_rw [he, Finset.sum_add_distrib, ih]
    simp

@[expose] def productKernel (ε N : ℝ) (w : List (KernelLetter ι n))
    (p : (ι → Amb n) × (ι → Amb n)) : ℝ :=
  ∏ i, siteKernel ε N (siteLetters i w) (p.1 i, p.2 i)

theorem smooth_productKernel (ε N : ℝ) (w : List (KernelLetter ι n)) :
    ContDiff ℝ (⊤ : ENat) (productKernel ε N w) := by
  refine contDiff_prod fun i _ => (smooth_siteKernel ε N (siteLetters i w)).comp ?_
  let P : (ι → Amb n) →L[ℝ] Amb n := proj i
  exact (P.contDiff.comp contDiff_fst).prodMk (P.contDiff.comp contDiff_snd)

private theorem productKernel_cons {ε : ℝ} (hε : 0 < ε) (N : ℝ)
    (w : List (KernelLetter ι n)) (a : KernelLetter ι n) (u v : ι → Amb n) :
    fderiv ℝ (fun p => productKernel ε N w (p, v)) u (siteGenerator a.1 a.2 u) =
      productKernel ε N (a :: w) (u, v) := by
  let f (i : ι) (x : Amb n) := siteKernel ε N (siteLetters i w) (x, v i)
  let F (i : ι) := f i ∘ (proj i : (ι → Amb n) →L[ℝ] Amb n)
  have hf (i : ι) : DifferentiableAt ℝ (f i) (u i) :=
    (((smooth_siteKernel ε N (siteLetters i w)).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt
  have hF (i : ι) : DifferentiableAt ℝ (F i) u :=
    (hf i).comp u (proj i : (ι → Amb n) →L[ℝ] Amb n).differentiableAt
  change fderiv ℝ (fun p => ∏ i, F i p) u (siteGenerator a.1 a.2 u) = _
  rw [fderiv_finsetProd (fun i _ => hF i)]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a.1]
  · have ha (i : ι) : (fderiv ℝ (F i) u) (siteGenerator a.1 a.2 u) =
        fderiv ℝ (f i) (u i) ((Pi.single a.1 (a.2 (u a.1)) : ι → Amb n) i) := by
      let P : (ι → Amb n) →L[ℝ] Amb n := proj i
      have h : HasFDerivAt (F i) ((fderiv ℝ (f i) (u i)).comp P) u :=
        (hf i).hasFDerivAt.comp u P.hasFDerivAt
      rw [h.fderiv]
      rfl
    rw [ha, Pi.single_eq_same, siteKernel_cons hε]
    rw [show productKernel ε N (a :: w) (u, v) =
      ∏ i, siteKernel ε N (siteLetters i (a :: w)) (u i, v i) from rfl,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a.1)]
    simp only [siteLetters, ite_true]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      simp [F, f, Ne.symm (Finset.mem_erase.mp hi).1]
  · intro i _ hi
    let P : (ι → Amb n) →L[ℝ] Amb n := proj i
    have h : HasFDerivAt (F i) ((fderiv ℝ (f i) (u i)).comp P) u :=
      (hf i).hasFDerivAt.comp u P.hasFDerivAt
    change _ * (fderiv ℝ (F i) u) (siteGenerator a.1 a.2 u) = 0
    rw [h.fderiv]
    simp [P, siteGenerator, Pi.single_eq_of_ne hi]
  · simp

theorem productKernel_eq_zero {ε N : ℝ} (w : List (KernelLetter ι n))
    (u v : ι → Amb n) (x : ι) (hx : siteKernel ε N (siteLetters x w) (u x, v x) = 0) :
    productKernel ε N w (u, v) = 0 := by
  unfold productKernel
  exact Finset.prod_eq_zero (Finset.mem_univ x) hx

private theorem graphPath_tangent (e : Sph n) {y : Amb n} (hy : ‖y‖ ≤ 1)
    (ho : height e y = 0) : HasDerivAt (graphPath e y) y 0 := by
  have hd := hasDerivAt_graphPath e hy ho (by norm_num : |(0 : ℝ)| < 1)
  have hp : spinGenerator (e : Amb n) y e = y := by
    have hh : inner ℝ y (e : Amb n) = 0 := by rw [real_inner_comm]; exact ho
    simp [spinGenerator, hh]
  convert hd using 1
  simp [graphSpeed, hp, smul_smul]

private theorem skew_tangent (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (e : Sph n) :
    height e (A e) = 0 := by
  have h₁ := hA (e : Amb n) (e : Amb n)
  have h₂ : inner ℝ (A e) (e : Amb n) = inner ℝ (e : Amb n) (A e) := by
    rw [real_inner_comm]
  change inner ℝ (e : Amb n) (A e) = 0
  linarith

private theorem agree_fderiv_site {G H : (ι → Amb n) → E} {q : Config ι n}
    (hG : DifferentiableAt ℝ G (ambientConfig q))
    (hH : DifferentiableAt ℝ H (ambientConfig q))
    (hGH : ∀ v : Config ι n, G (ambientConfig v) = H (ambientConfig v))
    (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (hAn : ‖A‖ ≤ 1) :
    fderiv ℝ G (ambientConfig q) (siteGenerator x A (ambientConfig q)) =
      fderiv ℝ H (ambientConfig q) (siteGenerator x A (ambientConfig q)) := by
  let y := A (q x : Amb n)
  have hy : ‖y‖ ≤ 1 := (A.le_opNorm _).trans (by simpa using hAn)
  have horth : height (q x) y = 0 := skew_tangent A hA (q x)
  let c := fun t => Function.update (ambientConfig q) x (graphPath (q x) y t)
  have hc0 : c 0 = ambientConfig q := by
    simp [c, ambientConfig]
  have hc : HasDerivAt c (siteGenerator x A (ambientConfig q)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = x
    · subst i
      simpa [c, siteGenerator, ambientConfig] using graphPath_tangent (q x) hy horth
    · simpa [c, siteGenerator, Function.update_of_ne hi, Pi.single_eq_of_ne hi] using
        hasDerivAt_const (0 : ℝ) (ambientConfig q i)
  have heq : G ∘ c =ᶠ[𝓝 0] H ∘ c := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
    have ht' : |t| ≤ 1 := by simpa [Metric.mem_ball, Real.dist_eq] using (show dist t 0 ≤ 1 from
      (Metric.mem_ball.mp ht).le)
    let v := Function.update q x ⟨graphPath (q x) y t, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact graphPath_norm _ hy horth ht'⟩
    have hv : c t = ambientConfig v := by
      funext i
      by_cases hi : i = x <;> simp [c, v, ambientConfig, hi]
    exact (congrArg G hv).trans ((hGH v).trans (congrArg H hv).symm)
  have hGc := (hc0.symm ▸ hG).hasFDerivAt.comp_hasDerivAt 0 hc
  have hHc := (hc0.symm ▸ hH).hasFDerivAt.comp_hasDerivAt 0 hc
  simpa only [hc0] using (hGc.congr_of_eventuallyEq heq.symm).unique hHc

private theorem smooth_rotWord_kernel (w : List (KernelLetter ι n)) {G : (ι → Amb n) → E}
    (hG : ContDiff ℝ (⊤ : ENat) G) : ContDiff ℝ (⊤ : ENat) (rotWord w G) := by
  induction w with
  | nil => exact hG
  | cons a w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator a.1 a.2).contDiff

theorem productKernel_representation [CompleteSpace E] [IsFiniteMeasure (productUnif ι n)]
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (o : Sph n)
    (F : Config ι n → E) (hF : StronglyMeasurable F) (M : ℝ) (hM : ∀ v, ‖F v‖ ≤ M)
    (G : (ι → Amb n) → E) (hG : ContDiff ℝ (⊤ : ENat) G)
    (hG0 : ∀ q, G (ambientConfig q) = zonalAverage ε F q)
    (w : List (KernelLetter ι n)) (hw : ∀ a ∈ w, SpinSkew a.2 ∧ ‖a.2‖ ≤ 1)
    (q : Config ι n) :
    rotWord w G (ambientConfig q) = ∫ v, productKernel ε (normalizer ε o) w
      (ambientConfig q, ambientConfig v) • F v ∂productUnif ι n := by
  let N := normalizer ε o
  have hc : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  induction w generalizing q with
  | nil =>
    rw [rotWord, hG0]
    apply integral_congr_ae
    exact .of_forall fun v => congrArg (fun z : ℝ => z • F v)
      (Finset.prod_congr rfl fun x _ => by
        change zonalDensity ε (q x) (v x) =
          siteKernel ε N [] ((q x : Amb n), (v x : Amb n))
        rw [siteKernel_nil hε hε' (q x) (v x)]
        change zonalProfile ε (q x) (v x) / normalizer ε (q x) = _
        rw [normalizer_eq ε (q x) o])
  | cons a w ih =>
    have htail := fun q => ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) q
    have ha := hw a (by simp)
    let p := ambientConfig q
    obtain ⟨hd, hdi⟩ := hasFDerivAt_kernelIntegral (μ := productUnif ι n)
      ((smooth_productKernel ε N w).of_le (by simp)) hc hF M hM p
    change fderiv ℝ (rotWord w G) p (siteGenerator a.1 a.2 p) = _
    rw [agree_fderiv_site ((smooth_rotWord_kernel w hG).differentiable (by simp)).differentiableAt
      hd.differentiableAt htail a.1 a.2 ha.1 ha.2, hd.fderiv]
    rw [integral_apply hdi]
    apply integral_congr_ae
    exact .of_forall fun v => congrArg (fun z : ℝ => z • F v)
      (productKernel_cons hε N w a p (ambientConfig v))

theorem continuous_rotWord_trace (w : List (KernelLetter ι n)) {G : (ι → Amb n) → E}
    (hG : ContDiff ℝ (⊤ : ENat) G) : Continuous (rotWord w G ∘ ambientConfig) :=
  (smooth_rotWord_kernel w hG).continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

end

end SigmaModel.Bg.ZonalWeighted
