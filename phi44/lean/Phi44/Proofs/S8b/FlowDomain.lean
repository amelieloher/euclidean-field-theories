module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Convex.Laplacian
import Phi44.Proofs.S7.Entry.Law
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The domain of the torus flow. The initial density uses the convolution in
paper lines 901–902. The subsequent densities use the Gaussian observation
of lines 278–285. The wave prediction at lines 2484–2488 is integrable
because the spins have first moments and each posterior averages the
previous level's integrable prediction.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix MatrixOrder

namespace Phi44.Proofs

private theorem flow_quartic_bound {g : ℝ} (hg : 0 < g) (mass s : ℝ) :
    -mass / 2 * s ^ 2 - g / 4 * s ^ 4 ≤ (1 - mass / 2) ^ 2 / g - s ^ 2 := by
  have h := mul_nonneg (show 0 ≤ g / 4 by positivity)
    (sq_nonneg (s ^ 2 - 2 * (1 - mass / 2) / g))
  field_simp [hg.ne'] at h ⊢
  nlinarith only [h]

private theorem flow_smoothed_nonneg (N : ℕ) [NeZero N] (u : TorusField N) :
    0 ≤ u ⬝ᵥ ((-laplacian N * (smoothing N)⁻¹) *ᵥ u) := by
  have hB := (referenceMatricesPosDef N).1
  have hLap : (laplacian N).IsHermitian := by
    have he : laplacian N = (64 : ℝ) • (smoothing N - 1) := by
      rw [smoothing, add_sub_cancel_left, smul_smul]
      norm_num
    rw [he]
    exact (hB.isHermitian.sub Matrix.isHermitian_one).smul (by simp)
  have hA : (-laplacian N).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hLap.neg fun f => ?_
    rw [star_trivial, convex_laplacian_energy]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let := hB.isUnit.invertible
  have hc : Commute (-laplacian N) (smoothing N) := by
    rw [smoothing]
    apply (Commute.one_right _).add_right
    show -laplacian N * ((64 : ℝ)⁻¹ • laplacian N) = ((64 : ℝ)⁻¹ • laplacian N) * -laplacian N
    rw [Matrix.mul_smul, Matrix.smul_mul, neg_mul, mul_neg]
  have hi := hc.invOf_right
  rw [Matrix.invOf_eq_nonsing_inv] at hi
  exact (Commute.mul_nonneg hA.nonneg hB.inv.posSemidef.nonneg hi).posSemidef.dotProduct_mulVec_nonneg u

private theorem flow_sitePotential_measurable (mass g : ℝ) :
    Measurable (singleSitePotential mass g) := by
  have h : Measurable (fun p : ℝ × ℝ =>
      Real.exp (-32 * (p.1 - p.2) ^ 2 - mass / 2 * p.1 ^ 2 - g / 4 * p.1 ^ 4)) := by
    fun_prop
  exact h.stronglyMeasurable.integral_prod_left'.measurable.log.neg

private theorem flow_sitePotential_integrable {L : ℕ} [NeZero L]
    (hsite : FirstObservationPosterior.site.Stmt) (mass g : ℝ) (hg : 0 < g) :
    Integrable (fun u => Real.exp (-singleSitePotential mass g u)) := by
  let c := (1 - mass / 2) ^ 2 / g
  let f (s : ℝ) := Real.exp (c - s ^ 2)
  let k (v : ℝ) := Real.exp (-32 * v ^ 2)
  have hf : Integrable f := by
    simpa only [f, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  have hk : Integrable k := integrable_exp_neg_mul_sq (by norm_num)
  let q (p : ℝ × ℝ) :=
    Real.exp (-32 * (p.1 - p.2) ^ 2 - mass / 2 * p.1 ^ 2 - g / 4 * p.1 ^ 4)
  have hq : Measurable q := by unfold q; fun_prop
  have hmajor : Integrable (fun p : ℝ × ℝ => f p.1 * k (p.2 - p.1))
      ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff (by unfold f k; fun_prop)).mpr
    constructor
    · filter_upwards [] with s
      simpa only [Function.comp_apply, sub_eq_add_neg] using
        ((measurePreserving_add_right (volume : Measure ℝ) (-s)).integrable_comp_of_integrable hk).const_mul (f s)
    · have he (s : ℝ) : (∫ u, ‖f s * k (u - s)‖) = f s * ∫ v, k v := by
        simp_rw [Real.norm_of_nonneg (show 0 ≤ f s * k (_ - s) by unfold f k; positivity)]
        rw [integral_const_mul]
        congr 1
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self k (-s)
      simp_rw [he]
      exact hf.mul_const _
  have hqi : Integrable q ((volume : Measure ℝ).prod volume) := by
    refine hmajor.mono' hq.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [show ‖q p‖ = q p from Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold q f k
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [flow_quartic_bound hg mass p.1]
  have he (u : ℝ) : Real.exp (-singleSitePotential mass g u) = ∫ s, q (s, u) := by
    have hi := (hsite.1 L mass g hg (fun _ => u) (0 : TorusSite L)).1
    rw [singleSitePotential, neg_neg, Real.exp_log (integral_exp_pos hi)]
  simpa only [he] using hqi.integral_prod_right

private theorem flow_first_measurable (L : ℕ) [NeZero L] (mass g : ℝ) :
    Measurable (firstEnergy L mass g) := by
  have hs := flow_sitePotential_measurable mass g
  unfold firstEnergy dotProduct mulVec
  fun_prop

private theorem flow_first_density (L : ℕ) [NeZero L] (hsite : FirstObservationPosterior.site.Stmt)
    (mass g : ℝ) (hg : 0 < g) : HasGibbsDensity (firstEnergy L mass g) := by
  apply (hasGibbsDensity_iff_integrable _).mpr
  have hprod : Integrable (fun u : TorusField L => ∏ i, Real.exp (-singleSitePotential mass g (u i))) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ u => Real.exp (-singleSitePotential mass g u))
      (fun _ => flow_sitePotential_integrable (L := L) hsite mass g hg)
  refine hprod.mono' (flow_first_measurable L mass g).neg.exp.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum, Real.exp_le_exp,
    Finset.sum_neg_distrib, firstEnergy]
  linarith only [flow_smoothed_nonneg L u]

private theorem flow_spin_exponent (L : ℕ) [NeZero L] (mass g : ℝ) (u s : TorusField L) :
    -spinPotential L mass g u s =
      (∑ x, 32 * u x ^ 2) +
        ∑ x, (-32 * (s x - u x) ^ 2 - mass / 2 * s x ^ 2 - g / 4 * s x ^ 4) := by
  unfold spinPotential
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem flow_spin_density (L : ℕ) [NeZero L] (h : FirstObservationPosterior.Stmt)
    (mass g : ℝ) (hg : 0 < g) (u : TorusField L) : HasGibbsDensity (spinPotential L mass g u) := by
  apply (hasGibbsDensity_iff_integrable _).mpr
  simp_rw [flow_spin_exponent, Real.exp_add]
  exact ((h L mass g hg).2.1 u).const_mul _

private theorem flow_transport_density {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') (H : TorusField N → ℝ)
    (h : HasGibbsDensity H) (hm : Measurable H) :
    HasGibbsDensity (transportEnergy e H) ∧ Measurable (transportEnergy e H) := by
  subst e
  exact ⟨h, hm⟩

private theorem flow_rg_measurable (b N : ℕ) [NeZero b] [NeZero N]
    (H : TorusField (b * N) → ℝ) (hH : Measurable H) :
    Measurable (rgStep b N H) := by
  have hm : Measurable (fun p : TorusField (b * N) × TorusField N =>
      Real.exp (-H p.1 - 1 / 2 * ∑ i, ((blockAvg b N *ᵥ p.1) i - p.2 i) ^ 2)) := by
    unfold mulVec dotProduct
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg

private theorem flow_observation (h : ObservationPosterior.Stmt)
    (b N : ℕ) [NeZero b] [NeZero N] (H : TorusField (b * N) → ℝ)
    (hH : HasGibbsDensity H) (hm : Measurable H) :
    let P := (gibbsLaw H).prod (stdGaussianField (TorusSite N))
    let obs := fun p : TorusField (b * N) × TorusField N => blockAvg b N *ᵥ p.1 + p.2
    (∀ y, HasGibbsDensity (conditionalPotential b H y)) ∧
    HasGibbsDensity (rgStep b N H) ∧
    (∀ F : TorusField (b * N) → ℝ, Measurable F → Integrable F (gibbsLaw H) →
      (∀ y, Integrable F (conditionalLaw b H y)) ∧
        P[F ∘ Prod.fst | MeasurableSpace.comap obs inferInstance] =ᵐ[P]
          fun p => ∫ x, F x ∂conditionalLaw b H (obs p)) ∧
    P.map obs = gibbsLaw (rgStep b N H) := by
  let μ := gibbsLaw H
  let ν := stdGaussianField (TorusSite N)
  let P := μ.prod ν
  let : IsProbabilityMeasure μ := hH.isProbabilityMeasure
  have hInd : IndepFun Prod.fst Prod.snd P :=
    indepFun_prod (μ := μ) (ν := ν) measurable_id measurable_id
  have hf : MeasurePreserving Prod.fst P μ := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd P ν := measurePreserving_snd
  obtain ⟨_, hp, hr, hF, hl⟩ := h (TorusSite (b * N)) (TorusSite N)
    (TorusField (b * N) × TorusField N) P H (blockAvg b N) Prod.fst Prod.snd
    hm measurable_fst measurable_snd hInd hf.map_eq hs.map_eq
  exact ⟨hp, hr, fun F hFm hFi => hF F hFm (hf.integrable_comp_of_integrable hFi), hl⟩

private theorem flow_level_regular (hs : FirstObservationPosterior.site.Stmt)
    (ho : ObservationPosterior.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (m : ℕ) (hm : m ≤ M) :
    HasGibbsDensity (flowEnergy b Q M mass g m) ∧ Measurable (flowEnergy b Q M mass g m) := by
  induction m with
  | zero =>
    exact ⟨flow_first_density _ hs mass g hg, flow_first_measurable _ mass g⟩
  | succ m ih =>
    obtain ⟨hd, hmeas⟩ := ih (Nat.le_of_succ_le hm)
    rw [flowEnergy_succ _ _ _ _ _ _ hm]
    have ht := flow_transport_density (levelSide_succ Q b M m hm) _ hd hmeas
    rw [← stepEnergy_eq _ _ _ _ _ _ hm] at ht
    have hr := flow_observation ho b _ _ ht.1 ht.2
    exact ⟨hr.2.1, flow_rg_measurable b _ _ ht.2⟩

public theorem flowDomain_of (h1 : FirstObservationPosterior.site.Stmt)
    (h2 : FirstObservationPosterior.Stmt) (h3 : ObservationPosterior.Stmt) : FlowDomain.Stmt := by
  intro b Q M _ _ mass g hg
  refine ⟨(hasGibbsDensity_iff_integrable _).mpr (h2 _ mass g hg).1,
    flow_spin_density _ h2 mass g hg, fun m hm => (flow_level_regular h1 h3 b Q M mass g hg m hm).1,
    ?_⟩
  intro m hm
  obtain ⟨hd, hmeas⟩ := flow_level_regular h1 h3 b Q M mass g hg m (Nat.le_of_succ_le hm)
  have ht := flow_transport_density (levelSide_succ Q b M m hm) _ hd hmeas
  rw [← stepEnergy_eq _ _ _ _ _ _ hm] at ht
  exact (stepDomain_iff_hasGibbsDensity _ _).mpr (flow_observation h3 b _ _ ht.1 ht.2).1

private theorem flow_coordinate_integrable {X : Type*} [Fintype X] (V : (X → ℝ) → ℝ)
    (hV : HasGibbsDensity V) (hm : Measurable V) (mass g C : ℝ) (hg : 0 < g)
    (hbound : ∀ s, -V s ≤ C + ∑ x, (-mass / 2 * s x ^ 2 - g / 4 * s x ^ 4))
    (x : X) : Integrable (fun s => s x) (gibbsLaw V) := by
  classical
  apply (integrable_tilted_iff hV.1 _).mpr
  let c := Real.exp (C + (Fintype.card X : ℝ) * ((1 - mass / 2) ^ 2 / g))
  let f (z : ℝ) := Real.exp (-1 * z ^ 2)
  let w (i : X) (z : ℝ) := if i = x then |z| * f z else f z
  have hw (i : X) : Integrable (w i) := by
    by_cases hi : i = x
    · simpa only [w, hi, ite_true, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul,
        Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, f] using
        (integrable_mul_exp_neg_mul_sq (b := 1) zero_lt_one).norm
    · simpa only [w, hi, ite_false, f] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hprod : Integrable (fun s : X → ℝ => ∏ i, w i (s i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod hw
  refine (hprod.const_mul c).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  have he (i : X) : w i (s i) = (if i = x then |s i| else 1) * f (s i) := by
    by_cases hi : i = x <;> simp only [w, hi, ite_true, ite_false, one_mul]
  have hx : (∏ i : X, if i = x then |s i| else (1 : ℝ)) = |s x| := by
    rw [Finset.prod_eq_single x]
    · simp
    · intro i _ hi
      simp only [hi, ite_false]
    · simp
  simp_rw [he, Finset.prod_mul_distrib, hx, f, ← Real.exp_sum, smul_eq_mul, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  dsimp only [c]
  rw [mul_left_comm (Real.exp _), mul_comm (Real.exp _) (Real.exp (∑ _, _)), ← Real.exp_add,
    mul_comm (Real.exp (-V s))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset X))
    (fun i _ => flow_quartic_bound hg mass (s i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    neg_mul, one_mul, Finset.sum_neg_distrib] at hsum ⊢
  have hv := hbound s
  rw [Finset.sum_sub_distrib] at hv
  linarith only [hv, hsum]

private theorem flow_wave_integrable {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    (p : TorusSite L) (hx : ∀ x : TorusSite L, Integrable (fun s : TorusField L => s x) μ) :
    Integrable (wave p) μ := by
  unfold wave
  exact integrable_finsetSum _ (fun x _ => (Complex.ofRealCLM.integrable_comp (hx x)).const_mul _)

private theorem flow_spinLaw_eq (L : ℕ) [NeZero L] (mass g : ℝ) (u : TorusField L) :
    spinConditionalLaw L mass g u = firstPosterior L mass g u := by
  unfold spinConditionalLaw gibbsLaw firstPosterior Measure.tilted
  simp_rw [flow_spin_exponent, Real.exp_add, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

private theorem flow_tilted_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (V : X × Y → ℝ) (hV : Measurable V) :
    Measurable (fun y => μ.tilted fun x => V (x, y)) := by
  let Z (y : Y) := ∫ x, Real.exp (V (x, y)) ∂μ
  have hZ : Measurable Z := hV.exp.stronglyMeasurable.integral_prod_left'.measurable
  let w (p : X × Y) := ENNReal.ofReal (Real.exp (V p) / Z p.2)
  have hw : Measurable w := (hV.exp.div (hZ.comp measurable_snd)).ennreal_ofReal
  rw [Measure.measurable_measure]
  intro s hs
  have hi : Measurable (fun p : X × Y => (Prod.fst ⁻¹' s).indicator w p) :=
    hw.indicator (measurable_fst hs)
  convert hi.lintegral_prod_left' (μ := μ) using 1
  funext y
  rw [Measure.tilted, withDensity_apply _ hs, ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (x, y) ∈ Prod.fst ⁻¹' s from hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (x, y) ∉ Prod.fst ⁻¹' s from hx)]

private theorem flow_tilted_integral_measurable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure X) [SigmaFinite μ]
    (V : X × Y → ℝ) (hV : Measurable V) (F : X → E) (hF : Measurable F) :
    Measurable (fun y => ∫ x, F x ∂(μ.tilted fun x => V (x, y))) := by
  let Z (y : Y) := ∫ x, Real.exp (V (x, y)) ∂μ
  have hZ : Measurable Z := hV.exp.stronglyMeasurable.integral_prod_left'.measurable
  have hw : Measurable (fun p : X × Y => (Real.exp (V p) / Z p.2) • F p.1) :=
    (hV.exp.div (hZ.comp measurable_snd)).smul (hF.comp measurable_fst)
  simp_rw [integral_tilted]
  exact hw.stronglyMeasurable.integral_prod_left'.measurable

/-- Real integrals of indicators determine the mixture of the posterior laws. -/
private theorem flow_bind_eq_of_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : Y → Measure X) [∀ y, IsProbabilityMeasure (K y)] (hm : Measurable K)
    (hreal : ∀ s, MeasurableSet s → (∫ y, (K y).real s ∂ν) = μ.real s) :
    ν.bind K = μ := by
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable]
  have hi : Integrable (fun y => (K y).real s) ν := by
    refine (integrable_const (1 : ℝ)).mono'
      (((Measure.measurable_coe hs).comp hm).ennreal_toReal.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ (K y).real s from ENNReal.toReal_nonneg)]
    exact measureReal_le_one (μ := K y)
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  rw [hreal s hs] at he
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using he.symm

private theorem flow_first_marginal_real (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g)
    (hp : FirstObservationPosterior.Stmt) (s : Set (TorusField L)) (hs : MeasurableSet s) :
    (∫ y, (spinConditionalLaw L mass g y).real s ∂firstObservationLaw L mass g) =
      (torusGibbs L mass g).real s := by
  let E := TorusField L
  let F : E → ℝ := s.indicator 1
  have hF : Measurable F := measurable_const.indicator hs
  have hb : ∃ c : ℝ, ∀ p : E × E, |F p.1| ≤ c := by
    refine ⟨1, fun p => ?_⟩
    by_cases h : p.1 ∈ s
    · simp only [F, Set.indicator_of_mem h, Pi.one_apply, abs_one, le_refl]
    · simp only [F, Set.indicator_of_notMem h, abs_zero, zero_le_one]
  have hi := (hp L mass g hg).2.2 (F ∘ Prod.fst) (hF.comp measurable_fst) hb
  let μ := torusGibbs L mass g
  let ν := noiseLaw L
  have : IsProbabilityMeasure ν := by
    unfold ν noiseLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hleft : (∫ p : E × E, F p.1 ∂(μ.prod ν)) = μ.real s := by
    rw [← integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable, hfst.map_eq]
    exact integral_indicator_one hs
  change (∫ p : E × E, F p.1 ∂(μ.prod ν)) =
    ∫ y, (∫ x, F x ∂firstPosterior L mass g y) ∂firstObservationLaw L mass g at hi
  rw [hleft] at hi
  simpa only [F, ← flow_spinLaw_eq, integral_indicator_one hs] using hi.symm

private theorem flow_spinLaw_measurable (L : ℕ) [NeZero L] (mass g : ℝ) :
    Measurable (spinConditionalLaw L mass g) := by
  let V (z : TorusField L × TorusField L) := -spinPotential L mass g z.2 z.1
  have hV : Measurable V := by unfold V spinPotential; fun_prop
  exact flow_tilted_measurable volume V hV

private theorem flow_first_bind (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g)
    (hs : FirstObservationPosterior.site.Stmt) (hp : FirstObservationPosterior.Stmt) :
    (gibbsLaw (firstEnergy L mass g)).bind (spinConditionalLaw L mass g) = torusGibbs L mass g := by
  let E := TorusField L
  let K := spinConditionalLaw L mass g
  let ν := gibbsLaw (firstEnergy L mass g)
  let μ := torusGibbs L mass g
  have hK (u : E) : IsProbabilityMeasure (K u) :=
    (flow_spin_density L hp mass g hg u).isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (hp L mass g hg).1
  have hνp : IsProbabilityMeasure ν := (flow_first_density L hs mass g hg).isProbabilityMeasure
  have hν : firstObservationLaw L mass g = ν := (Entry.firstObservation_marginal hp hs L mass g hg).2
  have he (s : Set E) (hm : MeasurableSet s) : (∫ y, (K y).real s ∂ν) = μ.real s :=
    (congrArg (fun η : Measure E => ∫ y, (K y).real s ∂η) hν).symm.trans
      (flow_first_marginal_real L mass g hg hp s hm)
  exact @flow_bind_eq_of_real E E _ _ μ ν hμ hνp K hK
    (flow_spinLaw_measurable L mass g) he

private theorem flow_first_prediction (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g)
    (hs : FirstObservationPosterior.site.Stmt) (hp : FirstObservationPosterior.Stmt)
    (p : TorusSite L) :
    (∀ u, Integrable (wave p) (spinConditionalLaw L mass g u)) ∧
    Measurable (spinCondExp L mass g (wave p)) ∧
    Integrable (spinCondExp L mass g (wave p)) (gibbsLaw (firstEnergy L mass g)) := by
  have hpmeas : Measurable (wave p) := by unfold wave; fun_prop
  let V (z : TorusField L × TorusField L) := -spinPotential L mass g z.2 z.1
  have hV : Measurable V := by unfold V spinPotential; fun_prop
  have hcond (u : TorusField L) : Integrable (wave p) (spinConditionalLaw L mass g u) := by
    apply flow_wave_integrable p
    have hm : Measurable (spinPotential L mass g u) := by unfold spinPotential; fun_prop
    refine flow_coordinate_integrable _ (flow_spin_density L hp mass g hg u)
      hm mass g (∑ x, 32 * u x ^ 2) hg (fun s => ?_)
    rw [flow_spin_exponent]
    refine add_le_add_right (Finset.sum_le_sum fun x _ => ?_) _
    linarith only [sq_nonneg (s x - u x)]
  have hspin : Integrable (wave p) (torusGibbs L mass g) := by
    apply flow_wave_integrable p
    have hm : Measurable (gibbsEnergy L mass g) := by unfold gibbsEnergy torusGrad; fun_prop
    refine flow_coordinate_integrable _ ((hasGibbsDensity_iff_integrable _).mpr (hp L mass g hg).1)
      hm mass g 0 hg (fun s => ?_)
    rw [gibbsEnergy, ← Finset.sum_neg_distrib, zero_add]
    refine Finset.sum_le_sum fun x _ => ?_
    have hgrad : 0 ≤ ∑ j, torusGrad L s x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hgrad]
  have hK := flow_spinLaw_measurable L mass g
  have hG : Measurable (spinCondExp L mass g (wave p)) :=
    flow_tilted_integral_measurable volume V hV _ hpmeas
  refine ⟨hcond, hG, ⟨hG.aestronglyMeasurable, ?_⟩⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hfinite := hspin.2
  rw [hasFiniteIntegral_iff_enorm, ← flow_first_bind L mass g hg hs hp,
    Measure.lintegral_bind hK.aemeasurable hpmeas.enorm.aemeasurable] at hfinite
  refine (lintegral_mono fun u => ?_).trans_lt hfinite
  have he := ofReal_integral_eq_lintegral_ofReal (hcond u).norm
    (ae_of_all _ fun _ => norm_nonneg _)
  simp only [ofReal_norm] at he ⊢
  rw [← he, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

private theorem flow_transport_prediction {N N' : ℕ} [NeZero N] [NeZero N']
    (e : N = N') (H : TorusField N → ℝ) (F : TorusField N → ℂ)
    (hm : Measurable F) (hi : Integrable F (gibbsLaw H)) :
    Measurable (transportFun e F) ∧ Integrable (transportFun e F) (gibbsLaw (transportEnergy e H)) := by
  subst e
  exact ⟨hm, hi⟩

private theorem flow_step_prediction (ho : ObservationPosterior.Stmt)
    (b N : ℕ) [NeZero b] [NeZero N] (H : TorusField (b * N) → ℝ)
    (hH : HasGibbsDensity H) (hHm : Measurable H) (F : TorusField (b * N) → ℂ)
    (hFm : Measurable F) (hFi : Integrable F (gibbsLaw H)) :
    (∀ y, Integrable F (conditionalLaw b H y)) ∧ Measurable (condExpStep b H F) ∧
      Integrable (condExpStep b H F) (gibbsLaw (rgStep b N H)) := by
  let V (z : TorusField (b * N) × TorusField N) := -conditionalPotential b H z.2 z.1
  have hV : Measurable V := by
    unfold V conditionalPotential mulVec dotProduct
    fun_prop
  let P := (gibbsLaw H).prod (stdGaussianField (TorusSite N))
  let obs (z : TorusField (b * N) × TorusField N) := blockAvg b N *ᵥ z.1 + z.2
  have hob : Measurable obs := by unfold obs mulVec dotProduct; fun_prop
  obtain ⟨_, _, hcond, hmap⟩ := flow_observation ho b N H hH hHm
  obtain ⟨hslice, hae⟩ := hcond (fun x => ‖F x‖) hFm.norm hFi.norm
  let G (y : TorusField N) := ∫ x, ‖F x‖ ∂conditionalLaw b H y
  have hG : Measurable G := flow_tilted_integral_measurable volume V hV _ hFm.norm
  have hGi : Integrable G (gibbsLaw (rgStep b N H)) := by
    change P.map obs = _ at hmap
    rw [← hmap]
    apply (integrable_map_measure hG.aestronglyMeasurable hob.aemeasurable).mpr
    exact integrable_condExp.congr hae
  have hpred : Measurable (condExpStep b H F) :=
    flow_tilted_integral_measurable volume V hV _ hFm
  refine ⟨fun y => (integrable_norm_iff hFm.aestronglyMeasurable).mp (hslice y), hpred, ?_⟩
  exact hGi.mono' hpred.aestronglyMeasurable
    (ae_of_all _ fun _ => norm_integral_le_integral_norm F)

public theorem wavePredictionIntegrable_of (h1 : FlowDomain.Stmt)
    (h2 : FirstObservationPosterior.site.Stmt) (h3 : FirstObservationPosterior.Stmt)
    (h4 : ObservationPosterior.Stmt) : WavePredictionIntegrable.Stmt := by
  intro b Q M _ _ mass g hg p
  let L := levelSide Q b M 0
  obtain ⟨hspin, hbaseM, hbaseI⟩ := flow_first_prediction L mass g hg h2 h3 p
  have advance (m : ℕ) (hm : m + 1 ≤ M)
      (hM : Measurable (predict b Q M mass g (wave p) m))
      (hI : Integrable (predict b Q M mass g (wave p) m) (levelLaw b Q M mass g m)) := by
    have hm' := Nat.le_of_succ_le hm
    have hd := (h1 b Q M mass g hg).2.2.1 m hm'
    have hHm := (flow_level_regular h2 h4 b Q M mass g hg m hm').2
    have ht := flow_transport_density (levelSide_succ Q b M m hm) _ hd hHm
    have hF := flow_transport_prediction (levelSide_succ Q b M m hm) _ _ hM hI
    rw [← stepEnergy_eq _ _ _ _ _ _ hm] at ht hF
    exact flow_step_prediction h4 b _ _ ht.1 ht.2 _ hF.1 hF.2
  have hlev (m : ℕ) (hm : m ≤ M) :
      Measurable (predict b Q M mass g (wave p) m) ∧
        Integrable (predict b Q M mass g (wave p) m) (levelLaw b Q M mass g m) := by
    induction m with
    | zero => exact ⟨hbaseM, hbaseI⟩
    | succ m ih =>
      obtain ⟨hM, hI⟩ := ih (Nat.le_of_succ_le hm)
      simpa only [predict, dite_eq_left hm, levelLaw, flowEnergy_succ _ _ _ _ _ _ hm] using
        (advance m hm hM hI).2
  refine ⟨hspin, fun m hm => ?_⟩
  obtain ⟨hM, hI⟩ := hlev m (Nat.le_of_succ_le hm)
  exact (advance m hm hM hI).1

end Phi44.Proofs
