module

public import KPZ.Proofs.Sec06.FirstOrder.Value
public import KPZ.Proofs.Sec06.FirstOrder.Tests
import KPZ.Proofs.Foundations.Flow.Value.Centres
import Mathlib.Probability.Moments.Covariance

/-!
# Covariance at a fixed initial height

Subtracting the initial smoothed height gives the increment of
the proof of Lemma 6.9. Polarization of its second moment gives the symmetric
cross bracket and the terms containing one increment and one diagonal energy.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.FirstOrder

/-- Bounded time integrals of noise expectations, with explicit integrability. -/
public theorem time_average_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T B : ℝ} (hT : 0 ≤ T) {F : ℝ → Ω → ℝ}
    (hF : Measurable (Function.uncurry F))
    (hB : ∀ r ∈ Icc 0 T, |∫ ω, F r ω ∂P| ≤ B) :
    IntervalIntegrable (fun r => ∫ ω, F r ω ∂P) volume 0 T ∧
      |∫ r in (0 : ℝ)..T, ∫ ω, F r ω ∂P| ≤ T * B := by
  have hm := (hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hb : ∀ᵐ r ∂(volume.restrict (Ioc 0 T)), ‖∫ ω, F r ω ∂P‖ ≤ B := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => ?_)
    exact (Real.norm_eq_abs _).trans_le (hB r (Ioc_subset_Icc_self hr))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT,
    intervalIntegral.integral_of_le hT]
  exact ⟨Integrable.of_bound hm.aestronglyMeasurable B hb, by
    simpa only [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hT, mul_comm T] using norm_integral_le_of_norm_le_const hb⟩

private theorem abs_integral_mul_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f e : Ω → ℝ} (hf : Integrable f P) {K : ℝ}
    (he : AEStronglyMeasurable e P) (heb : ∀ᵐ ω ∂P, |e ω| ≤ K) :
    Integrable (fun ω => f ω * e ω) P ∧
      |∫ ω, f ω * e ω ∂P| ≤ K * ∫ ω, |f ω| ∂P := by
  have hi := hf.abs.const_mul K
  have hb : ∀ᵐ ω ∂P, ‖f ω * e ω‖ ≤ K * |f ω| := by
    filter_upwards [heb] with ω hω
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm K]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  have hp := hi.mono' (hf.aestronglyMeasurable.mul he) hb
  refine ⟨hp, ?_⟩
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ ω, ‖f ω * e ω‖ ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (fun ω => f ω * e ω)
    _ ≤ _ := integral_mono_ae hp.norm hi hb

private theorem mean_bound {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hV : Foundations.ValueDriftCentres.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    {S T : ℝ} (hT : 0 ≤ T) (hTS : T < S) (x : Plane) :
    |∫ ω, valueAlong η d v ξ S T h x ω ∂P| ≤ T * (v * rescale d η.autocorr 0 / 2) := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e (r : ℝ) (ω : Ω) :=
    pairing η d v l (maximiser (S - r) (flow η d v ξ 0 r h ω) x)
      (maximiser (S - r) (flow η d v ξ 0 r h ω) x)
  have hm := (value_power_drift (η := η) hV hd hv hdl hlt hξ hh (fun _ : Fin 1 => x) hT hTS
    L 1 Nat.one_pos).2.2
  dsimp only at hm
  simp only [L, ContinuousLinearMap.proj_apply, Fin.sum_univ_one, Nat.descFactorial,
    Nat.reduceSub, Nat.cast_zero, Nat.cast_one, pow_zero, zero_mul, one_mul, pow_one,
    Pi.single_eq_same, zero_sub] at hm
  let F (r : ℝ) (ω : Ω) := -e (max 0 r) ω / 2
  have hF : Measurable (Function.uncurry F) := by
    have H := (Foundations.measurable_energyAt (η := η) hd hv hdl hξ.toIsWhiteNoise S x x).comp
      (f := fun q : ℝ × Ω => ((q.1, h), q.2)) (by fun_prop)
    exact H.neg.div_const 2
  have hbound (r : ℝ) (hr : r ∈ Icc 0 T) :
      |∫ ω, F r ω ∂P| ≤ v * rescale d η.autocorr 0 / 2 := by
    have hb := flow_pairing_bound (η := η) hd hv hdl hlt hξ hh hr.1 (hr.2.trans_lt hTS) x x
    have hn : ∀ᵐ ω ∂P, ‖F r ω‖ ≤ v * rescale d η.autocorr 0 / 2 := by
      filter_upwards [hb] with ω hω
      simp only [F, max_eq_right hr.1, Real.norm_eq_abs, abs_div, abs_neg, e, abs_of_nonneg hω.1,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right hω.2 (by norm_num)
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (f := F r) hn)
  have he : (∫ ω, valueAlong η d v ξ S T h x ω ∂P) =
      ∫ r in (0 : ℝ)..T, ∫ ω, F r ω ∂P := by
    rw [hm]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hT] at hr
    simp only [F, e, max_eq_right hr.1]
  rw [he]
  exact (time_average_bound hT hF hbound).2

private theorem drift_pair_moment {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hV : Foundations.ValueDriftCentres.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    {S T : ℝ} (hT : 0 ≤ T) (hTS : T < S) (x y : Plane) :
    let Y (z : Plane) r ω := valueAlong η d v ξ S r h z ω
    let Q (z z' : Plane) r ω := pairing η d v l
      (maximiser (S - r) (flow η d v ξ 0 r h ω) z)
      (maximiser (S - r) (flow η d v ξ 0 r h ω) z')
    let D r ω := (Q x y r ω + Q y x r ω - Y y r ω * Q x x r ω - Y x r ω * Q y y r ω) / 2
    (∫ ω, Y x T ω * Y y T ω ∂P) = ∫ r in (0 : ℝ)..T, ∫ ω, D r ω ∂P := by
  dsimp only
  let Y (z : Plane) r ω := valueAlong η d v ξ S r h z ω
  let Q (z z' : Plane) r ω := pairing η d v l
    (maximiser (S - r) (flow η d v ξ 0 r h ω) z)
    (maximiser (S - r) (flow η d v ξ 0 r h ω) z')
  let L₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let X : Fin 2 → Plane := ![x, y]
  let R (a b : ℝ) (r : ℝ) (ω : Ω) :=
    a ^ 2 * Q x x r ω + a * b * Q x y r ω + b * a * Q y x r ω + b ^ 2 * Q y y r ω -
      (a * Q x x r ω + b * Q y y r ω) * (a * Y x r ω + b * Y y r ω)
  have read (a b : ℝ) :
      Integrable (fun ω => (a * Y x T ω + b * Y y T ω) ^ 2) P ∧
      Integrable (Function.uncurry (R a b)) ((volume.restrict (Icc 0 T)).prod P) ∧
      (∫ ω, (a * Y x T ω + b * Y y T ω) ^ 2 ∂P) =
        ∫ r in (0 : ℝ)..T, ∫ ω, R a b r ω ∂P := by
    have h := value_power_drift (η := η) hV hd hv hdl hlt hξ hh X hT hTS
      (a • L₀ + b • L₁) 2 (by decide)
    have hD (r : ℝ) (ω : Ω) :
        ((∑ i : Fin 2, ∑ j : Fin 2,
          (2 * ((a • L₀ + b • L₁) (Pi.single i 1) * (a • L₀ + b • L₁) (Pi.single j 1))) *
            Q (X i) (X j) r ω) -
          ∑ i : Fin 2, (2 * (a * Y x r ω + b * Y y r ω) *
            (a • L₀ + b • L₁) (Pi.single i 1)) * Q (X i) (X i) r ω) / 2 = R a b r ω := by
      simp [Fin.sum_univ_two, L₀, L₁, X, R]
      ring
    dsimp only at h
    norm_num only [show Nat.descFactorial 2 2 = 2 by decide, Nat.cast_ofNat, Nat.reduceSub,
      pow_zero, pow_one, mul_one] at h
    have hY (r : ℝ) (ω : Ω) :
        (a • L₀ + b • L₁) (fun i => Y (X i) r ω) = a * Y x r ω + b * Y y r ω := by
      simp only [add_apply, smul_apply, smul_eq_mul,
        L₀, L₁, ContinuousLinearMap.proj_apply, X, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [Y] at hY
    simp_rw [hY] at h
    have hh := hD
    simp only [Q, Y] at hh
    simp_rw [hh] at h
    exact h
  obtain ⟨i₀, j₀, e₀⟩ := read 1 0
  obtain ⟨i₁, j₁, e₁⟩ := read 0 1
  obtain ⟨i₂, j₂, e₂⟩ := read 1 1
  let I := volume.restrict (Icc (0 : ℝ) T)
  let J := volume.restrict (Ioc (0 : ℝ) T)
  have jrestrict {f : ℝ × Ω → ℝ} (hf : Integrable f (I.prod P)) : Integrable f (J.prod P) :=
    hf.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)
  have product_read (a b : ℝ) (hj : Integrable (Function.uncurry (R a b)) (I.prod P)) :
      (∫ r in (0 : ℝ)..T, ∫ ω, R a b r ω ∂P) =
        ∫ p, Function.uncurry (R a b) p ∂J.prod P := by
    rw [intervalIntegral.integral_of_le hT, integral_prod _ (jrestrict hj)]
    rfl
  rw [product_read 1 0 j₀] at e₀
  rw [product_read 0 1 j₁] at e₁
  rw [product_read 1 1 j₂] at e₂
  let D (r : ℝ) (ω : Ω) := (Q x y r ω + Q y x r ω - Y y r ω * Q x x r ω - Y x r ω * Q y y r ω) / 2
  have hd_eq (p : ℝ × Ω) :
      Function.uncurry D p = (Function.uncurry (R 1 1) p - Function.uncurry (R 1 0) p -
        Function.uncurry (R 0 1) p) / 2 := by
    simp only [D, R, Function.uncurry]
    ring
  have jd : Integrable (Function.uncurry D) (J.prod P) := by
    refine ((((jrestrict j₂).sub (jrestrict j₀)).sub (jrestrict j₁)).div_const 2).congr ?_
    exact ae_of_all _ fun p => (hd_eq p).symm
  change (∫ ω, Y x T ω * Y y T ω ∂P) = ∫ r in (0 : ℝ)..T, ∫ ω, D r ω ∂P
  rw [intervalIntegral.integral_of_le hT]
  change _ = ∫ r, ∫ ω, Function.uncurry D (r, ω) ∂P ∂J
  rw [← integral_prod _ jd]
  have hp : (∫ p, Function.uncurry D p ∂J.prod P) =
      (∫ p, ((Function.uncurry (R 1 1) - Function.uncurry (R 1 0)) -
        Function.uncurry (R 0 1)) p / 2 ∂J.prod P) :=
    integral_congr_ae (ae_of_all _ hd_eq)
  rw [hp, integral_div]
  simp only [Pi.sub_apply]
  have jsub : Integrable (fun p => Function.uncurry (R 1 1) p - Function.uncurry (R 1 0) p)
      (J.prod P) := (jrestrict j₂).sub (jrestrict j₀)
  rw [integral_sub jsub (jrestrict j₁), integral_sub (jrestrict j₂) (jrestrict j₀),
    ← e₂, ← e₀, ← e₁]
  have isub : Integrable (fun ω => (1 * Y x T ω + 1 * Y y T ω) ^ 2 -
      (1 * Y x T ω + 0 * Y y T ω) ^ 2) P := i₂.sub i₀
  rw [← integral_sub i₂ i₀, ← integral_sub isub i₁, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- Cross bracket evaluated at the flow, extended to negative times by freezing at zero. -/
@[expose] public noncomputable def flowCrossBracket {l : ℝ≥0∞}
    {Ω : Type} (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (S : ℝ) (x y : Plane) (r : ℝ) (h : Height) (ω : Ω) : ℝ :=
  let g := flow η d v ξ 0 (max 0 r) h ω
  let s := S - max 0 r
  (pairing η d v l (maximiser s g x) (maximiser s g y) +
    pairing η d v l (maximiser s g y) (maximiser s g x)) / 2

public theorem measurable_crossBracket {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) (S : ℝ) (x y : Plane) :
    Measurable (fun p : (ℝ × Height) × Ω => flowCrossBracket η d v ξ S x y p.1.1 p.1.2 p.2) := by
  apply Measurable.div_const
  exact (Foundations.measurable_energyAt (η := η) hd hv hdl hξ S x y).add
    (Foundations.measurable_energyAt (η := η) hd hv hdl hξ S y x)

public theorem flowCrossBracket_bound {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    {r S : ℝ} (hr : 0 ≤ r) (hrS : r < S) (x y : Plane) :
    ∀ᵐ ω ∂P, |flowCrossBracket η d v ξ S x y r h ω| ≤ v * rescale d η.autocorr 0 := by
  filter_upwards [flow_pairing_bound (η := η) hd hv hdl hlt hξ hh hr hrS x y,
    flow_pairing_bound (η := η) hd hv hdl hlt hξ hh hr hrS y x] with ω h₁ h₂
  unfold flowCrossBracket
  rw [max_eq_right hr]
  rw [abs_of_nonneg (div_nonneg (add_nonneg h₁.1 h₂.1) (by norm_num))]
  linarith only [h₁.2, h₂.2]

public theorem covariance_drift_error {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hV : Foundations.ValueDriftCentres.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    {S T : ℝ} (hT : 0 ≤ T) (hTS : T < S) (x y : Plane)
    {B : ℝ}
    (hval : ∀ r ∈ Icc 0 T, ∀ z : Plane,
      let Y := fun ω => valueAlong η d v ξ S r h z ω
      MemLp Y 2 P ∧ (∫ ω, |Y ω| ∂P) ≤ B) :
    let F z ω := smoothedHeight (S - T) (flow η d v ξ 0 T h ω) z
    let K := v * rescale d η.autocorr 0
    |cov[F x, F y; P] -
      (∫ r in (0 : ℝ)..T, ∫ ω, flowCrossBracket η d v ξ S x y r h ω ∂P)| ≤
        T * (K * B) + (T * (K / 2)) ^ 2 := by
  dsimp only
  let Y (z : Plane) r ω := valueAlong η d v ξ S (max 0 r) h z ω
  let Q (z z' : Plane) r ω := pairing η d v l
    (maximiser (S - max 0 r) (flow η d v ξ 0 (max 0 r) h ω) z)
    (maximiser (S - max 0 r) (flow η d v ξ 0 (max 0 r) h ω) z')
  let K := v * rescale d η.autocorr 0
  let A r ω := flowCrossBracket η d v ξ S x y r h ω
  let E r ω := (Y y r ω * Q x x r ω + Y x r ω * Q y y r ω) / 2
  have Emeas (z : Plane) : Measurable (Function.uncurry (Y z)) :=
    (Foundations.measurable_valueAt (η := η) hd hv hdl hξ.toIsWhiteNoise S z).comp
      (f := fun q : ℝ × Ω => ((q.1, h), q.2)) (by fun_prop)
  have Qmeas (z z' : Plane) : Measurable (Function.uncurry (Q z z')) :=
    (Foundations.measurable_energyAt (η := η) hd hv hdl hξ.toIsWhiteNoise S z z').comp
      (f := fun q : ℝ × Ω => ((q.1, h), q.2)) (by fun_prop)
  have Em : Measurable (Function.uncurry E) :=
    (((Emeas y).mul (Qmeas x x)).add ((Emeas x).mul (Qmeas y y))).div_const 2
  have Am : Measurable (Function.uncurry A) :=
    (measurable_crossBracket (η := η) hd hv hdl hξ.toIsWhiteNoise S x y).comp
      (f := fun q : ℝ × Ω => ((q.1, h), q.2)) (by fun_prop)
  have hK : 0 ≤ K := by
    have H := flow_pairing_bound (η := η) hd hv hdl hlt hξ hh le_rfl (hT.trans_lt hTS) x x
    obtain ⟨ω, hω⟩ := H.exists
    exact hω.1.trans hω.2
  have hrT : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have YLp (r : ℝ) (hr : r ∈ Icc 0 T) (z : Plane) : MemLp (Y z r) 2 P := by
    simpa only [Y, max_eq_right hr.1] using (hval r hr z).1
  have Yabs (r : ℝ) (hr : r ∈ Icc 0 T) (z : Plane) : (∫ ω, |Y z r ω| ∂P) ≤ B := by
    simpa only [Y, max_eq_right hr.1] using (hval r hr z).2
  have QB (r : ℝ) (hr : r ∈ Icc 0 T) (z z' : Plane) : ∀ᵐ ω ∂P, |Q z z' r ω| ≤ K := by
    filter_upwards [flow_pairing_bound (η := η) hd hv hdl hlt hξ hh hr.1 (hr.2.trans_lt hTS) z z']
      with ω hω
    simpa only [Q, max_eq_right hr.1, abs_of_nonneg hω.1] using hω.2
  have ab (r : ℝ) (hr : r ∈ Icc 0 T) : ∀ᵐ ω ∂P, |A r ω| ≤ K :=
    flowCrossBracket_bound hd hv hdl hlt hξ hh hr.1 (hr.2.trans_lt hTS) x y
  have ai (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (A r) P :=
    Integrable.of_bound (Am.comp measurable_prodMk_left).aestronglyMeasurable K
      (by simpa only [Real.norm_eq_abs] using ab r hr)
  have ei (r : ℝ) (hr : r ∈ Icc 0 T) :
      Integrable (E r) P ∧ |∫ ω, E r ω ∂P| ≤ K * B := by
    have aux (z z' : Plane) : Integrable (fun ω => Y z r ω * Q z' z' r ω) P ∧
        |∫ ω, Y z r ω * Q z' z' r ω ∂P| ≤ K * ∫ ω, |Y z r ω| ∂P :=
      abs_integral_mul_le ((YLp r hr z).integrable (by norm_num))
        ((Qmeas z' z').comp measurable_prodMk_left).aestronglyMeasurable (QB r hr z' z')
    obtain ⟨hi, hbound⟩ := aux y x
    obtain ⟨hi', hbound'⟩ := aux x y
    refine ⟨(hi.add hi').div_const 2, ?_⟩
    change |∫ ω, (Y y r ω * Q x x r ω + Y x r ω * Q y y r ω) / 2 ∂P| ≤ _
    rw [integral_div, integral_add hi hi', abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (abs_add_le ..).trans ((add_le_add
      (hbound.trans (mul_le_mul_of_nonneg_left (Yabs r hr y) hK))
      (hbound'.trans (mul_le_mul_of_nonneg_left (Yabs r hr x) hK))).trans_eq (by ring))
  have aavg := time_average_bound hT Am (fun r hr => by
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (f := A r)
        (by simpa only [Real.norm_eq_abs] using ab r hr)))
  have eavg := time_average_bound hT Em (fun r hr => (ei r hr).2)
  have hid : (∫ ω, Y x T ω * Y y T ω ∂P) =
      (∫ r in (0 : ℝ)..T, ∫ ω, A r ω ∂P) - ∫ r in (0 : ℝ)..T, ∫ ω, E r ω ∂P := by
    have H := drift_pair_moment (η := η) hV hd hv hdl hlt hξ hh hT hTS x y
    dsimp only at H
    rw [← intervalIntegral.integral_sub aavg.1 eavg.1]
    simp only [Y, max_eq_right hT]
    refine H.trans (intervalIntegral.integral_congr fun r hr => ?_)
    rw [uIcc_of_le hT] at hr
    rw [← integral_sub (ai r hr) (ei r hr).1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [A, E, Q, Y, flowCrossBracket, max_eq_right hr.1]
    ring
  have hcov : cov[fun ω => smoothedHeight (S - T) (flow η d v ξ 0 T h ω) x,
      fun ω => smoothedHeight (S - T) (flow η d v ξ 0 T h ω) y; P] = cov[Y x T, Y y T; P] := by
    have HF (z : Plane) : (fun ω => smoothedHeight (S - T) (flow η d v ξ 0 T h ω) z) =
        fun ω => Y z T ω + smoothedHeight S h z := by
      funext ω
      simp only [Y, max_eq_right hT, valueAlong, sub_add_cancel]
    rw [HF x, HF y, covariance_add_const_left ((YLp T hrT x).integrable (by norm_num)),
      covariance_add_const_right ((YLp T hrT y).integrable (by norm_num))]
  rw [hcov, covariance_eq_sub (YLp T hrT x) (YLp T hrT y)]
  simp only [Pi.mul_apply]
  rw [hid]
  change |(_ - _) - (_ * _) - _| ≤ T * (K * B) + (T * (K / 2)) ^ 2
  have hm (z : Plane) : |∫ ω, Y z T ω ∂P| ≤ T * (K / 2) := by
    simpa only [Y, max_eq_right hT, K] using mean_bound (η := η) hV hd hv hdl hlt hξ hh hT hTS z
  rw [show ∀ a b c : ℝ, a - b - c - a = -(b + c) from fun a b c => by ring, abs_neg]
  refine (abs_add_le ..).trans (add_le_add eavg.2 ?_)
  rw [abs_mul, pow_two]
  exact mul_le_mul (hm x) (hm y) (abs_nonneg _) (by positivity)

end KPZ.FirstOrder
