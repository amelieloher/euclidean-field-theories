module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.PathMoments
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.DerivativeMoments
import KPZ.Proofs.Foundations.Flow.Interpolation.Mass
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Measurable mass coefficients

Extending the coordinate derivatives by zero gives measurable representatives.
The extension agrees with the prescribed derivatives almost surely at each
time, by positivity of the masses.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {k : ℕ}

@[expose] public noncomputable def massVector (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (μ : Fin k → Measure Path) (t : ℝ) (ω : Ω) : Fin k → ℝ :=
  fun i => massAt η d v ξ t (μ i) ω

public theorem measurable_massVector (μ : Fin k → Measure Path) [∀ i, IsProbabilityMeasure (μ i)]
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2)) :
    Measurable (fun p : ℝ × Ω => massVector η d v ξ μ p.1 p.2) :=
  Measurable.of_eval fun i => InterpolationProof.measurable_mass (μ i) hw

@[expose] public noncomputable def massCoefficient (Φ : (Fin k → ℝ) → ℝ)
    {j : ℕ} (w : Fin j → Fin k → ℝ) : (Fin k → ℝ) → ℝ := by
  classical
  exact (positiveOrthant k).piecewise (fun m => iteratedFDeriv ℝ j Φ m w) (fun _ => 0)

public theorem massCoefficient_eq {Φ : (Fin k → ℝ) → ℝ} {j : ℕ}
    (w : Fin j → Fin k → ℝ) {m : Fin k → ℝ} (hm : m ∈ positiveOrthant k) :
    massCoefficient Φ w m = iteratedFDeriv ℝ j Φ m w := by
  classical
  exact piecewise_eq_of_mem _ _ _ hm

public theorem measurable_massCoefficient {Φ : (Fin k → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k)) {j : ℕ} (hj : j ≤ 3) (w : Fin j → Fin k → ℝ) :
    Measurable (massCoefficient Φ w) := by
  obtain ⟨G, hG, he⟩ := measurable_mass_derivative hf hj w
  classical
  have he' : massCoefficient Φ w = (positiveOrthant k).piecewise G (fun _ => 0) := by
    funext m
    by_cases hm : m ∈ positiveOrthant k
    · rw [piecewise_eq_of_mem _ _ _ hm, he m hm, massCoefficient_eq w hm]
    · simp [massCoefficient, piecewise_eq_of_notMem _ _ _ hm]
  rw [he']
  exact hG.piecewise (isOpen_positiveOrthant k).measurableSet measurable_const

public theorem coordinate_moment_family (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Fin k → Measure Path) [∀ a, IsProbabilityMeasure (μ a)] {T : ℝ} (hT : 0 ≤ T)
    {s t : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ T) :
    let a := fun i => massVector η d v ξ μ (s i)
    let b := fun i => massVector η d v ξ μ (t i)
    (∀ i, ∀ᵐ ω ∂P, a i ω ∈ positiveOrthant k) ∧
    (∀ i, ∀ᵐ ω ∂P, b i ω ∈ positiveOrthant k) ∧
    MomentBound P (fun i ω => massEnvelope (a i ω) (b i ω)) (fun _ => 1) ∧
    MomentBound P (fun i ω => ‖b i ω - a i ω‖)
      (fun i => ENNReal.ofReal (Real.sqrt (t i - s i))) := by
  intro a b
  have ha (j : Fin k) := mass_moment_family (η := η) hξ hd hv hdl (μ j) hT
    (s := s) (t := s) hs (fun _ => le_rfl) (fun i => (hst i).trans (ht i))
  have hb (j : Fin k) := mass_moment_family (η := η) hξ hd hv hdl (μ j) hT hs hst ht
  have hw := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  let M (p : ℝ × Ω) := massVector η d v ξ μ p.1 p.2
  have hm : Measurable M := measurable_massVector μ hw
  have hM (r : ℝ) : Measurable (massVector η d v ξ μ r) := by
    change Measurable (M ∘ Prod.mk r)
    exact hm.comp measurable_prodMk_left
  refine ⟨fun i => ae_all_iff.2 fun j => (ha j).1 i,
    fun i => ae_all_iff.2 fun j => (hb j).1 i,
    envelope_moments (fun j => (ha j).2.1) (fun j => (hb j).2.1) (fun j => (ha j).2.2.1)
      (fun j => (hb j).2.2.1), ?_⟩
  exact vector_increment_moments (fun i => hM (s i)) (fun i => hM (t i)) (fun j => (hb j).2.2.2)

public theorem coefficients_moment_family (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Fin k → Measure Path) [∀ a, IsProbabilityMeasure (μ a)] {T : ℝ} (hT : 0 ≤ T)
    {Φ : (Fin k → ℝ) → ℝ} (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k))
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg : ∀ j ≤ 3, ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ j Φ z‖ ≤ C * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N)
    {j : ℕ} (hj : j < 3) (w : Fin j → Fin k → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1)
    {s t : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ T) :
    let M := massVector η d v ξ μ
    let V := fun t ω => massCoefficient Φ w (M t ω)
    MomentBound P (V ∘ t) (fun _ => 1) ∧
    MomentBound P (fun i ω => V (t i) ω - V (s i) ω)
      (fun i => ENNReal.ofReal (Real.sqrt (t i - s i))) := by
  intro M V
  have hwgt := (jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).1
  let A (p : ℝ × Ω) := M p.1 p.2
  have hmA : Measurable A := measurable_massVector μ hwgt
  have hm (r : ℝ) : Measurable (M r) := by
    change Measurable (A ∘ Prod.mk r)
    exact hmA.comp measurable_prodMk_left
  obtain ⟨ha, hb, he, hi⟩ := coordinate_moment_family (η := η) hξ hd hv hdl μ hT hs hst ht
  have he' := (coordinate_moment_family (η := η) hξ hd hv hdl μ hT
    (s := t) (t := t) (fun i => (hs i).trans (hst i)) (fun _ => le_rfl) ht).2.2.1
  have h₀ := derivative_moments hf hj.le hC (hg j hj.le) w hw (fun i => hm (t i)) hb he'
  have h₁ := derivative_increment_moments hf hj hC (hg (j + 1) hj) w hw
    (fun i => hm (s i)) (fun i => hm (t i)) ha hb he hi
  refine ⟨h₀.congr (fun i => (hb i).mono fun _ h => (massCoefficient_eq w h).symm),
    h₁.congr (fun i => ?_)⟩
  filter_upwards [ha i, hb i] with ω ha' hb'
  change _ = massCoefficient Φ w (M (t i) ω) - massCoefficient Φ w (M (s i) ω)
  rw [massCoefficient_eq w ha', massCoefficient_eq w hb']

/-- The order-zero coefficient of the Taylor expansion. -/
@[expose] public noncomputable def valueCoefficient (Φ : (Fin k → ℝ) → ℝ) :=
  massCoefficient Φ (fun i : Fin 0 => i.elim0)

@[expose] public noncomputable def gradientCoefficient (Φ : (Fin k → ℝ) → ℝ) (a : Fin k) :=
  massCoefficient Φ (fun _ : Fin 1 => Pi.single a 1)

@[expose] public noncomputable def hessianCoefficient (Φ : (Fin k → ℝ) → ℝ) (a b : Fin k) :=
  massCoefficient Φ ![Pi.single a 1, Pi.single b 1]

public theorem valueCoefficient_eq {Φ : (Fin k → ℝ) → ℝ} {m : Fin k → ℝ}
    (hm : m ∈ positiveOrthant k) : valueCoefficient Φ m = Φ m :=
  (massCoefficient_eq _ hm).trans (iteratedFDeriv_zero_apply _)

public theorem gradientCoefficient_eq {Φ : (Fin k → ℝ) → ℝ} {m : Fin k → ℝ}
    (hm : m ∈ positiveOrthant k) (a : Fin k) :
    gradientCoefficient Φ a m = fderiv ℝ Φ m (Pi.single a 1) :=
  (massCoefficient_eq _ hm).trans (iteratedFDeriv_one_apply _)

public theorem mass_taylor_coordinates {Φ : (Fin k → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k)) {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg : ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ 3 Φ z‖ ≤ C * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N)
    {x y : Fin k → ℝ} (hx : x ∈ positiveOrthant k) (hy : y ∈ positiveOrthant k) :
    ‖valueCoefficient Φ y - valueCoefficient Φ x -
      (∑ a, gradientCoefficient Φ a x * (y a - x a)) -
      (∑ a, ∑ b, hessianCoefficient Φ a b x * ((y a - x a) * (y b - x b))) / 2‖ ≤
      C * massEnvelope x y ^ N * ‖y - x‖ ^ 3 := by
  let w := y - x
  have hw : w = ∑ a : Fin k, w a • Pi.single a (1 : ℝ) := by
    classical
    ext b
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have h₁ : fderiv ℝ Φ x w = ∑ a, gradientCoefficient Φ a x * w a := by
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, gradientCoefficient_eq hx]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h₂ : (iteratedFDeriv ℝ 2 Φ x (fun _ => w)) =
      ∑ a, ∑ b, hessianCoefficient Φ a b x * (w a * w b) := by
    rw [multilinear_coordinates, ← (finTwoArrowEquiv (Fin k)).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hessianCoefficient, massCoefficient_eq _ hx, Fin.prod_univ_two]
    have he : (fun i => Pi.single ((finTwoArrowEquiv (Fin k)).symm (a, b) i) (1 : ℝ)) =
        ![Pi.single a 1, Pi.single b 1] := by
      funext i
      fin_cases i <;> simp [finTwoArrowEquiv]
    rw [he]
    simp [finTwoArrowEquiv]
  have h := mass_taylor hf hC hg hx hy
  change ‖Φ y - (Φ x + fderiv ℝ Φ x w +
    (iteratedFDeriv ℝ 2 Φ x (fun _ => w)) / 2)‖ ≤ _ at h
  rw [h₁, h₂] at h
  simpa only [valueCoefficient_eq hx, valueCoefficient_eq hy, ← sub_sub, w, Pi.sub_apply] using h

end KPZ.Foundations.InterpolationMain
