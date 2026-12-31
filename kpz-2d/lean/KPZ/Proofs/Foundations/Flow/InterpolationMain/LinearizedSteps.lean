module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.SlabErrors
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.StepExpectations
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TestIntegrals

/-!
# Replacing fresh exponentials by integrated covariances

These estimates account for the original tuple, the tuple with one added
mass path, and the pair of mass paths in the Hessian term.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [prob : IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ} {T : ℝ}

public theorem weighted_test_increment (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {G : (Fin n → Path) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ X, ‖G X‖ ≤ B)
    {Z : Ω → ℝ} (hZ : HasPastVersion P ξ s Z) (hZ₂ : MemLp Z 2 P) :
    ∫ ω, Z ω * (testAt η d v ξ t Λ G ω - testAt η d v ξ s Λ G ω) ∂P =
      ∫ ω, Z ω * testAt η d v ξ s Λ
        (fun X => G X * (Real.exp (slabCovariance (torusPotential η d v l) s t X) - 1)) ω ∂P := by
  let c := torusPotential η d v l
  let H (X : Fin n → Path) := G X * Real.exp (slabCovariance c s t X)
  have hH : Measurable H := hG.mul (measurable_slabCovariance hc.measurable s t).exp
  let L : ℝ := n ^ 2 * K * (t - s)
  have hB' : B ≤ B * Real.exp L :=
    le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr (by dsimp [L]; positivity))
  have hHb (X : Fin n → Path) : ‖H X‖ ≤ B * Real.exp L := by
    dsimp only [H]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (hGb X) (Real.exp_le_exp.mpr (slabCovariance_bounds hK hb hst X).2)
      (Real.exp_nonneg _) hB
  have hm (r : ℝ) (hr : 0 ≤ r) (J : (Fin n → Path) → ℝ) (hJ : Measurable J)
      (hJb : ∀ X, ‖J X‖ ≤ B * Real.exp L) : MemLp (testAt η d v ξ r Λ J) 2 P := by
    simpa using test_memLp hξ hd hv hdl Λ hr (show (1 : ℝ) ≤ 2 by norm_num) hJ
      (mul_nonneg hB (Real.exp_nonneg _)) hJb
  let : ENNReal.HolderConjugate 2 2 := NNReal.HolderConjugate.two_two.coe_ennreal
  have hiₜ : Integrable (fun ω => Z ω * testAt η d v ξ t Λ G ω) P :=
    hZ₂.integrable_mul (hm t (hs.trans hst) G hG fun X => (hGb X).trans hB')
  have hiₛ : Integrable (fun ω => Z ω * testAt η d v ξ s Λ G ω) P :=
    hZ₂.integrable_mul (hm s hs G hG fun X => (hGb X).trans hB')
  have hiH : Integrable (fun ω => Z ω * testAt η d v ξ s Λ H ω) P :=
    hZ₂.integrable_mul (hm s hs H hH hHb)
  simp_rw [mul_sub]
  rw [integral_sub hiₜ hiₛ, weighted_slab_ae hξ hd hv hdl hc hK hb hs hst Λ hG hB hGb hZ hZ₂,
    ← integral_sub hiH hiₛ]
  apply integral_congr_ae
  filter_upwards [(integrable_tupleWeight_prod hξ hd hv hdl Λ hs).prod_left_ae] with ω hω
  rw [← mul_sub]
  congr 1
  rw [← test_sub hω hH hG hHb (fun X => (hGb X).trans hB')]
  simp only [H, c, mul_one]

include prob in
public theorem linearize_expm1 (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hc : Measurable (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    {G : TimeStep T → (Fin n → Path) → ℝ} (hG : ∀ q, Measurable (G q))
    {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ q X, ‖G q X‖ ≤ B)
    {Z : TimeStep T → Ω → ℝ} (hZ : MomentBound P Z (fun _ => 1)) :
    let S := fun q : TimeStep T => slabCovariance (torusPotential η d v l) q.start q.finish
    (fun q => (∫ ω, Z q ω * testAt η d v ξ q.start Λ
      (fun X => G q X * (Real.exp (S q X) - 1)) ω ∂P) -
      ∫ ω, Z q ω * testAt η d v ξ q.start Λ (fun X => G q X * S q X) ω ∂P) =O[⊤]
        TimeStep.errorRate := by
  intro S
  let L : ℝ := n ^ 2 * K
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) hK
  have hmS (q : TimeStep T) : Measurable (S q) := measurable_slabCovariance hc q.start q.finish
  have hbS (q : TimeStep T) (X : Fin n → Path) :
      0 ≤ S q X ∧ S q X ≤ L * q.length := slabCovariance_bounds hK hb q.ordered X
  apply weighted_test_error hξ hd hv hdl hT Λ hZ (C := B * (Real.exp (L * T) * L ^ 2))
    (fun q => (hG q).mul ((hmS q).exp.sub_const 1)) (fun q => (hG q).mul (hmS q))
  case hB =>
    intro q
    refine ⟨B * (Real.exp (L * q.length) + 1 + L * q.length), fun X => ?_⟩
    obtain ⟨h₁, h₂⟩ := hbS q X
    have hr : ‖Real.exp (S q X) - 1‖ ≤ Real.exp (L * q.length) + 1 := by
      exact (norm_sub_le _ _).trans (by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), norm_one]
        exact add_le_add_left (Real.exp_le_exp.mpr h₂) 1)
    simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg h₁]
    constructor
    · exact mul_le_mul (hGb q X) (hr.trans (le_add_of_nonneg_right
        (mul_nonneg hL q.length_nonneg))) (norm_nonneg _) hB
    · exact mul_le_mul (hGb q X) (h₂.trans (le_add_of_nonneg_left (by positivity))) h₁ hB
  case hC => positivity
  case hGH =>
    intro q X
    simp only [Pi.mul_apply]
    rw [← mul_sub, norm_mul]
    obtain ⟨h₁, h₂⟩ := hbS q X
    exact (mul_le_mul (hGb q X) (norm_expm1_error h₁ h₂ hL q.length_nonneg q.length_le)
      (norm_nonneg _) hB).trans_eq (by ring)

include prob in
public theorem linearize_exp_difference (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hT : 0 ≤ T)
    (hc : Measurable (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (Λ : Measure (Fin (n + 1) → Path)) [IsFiniteMeasure Λ]
    {G : TimeStep T → (Fin (n + 1) → Path) → ℝ} (hG : ∀ q, Measurable (G q))
    {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ q X, ‖G q X‖ ≤ B)
    {Z : TimeStep T → Ω → ℝ} (hZ : MomentBound P Z (fun _ => 1)) :
    let c := torusPotential η d v l
    let S := fun q : TimeStep T => slabCovariance c q.start q.finish
    let U := fun q : TimeStep T => slabCovariance (n := n) c q.start q.finish ∘ Fin.init
    (fun q => (∫ ω, Z q ω * testAt η d v ξ q.start Λ
      (fun X => G q X * (Real.exp (S q X) - Real.exp (U q X))) ω ∂P) -
      ∫ ω, Z q ω * testAt η d v ξ q.start Λ
      (fun X => G q X * (S q X - U q X)) ω ∂P) =O[⊤] TimeStep.errorRate := by
  intro c S U
  let L : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * K
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) hK
  have hmS (q : TimeStep T) : Measurable (S q) := measurable_slabCovariance hc q.start q.finish
  have hmU (q : TimeStep T) : Measurable (U q) :=
    (measurable_slabCovariance hc q.start q.finish).comp measurable_init
  have hs (q : TimeStep T) (X : Fin (n + 1) → Path) :
      0 ≤ S q X ∧ S q X ≤ L * q.length := slabCovariance_bounds hK hb q.ordered X
  have hu (q : TimeStep T) (X : Fin (n + 1) → Path) :
      0 ≤ U q X ∧ U q X ≤ L * q.length := by
    obtain ⟨h₁, h₂⟩ := slabCovariance_bounds hK hb q.ordered (Fin.init X)
    refine ⟨h₁, h₂.trans ?_⟩
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) hK) q.length_nonneg
  apply weighted_test_error hξ hd hv hdl hT Λ hZ
    (C := B * (2 * Real.exp (L * T) * L ^ 2))
    (fun q => (hG q).mul ((hmS q).exp.sub (hmU q).exp)) (fun q => (hG q).mul ((hmS q).sub (hmU q)))
  case hB =>
    intro q
    refine ⟨B * (2 * Real.exp (L * q.length) + 2 * L * q.length), fun X => ?_⟩
    have h₁ : ‖Real.exp (S q X) - Real.exp (U q X)‖ ≤ 2 * Real.exp (L * q.length) :=
      (norm_sub_le _ _).trans (by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _), two_mul]
        exact add_le_add (Real.exp_le_exp.mpr (hs q X).2) (Real.exp_le_exp.mpr (hu q X).2))
    have h₂ : ‖S q X - U q X‖ ≤ 2 * L * q.length :=
      (norm_sub_le _ _).trans (by
        rw [Real.norm_of_nonneg (hs q X).1, Real.norm_of_nonneg (hu q X).1, mul_assoc, two_mul]
        exact add_le_add (hs q X).2 (hu q X).2)
    simp only [Pi.mul_apply, Pi.sub_apply, norm_mul]
    exact ⟨mul_le_mul (hGb q X) (h₁.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hL) q.length_nonneg)))
      (norm_nonneg _) hB, mul_le_mul (hGb q X) (h₂.trans (le_add_of_nonneg_left (by positivity)))
      (norm_nonneg _) hB⟩
  case hC => positivity
  case hGH =>
    intro q X
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul (hGb q X)
      (norm_exp_difference_error (hs q X).1 (hu q X).1 (hs q X).2 (hu q X).2 hL
        q.length_nonneg q.length_le) (norm_nonneg _) hB).trans_eq (by ring)

end KPZ.Foundations.InterpolationMain
