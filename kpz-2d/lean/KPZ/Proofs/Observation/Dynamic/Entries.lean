module

import KPZ.Proofs.Common.ExpansionBounds
public import KPZ.Statements.Weak.DynamicObservation
public import KPZ.Statements.Sec06.ObservationExpansion
import KPZ.Proofs.Sec07.Entries.Scalar
import KPZ.Proofs.Sec07.Entries.Sample
import KPZ.Proofs.Observation.Dynamic.Sample
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Sec06.Expansion

/-!
# Lemma 6.12 of the original paper (paper 1, Lemma 6.15) at a general law of observation times

Copied from `KPZ/Proofs/Sec07/Entries.lean` (original paper, law β_τ), with β_τ replaced by an arbitrary
law ν on (0, 1]. The observation expansion of Theorem 6.4 is generic in the law of times
(`KPZ.MatrixEntryProof.averaged_observation`), so the constants are chosen before ν. The time law
enters only through `KPZ.Observation.DynamicProof.energy_difference`.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Observation

open MatrixEntryProof DynamicProof

private def entryShape (p : Fin 6) : ObservationShape :=
  ![⟨0, 2, 0, 0, 0, 0⟩, ⟨0, 1, 1, 0, 0, 0⟩,
    ⟨0, 2, 1, 0, 0, 0⟩, ⟨0, 1, 2, 0, 0, 0⟩,
    ⟨0, 2, 1, 0, 0, 0⟩, ⟨0, 1, 2, 0, 0, 0⟩] p

private def entryTest (p : Fin 6) (i : Fin (entryShape p).positions) : Option (Fin 2) :=
  ![fun _ => some 0, fun _ => some 0,
    fun j : ℕ => if j < 2 then some 0 else none, fun j => if j = 0 then none else some 0,
    fun j => if j < 2 then some 1 else none, fun j => if j = 0 then none else some 1] p i.val

private def entryPower (p : Fin 6) : ℕ := if p.val < 2 then 1 else 2

private def initialTest (V : Option (Fin 2) → Height → ℝ) (p : Fin 6) : Height → ℝ :=
  ![fun h => V (some 0) h ^ 2, V (some 0),
    fun h => V (some 0) h ^ 2, V none,
    fun h => V (some 1) h ^ 2, V none] p

private def futureTest (V : Option (Fin 2) → Height → ℝ) (p : Fin 6) : Height → ℝ :=
  ![fun _ => 1, V (some 0), V none, fun h => V (some 0) h ^ 2,
    V none, fun h => V (some 1) h ^ 2] p

private theorem entry_shape_size (p : Fin 6) : (entryShape p).size ≤ 3 := by
  fin_cases p <;> decide

private theorem entry_shape_power (p : Fin 6) : 2 * entryPower p ≤ (entryShape p).positions + 1 := by
  fin_cases p <;> decide

private theorem entry_shape_group (p : Fin 6) (i : Fin (entryShape p).positions) :
    (entryShape p).group i = 1 ∨ (entryShape p).group i = 2 := by
  revert i
  fin_cases p <;> decide

private theorem entry_shape_powers (p : Fin 6) :
    (entryShape p).firstPower = 0 ∧ (entryShape p).secondPower = 0 := by
  fin_cases p <;> decide

private theorem entry_sample_product (V : Option (Fin 2) → Height → ℝ)
    (p : Fin 6) (h h' : Height) :
    (∏ i : Fin (entryShape p).positions,
      V (entryTest p i) (if (entryShape p).group i = 1 then h else h')) =
        initialTest V p h * futureTest V p h' := by
  fin_cases p <;>
    (first | change (∏ i : Fin 2, _) = _ | change (∏ i : Fin 3, _) = _) <;>
    norm_num [entryShape, entryTest, initialTest, futureTest, ObservationShape.positions,
      ObservationShape.group, Fin.prod_univ_two, Fin.prod_univ_three, sq, mul_assoc]

private theorem initial_measurable {V : Option (Fin 2) → Height → ℝ}
    (hV : ∀ r, Measurable (V r)) (p : Fin 6) : Measurable (initialTest V p) := by
  fin_cases p <;>
    first | exact hV _ | exact (hV _).pow_const _

private theorem future_measurable {V : Option (Fin 2) → Height → ℝ}
    (hV : ∀ r, Measurable (V r)) (p : Fin 6) : Measurable (futureTest V p) := by
  fin_cases p <;>
    first | exact measurable_const | exact hV _ | exact (hV _).pow_const _

private def entryWeight (U : ℝ) (i : Fin 3) : Fin 6 → ℝ :=
  ![![2 * U ^ 2, -2 * U ^ 2, 0, 0, 0, 0],
    ![U ^ 2, 0, 0, 0, 0, 0],
    ![0, 0, U ^ 3, -(U ^ 3), U ^ 3, -(U ^ 3)]] i

private theorem finite_linear_bound (w z : Fin 6 → ℝ) {C K : ℝ}
    (hC : 0 ≤ C) (hK : (∑ p, |w p|) ≤ K) (hz : ∀ p, |z p| ≤ C) :
    |∑ p, w p * z p| ≤ K * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ ∑ p, |w p| * C := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hz p) (abs_nonneg _)
    _ = _ * C := Finset.sum_mul .. |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hC

private theorem linear_coefficients {k : ℕ} {C K θ d L : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d) (hL : 0 ≤ L) (w : Fin 6 → ℝ)
    (hK : (∑ p, |w p|) ≤ K) (a b : Fin 6 → ℕ → ℝ)
    (h : ∀ p, ExpansionCoefficients (fun x : ℝ => ‖x‖ₑ) k C θ d L (a p) (b p)) :
    ExpansionCoefficients (fun x : ℝ => ‖x‖ₑ) k (K * C) θ d L
      (fun j => ∑ p, w p * a p j) (fun j => ∑ p, w p * b p j) := by
  intro j hj
  have hh (p : Fin 6) := h p j hj
  have hD : 0 ≤ d ^ θ + L ^ (-θ) := add_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hL _)
  simp only [Real.enorm_eq_ofReal_abs] at hh ⊢
  constructor
  · exact ENNReal.ofReal_le_ofReal (finite_linear_bound w _ hC hK fun p =>
      (ENNReal.ofReal_le_ofReal_iff hC).mp (hh p).1)
  · rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [mul_assoc]
    exact ENNReal.ofReal_le_ofReal (finite_linear_bound w _ (mul_nonneg hC hD) hK fun p =>
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hD)).mp (hh p).2)

private theorem linear_error {k : ℕ} {C K u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (w X : Fin 6 → ℝ) (hK : (∑ p, |w p|) ≤ K) (a : Fin 6 → ℕ → ℝ)
    (h : ∀ p, ExpansionError (fun x : ℝ => ‖x‖ₑ) k C u (X p) (a p)) :
    ExpansionError (fun x : ℝ => ‖x‖ₑ) k (K * C) u (∑ p, w p * X p)
      (fun j => ∑ p, w p * a p j) := by
  have he : expansionPolynomial k u (fun j => ∑ p, w p * a p j) =
      ∑ p, w p * expansionPolynomial k u (a p) := by
    simp only [expansionPolynomial, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [ExpansionError, he, ← Finset.sum_sub_distrib, ← mul_sub, mul_assoc,
    Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal
    (finite_linear_bound w _ (mul_nonneg hC (pow_nonneg hu _)) hK fun p =>
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (pow_nonneg hu _))).mp
        (by simpa only [ExpansionError, Real.enorm_eq_ofReal_abs] using h p))

private def averagedEntry {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (ν : Measure ℝ) (η : Mollifier) (ψ : MatrixBump) (U d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (p : Fin 6) : ℝ :=
  let V := fun r => heightTest (matrixTest η ψ U d l r)
  (∫ t, pairMoment η d v μ P ξ (initialTest V p) (futureTest V p) t
    ∂ν) / referenceCoupling η d v ^ entryPower p

private theorem energy_scale {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (ν : Measure ℝ) (η : Mollifier) (d v : ℝ) (μ : Measure Height) (P : Measure Ω)
    (ξ : NoiseSpace l → Ω → ℝ) (V W : Height → ℝ) (a b : ℝ) :
    energyPairing ν η d v μ P ξ (fun h => a * V h) (fun h => b * W h) =
      (a * b) * energyPairing ν η d v μ P ξ V W := by
  unfold energyPairing
  simp_rw [show ∀ x y z : ℝ, b * x * (a * y - a * z) = (a * b) * (x * (y - z)) from
    fun _ _ _ => by ring, integral_const_mul]
  ring

private theorem entry_averages {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {ψ : MatrixBump} {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {U d v : ℝ} {ν : Measure ℝ}
    (hU : 0 < U) (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hdl : ENNReal.ofReal d ≤ l)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (hν : IsObservationLaw 1 ν)
    (htest : ∀ r, Measurable (matrixTest η ψ U d l r) ∧ ∀ x, |matrixTest η ψ U d l r x| ≤ 1) :
    let u := referenceCoupling η d v
    let Φ := directionalHeightTest η ψ d l 0
    ∀ i : Fin 3,
      ![energyPairing ν η d v μ P ξ Φ Φ / u, variance Φ μ / u,
        directionalSkew ν η ψ d v μ P ξ / u ^ 2] i =
        ∑ p, entryWeight U i p * averagedEntry ν η ψ U d v μ P ξ p := by
  intro u Φ i
  let : IsProbabilityMeasure μ := hμ.1
  let V := fun r => heightTest (matrixTest η ψ U d l r)
  let m := ν
  let := hν.isProbabilityMeasure
  let J := fun f g => ∫ t, pairMoment η d v μ P ξ f g t ∂m
  have hm (r : Option (Fin 2)) : Measurable (V r) := heightTest_measurable (htest r).1
  have hb (r : Option (Fin 2)) (h : Height) (hh : IsPeriodic l h) : |V r h| ≤ 1 :=
    heightTest_bound (htest r).2 (zero_lt_one.trans_le hl) hlt hh
  have hb₂ (r : Option (Fin 2)) (h : Height) (hh : IsPeriodic l h) : |V r h ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb r h hh) 2).trans_eq (one_pow _)
  have hshift (r : Option (Fin 2)) (h : Height) (hh : IsPeriodic l h) (c : ℝ) :
      V r (h + ContinuousMap.const Plane c) = V r h :=
    heightTest_add_const _ (zero_lt_one.trans_le hl) hlt hh c
  have he (f g : Height → ℝ) (hf : Measurable f) (hg : Measurable g)
      (hf' : ∀ h : Height, IsPeriodic l h → |f h| ≤ 1)
      (hg' : ∀ h : Height, IsPeriodic l h → |g h| ≤ 1)
      (hs : ∀ h : Height, IsPeriodic l h → ∀ c : ℝ, f (h + ContinuousMap.const Plane c) = f h) :
      energyPairing ν η d v μ P ξ f g = 2 * ((∫ h, g h * f h ∂μ) - J g f) :=
    DynamicProof.energy_difference (hν.ae_mem_Icc.mono fun _ ht => ht.1) hd.1 hv.le hdl hlt hξ hμ
      hf hg zero_le_one zero_le_one hf' hg'
  have hdir (j : Fin 2) : directionalHeightTest η ψ d l j = fun h => U * V (some j) h :=
    funext fun h => (matrix_height_test η ψ U d l (some j) h hU.ne').symm
  have hrad : radialHeightTest ψ l = fun h => U * V none h :=
    funext fun h => (matrix_height_test η ψ U d l none h hU.ne').symm
  have hmean : ∫ h, V (some 0) h ∂μ = 0 :=
    stationary_test_mean_zero hd.1 hv.le hdl hlt hμ (htest _).1 (matrix_test_odd η ψ U hd.1 l 0)
  have hmes : Measurable Φ := by
    change Measurable (directionalHeightTest η ψ d l 0)
    rw [hdir]
    exact (hm _).const_mul U
  have hΦmean : ∫ h, Φ h ∂μ = 0 := by
    change ∫ h, directionalHeightTest η ψ d l 0 h ∂μ = _
    rw [hdir, integral_const_mul, hmean, mul_zero]
  have hvar : variance Φ μ = U ^ 2 * ∫ h, V (some 0) h ^ 2 ∂μ := by
    rw [variance_of_integral_eq_zero hmes.aemeasurable hΦmean]
    change (∫ h, directionalHeightTest η ψ d l 0 h ^ 2 ∂μ) = _
    simp only [hdir, mul_pow, integral_const_mul]
  have hsquare : J (fun h => V (some 0) h ^ 2) (fun _ => 1) =
      ∫ h, V (some 0) h ^ 2 ∂μ := by
    simp only [J, pairMoment_one, integral_const, probReal_univ, one_smul]
  have hdiag : energyPairing ν η d v μ P ξ Φ Φ =
      (U * U) * (2 * ((∫ h, V (some 0) h * V (some 0) h ∂μ) - J (V (some 0)) (V (some 0)))) := by
    change energyPairing ν η d v μ P ξ (directionalHeightTest η ψ d l 0)
      (directionalHeightTest η ψ d l 0) = _
    rw [hdir, energy_scale, he _ _ (hm _) (hm _) (hb _) (hb _) (hshift _)]
  have hskew (j : Fin 2) :
      let f := fun h => directionalHeightTest η ψ d l j h ^ 2
      let g := radialHeightTest ψ l
      (energyPairing ν η d v μ P ξ f g - energyPairing ν η d v μ P ξ g f) / 2 =
        U ^ 3 * (J (fun h => V (some j) h ^ 2) (V none) -
          J (V none) (fun h => V (some j) h ^ 2)) := by
    dsimp only
    simp only [hdir, hrad, mul_pow]
    rw [energy_scale, energy_scale,
      he _ _ ((hm _).pow_const 2) (hm _) (hb₂ _) (hb _)
        (fun h hh c => congrArg (· ^ 2) (hshift _ h hh c)),
      he _ _ (hm _) ((hm _).pow_const 2) (hb _) (hb₂ _) (hshift _)]
    simp_rw [mul_comm (V none _)]
    ring
  have hdiag' := hdiag
  simp only [← sq, ← hsquare] at hdiag'
  fin_cases i
  · simp [entryWeight, Fin.sum_univ_succ, averagedEntry, entryPower, initialTest, futureTest,
      hdiag', J, V, u]
    ring
  · simp [entryWeight, Fin.sum_univ_succ, averagedEntry, initialTest, futureTest, entryPower,
      ← hsquare, hvar, J, V, u]
    ring
  · simp only [directionalSkew, Fin.sum_univ_two]
    rw [hskew 0, hskew 1]
    simp [entryWeight, Fin.sum_univ_succ, averagedEntry, entryPower, initialTest, futureTest, J, V, u]
    ring

/-- Draft-4 Lemma 6.12 (paper 1, Lemma 6.15) at every law ν of observation times in (0, 1]. -/
public theorem matrixEntriesExpansion : MatrixEntriesExpansion.Stmt := by
  intro η ψ k
  have h := KPZ.observationExpansion
  obtain ⟨U, M, hU, hM, hplane, htest⟩ := matrix_test_data η ψ
  obtain ⟨u₁, θ₁, C₁, hu₁, hθ₁, hC₁, hpair⟩ :=
    averaged_observation h η k 1 3 (show 0 ≤ 3 * M by positivity)
  obtain ⟨u₂, θ₂, C₂, hu₂, hθ₂, hC₂, htriple⟩ :=
    averaged_observation h η k 2 3 (show 0 ≤ 3 * M by positivity)
  let u₀ := min u₁ u₂
  let θ := min θ₁ θ₂
  let C := C₁ + C₂
  let K := 1 + ∑ i : Fin 3, ∑ p, |entryWeight U i p|
  have hK (i : Fin 3) : (∑ p, |entryWeight U i p|) ≤ K :=
    (Finset.single_le_sum (f := fun i : Fin 3 => ∑ p, |entryWeight U i p|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hC : 0 < C := add_pos hC₁ hC₂
  refine ⟨u₀, θ, K * C, lt_min hu₁ hu₂, lt_min hθ₁ hθ₂, mul_pos hK₀ hC, ?_⟩
  intro ν hν
  let m := ν
  let : IsProbabilityMeasure m := hν.isProbabilityMeasure
  have hm : ∀ᵐ T ∂m, T ∈ Icc (0 : ℝ) 1 := hν.ae_mem_Icc
  have hex (p : Fin 6) : ∃ (A : ℝ → ℝ≥0∞ → ℕ → ℝ) (B : ℕ → ℝ),
      (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        ExpansionCoefficients (fun x : ℝ => ‖x‖ₑ) k C θ d l.toReal (A d l) B) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v : ℝ, WeakCoupling η u₀ d v →
        ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
        ExpansionError (fun x : ℝ => ‖x‖ₑ) k C (referenceCoupling η d v)
          (averagedEntry ν η ψ U d v μ P ξ p) (A d l) := by
    let a := entryShape p
    let f := fun d l i => matrixTest η ψ U d l (entryTest p i)
    let g := fun X : Fin a.positions → Plane => ∏ i, matrixPlaneTest ψ U (entryTest p i) (X i)
    have hgroup (i : Fin a.positions) : a.group i ≠ 0 := by
      change (entryShape p).group i ≠ 0
      rcases entry_shape_group p i with hi | hi <;> simp [hi]
    have hg : Measurable g := Finset.measurable_prod _ fun i _ =>
      ((hplane _).1.comp (measurable_pi_apply i))
    have hgb (X : Fin a.positions → Plane) : |g X| ≤ 1 := by
      dsimp only [g]
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (hplane _).2 (X i)
    have hf (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) (l : ℝ≥0∞) (hl : 1 ≤ l) (hlt : l < ⊤) :
        (∀ i, Measurable (f d l i) ∧ IsPeriodic l (f d l i) ∧ ∀ x, |f d l i x| ≤ 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∫ x, f d l i x ∂observationFreeLaw t (a.group i) = 0) ∧
        ∀ X, |(∏ i, f d l i (X i)) - g X| ≤
          (3 * M) * (d + l.toReal⁻¹) * (1 + ⨆ i : Fin a.positions, torusNorm ⊤ (X i)) := by
      obtain ⟨_, _, hF, hz, hdiff⟩ := matrix_product_data (entryTest p) hM hd.1
        (fun i => hplane (entryTest p i)) (fun i => htest d hd l hl hlt (entryTest p i)) hgroup
      refine ⟨hF, fun t _ => hz t, fun X => (hdiff X).trans ?_⟩
      have ha : a.positions ≤ 3 := by
        have hh := entry_shape_size p
        change a.positions + a.firstPower + a.secondPower ≤ 3 at hh
        omega
      have hR : 0 ≤ ⨆ i : Fin a.positions, torusNorm ⊤ (X i) :=
        Real.iSup_nonneg fun _ => Metric.infDist_nonneg
      have hD : 0 ≤ d + l.toReal⁻¹ := add_nonneg hd.1.le (inv_nonneg.mpr ENNReal.toReal_nonneg)
      gcongr
      exact_mod_cast ha
    by_cases hp : p.val < 2
    case' pos =>
      have hp' : entryPower p = 1 := ite_eq_left hp
      obtain ⟨A, B, hA, hE⟩ := hpair a (entry_shape_size p)
        (hp' ▸ entry_shape_power p) m hm f g hg hgb hf
      have hu' : u₀ ≤ u₁ := min_le_left _ _
      have hθ' : θ ≤ θ₁ := min_le_left _ _
      have hC' : C₁ ≤ C := le_add_of_nonneg_right hC₂.le
      have hC₀ := hC₁.le
    case' neg =>
      have hp' : entryPower p = 2 := ite_eq_right hp
      obtain ⟨A, B, hA, hE⟩ := htriple a (entry_shape_size p)
        (hp' ▸ entry_shape_power p) m hm f g hg hgb hf
      have hu' : u₀ ≤ u₂ := min_le_right _ _
      have hθ' : θ ≤ θ₂ := min_le_right _ _
      have hC' : C₂ ≤ C := le_add_of_nonneg_left hC₁.le
      have hC₀ := hC₂.le
    all_goals
      refine ⟨A, B, ?_, ?_⟩
      · intro d hd l hl hlt
        exact KPZ.expansionCoefficients_mono hC₀ hC' hθ' hd
          (by simpa using ENNReal.toReal_mono hlt.ne hl) (hA d hd l hl hlt)
      · intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ
        have hw' : WeakCoupling η _ d v :=
          { hw with coupling_le := hw.coupling_le.trans hu' }
        let : IsProbabilityMeasure μ := hμ.1
        have hdl : ENNReal.ofReal d ≤ l :=
          ((ENNReal.ofReal_le_ofReal hw.d_le_one).trans_eq ENNReal.ofReal_one).trans hl
        let V := fun r => heightTest (matrixTest η ψ U d l r)
        have hV (r : Option (Fin 2)) : Measurable (V r) :=
          heightTest_measurable (htest d ⟨hw.d_pos, hw.d_le_one⟩ l hl hlt r).1.1
        have hVi := initial_measurable hV p
        have hVf := future_measurable hV p
        have heq : (fun t => ∫ z, observationSampleIntegral η d v ξ t a
            (fun X => ∏ i, f d l i (X i)) z ∂observationInputLaw μ P) =ᵐ[m]
            pairMoment η d v μ P ξ (initialTest V p) (futureTest V p) :=
          hm.mono fun t ht => observation_pair hw.d_pos hw.v_pos.le hdl hlt hξ hμ ht.1 a
            (entry_shape_group p) (entry_shape_powers p).1 (entry_shape_powers p).2
            (f d l) hVi hVf (entry_sample_product V p)
        have hmeas := (pairMoment_ae_measurable (hm.mono fun _ ht => ht.1)
          hw.d_pos hw.v_pos.le hdl hξ hVi hVf).congr heq.symm
        have hh := hE Ω P l ξ hξ hl hlt d v hw' μ hμ hmeas
        unfold ExpansionError at hh ⊢
        rw [averagedEntry, hp', ← integral_congr_ae heq]
        exact hh.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hC' (pow_nonneg hw.coupling_pos.le _)))
  choose A B hA hE using hex
  refine ⟨fun i d l j => ∑ p, entryWeight U i p * A p d l j,
    fun i j => ∑ p, entryWeight U i p * B p j, ?_, ?_⟩
  · intro i d hd l hl hlt
    exact linear_coefficients hC.le hd.1 ENNReal.toReal_nonneg _ (hK i)
      (fun p => A p d l) B (fun p => hA p d hd l hl hlt)
  · intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u Φ i
    have hdl : ENNReal.ofReal d ≤ l :=
      ((ENNReal.ofReal_le_ofReal hw.d_le_one).trans_eq ENNReal.ofReal_one).trans hl
    have ht (r : Option (Fin 2)) :
        Measurable (matrixTest η ψ U d l r) ∧ ∀ x, |matrixTest η ψ U d l r x| ≤ 1 :=
      ⟨(htest d ⟨hw.d_pos, hw.d_le_one⟩ l hl hlt r).1.1,
        (htest d ⟨hw.d_pos, hw.d_le_one⟩ l hl hlt r).1.2.2⟩
    rw [entry_averages (zero_lt_one.trans_le hU) ⟨hw.d_pos, hw.d_le_one⟩ hw.v_pos hdl hl hlt hξ hμ hν ht]
    exact linear_error hC.le hw.coupling_pos.le _ _ (hK i) (fun p => A p d l)
      (fun p => hE p Ω P l ξ hξ hl hlt d v hw μ hμ)

end KPZ.Observation
