module

public import Phi44.Proofs.S1314.Generator.BoxAverage
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S9.TunedTori
import Phi44.Proofs.S1314.DynSup.Moments
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Quadratic spin moments and the boundary error estimate in line 4499. -/

open MeasureTheory Filter
open scoped ENNReal Topology NNReal BoundedContinuousFunction

namespace Phi44.Proofs.Generator

/-- Uniform second moments in the small-coupling interval, from (S3) and the tuned limit. -/
public theorem uniform_spin_L2 (he : FlowExports.Stmt) (hm : TunedMass.Stmt) (ht : TunedTori.Stmt) :
    ∃ B > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ x : Site,
      eLpNorm (fun φ : Field => φ x) 2 (criticalLaw g) ≤ ENNReal.ofReal B := by
  obtain ⟨A, hA, h⟩ := DynSup.critical_site_moments he hm ht
  let B := A * Real.sqrt 2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with g hg
  intro x
  have heq : ∀ φ : Field, ‖φ x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|φ x| ^ (2 : ℕ)) := by
    intro φ
    rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  have hnorm := eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun φ : Field => φ x)
    (μ := criticalLaw g) (p := 2) (by norm_num) (by norm_num)
    (measurable_pi_apply x).aestronglyMeasurable
  rw [hnorm]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [heq]
  calc
    _ ≤ (ENNReal.ofReal (B ^ (2 : ℕ))) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (hg 2 (by decide) x) (by positivity)
    _ = ENNReal.ofReal B := by
      rw [ENNReal.ofReal_pow hB.le, ← ENNReal.rpow_natCast_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
        ENNReal.rpow_one]

private def exteriorSpin (S : Finset Site) (z : Site) (φ : Field) : ℝ :=
  if z ∈ S then 0 else φ z

private theorem exteriorSpin_bound (μ : Measure Field) (S : Finset Site) (z : Site)
    {B : ℝ≥0∞} (hB : ∀ x : Site, eLpNorm (fun φ : Field => φ x) 2 μ ≤ B) :
    eLpNorm (exteriorSpin S z) 2 μ ≤ B := by
  unfold exteriorSpin
  by_cases hz : z ∈ S
  · have he : (fun φ : Field => if z ∈ S then 0 else φ z) = 0 := by
      funext φ
      simp only [hz, ite_true, Pi.zero_apply]
    rw [he, eLpNorm_zero]
    exact zero_le
  · simpa only [hz, ite_false] using hB z

private theorem sum_bound {ι : Type*} (μ : Measure Field) (s : Finset ι) (f : ι → Field → ℝ)
    (B : ℝ≥0∞) (hf : ∀ i ∈ s, eLpNorm (f i) 2 μ ≤ B) :
    eLpNorm (fun φ => ∑ i ∈ s, f i φ) 2 μ ≤ s.card * B := by
  have he : (fun φ => ∑ i ∈ s, f i φ) = ∑ i ∈ s, f i := by
    funext φ
    exact (Finset.sum_apply φ s f).symm
  rw [he]
  refine (eLpNorm_sum_le (by norm_num : (1 : ENNReal) ≤ 2)).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hf

/-- The box generator error is bounded by the site count times the maximum boundary derivative
and the uniform moment of the exterior spins. -/
public theorem box_boundary_L2 (μ : Measure Field) (S : Finset Site) (F : Field → ℝ)
    (g : ℝ) (hF : ∀ x ∈ S, Measurable (spinPartial F x)) {B d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ x : Site, eLpNorm (fun φ : Field => φ x) 2 μ ≤ ENNReal.ofReal B)
    (hder : ∀ x ∈ S, (∃ i : Fin 4, x + unitVec i ∉ S ∨ x - unitVec i ∉ S) →
      ∀ φ, ‖spinPartial F x φ‖ ≤ d) :
    eLpNorm (fun φ =>
      (∑ x ∈ S, (spinPartial (fun ψ => spinPartial F x ψ) x φ +
        langevinDrift (criticalMass g) g (zeroExterior S φ) x * spinPartial F x φ)) -
          cylinderGenerator g S F φ) 2 μ ≤
      S.card * (ENNReal.ofReal d * (8 * ENNReal.ofReal B)) := by
  classical
  simp_rw [box_generator_difference]
  let a (x : Site) (φ : Field) := ∑ i : Fin 4,
    (exteriorSpin S (x + unitVec i) φ + exteriorSpin S (x - unitVec i) φ)
  have ha (x : Site) : eLpNorm (a x) 2 μ ≤ 8 * ENNReal.ofReal B := by
    apply (sum_bound μ Finset.univ _ (ENNReal.ofReal B + ENNReal.ofReal B) ?_).trans
    · norm_num only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      ring_nf
      exact le_rfl
    · intro i _
      exact (eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)).trans
        (add_le_add (exteriorSpin_bound μ S _ hB) (exteriorSpin_bound μ S _ hB))
  change eLpNorm (-(fun φ => ∑ x ∈ S, a x φ * spinPartial F x φ)) 2 μ ≤ _
  rw [eLpNorm_neg]
  apply sum_bound
  intro x hx
  by_cases h : ∃ i : Fin 4, x + unitVec i ∉ S ∨ x - unitVec i ∉ S
  · have he (z : Site) : Continuous (exteriorSpin S z) := by
      unfold exteriorSpin
      by_cases hz : z ∈ S
      · simp only [hz, ite_true]
        exact continuous_const
      · simp only [hz, ite_false]
        exact continuous_apply z
    have hc : Continuous (a x) := continuous_finsetSum _ fun i _ =>
      (he (x + unitVec i)).add (he (x - unitVec i))
    have hmeas := (hc.measurable.mul (hF x hx)).aestronglyMeasurable (μ := μ)
    have H : eLpNorm (fun φ => a x φ * spinPartial F x φ) 2 μ ≤
        eLpNorm (d • a x) 2 μ := by
      apply eLpNorm_mono hmeas
      intro φ
      rw [Pi.mul_apply, norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hd, mul_comm d]
      exact mul_le_mul_of_nonneg_left (hder x hx h φ) (norm_nonneg _)
    exact H.trans ((eLpNorm_const_smul_le).trans (by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hd]
      gcongr
      exact ha x))
  · have hz (φ : Field) : a x φ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hp : x + unitVec i ∈ S :=
        Classical.byContradiction fun hi => h ⟨i, Or.inl hi⟩
      have hm : x - unitVec i ∈ S :=
        Classical.byContradiction fun hi => h ⟨i, Or.inr hi⟩
      simp only [exteriorSpin, hp, hm, ite_true, add_zero]
    simp only [hz, zero_mul]
    change eLpNorm (0 : Field → ℝ) 2 μ ≤ _
    rw [eLpNorm_zero]
    exact zero_le

private theorem expTail_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ expTail t n := by
  apply tsum_nonneg
  intro k
  split_ifs <;> positivity

private theorem box_card (n : ℕ) : (box n).card = (2 * n + 1) ^ 4 := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h]

private theorem box_card_mul_geom (r : ℕ) :
    Tendsto (fun n : ℕ => ((box (n + r)).card : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hh := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 4
    (r := 1 / 2) (by norm_num)).tendsto_atTop_zero.const_mul ((3 + 2 * (r : ℝ)) ^ 4)
  rw [mul_zero] at hh
  refine Tendsto.squeeze' tendsto_const_nhds hh (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hbase : 2 * ((n : ℝ) + r) + 1 ≤ (3 + 2 * (r : ℝ)) * n := by
    nlinarith only [hn', mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr hn')]
  rw [box_card]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase 4) (by positivity)

/-- Factorial boundary decay makes the generator error vanish in (L^2(mu)), even with the
volume of the box used as an upper bound for the number of boundary sites. -/
public theorem box_boundary_L2_tendsto (μ : Measure Field) (F : ℕ → Field → ℝ)
    (g t C B : ℝ) (ht : 0 ≤ t) (hC : 0 ≤ C) (hB0 : 0 ≤ B) (r : ℕ)
    (hB : ∀ x : Site, eLpNorm (fun φ : Field => φ x) 2 μ ≤ ENNReal.ofReal B)
    (hc : ∀ n x, x ∈ box (n + r) → Measurable (spinPartial (F n) x))
    (hder : ∀ n x, x ∈ box (n + r) →
      (∃ i : Fin 4, x + unitVec i ∉ box (n + r) ∨ x - unitVec i ∉ box (n + r)) →
        ∀ φ, ‖spinPartial (F n) x φ‖ ≤ C * expTail t n) :
    Tendsto (fun n : ℕ =>
      let S := box (n + r)
      eLpNorm (fun φ =>
        (∑ x ∈ S, (spinPartial (fun ψ => spinPartial (F n) x ψ) x φ +
          langevinDrift (criticalMass g) g (zeroExterior S φ) x * spinPartial (F n) x φ)) -
            cylinderGenerator g S (F n) φ) 2 μ) atTop (𝓝 0) := by
  have hlim := (box_card_mul_geom r).const_mul (C * Real.exp (16 * t) * (8 * B))
  rw [mul_zero] at hlim
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  refine Tendsto.squeeze tendsto_const_nhds hlim' (fun _ => zero_le) fun n => ?_
  have htail := expTail_le_geom ht n
  have htn := expTail_nonneg ht n
  refine (box_boundary_L2 μ (box (n + r)) (F n) g (hc n) (mul_nonneg hC htn) hB (hder n)).trans ?_
  have hbound : C * expTail t n ≤ C * Real.exp (16 * t) * (1 / 2 : ℝ) ^ n := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left htail hC
  have he (d : ℝ) (hd : 0 ≤ d) :
      ((box (n + r)).card : ℝ≥0∞) * (ENNReal.ofReal d * (8 * ENNReal.ofReal B)) =
        ENNReal.ofReal (((box (n + r)).card : ℝ) * (d * (8 * B))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul hd, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  rw [he _ (mul_nonneg hC htn)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((box (n + r)).card : ℝ) * ((C * Real.exp (16 * t) * (1 / 2 : ℝ) ^ n) * (8 * B)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem mem_box_iff {r : ℕ} {x : Site} :
    x ∈ box r ↔ ∀ i, -(r : ℤ) ≤ x i ∧ x i ≤ r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

/-- A larger centered box contains the smaller one. -/
public theorem box_mem_add {r : ℕ} {x : Site} (h : x ∈ box r) (ρ : ℕ) :
    x ∈ box (ρ + r) := by
  rw [mem_box_iff] at h ⊢
  intro i
  have hh := h i
  omega

private theorem boundary_dist {r ρ : ℕ} {x y : Site} (hx : x ∈ box r)
    (hy : ∃ j : Fin 4, y + unitVec j ∉ box (ρ + r) ∨ y - unitVec j ∉ box (ρ + r)) :
    ρ ≤ siteDistOne x y := by
  by_contra h
  have hlt : siteDistOne x y < ρ := Nat.lt_of_not_ge h
  have hi (i : Fin 4) : (x i - y i).natAbs < ρ :=
    (Finset.single_le_sum (f := fun j : Fin 4 => (x j - y j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_lt hlt
  have hy' (i : Fin 4) : -((ρ + r : ℕ) : ℤ) < y i ∧ y i < (ρ + r : ℕ) := by
    have hh := mem_box_iff.mp hx i
    have hd := hi i
    omega
  obtain ⟨j, hj⟩ := hy
  have hunit (i : Fin 4) : 0 ≤ unitVec j i ∧ unitVec j i ≤ 1 := by
    unfold unitVec
    by_cases h : i = j <;> simp [h]
  have hplus : y + unitVec j ∈ box (ρ + r) := mem_box_iff.mpr fun i => by
    simp only [Pi.add_apply]
    have h₁ := hy' i
    have h₂ := hunit i
    omega
  have hminus : y - unitVec j ∈ box (ρ + r) := mem_box_iff.mpr fun i => by
    simp only [Pi.sub_apply]
    have h₁ := hy' i
    have h₂ := hunit i
    omega
  exact hj.elim (fun h => h hplus) (fun h => h hminus)

/-- The truncated box expectations in line 4493 have vanishing boundary error, as used in line 4499. -/
public theorem box_test_boundary_vanishes (hwalk : WalkBounds.Stmt)
    (μ : Measure Field) {g : ℝ} (hg : 0 ≤ g) {n : ℕ}
    (r : ℕ) (s : Fin n → Site) (hs : ∀ i, s i ∈ box r)
    (ν : ∀ ρ : ℕ, Measure (PathSpace (BoxE (box (ρ + r)))))
    [∀ ρ, IsProbabilityMeasure (ν ρ)]
    (f : (Fin n → ℝ) →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) {T B : ℝ}
    (hT : 0 ≤ T) (hB0 : 0 ≤ B)
    (hB : ∀ x : Site, eLpNorm (fun φ : Field => φ x) 2 μ ≤ ENNReal.ofReal B) :
    Tendsto (fun ρ : ℕ =>
      let S := box (ρ + r)
      let F := boxTest (criticalMass g) g hg (fun i => ⟨s i, box_mem_add (hs i) ρ⟩) (ν ρ) f T
      eLpNorm (fun φ =>
        (∑ x ∈ S, (spinPartial (fun ψ => spinPartial F x ψ) x φ +
          langevinDrift (criticalMass g) g (zeroExterior S φ) x * spinPartial F x φ)) -
            cylinderGenerator g S F φ) 2 μ) atTop (𝓝 0) := by
  let C := (L : ℝ) * Real.exp (|criticalMass g| * T) * T
  have hC : 0 ≤ C := by unfold C; positivity
  let s' (ρ : ℕ) (i : Fin n) : box (ρ + r) := ⟨s i, box_mem_add (hs i) ρ⟩
  let F (ρ : ℕ) := boxTest (criticalMass g) g hg (s' ρ) (ν ρ) f T
  refine box_boundary_L2_tendsto μ F g T C B hT hC hB0 r hB ?_ ?_
  · intro ρ y hy
    exact box_test_partial_measurable (criticalMass g) g hg (s' ρ) (ν ρ) f T ⟨y, hy⟩
  · intro ρ y hy hd φ
    exact box_test_partial_bound hwalk hg (s' ρ) ⟨y, hy⟩ (ν ρ) f hf
      (fun i => boundary_dist (hs i) hd) hT φ

end Phi44.Proofs.Generator
