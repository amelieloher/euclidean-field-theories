module

public import Phi44.Proofs.P1.OU.CellVolume
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tails of sampled Schwartz weights

A comparison with the integrable continuum weight `(1 + |y|)⁻⁵`
controls the omitted lattice samples uniformly at scales `R ≥ 1`.
This supplies the spatial cutoff estimate for paper line 4987.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs

private noncomputable def ou_samplePoint (R : ℝ) (x : Site) : Space :=
  R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ))

private theorem ou_sample_cell_dist {R : ℝ} (hR : 1 ≤ R) {x : Site} {y : Space}
    (hy : floorSite R y = x) : ‖y - ou_samplePoint R x‖ ≤ 2 := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hc (i : Fin 4) : |(y - ou_samplePoint R x) i| ≤ 1 := by
    have he : (x i : ℝ) = (⌊R * y i⌋ : ℝ) := by
      exact congrArg (fun z : Site => (z i : ℝ)) hy.symm
    rw [PiLp.sub_apply]
    change |y i - R⁻¹ * (x i : ℝ)| ≤ 1
    rw [← div_eq_inv_mul, abs_le]
    constructor
    · have h := Int.floor_le (R * y i)
      have hd : (x i : ℝ) / R ≤ y i := (div_le_iff₀ hp).mpr (by rw [he, mul_comm (y i) R]; exact h)
      linarith only [hd]
    · have h := Int.lt_floor_add_one (R * y i)
      have hd : y i - (x i : ℝ) / R ≤ R⁻¹ := by
        rw [← one_div]
        apply (le_div_iff₀ hp).mpr
        rw [sub_mul, div_mul_cancel₀ _ hp.ne', he, mul_comm (y i) R]
        linarith only [h]
      have hInv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      exact hd.trans hInv
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      (sq_le_sq.mpr ((hc i).trans_eq (abs_one.symm))).trans_eq (one_pow _)
    _ = _ := by norm_num

private theorem ou_sample_outside {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    {x : Site} (hx : x ∉ box ⌊a * R⌋₊) : a ≤ ‖ou_samplePoint R x‖ := by
  by_contra! h
  apply hx
  rw [box, Fintype.mem_piFinset]
  intro i
  have hcoord : |(x i : ℝ)| / R ≤ ‖ou_samplePoint R x‖ := by
    have hh := PiLp.norm_apply_le (ou_samplePoint R x) i
    change ‖R⁻¹ * (x i : ℝ)‖ ≤ _ at hh
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul] using hh
  have hlt : |(x i : ℝ)| < a * R := (div_lt_iff₀ hR).mp (hcoord.trans_lt h)
  have hn : (x i).natAbs ≤ ⌊a * R⌋₊ := by
    rw [Nat.le_floor_iff (mul_nonneg ha hR.le), Nat.cast_natAbs, Int.cast_abs]
    exact hlt.le
  rw [Finset.mem_Icc, ← abs_le]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hn

/-- The nonnegative weights in (e.ΘR) are summable, and those outside
`box ⌊aR⌋` have sum at most `C/(1+a)`, uniformly in `R ≥ 1`. -/
public theorem ou_sampled_bracket_weight_tail (h : SchwartzTestFn) :
    ∃ C ≥ (0 : ℝ), ∀ R ≥ (1 : ℝ),
      let w := fun x : Site => (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2
      Summable w ∧ ∀ a ≥ (0 : ℝ), (∑' x : Site, if x ∈ box ⌊a * R⌋₊ then 0 else w x) ≤ C / (1 + a) := by
  classical
  let G := fun y : Space => ((1 + ‖y‖) ^ 5)⁻¹
  have hGpos (y : Space) : 0 ≤ G y := by unfold G; positivity
  have hG : Integrable G := by
    have he (y : Space) : G y = (1 + ‖y‖) ^ (-(5 : ℝ)) := by
      unfold G
      rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [show G = (fun y : Space => (1 + ‖y‖) ^ (-(5 : ℝ))) from funext he]
    apply integrable_one_add_norm
    norm_num [finrank_euclideanSpace_fin]
  let B := 2 ^ 3 * (Finset.Iic ((3, 0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) h
  have hB (y : Space) : (1 + ‖y‖) ^ 3 * |h y| ≤ B := by
    have he := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (3, 0)) (k := 3) (n := 0) le_rfl le_rfl h y
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using he
  let C := (3 : ℝ) ^ 5 * B ^ 2 * ∫ y, G y
  refine ⟨C, by dsimp [C]; exact mul_nonneg (by positivity) (integral_nonneg hGpos), ?_⟩
  intro R hR w
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hw (x : Site) : 0 ≤ w x := by unfold w; positivity
  let cell := fun x : Site => floorSite R ⁻¹' {x}
  have hm (x : Site) : MeasurableSet (cell x) := by
    have hMeas : Measurable (floorSite R) := by
      apply Measurable.of_eval
      intro i
      exact Int.measurable_floor.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable
    exact hMeas (measurableSet_singleton x)
  have hd : Pairwise (Function.onFun Disjoint cell) := by
    intro x x' hne
    refine disjoint_left.2 fun y h₁ h₂ => hne ?_
    exact h₁.symm.trans h₂
  have hc : (⋃ x, cell x) = univ := by ext y; simp [cell]
  have hsum : HasSum (fun x => ∫ y in cell x, G y) (∫ y, G y) := by
    have he := hasSum_integral_iUnion hm hd (μ := volume) (f := G) hG.integrableOn
    rwa [hc, Measure.restrict_univ] at he
  have hcomp (a : ℝ) (ha : 0 ≤ a) (x : Site) (hx : a ≤ ‖ou_samplePoint R x‖) :
      w x ≤ ((3 : ℝ) ^ 5 * B ^ 2 / (1 + a)) * ∫ y in cell x, G y := by
    let z := ou_samplePoint R x
    have hB₀ : 0 ≤ B := (mul_nonneg (by positivity) (abs_nonneg _)).trans (hB z)
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + ‖z‖) ^ 3 * |h z|) (hB z) 2
    have hwz : (h z) ^ 2 ≤ B ^ 2 / ((1 + a) * (1 + ‖z‖) ^ 5) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ (h z) ^ 2 * ((1 + ‖z‖) * (1 + ‖z‖) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (add_le_add_right hx _) (by positivity)) (by positivity)
        _ = ((1 + ‖z‖) ^ 3 * |h z|) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ _ := hsq
    have hpw (y : Space) (hy : y ∈ cell x) :
        (h z) ^ 2 ≤ ((3 : ℝ) ^ 5 * B ^ 2 / (1 + a)) * G y := by
      have hz := ou_sample_cell_dist hR (show floorSite R y = x from hy)
      change ‖y - z‖ ≤ 2 at hz
      have hTriangle : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
      have hzy : 1 + ‖y‖ ≤ 3 * (1 + ‖z‖) := by linarith only [hz, hTriangle, norm_nonneg z]
      have hpowers := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖y‖) hzy 5
      have he : B ^ 2 / ((1 + a) * (1 + ‖z‖) ^ 5) ≤
          ((3 : ℝ) ^ 5 * B ^ 2 / (1 + a)) * G y := by
        unfold G
        rw [← div_eq_mul_inv, div_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [mul_pow] at hpowers
        calc
          _ ≤ (1 + a) * B ^ 2 * ((3 : ℝ) ^ 5 * (1 + ‖z‖) ^ 5) := by
            rw [← mul_assoc, mul_comm (B ^ 2) (1 + a)]
            exact mul_le_mul_of_nonneg_left hpowers (by positivity)
          _ = _ := by ring
      exact hwz.trans he
    have hvol : (volume.restrict (cell x)).real univ = (R⁻¹) ^ 4 := by
      rw [Measure.real, Measure.restrict_apply_univ, ou_volume_cell hp, ENNReal.toReal_ofReal (by positivity)]
    calc
      w x = ∫ y in cell x, (h z) ^ 2 := by rw [integral_const, hvol]; rfl
      _ ≤ ∫ y in cell x, ((3 : ℝ) ^ 5 * B ^ 2 / (1 + a)) * G y :=
        setIntegral_mono_on
          (integrableOn_const (by rw [show cell x = floorSite R ⁻¹' {x} from rfl, ou_volume_cell hp]; finiteness))
          (hG.const_mul _).integrableOn (hm x) hpw
      _ = _ := integral_const_mul _ _
  have hDom (J : Finset Site) (a : ℝ) (ha : 0 ≤ a) (hJ : ∀ x ∈ J, a ≤ ‖ou_samplePoint R x‖) :
      ∑ x ∈ J, w x ≤ C / (1 + a) := by
    calc
      _ ≤ ∑ x ∈ J, ((3 : ℝ) ^ 5 * B ^ 2 / (1 + a)) * ∫ y in cell x, G y :=
        Finset.sum_le_sum fun x hx => hcomp a ha x (hJ x hx)
      _ ≤ ((3 : ℝ) ^ 5 * B ^ 2 / (1 + a)) * ∫ y, G y := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_hasSum J (fun x _ => integral_nonneg hGpos) hsum)
          (by positivity)
      _ = _ := by unfold C; ring
  refine ⟨summable_of_sum_le hw (fun J => hDom J 0 le_rfl fun _ _ => norm_nonneg _), ?_⟩
  intro a ha
  apply Real.tsum_le_of_sum_le
  · intro x
    change 0 ≤ (if x ∈ box ⌊a * R⌋₊ then 0 else w x)
    split <;> first | exact le_rfl | exact hw x
  · intro J
    have he := hDom (J.filter fun x => x ∉ box ⌊a * R⌋₊) a ha
      (fun x hx => ou_sample_outside hp ha (Finset.mem_filter.mp hx).2)
    rw [Finset.sum_filter] at he
    simpa only [ite_not] using he

end Phi44.Proofs
