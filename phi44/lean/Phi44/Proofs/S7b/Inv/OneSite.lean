module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Defs.S7.Capacity
import Phi44.Proofs.S7b.Inv.Coercivity
import Phi44.Proofs.S7b.Inv.Source
import Phi44.Proofs.S7b.Inv.Energy
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.HsInv.Coercivity
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The squared-norm estimate for a transfer column (paper, lines 1302–1306). -/

open MeasureTheory Finset
open scoped Matrix ENNReal ContDiff

namespace Phi44.Proofs

open HsBl

private theorem inv_hessian_entry_bound {X : Type} [Fintype X] [DecidableEq X]
    {W : (X → ℝ) → ℝ} (hW : HasBoundedHigherDerivs W) :
    ∃ B, ∀ z i j, |sitePartial i (sitePartial j W) z| ≤ B := by
  obtain ⟨B, hB⟩ := hW.bounded 2 le_rfl
  refine ⟨B, fun z i j => ?_⟩
  have hh := (iteratedFDeriv ℝ 2 W z).le_opNorm ![Pi.single i 1, Pi.single j 1]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
  rw [← gibbs_secondPartial (hW.contDiff.of_le (by simp))] at hh
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single,
    norm_one, mul_one, Real.norm_eq_abs] at hh
  exact hh.trans (hB z)

private theorem inv_eLpNorm_two_eq {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ z, f z ^ 2 ∂μ)) := by
  have hs := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hnn : 0 ≤ ∫ z, f z ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  have hei (z : X) : ‖f z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (f z ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (show (0 : ℝ) ≤ 2 by norm_num)]
    congr 1
    change ‖f z‖ ^ (↑(2 : ℕ) : ℝ) = _
    rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  simp_rw [hei]
  rw [← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun z => sq_nonneg (f z)),
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]

private theorem inv_holder {X : Type} [Fintype X] (v g : X → ℝ) :
    ∑ i, v i * g i ≤ (Real.sqrt (Real.sqrt (∑ i, v i ^ 4))) *
      (∑ i, |g i| ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset X))
    (f := fun i => |v i|) (g := fun i => |g i|) hpq
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  have he (i) : |v i| ^ (4 : ℝ) = v i ^ (4 : ℕ) := by
    change |v i| ^ (↑(4 : ℕ) : ℝ) = _
    rw [Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  simp_rw [he] at hh
  have hroot : Real.sqrt (Real.sqrt (∑ i, v i ^ 4)) = (∑ i, v i ^ 4) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hroot, show (3 / 4 : ℝ) = 1 / (4 / 3) by norm_num]
  exact (sum_le_sum fun i _ => (le_abs_self _).trans_eq (abs_mul _ _)).trans hh

private theorem inv_weighted_column_test {X Y : Type} [Fintype X] [DecidableEq X]
    {W : (X → ℝ) → ℝ} {T : X → Y → ℝ} {J : (X → ℝ) → X → Y → ℝ}
    (hW : HasBoundedHigherDerivs W) (hμ : IsProbabilityMeasure (gibbsLaw W))
    (hJ : IsTransferMatrix W T J) (y : Y) (ρ : X → ℝ) :
    (∀ i, Integrable (fun z => ρ i ^ 2 * (J z i y * scalarOperator W (fun w => J w i y) z))
      (gibbsLaw W)) ∧
    0 ≤ ∫ z, ∑ i, ρ i ^ 2 * (J z i y * scalarOperator W (fun w => J w i y) z) ∂gibbsLaw W := by
  let := hμ
  let u (z : X → ℝ) (i : X) := J z i y
  let A (z : X → ℝ) (i j : X) := sitePartial i (sitePartial j W) z
  have hu (i : X) := hJ.memLp i y
  have hsplit (i : X) : scalarOperator W (fun w => u w i) =
      fun z => T i y - ∑ j, A z i j * u z j := by
    funext z
    have hh := hJ.equation y z (fun _ => i)
    simp only [hsOperator, Fin.sum_univ_one, Function.update_self] at hh
    change scalarOperator W (fun w => u w i) z + ∑ j, A z i j * u z j = T i y at hh
    exact eq_sub_iff_add_eq.mpr hh
  obtain ⟨B, hB⟩ := inv_hessian_entry_bound hW
  have hA (i j : X) : MemLp (fun z => A z i j * u z j) 2 (gibbsLaw W) := by
    have hc := (contDiff_sitePartial i (contDiff_sitePartial j hW.contDiff)).continuous
    refine ((hu j).norm.const_mul B).mono' (hc.mul (hJ.contDiff j y).continuous).aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    change ‖A z i j * u z j‖ ≤ B * ‖u z j‖
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB z i j) (abs_nonneg _)
  have hL (i : X) : MemLp (scalarOperator W (fun w => u w i)) 2 (gibbsLaw W) := by
    rw [hsplit]
    exact (memLp_const (T i y)).sub (memLp_finsetSum _ fun j _ => hA i j)
  have henergy (i : X) :=
    inv_scalar_energy hW.contDiff (hJ.contDiff i y) (hu i) (hL i)
  have hi (i : X) : Integrable (fun z => ρ i ^ 2 * (u z i * scalarOperator W (fun w => u w i) z))
      (gibbsLaw W) := ((hu i).integrable_mul (hL i)).const_mul _
  have henergy_eq :
      (∫ z, ∑ i, ρ i ^ 2 * (u z i * scalarOperator W (fun w => u w i) z) ∂gibbsLaw W) =
        ∑ i, ρ i ^ 2 * ∫ z, ∑ j, sitePartial j (fun w => u w i) z ^ 2 ∂gibbsLaw W := by
    rw [integral_finsetSum _ fun i _ => hi i]
    exact sum_congr rfl fun i _ => by rw [integral_const_mul, (henergy i).2]
  refine ⟨hi, ?_⟩
  change 0 ≤ ∫ z, ∑ i, ρ i ^ 2 * (u z i * scalarOperator W (fun w => u w i) z) ∂gibbsLaw W
  rw [henergy_eq]
  exact sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- The transfer bound from the pointwise conjugated Hessian and Sobolev estimates. -/
public theorem inv_oneSite {b n : ℕ} [NeZero b] [NeZero n] (hb : Odd b)
    {V : TorusField (b * n) → ℝ} (p : TorusField n)
    (hV : HasBoundedHigherDerivs V) (hμ : IsProbabilityMeasure (conditionalLaw b V p))
    {c S c₀ ζ : ℝ} (hc : 0 < c) (hS : 0 < S) (hc₀ : c₀ ≤ 1) (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1)
    (hco : ∀ ρ : TorusField (b * n), IsMultiplier b c₀ ζ ρ → ∀ φ f : TorusField (b * n),
        c * (f ⬝ᵥ ((-laplacian (b * n) +
            ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)) *ᵥ f)) ≤
        (fun x => ρ x * f x) ⬝ᵥ ((hessian V φ + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ fun x => f x / ρ x))
    (hc₀₀ : 0 ≤ c₀)
    (hSob : ∀ f : TorusField (b * n), Real.sqrt (∑ z, f z ^ 4) ≤
        S * (f ⬝ᵥ ((-laplacian (b * n) +
          ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)) *ᵥ f)))
    {J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    (hJ : IsTransfer b V p J) (x : TorusSite (b * n)) (y : TorusSite n) :
    eLpNorm (fun φ => J φ x y) 2 (conditionalLaw b V p) ≤
      ENNReal.ofReal (((Real.exp (4 / 3) * 8202) ^ (3 / 4 : ℝ) * S / c) *
        (b : ℝ) ^ (-ζ) * Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) := by
  let W := conditionalPotential b V p
  let μ := gibbsLaw W
  let X := TorusSite (b * n)
  have : IsProbabilityMeasure μ := hμ
  let ρ := invSiteWeight b c₀ ζ x y
  let K := (Real.exp (4 / 3) * 8202) ^ (3 / 4 : ℝ)
  let u (φ : TorusField (b * n)) (i : X) := J φ i y
  let v (φ : TorusField (b * n)) (i : X) := ρ i * u φ i
  let A (φ : TorusField (b * n)) (i j : X) := sitePartial i (sitePartial j W) φ
  let g (i : X) := ρ i * (blockAvg b n)ᵀ i y
  let a (φ : TorusField (b * n)) := Real.sqrt (Real.sqrt (∑ i, v φ i ^ 4))
  let D (φ : TorusField (b * n)) := ∑ i, ρ i ^ 2 * (u φ i * scalarOperator W (fun z => u z i) φ)
  let R (φ : TorusField (b * n)) := ∑ i, v φ i * g i
  have hW := shift_conditional_bounded hV p
  have hρ (i : X) : 0 < ρ i := invSiteWeight_pos c₀ ζ x y i
  have hJ' : IsTransferMatrix W (blockAvg b n)ᵀ J := hJ
  have hv (i : X) : MemLp (fun φ => v φ i) 2 μ := (hJ'.memLp i y).const_mul _
  have hvsq (i : X) : Integrable (fun φ => v φ i ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hv i).aestronglyMeasurable).mp (hv i)
  have hD' := inv_weighted_column_test hW (show IsProbabilityMeasure μ from hμ) hJ' y ρ
  have hD : Integrable D μ := integrable_finsetSum _ fun i _ => hD'.1 i
  have hR : Integrable R μ := integrable_finsetSum _ fun i _ =>
    ((hv i).integrable (by norm_num)).mul_const (g i)
  have heq (φ : TorusField (b * n)) :
      R φ - D φ = ∑ i, ∑ j, ρ i ^ 2 * u φ i * A φ i j * u φ j := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hh := hJ'.equation y φ (fun _ => i)
    simp only [hsOperator, Fin.sum_univ_one, Function.update_self] at hh
    change scalarOperator W (fun z => u z i) φ + ∑ j, A φ i j * u φ j =
      (blockAvg b n)ᵀ i y at hh
    dsimp only [v, g]
    rw [← hh, show (∑ j, ρ i ^ 2 * u φ i * A φ i j * u φ j) =
      (ρ i ^ 2 * u φ i) * ∑ j, A φ i j * u φ j by simp only [mul_sum, mul_assoc]]
    ring
  have hco' (φ : TorusField (b * n)) :
      (c / S) * a φ ^ 2 ≤ R φ - D φ := by
    have hs := hSob (v φ)
    have h := hco ρ (invSiteWeight_isMultiplier hc₀₀ hζ₀ x y) φ (v φ)
    have hs' : a φ ^ 2 = Real.sqrt (∑ i, v φ i ^ 4) := Real.sq_sqrt (Real.sqrt_nonneg _)
    rw [hs']
    have hbound := mul_le_mul_of_nonneg_left hs (div_nonneg hc.le hS.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hS.ne'] at hbound
    refine hbound.trans (h.trans_eq ?_)
    rw [heq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← inv_conditional_secondPartial (hV.contDiff.of_le (by simp)) p]
    change ρ i * (ρ i * u φ i) * (A φ i j * (ρ j * u φ j / ρ j)) = _
    rw [mul_comm (ρ j), mul_div_cancel_right₀ _ (hρ j).ne']
    ring
  have hsite (φ : TorusField (b * n)) : v φ x ^ 2 ≤ a φ ^ 2 := by
    rw [show a φ ^ 2 = Real.sqrt (∑ i, v φ i ^ 4) from Real.sq_sqrt (Real.sqrt_nonneg _)]
    apply (Real.le_sqrt (sq_nonneg _) (by positivity)).2
    rw [← pow_mul]
    exact single_le_sum (f := fun i => v φ i ^ 4) (fun _ _ => by positivity) (mem_univ x)
  have hacont : Continuous a :=
    (continuous_finsetSum _ fun i _ => ((hJ'.contDiff i y).continuous.const_mul (ρ i)).pow 4).sqrt.sqrt
  have hA : Integrable (fun φ => a φ ^ 2) μ := by
    refine (integrable_finsetSum (univ : Finset X) fun i _ => hvsq i).mono' (hacont.pow 2).aestronglyMeasurable ?_
    apply ae_of_all
    intro φ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hs : (∑ i, v φ i ^ 4) ≤ (∑ i, v φ i ^ 2) ^ 2 := by
      simpa only [← pow_mul] using
        (sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset X)) (f := fun i => v φ i ^ 2) fun _ _ => sq_nonneg _)
    rw [show a φ ^ 2 = Real.sqrt (∑ i, v φ i ^ 4) from Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (sum_nonneg fun _ _ => sq_nonneg _))
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hRbound (φ : TorusField (b * n)) : R φ ≤ a φ * K :=
    (inv_holder (v φ) g).trans (mul_le_mul_of_nonneg_left
      (inv_weighted_source_bound hb hc₀ hζ x y) (Real.sqrt_nonneg _))
  let t := c / S
  have ht : 0 < t := div_pos hc hS
  have hfirst : t * (∫ φ, a φ ^ 2 ∂μ) ≤ ∫ φ, R φ ∂μ := by
    rw [← integral_const_mul]
    exact (integral_mono (hA.const_mul _) (hR.sub hD) hco').trans
      (by
        change (∫ φ, R φ - D φ ∂μ) ≤ _
        rw [integral_sub hR hD]
        exact sub_le_self _ hD'.2)
  have hsecond : (∫ φ, R φ ∂μ) ≤ (t / 2) * (∫ φ, a φ ^ 2 ∂μ) + K ^ 2 / (2 * t) := by
    have hconst : (∫ _ : TorusField (b * n), K ^ 2 / (2 * t) ∂μ) = K ^ 2 / (2 * t) := by
      simp [integral_const, Measure.real]
    rw [← integral_const_mul, ← hconst, ← integral_add (hA.const_mul _) (integrable_const _)]
    refine integral_mono hR ((hA.const_mul _).add (integrable_const _)) fun φ => (hRbound φ).trans ?_
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * t by positivity)).mp
    rw [mul_add, mul_div_cancel₀ _ (by positivity : 2 * t ≠ 0)]
    nlinarith only [sq_nonneg (t * a φ - K)]
  have hA' : (∫ φ, a φ ^ 2 ∂μ) ≤ (K / t) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (hfirst.trans hsecond) ht.le
    have hmul : t * ((t / 2) * (∫ φ, a φ ^ 2 ∂μ) + K ^ 2 / (2 * t)) =
        (t ^ 2 * (∫ φ, a φ ^ 2 ∂μ) + K ^ 2) / 2 := by field_simp [ht.ne']
    rw [hmul] at hh
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos ht 2)).mpr
    nlinarith only [hh]
  have hu := hJ'.memLp x y
  have huSq := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hpoint : ρ x ^ 2 * (∫ φ, u φ x ^ 2 ∂μ) ≤ (K / t) ^ 2 := by
    refine le_trans ?_ hA'
    rw [← integral_const_mul]
    refine integral_mono (huSq.const_mul _) hA fun φ => ?_
    rw [← mul_pow]
    exact hsite φ
  have hr : Real.sqrt (∫ φ, u φ x ^ 2 ∂μ) ≤ (K / t) / ρ x := by
    have hI : 0 ≤ ∫ φ, u φ x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    apply (le_div_iff₀ (hρ x)).2
    have h := Real.sqrt_le_sqrt hpoint
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hρ x).le,
      Real.sqrt_sq (div_nonneg hK ht.le)] at h
    simpa only [mul_comm (ρ x)] using h
  have hρinv : (ρ x)⁻¹ ≤ (b : ℝ) ^ (-ζ) * Real.exp (-c₀ * torusDist x (scaleSite b y) / b) := by
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    change (Real.exp _ * (1 + b / (1 + torusDist x x)) ^ ζ)⁻¹ ≤ _
    rw [coercive_dist_self, add_zero, div_one, mul_inv, ← Real.exp_neg, Real.rpow_neg hb'.le,
      show -(c₀ * torusDist x (scaleSite b y) / b) =
        -c₀ * torusDist x (scaleSite b y) / b by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (Real.rpow_pos_of_pos hb' _) (Real.rpow_le_rpow hb'.le (le_add_of_nonneg_left zero_le_one) hζ₀))
      (Real.exp_nonneg _)
  change eLpNorm (fun φ => u φ x) 2 μ ≤ _
  rw [inv_eLpNorm_two_eq (show MemLp (fun φ => u φ x) 2 μ from hu)]
  apply ENNReal.ofReal_le_ofReal
  refine hr.trans ?_
  rw [div_eq_mul_inv]
  calc
    _ ≤ (K / t) * ((b : ℝ) ^ (-ζ) * Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) :=
      mul_le_mul_of_nonneg_left hρinv (div_nonneg hK ht.le)
    _ = _ := by dsimp [t, K]; field_simp [hS.ne', hc.ne']

end Phi44.Proofs
