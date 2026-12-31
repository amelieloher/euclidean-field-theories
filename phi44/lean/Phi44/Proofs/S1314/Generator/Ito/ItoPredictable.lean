module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Predictable sums in the quadratic Itô term

The centered products of independent noise increments enter the quadratic
term in the Itô expansion at paper line 4993. Summable second-moment bounds
make their left-point weighted sums vanish almost surely.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.Generator.Ito

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

private theorem ou_predictable_indep (ℱ : Filtration ℕ m)
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Indep (ℱ j) ((borel ℝ).comap (Y j)) μ)
    {j : ℕ} {a : Ω → ℝ} (ha : Measurable[ℱ j] a) : IndepFun a (Y j) μ :=
  indep_of_indep_of_le_left (hY j) ha.comap_le

/-- The second moment of a predictable sum of independent, centered innovations.
The one-step measurability of each innovation puts earlier summands in the past of later ones. -/
public theorem ou_predictable_sum_energy [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    (a Y : ℕ → Ω → ℝ) (ha : ∀ j, Measurable[ℱ j] (a j))
    (hYm : ∀ j, Measurable[ℱ (j + 1)] (Y j))
    (hY : ∀ j, Indep (ℱ j) ((borel ℝ).comap (Y j)) μ)
    (ha₂ : ∀ j, MemLp (a j) 2 μ) (hY₂ : ∀ j, MemLp (Y j) 2 μ)
    (hY₀ : ∀ j, ∫ ω, Y j ω ∂μ = 0) (N : ℕ) :
    MemLp (fun ω => ∑ j ∈ range N, a j ω * Y j ω) 2 μ ∧
    (∫ ω, (∑ j ∈ range N, a j ω * Y j ω) ^ 2 ∂μ) =
      ∑ j ∈ range N, (∫ ω, a j ω ^ 2 ∂μ) * (∫ ω, Y j ω ^ 2 ∂μ) := by
  let Z (j : ℕ) (ω : Ω) : ℝ := a j ω * Y j ω
  have hmZ (j : ℕ) : Measurable[ℱ (j + 1)] (Z j) :=
    ((ha j).mono (ℱ.mono (Nat.le_succ j)) le_rfl).mul (hYm j)
  have hZ₂ (j : ℕ) : MemLp (Z j) 2 μ := by
    refine (memLp_two_iff_integrable_sq ((hmZ j).mono (ℱ.le _) le_rfl).aestronglyMeasurable).2 ?_
    have hi := (ou_predictable_indep ℱ hY (ha j)).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2)
    have hprod := hi.integrable_mul (ha₂ j).integrable_sq (hY₂ j).integrable_sq
    change Integrable (fun ω => a j ω ^ 2 * Y j ω ^ 2) μ at hprod
    simpa only [Z, mul_pow] using hprod
  have hdiag (j : ℕ) :
      (∫ ω, Z j ω ^ 2 ∂μ) = (∫ ω, a j ω ^ 2 ∂μ) * (∫ ω, Y j ω ^ 2 ∂μ) := by
    have hi := (ou_predictable_indep ℱ hY (ha j)).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2)
    simpa only [Z, mul_pow, Function.comp_apply, id_eq] using
      hi.integral_fun_mul_eq_mul_integral (ha₂ j).integrable_sq.aestronglyMeasurable
        (hY₂ j).integrable_sq.aestronglyMeasurable
  have hcross (i j : ℕ) (hij : i < j) : (∫ ω, Z i ω * Z j ω ∂μ) = 0 := by
    have hb : Measurable[ℱ j] (fun ω => Z i ω * a j ω) :=
      ((hmZ i).mono (ℱ.mono hij) le_rfl).mul (ha j)
    have hind := ou_predictable_indep ℱ hY hb
    simp only [Z] at hind
    calc
      (∫ ω, Z i ω * Z j ω ∂μ) = ∫ ω, (Z i ω * a j ω) * Y j ω ∂μ := by
        simp only [Z, mul_assoc]
      _ = (∫ ω, Z i ω * a j ω ∂μ) * (∫ ω, Y j ω ∂μ) :=
        hind.integral_fun_mul_eq_mul_integral ((hb.mono (ℱ.le _) le_rfl).aestronglyMeasurable)
          (hY₂ j).aestronglyMeasurable
      _ = 0 := by rw [hY₀, mul_zero]
  change MemLp (fun ω => ∑ j ∈ range N, Z j ω) 2 μ ∧ _
  induction N with
  | zero => simp
  | succ N ih =>
    let S (ω : Ω) := ∑ j ∈ range N, Z j ω
    have hS : MemLp S 2 μ := ih.1
    have hSZ : Integrable (fun ω => S ω * Z N ω) μ := hS.integrable_mul (hZ₂ N)
    have hzero : (∫ ω, S ω * Z N ω ∂μ) = 0 := by
      simp only [S, sum_mul]
      rw [integral_finsetSum (f := fun j ω => Z j ω * Z N ω) _
        (fun j _ => (hZ₂ j).integrable_mul (hZ₂ N))]
      exact sum_eq_zero fun j hj => hcross j N (mem_range.mp hj)
    simp only [sum_range_succ]
    refine ⟨hS.add (hZ₂ N), ?_⟩
    change (∫ ω, (S ω + Z N ω) ^ 2 ∂μ) = _
    calc
      (∫ ω, (S ω + Z N ω) ^ 2 ∂μ) =
          ∫ ω, (S ω ^ 2 + 2 * (S ω * Z N ω)) + Z N ω ^ 2 ∂μ := by
        congr 1
        funext ω
        ring
      _ = (∫ ω, S ω ^ 2 ∂μ) + (2 * ∫ ω, S ω * Z N ω ∂μ) + ∫ ω, Z N ω ^ 2 ∂μ := by
        have h1 : Integrable (fun ω => S ω ^ 2 + 2 * (S ω * Z N ω)) μ :=
          hS.integrable_sq.add (hSZ.const_mul 2)
        rw [integral_add h1 (hZ₂ N).integrable_sq,
          integral_add hS.integrable_sq (hSZ.const_mul 2), integral_const_mul]
      _ = _ := by
        rw [hzero, mul_zero, add_zero, hdiag]
        exact congrArg (· + (∫ ω, a N ω ^ 2 ∂μ) * (∫ ω, Y N ω ^ 2 ∂μ)) ih.2


private theorem ou_ae_zero_of_summable_energy {X : ℕ → Ω → ℝ} (hX : ∀ q, MemLp (X q) 2 μ)
    {b : ℕ → ℝ} (hb : Summable b) (hbound : ∀ q, (∫ ω, X q ω ^ 2 ∂μ) ≤ b q) :
    ∀ᵐ ω ∂μ, Tendsto (fun q => X q ω) atTop (𝓝 0) := by
  let G (q : ℕ) (ω : Ω) := ENNReal.ofReal (X q ω ^ 2)
  have hG (q : ℕ) : AEMeasurable (G q) μ :=
    ((hX q).aemeasurable.pow_const 2).ennreal_ofReal
  have hb' : (∫⁻ ω, ∑' q, G q ω ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hG]
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun q => ?_) hb.tsum_ofReal_lt_top).ne
    rw [show (∫⁻ ω, G q ω ∂μ) = ENNReal.ofReal (∫ ω, X q ω ^ 2 ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal (hX q).integrable_sq
        (.of_forall fun _ => sq_nonneg _)).symm]
    exact ENNReal.ofReal_le_ofReal (hbound q)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hG) hb'] with ω hω
  let x (q : ℕ) : ℝ≥0 := ⟨X q ω ^ 2, sq_nonneg _⟩
  have hx : Summable (fun q => (x q : ℝ)) := by
    refine ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ?_
    have he (q : ℕ) : G q ω = (x q : ℝ≥0∞) := by
      change ENNReal.ofReal (X q ω ^ 2) = _
      exact ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)
    simpa only [he] using hω.ne
  have hs := (Real.continuous_sqrt.tendsto 0).comp hx.tendsto_atTop_zero
  change Tendsto (fun q => √(X q ω ^ 2)) atTop (𝓝 (√(0 : ℝ))) at hs
  have hn : Tendsto (fun q => ‖X q ω‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hs
  rwa [tendsto_zero_iff_norm_tendsto_zero]

/-- Predictable sums of centered innovations converge almost surely to zero
if their total second moments are summable across the partitions. The weights
may have a finite bound depending on the sample path. -/
public theorem ou_predictable_sums_ae_zero [IsProbabilityMeasure μ] (N : ℕ → ℕ)
    (ℱ : ℕ → Filtration ℕ m) (a Y : ℕ → ℕ → Ω → ℝ)
    (ha : ∀ q k, Measurable[ℱ q k] (a q k))
    (hYm : ∀ q k, Measurable[ℱ q (k + 1)] (Y q k))
    (hY : ∀ q k, Indep (ℱ q k) ((borel ℝ).comap (Y q k)) μ)
    (hY₂ : ∀ q k, MemLp (Y q k) 2 μ)
    (hY₀ : ∀ q k, ∫ ω, Y q k ω ∂μ = 0)
    (hE : Summable fun q => ∑ k ∈ range (N q), ∫ ω, Y q k ω ^ 2 ∂μ)
    (hb : ∀ᵐ ω ∂μ, ∃ R : ℕ, ∀ q k, k < N q → |a q k ω| ≤ R) :
    ∀ᵐ ω ∂μ, Tendsto (fun q => ∑ k ∈ range (N q), a q k ω * Y q k ω) atTop (𝓝 0) := by
  let b (R q k : ℕ) (ω : Ω) := max (-(R : ℝ)) (min (R : ℝ) (a q k ω))
  have hbm (R q k : ℕ) : Measurable[ℱ q k] (b R q k) :=
    measurable_const.max (measurable_const.min (ha q k))
  have hbR (R q k : ℕ) (ω : Ω) : b R q k ω ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := by
    refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
    linarith only [Nat.cast_nonneg (α := ℝ) R]
  have hb₂ (R q k : ℕ) : MemLp (b R q k) 2 μ :=
    memLp_of_bounded (.of_forall (hbR R q k)) ((hbm R q k).mono ((ℱ q).le k) le_rfl).aestronglyMeasurable 2
  have ht (R : ℕ) : ∀ᵐ ω ∂μ,
      Tendsto (fun q => ∑ k ∈ range (N q), b R q k ω * Y q k ω) atTop (𝓝 0) := by
    have hh := fun q => ou_predictable_sum_energy (ℱ q) (b R q) (Y q) (hbm R q)
      (hYm q) (hY q) (hb₂ R q) (hY₂ q) (hY₀ q) (N q)
    refine ou_ae_zero_of_summable_energy (fun q => (hh q).1) (hE.mul_left ((R : ℝ) ^ 2)) ?_
    intro q
    rw [(hh q).2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ω => sq_nonneg _)
    have hpt (ω : Ω) : b R q k ω ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [← sq_abs (b R q k ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hbR R q k ω)) 2
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (hb₂ R q k).integrable_sq (integrable_const _) hpt
  filter_upwards [ae_all_iff.mpr ht, hb] with ω hω hbω
  obtain ⟨R, hR⟩ := hbω
  convert hω R using 1
  funext q
  refine sum_congr rfl fun k hk => ?_
  have hk' := abs_le.mp (hR q k (mem_range.mp hk))
  dsimp only [b]
  rw [min_eq_right hk'.2, max_eq_right hk'.1]

end Phi44.Proofs.Generator.Ito
