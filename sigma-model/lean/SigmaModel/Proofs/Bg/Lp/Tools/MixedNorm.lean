module

public import SigmaModel.Statements.Bg.Lp.MixedNorm
import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Proof of `MixedNorm.Stmt`

The counting and product estimates concern L3849–L3854, L4121–L4127 and L4699–L4707.
The Schur estimates serve L4153–L4164 and L4184–L4211.
Young's inequality and the band kernel mass appear at L4232–L4236.





-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal

namespace SigmaModel.Bg.MixedNorm

private theorem schurNorms : SchurNorms := by
  intro Ω ι κ F _ _ _ _ μ p K c g a b ha hg hr hc
  rw [← Real.sqrt_mul' _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∀ k, lpNorm (g k) (ENNReal.ofReal p) μ ^ 2 ≤
      a * ∑ i, (K k i : ℝ) * c i ^ 2 := by
    intro k
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (K k i : ℝ))
      (fun i => Real.sqrt (K k i : ℝ) * c i)
    have h3 (i : ι) : Real.sqrt (K k i : ℝ) * (Real.sqrt (K k i : ℝ) * c i) =
        K k i * c i := by
      rw [← mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
    simp only [h3, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)] at h2
    refine (pow_le_pow_left₀ lpNorm_nonneg (hg k) 2).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (hr k)
      (Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
  calc _ ≤ ∑ k, a * ∑ i, (K k i : ℝ) * c i ^ 2 := Finset.sum_le_sum fun k _ => h1 k
    _ = a * ∑ i, (∑ k, (K k i : ℝ)) * c i ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ a * ∑ i, b * c i ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) ha
      exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

private theorem young : Young := by
  intro ι _ k f hk hf
  have hb : ∃ B, ∀ i, |f i| ≤ B := by
    refine ⟨Real.sqrt (∑' i, f i ^ 2), fun i => Real.abs_le_sqrt ?_⟩
    exact hf.le_tsum i fun j _ => sq_nonneg _
  obtain ⟨B, hB⟩ := hb
  have hs : ∀ i, Summable (fun j => |k j * f (-j + i)|) := fun i =>
    (hk.mul_right B).of_nonneg_of_le (fun j => abs_nonneg _) fun j => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  have hP : Summable (fun x : ι × ι => |k x.1| * f (-x.1 + x.2) ^ 2) := by
    have h0 : Summable (fun x : ι × ι => |k x.1| * f x.2 ^ 2) :=
      hk.mul_of_nonneg hf (fun _ => abs_nonneg _) fun _ => sq_nonneg _
    have h1 := (Equiv.prodShear (Equiv.refl ι) fun j => Equiv.addLeft (-j)).summable_iff.2 h0
    refine h1.congr fun x => ?_
    rfl
  have hP' := hP.prod_symm
  have hq : ∀ i, Summable (fun j => |k j| * f (-j + i) ^ 2) := fun i => hP'.prod_factor i
  have hS : Summable (fun i => ∑' j, |k j| * f (-j + i) ^ 2) := hP'.prod
  have hT : (∑' i, ∑' j, |k j| * f (-j + i) ^ 2) = (∑' j, |k j|) * ∑' i, f i ^ 2 := by
    have hP2 : Summable (Function.uncurry fun i j => |k j| * f (-j + i) ^ 2) := hP'
    rw [← hP2.tsum_comm, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [tsum_mul_left]
    congr 1
    exact (Equiv.addLeft (-j)).tsum_eq fun i => f i ^ 2
  have hpt : ∀ i, (∑' j, k j * f (-j + i)) ^ 2 ≤
      (∑' j, |k j|) * ∑' j, |k j| * f (-j + i) ^ 2 := by
    intro i
    have hA : 0 ≤ ∑' j, |k j| := tsum_nonneg fun _ => abs_nonneg _
    have hC : 0 ≤ ∑' j, |k j| * f (-j + i) ^ 2 :=
      tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have h1 : ∀ s : Finset ι, |∑ j ∈ s, k j * f (-j + i)| ≤
        Real.sqrt ((∑' j, |k j|) * ∑' j, |k j| * f (-j + i) ^ 2) := by
      intro s
      refine Real.abs_le_sqrt ?_
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt |k j|)
        (fun j => Real.sqrt |k j| * |f (-j + i)|)
      have h3 (j : ι) : Real.sqrt |k j| * (Real.sqrt |k j| * |f (-j + i)|) =
          |k j * f (-j + i)| := by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
      simp only [h3, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] at h2
      have h4 : (∑ j ∈ s, k j * f (-j + i)) ^ 2 ≤ (∑ j ∈ s, |k j * f (-j + i)|) ^ 2 :=
        sq_le_sq.2 ((Finset.abs_sum_le_sum_abs _ _).trans (le_abs_self _))
      refine h4.trans (h2.trans ?_)
      exact mul_le_mul (hk.sum_le_tsum s fun _ _ => abs_nonneg _)
        ((hq i).sum_le_tsum s fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) hA
    have h5 := le_of_tendsto' ((hs i).of_abs.hasSum.abs) h1
    calc _ = |∑' j, k j * f (-j + i)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h5 2
      _ = _ := Real.sq_sqrt (mul_nonneg hA hC)
  have hG := (hS.mul_left (∑' j, |k j|)).of_nonneg_of_le (fun i => sq_nonneg _) hpt
  refine ⟨hs, hG, (hG.tsum_le_tsum hpt (hS.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left, hT]; ring


private theorem maxNorm_nonneg {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (f : ι → Ω → E) :
    0 ≤ maxNorm μ p f := NNReal.coe_nonneg _

private theorem lpNorm_le_maxNorm {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] (μ : Measure Ω) (p : ℝ) (f : ι → Ω → E) (i : ι) :
    lpNorm (f i) (ENNReal.ofReal p) μ ≤ maxNorm μ p f := by
  have h := Finset.le_sup (f := fun j => (lpNorm (f j) (ENNReal.ofReal p) μ).toNNReal)
    (Finset.mem_univ i)
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr h)

private theorem supportBound : SupportBound := by
  classical
  intro Ω ι E _ _ _ μ p f s hp hf hzero
  have hs : (∑ i ∈ s, lpNorm (f i) (ENNReal.ofReal p) μ ^ 2) =
      ∑ i, lpNorm (f i) (ENNReal.ofReal p) μ ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    have h := (lpNorm_eq_zero (hf i) (by positivity)).2 (hzero i hi)
    simp [h]
  let b := MixedNorm.maxNorm μ p f
  have hb : 0 ≤ b := NNReal.coe_nonneg _
  rw [MixedNorm.squareNorm, ← hs]
  calc
    _ ≤ Real.sqrt (s.card * b ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ lpNorm_nonneg (lpNorm_le_maxNorm μ p f i) _
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hb]

private theorem bandKernel : BandKernel := by
  intro a ha
  change Summable (fun z : ℤ => a⁻¹ ^ (z.natAbs - 1)) ∧
    (∑' z : ℤ, a⁻¹ ^ (z.natAbs - 1)) = 3 + 2 / (a - 1)
  have ha0 : 0 < a := by linarith
  have hq0 : 0 ≤ a⁻¹ := inv_nonneg.mpr ha0.le
  have hq1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hg := summable_geometric_of_lt_one hq0 hq1
  have hn : Summable (fun n : ℕ => a⁻¹ ^ (n - 1)) :=
    (summable_nat_add_iff 1).mp (by simpa using hg)
  have hs : Summable (fun z : ℤ => a⁻¹ ^ (z.natAbs - 1)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa only [Int.natAbs_natCast, Int.natAbs_neg] using And.intro hn hn
  refine ⟨hs, ?_⟩
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun z => by simp) hs]
  have ht : (∑' n : ℕ+, a⁻¹ ^ (Int.natAbs (n : ℤ) - 1)) = (1 - a⁻¹)⁻¹ := by
    simp only [Int.natAbs_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => a⁻¹ ^ (n - 1))]
    simpa using tsum_geometric_of_lt_one hq0 hq1
  rw [ht]
  simp only [Int.natAbs_zero, Nat.zero_sub, pow_zero]
  have hdiff : a - 1 ≠ 0 := (sub_pos.mpr ha).ne'
  have hi : 1 - a⁻¹ = (a - 1) / a := by
    rw [sub_div, div_self ha0.ne', one_div]
  have hsplit : a / (a - 1) = 1 + (a - 1)⁻¹ := by
    calc
      a / (a - 1) = ((a - 1) + 1) / (a - 1) := by ring
      _ = _ := by rw [add_div, div_self hdiff, one_div]
  rw [hi, inv_div, hsplit]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, div_eq_mul_inv]
  ring


private theorem counting : Counting := by
  intro Ω ι κ E _ _ _ _ μ p f hp hf
  let a : κ → ι → ℝ := fun j i => lpNorm (f j i) (ENNReal.ofReal p) μ
  have hpoint (i : ι) :
      lpNorm ((∑ j, f j) i) (ENNReal.ofReal p) μ ≤ (∑ j, a j) i := by
    simpa only [Finset.sum_apply] using
      (lpNorm_sum_le (s := univ) (fun j _ => hf j i) (by simpa using hp))
  have hnorm (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
      ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i, v i ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (sum_congr rfl fun i _ => by
      simp [Real.norm_eq_abs, abs_of_nonneg (hv i)])
  unfold squareNorm
  calc
    _ ≤ Real.sqrt (∑ i, ((∑ j, a j) i) ^ 2) :=
      Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hpoint i) 2)
    _ = ‖∑ j, WithLp.toLp 2 (a j)‖ := by
      rw [← WithLp.toLp_sum, hnorm]
      intro i
      rw [Finset.sum_apply]
      exact sum_nonneg fun j _ => lpNorm_nonneg
    _ ≤ ∑ j, ‖WithLp.toLp 2 (a j)‖ := norm_sum_le _ _
    _ = _ := sum_congr rfl fun j _ => hnorm (a j) fun _ => lpNorm_nonneg


private theorem schur : Schur := by
  intro Ω ι κ E F _ _ _ _ _ μ p K f g a b hp ha _hb hf hgm hG hr hc
  have hpe : 1 ≤ ENNReal.ofReal p := by simpa using hp
  let row : κ → ι → Ω → ℝ := fun k i => (K k i : ℝ) • fun x => ‖f i x‖
  have hrow (k : κ) (i : ι) : MemLp (row k i) (ENNReal.ofReal p) μ :=
    (hf i).norm.const_smul (K k i : ℝ)
  have hsum (k : κ) : MemLp (∑ i, row k i) (ENNReal.ofReal p) μ := by
    rw [show (∑ i, row k i) = (fun x => ∑ i, row k i x) by
      funext x
      exact Finset.sum_apply x univ (row k)]
    exact memLp_finsetSum univ (fun i _ => hrow k i)
  have hae (k : κ) : ∀ᵐ x ∂μ, ‖g k x‖ ≤ (∑ i, row k i) x := by
    simpa only [Finset.sum_apply, row, Pi.smul_apply, smul_eq_mul] using hG k
  have hmono (k : κ) := eLpNorm_mono_ae_real (p := ENNReal.ofReal p) (hgm k) (hae k)
  have hg (k : κ) : MemLp (g k) (ENNReal.ofReal p) μ :=
    (hmono k).trans_lt (hsum k).eLpNorm_lt_top
  refine ⟨hg, schurNorms Ω ι κ F μ p K (fun i => lpNorm (f i) (ENNReal.ofReal p) μ)
    g a b ha (fun k => ?_) hr hc⟩
  calc
    lpNorm (g k) (ENNReal.ofReal p) μ ≤ lpNorm (∑ i, row k i) (ENNReal.ofReal p) μ := by
      simpa only [← toReal_eLpNorm] using ENNReal.toReal_mono (hsum k).eLpNorm_ne_top (hmono k)
    _ ≤ ∑ i, lpNorm (row k i) (ENNReal.ofReal p) μ :=
      lpNorm_sum_le (fun i _ => hrow k i) hpe
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp [row, lpNorm_const_smul, (hf i).aestronglyMeasurable]


private theorem lpNorm_finsetSum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {s : Finset ι} {f : ι → Ω → ℝ} (hp : 1 ≤ p)
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    lpNorm (fun x => ∑ i ∈ s, f i x) p μ ≤ ∑ i ∈ s, lpNorm (f i) p μ := by
  rw [← show (∑ i ∈ s, f i) = (fun x => ∑ i ∈ s, f i x) by
    funext x
    exact Finset.sum_apply x s f]
  exact lpNorm_sum_le hf hp

private theorem halfExponentProduct {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {f g : Ω → ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal (2 * p)) μ)
    (hg : MemLp g (ENNReal.ofReal (2 * p)) μ) :
    MemLp (fun x => f x * g x) (ENNReal.ofReal p) μ ∧
      lpNorm (fun x => f x * g x) (ENNReal.ofReal p) μ ≤
        lpNorm f (ENNReal.ofReal (2 * p)) μ * lpNorm g (ENNReal.ofReal (2 * p)) μ := by
  exact LpTools.memLp_mul_and_lpNorm_le hp (by positivity) (by positivity)
    (by field_simp; norm_num) hf hg

private theorem partnerBound : PartnerBound := by
  intro Ω ι κ _ _ _ μ p s f c hp hf hc
  have hp0 : 0 < p := by linarith
  have hpe : 1 ≤ ENNReal.ofReal p := by simpa using hp
  let fc : ι → κ → Ω → ℝ := fun i j x => f j x * c i j x
  have hprod (i : ι) (j : κ) := halfExponentProduct hp0 (hf j) (hc i j)
  refine ⟨fun i => memLp_finsetSum (s i) (fun j _ => (hprod i j).1), fun i => ?_⟩
  change lpNorm (fun x => ∑ j ∈ s i, fc i j x) (ENNReal.ofReal p) μ ≤ _
  calc
    _ ≤ ∑ j ∈ s i, lpNorm (fc i j) (ENNReal.ofReal p) μ :=
      lpNorm_finsetSum_le hpe fun j _ => (hprod i j).1
    _ ≤ ∑ _j ∈ s i, maxNorm μ (2 * p) f * maxNorm μ (2 * p) (c i) := by
      apply sum_le_sum
      intro j _
      exact (hprod i j).2.trans (mul_le_mul (lpNorm_le_maxNorm μ _ f j)
        (lpNorm_le_maxNorm μ _ (c i) j) lpNorm_nonneg (maxNorm_nonneg μ _ f))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

private theorem threeFactorBound : ThreeFactorBound := by
  intro Ω ι _ _ μ p f g h hp hf hg hh
  have hp0 : 0 < p := by linarith
  have hpe : 1 ≤ ENNReal.ofReal p := by simpa using hp
  have hgh (i : ι) := halfExponentProduct (p := 2 * p) (by positivity)
    (by simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hg i)
    (by simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hh i)
  have hprod (i : ι) := halfExponentProduct hp0 (hf i) (hgh i).1
  let fgh : ι → Ω → ℝ := fun i x => f i x * (g i x * h i x)
  simp only [mul_assoc]
  refine ⟨memLp_finsetSum univ (fun i _ => (hprod i).1), ?_⟩
  let G i := lpNorm (g i) (ENNReal.ofReal (4 * p)) μ
  let H i := lpNorm (h i) (ENNReal.ofReal (4 * p)) μ
  calc
    _ ≤ ∑ i, lpNorm (fgh i) (ENNReal.ofReal p) μ :=
      lpNorm_finsetSum_le hpe fun i _ => (hprod i).1
    _ ≤ ∑ i, maxNorm μ (2 * p) f * (G i * H i) := by
      apply sum_le_sum
      intro i _
      have hc : lpNorm (fun x => g i x * h i x) (ENNReal.ofReal (2 * p)) μ ≤ G i * H i := by
        simpa only [G, H, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using (hgh i).2
      exact (hprod i).2.trans (mul_le_mul (lpNorm_le_maxNorm μ _ f i) hc
        lpNorm_nonneg (maxNorm_nonneg μ _ f))
    _ = maxNorm μ (2 * p) f * ∑ i, G i * H i := by rw [mul_sum]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ G H)
        (maxNorm_nonneg μ _ f)

end SigmaModel.Bg.MixedNorm

namespace SigmaModel.Bg

/-- The mixed-norm estimates for finite labels and discrete convolution. -/
theorem MixedNorm.proof : MixedNorm.Stmt :=
  ⟨MixedNorm.counting, MixedNorm.supportBound, MixedNorm.schur, MixedNorm.schurNorms,
    MixedNorm.partnerBound, MixedNorm.threeFactorBound, MixedNorm.young, MixedNorm.bandKernel⟩

end SigmaModel.Bg
