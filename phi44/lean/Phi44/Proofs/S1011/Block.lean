module

public import Phi44.Statements.S1011.BlockCumulant
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S1011.TwoTori
public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S1011.Block.Integral
import Phi44.Proofs.S1011.Block.Observation
import Phi44.Proofs.S1011.Block.TunedLimit
import Phi44.Proofs.S1011.Block.FlowRates
import Phi44.Proofs.S1011.Cov.TunedExports

/-! # The cumulant of a block

Theorem 11.8, paper lines 3762–3801. At fixed level we first pass to the
depth limit. The resulting increments of the discrepancy can then be
summed from infinity.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44.Proofs

open BlockCells

private theorem setup_and {P Q : TunedSetup → Prop}
    (hP : TunedSetup.Eventually P) (hQ : TunedSetup.Eventually Q) :
    TunedSetup.Eventually (fun D => P D ∧ Q D) := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hP, hQ] with kap hp hq
  filter_upwards [hp, hq] with b hp hq
  intro hb ho
  filter_upwards [hp hb ho, hq hb ho] with θ hp hq
  intro Q hQ hr
  filter_upwards [hp Q hQ hr, hq Q hQ hr] with C hp hq
  filter_upwards [hp, hq] with K hp hq
  exact ⟨hp, hq⟩

private theorem setup_mono {P Q : TunedSetup → Prop} (hp : TunedSetup.Eventually P)
    (h : ∀ D, P D → Q D) : TunedSetup.Eventually Q := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hp] with kap hk
  filter_upwards [hk] with b hb
  intro hpos ho
  filter_upwards [hb hpos ho] with θ hθ
  intro Q hQ hr
  filter_upwards [hθ Q hQ hr] with C hC
  filter_upwards [hC] with K hK
  exact h _ hK

private theorem small_le_one : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ 1 :=
  (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds

private theorem setup_bounds : TunedSetup.Eventually (fun D =>
    3 ≤ D.b ∧ Odd D.b ∧ IsDepthRatio D.b D.θ D.Q ∧ D.θ ≤ 1) := by
  unfold TunedSetup.Eventually
  apply Eventually.of_forall
  intro kap
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
  intro hpos ho
  filter_upwards [small_le_one] with θ hθ
  intro Q hQ hr
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨hb, ho, hr, hθ⟩

private theorem power_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} {n : ℕ} (h : MemLp U n μ) :
    Integrable (fun φ => U φ ^ n) μ :=
  (integrable_norm_iff (show AEStronglyMeasurable (fun φ => U φ ^ n) μ from
    h.aestronglyMeasurable.pow n)).mp (by simpa only [norm_pow] using h.integrable_norm_pow')

private theorem ell_rpow (b m : ℕ) (c : ℝ) :
    ((b : ℝ) ^ m) ^ (-c) = ((b : ℝ) ^ (-c)) ^ m := by
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _) m, mul_comm, Real.rpow_mul (Nat.cast_nonneg _),
    Real.rpow_natCast]

private theorem discrepancy_tendsto_zero {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hD : StiffnessDefined g) (hI : BlockIntegralIsFinitePositive)
    (hν : Tendsto T.critNu atTop (𝓝 (stiffness g))) (hg : Tendsto T.critG atTop (𝓝 0))
    (hs : Tendsto (criticalBlockCumulant D g) atTop (𝓝 0)) :
    Tendsto (blockDiscrepancy T) atTop (𝓝 0) := by
  have ht := (((hν.pow 2).mul hs).neg.sub (hg.const_mul (6 * blockIntegral))).const_mul
    (6 * blockIntegral)⁻¹
  simp only [mul_zero, neg_zero, sub_zero] at ht
  refine ht.congr fun m => ?_
  have h := blockDiscrepancy_cum4 T hD hI m
  change _ = -(T.critNu m ^ 2 * criticalBlockCumulant D g m) -
    (6 * blockIntegral) * T.critG m at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (by positivity [hI.2.2]), one_mul]

private def incrementConstant (K C1 Cw Cb Cq : ℝ) : ℝ :=
  1 + K + (Cw + 3 * Cw ^ 2 + Cb) + (blockIntegral + Cq) + Cq +
    (C1 * (K ^ 3 + 2) + 2 * Cb)

private def discrepancyConstant (K C1 Cw Cb Cq : ℝ) : ℝ :=
  1 + (120 * incrementConstant K C1 Cw Cb Cq ^ 2 / (6 * blockIntegral)) * (1 + K ^ 2)

private theorem block_discrepancy_increment {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hstiff : StiffnessDefined g) (hI : BlockIntegralIsFinitePositive) (m : ℕ) {K' : ℝ}
    (hinc : |T.critNu (m + 1) ^ 2 * criticalBlockCumulant D g (m + 1) -
      T.critNu m ^ 2 * criticalBlockCumulant D g m +
      6 * blockIntegral * (T.critG (m + 1) - T.critG m)| ≤ 120 * K' ^ 2 * T.critG m ^ 3) :
    |blockDiscrepancy T (m + 1) - blockDiscrepancy T m| ≤
      (120 * K' ^ 2 / (6 * blockIntegral)) * T.critG m ^ 3 := by
  let γ := T.critG
  let v := T.critNu
  let s := criticalBlockCumulant D g
  let e := blockDiscrepancy T
  have hI0 : 0 < blockIntegral := hI.2.2
  have heq : -(6 * blockIntegral) * (e (m + 1) - e m) =
      v (m + 1) ^ 2 * s (m + 1) - v m ^ 2 * s m + 6 * blockIntegral * (γ (m + 1) - γ m) := by
    rw [mul_sub, neg_mul, neg_mul]
    change -((6 * blockIntegral) * e (m + 1)) - -((6 * blockIntegral) * e m) = _
    rw [blockDiscrepancy_cum4 T hstiff hI, blockDiscrepancy_cum4 T hstiff hI]
    change -(-(v (m + 1) ^ 2 * s (m + 1)) - 6 * blockIntegral * γ (m + 1)) -
      -(-(v m ^ 2 * s m) - 6 * blockIntegral * γ m) = _
    ring
  rw [← heq, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 6 * blockIntegral)] at hinc
  change |e (m + 1) - e m| ≤ (120 * K' ^ 2 / (6 * blockIntegral)) * γ m ^ 3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm |e (m + 1) - e m|]
  exact hinc

private theorem discrepancy_increment_at {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hstiff : StiffnessDefined g) (hI : BlockIntegralIsFinitePositive) (m : ℕ)
    {c K C1 Cw Cb Cq r : ℝ}
    (hK0 : 0 ≤ K) (hC1 : 0 < C1) (hCw : 0 < Cw) (hCb : 0 < Cb) (hCq : 0 < Cq)
    (hK' : 1 ≤ incrementConstant K C1 Cw Cb Cq) (hb' : (1 : ℝ) < D.b)
    (hgm : r ^ m ≤ T.critG m ^ 3) (hgm1 : T.critG m ≤ 1)
    (hdecay : (D.b : ℝ)⁻¹ ^ m ≤ r ^ m)
    (hdecay1 : (D.b : ℝ)⁻¹ ^ (m + 1) ≤ r ^ m)
    (hdecay2 : D.ell (m + 1) ^ (-c) ≤ r ^ m)
    (hdecay3 : (1 / 2 : ℝ) ^ (m + 1) ≤ r ^ m)
    (hγv : ∀ i, 0 < T.critG i ∧ T.critNu i ∈ Icc (1 / 2 : ℝ) 2)
    (hcomparable : T.critG (m + 1) ≤ K * T.critG m)
    (hincrements : |T.critG (m + 1) - T.critG m| ≤ K * T.critG m ^ 2 ∧
      |T.critNu (m + 1) - T.critNu m| ≤ K * T.critG m ^ 2)
    (hsl : |criticalBlockCumulant D g m| ≤ incrementConstant K C1 Cw Cb Cq * T.critG m)
    (J : ℕ → ℝ)
    (hJ : |J (m + 1) - blockIntegral| ≤ Cq / (D.b : ℝ) ^ (m + 1))
    (hConsLim :
      |criticalBlockCumulant D g (m + 1) - criticalBlockCumulant D g m +
        6 * (T.critNu (m + 1) ^ 2 * T.critG (m + 1) - T.critNu m ^ 2 * T.critG m) *
          ((T.critNu (m + 1))⁻¹ ^ 4 * J (m + 1))| ≤
      C1 * (T.critG (m + 1) ^ 3 + D.ell (m + 1) ^ (-c) + (1 / 2 : ℝ) ^ (m + 1)) +
        (Cb / (D.b : ℝ) ^ (m + 1) + Cb / (D.b : ℝ) ^ m)) :
    |blockDiscrepancy T (m + 1) - blockDiscrepancy T m| ≤
      (120 * incrementConstant K C1 Cw Cb Cq ^ 2 / (6 * blockIntegral)) * T.critG m ^ 3 := by
  let γ := T.critG
  let K' := incrementConstant K C1 Cw Cb Cq
  have hI0 : 0 < blockIntegral := hI.2.2
  have hP : 0 ≤ C1 * (K ^ 3 + 2) := mul_nonneg hC1.le (by positivity)
  have hgpos : 0 ≤ γ m := (hγv m).1.le
  have hγpow := pow_le_pow_left₀ (hγv (m + 1)).1.le hcomparable 3
  rw [mul_pow] at hγpow
  have hJ' : |blockIntegral - J (m + 1)| ≤ K' * γ m := by
    rw [abs_sub_comm]
    refine hJ.trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    have hKq : Cq ≤ K' := by
      unfold K' incrementConstant
      linarith only [hK0, hCw, sq_nonneg Cw, hCb, hI0, hCq, hP]
    exact mul_le_mul hKq (hdecay1.trans
      (hgm.trans (pow_le_of_le_one hgpos hgm1 (by decide)))) (by positivity)
      (zero_le_one.trans hK')
  have hJb : |J (m + 1)| ≤ K' := by
    have hh := abs_add_le (J (m + 1) - blockIntegral) blockIntegral
    rw [sub_add_cancel, abs_of_nonneg hI0.le] at hh
    refine hh.trans ((add_le_add hJ le_rfl).trans ?_)
    have ht : Cq / (D.b : ℝ) ^ (m + 1) ≤ Cq :=
      div_le_self hCq.le (one_le_pow₀ (by linarith only [hb']))
    unfold K' incrementConstant
    linarith only [ht, hK0, hCb, hCw, sq_nonneg Cw, hCq, hP]
  have hFive : C1 * (γ (m + 1) ^ 3 + D.ell (m + 1) ^ (-c) + (1 / 2 : ℝ) ^ (m + 1)) +
      (Cb / (D.b : ℝ) ^ (m + 1) + Cb / (D.b : ℝ) ^ m) ≤ K' * γ m ^ 3 := by
    simp only [div_eq_mul_inv, ← inv_pow]
    have hp := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hγpow (hdecay2.trans hgm)) (hdecay3.trans hgm)) hC1.le
    have hq := add_le_add (mul_le_mul_of_nonneg_left (hdecay1.trans hgm) hCb.le)
      (mul_le_mul_of_nonneg_left (hdecay.trans hgm) hCb.le)
    have hk : C1 * (K ^ 3 + 2) + 2 * Cb ≤ K' := by
      unfold K' incrementConstant
      linarith only [hK0, hCw, hCb, hI0, hCq, sq_nonneg Cw]
    nlinarith only [hp, hq, mul_le_mul_of_nonneg_right hk (show 0 ≤ γ m ^ 3 by positivity)]
  have hKK : K ≤ K' := by
    unfold K' incrementConstant
    linarith only [hCw, hCb, hI0, hCq, sq_nonneg Cw, hP]
  have hνstep := hincrements.2.trans (mul_le_mul_of_nonneg_right hKK (sq_nonneg _))
  have hgstep := hincrements.1.trans (mul_le_mul_of_nonneg_right hKK (sq_nonneg _))
  have hinc := block_cum4_increment hgpos hK' (hγv m).2 (hγv (m + 1)).2 hνstep hgstep hsl hJb hJ'
    (hConsLim.trans hFive)
  exact block_discrepancy_increment T hstiff hI m hinc

private theorem discrepancy_tail {γ e : ℕ → ℝ} {K E : ℝ} (hK : 0 ≤ K) (hE : 0 < E)
    (hγ : ∀ i, 0 ≤ γ i) (he₀ : Tendsto e atTop (𝓝 0))
    (hcomparable : ∀ m j, m ≤ j → γ j ≤ K * γ m)
    (hsum : Summable (fun i => γ i ^ 2))
    (hGtail : ∀ m, (∑' i, γ (m + i) ^ 2) ≤ K * γ m)
    (hInc : ∀ᶠ m in atTop, |e (m + 1) - e m| ≤ E * γ m ^ 3) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      |e m| ≤ (1 + E * (1 + K ^ 2)) * γ m ^ 2 ∧
      |e (m + 1) - e m| ≤ (1 + E * (1 + K ^ 2)) * γ m ^ 3 := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hInc
  refine ⟨m₀, fun m hm => ?_⟩
  have hmstep : |e (m + 1) - e m| ≤ E * γ m ^ 3 := hm₀ m hm
  let A : ℝ := E * K * γ m
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hE.le hK) (hγ m)
  have hshift : Summable (fun i => γ (m + i) ^ 2) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff m).2 hsum
  have hSum : Summable (fun i => A * γ (m + i) ^ 2) := hshift.mul_left A
  have hstep (i : ℕ) : |e (m + i + 1) - e (m + i)| ≤ A * γ (m + i) ^ 2 := by
    have hmle : m ≤ m + i := Nat.le_add_right m i
    calc
      _ ≤ E * γ (m + i) ^ 3 := hm₀ (m + i) (hm.trans hmle)
      _ = E * γ (m + i) * γ (m + i) ^ 2 := by ring
      _ ≤ A * γ (m + i) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold A
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcomparable m (m + i) hmle) hE.le
  have htail' : |e m| ≤ E * K ^ 2 * γ m ^ 2 := calc
    _ ≤ ∑' i, A * γ (m + i) ^ 2 := block_abs_le_increment_tail he₀ m hSum hstep
    _ = A * ∑' i, γ (m + i) ^ 2 := tsum_mul_left
    _ ≤ A * (K * γ m) := mul_le_mul_of_nonneg_left (hGtail m) hA
    _ = E * K ^ 2 * γ m ^ 2 := by dsimp [A]; ring
  have hcoef1 : E * K ^ 2 ≤ 1 + E * (1 + K ^ 2) := by
    rw [mul_add]
    linarith only [hE]
  have hcoef2 : E ≤ 1 + E * (1 + K ^ 2) := by
    rw [mul_add]
    linarith only [mul_nonneg hE.le (sq_nonneg K)]
  exact ⟨htail'.trans (mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg (γ m))),
    hmstep.trans (mul_le_mul_of_nonneg_right hcoef2 (pow_nonneg (hγ m) 3))⟩

private theorem discrepancy_from_limits {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hb : 3 ≤ D.b) (hg0 : 0 < g) (hstiff : StiffnessDefined g)
    (hI : BlockIntegralIsFinitePositive) (hν : Tendsto T.critNu atTop (𝓝 (stiffness g)))
    {c cf K C1 Cw Cb Cq : ℝ}
    (hc : 0 < c) (hcf : 0 < cf) (hK : 1 ≤ K) (hC1 : 0 < C1)
    (hCw : 0 < Cw) (hCb : 0 < Cb) (hCq : 0 < Cq)
    (hsize : ∀ m : ℕ, cf / (g⁻¹ + m) ≤ T.critG m)
    (hγv : ∀ m, 0 < T.critG m ∧ T.critNu m ∈ Icc (1 / 2 : ℝ) 2)
    (hγ0 : Tendsto T.critG atTop (𝓝 0))
    (hcomparable : ∀ m j, m ≤ j → T.critG j ≤ K * T.critG m)
    (hincrements : ∀ m, |T.critG (m + 1) - T.critG m| ≤ K * T.critG m ^ 2 ∧
      |T.critNu (m + 1) - T.critNu m| ≤ K * T.critG m ^ 2)
    (hsum : Summable (fun i => T.critG i ^ 2))
    (hGtail : ∀ m, (∑' i, T.critG (m + i) ^ 2) ≤ K * T.critG m)
    (hSb : ∀ m, |criticalBlockCumulant D g m| ≤
      Cw * T.critG m + 3 * (Cw * T.critG m) ^ 2 + Cb / (D.b : ℝ) ^ m)
    (J : ℕ → ℝ)
    (hJ : ∀ m, |J m - blockIntegral| ≤ Cq / (D.b : ℝ) ^ m)
    (hConsLim : ∀ m,
      |criticalBlockCumulant D g (m + 1) - criticalBlockCumulant D g m +
        6 * (T.critNu (m + 1) ^ 2 * T.critG (m + 1) - T.critNu m ^ 2 * T.critG m) *
          ((T.critNu (m + 1))⁻¹ ^ 4 * J (m + 1))| ≤
      C1 * (T.critG (m + 1) ^ 3 + D.ell (m + 1) ^ (-c) + (1 / 2 : ℝ) ^ (m + 1)) +
        (Cb / (D.b : ℝ) ^ (m + 1) + Cb / (D.b : ℝ) ^ m)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      |blockDiscrepancy T m| ≤ discrepancyConstant K C1 Cw Cb Cq * T.critG m ^ 2 ∧
      |blockDiscrepancy T (m + 1) - blockDiscrepancy T m| ≤
        discrepancyConstant K C1 Cw Cb Cq * T.critG m ^ 3 := by
  let γ := T.critG
  let v := T.critNu
  let s := criticalBlockCumulant D g
  let e := blockDiscrepancy T
  have hI0 : 0 < blockIntegral := hI.2.2
  let K' := incrementConstant K C1 Cw Cb Cq
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hP : 0 ≤ C1 * (K ^ 3 + 2) := mul_nonneg hC1.le (by positivity)
  have hK' : 1 ≤ K' := by
    unfold K' incrementConstant
    linarith only [hK0, hCw, sq_nonneg Cw, hCb, hI0, hCq, hP]
  let E := 120 * K' ^ 2 / (6 * blockIntegral)
  have hE : 0 < E := by unfold E; positivity [show 0 < K' from zero_lt_one.trans_le hK']
  let C := 1 + E * (1 + K ^ 2)
  change ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    |e m| ≤ C * γ m ^ 2 ∧ |e (m + 1) - e m| ≤ C * γ m ^ 3
  have hb' : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b by omega)
  let r := max ((D.b : ℝ) ^ (-c)) (max (D.b : ℝ)⁻¹ (1 / 2 : ℝ))
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := max_lt (Real.rpow_lt_one_of_one_lt_of_neg hb' (neg_neg_of_pos hc))
    (max_lt (inv_lt_one_of_one_lt₀ hb') (by norm_num))
  have hdecay (m : ℕ) : (D.b : ℝ)⁻¹ ^ m ≤ r ^ m :=
    pow_le_pow_left₀ (by positivity) ((le_max_left _ _).trans (le_max_right _ _)) _
  have hdecay1 (m : ℕ) : (D.b : ℝ)⁻¹ ^ (m + 1) ≤ r ^ m :=
    (hdecay (m + 1)).trans (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr1.le)
  have hdecay2 (m : ℕ) : D.ell (m + 1) ^ (-c) ≤ r ^ m := by
    rw [TunedSetup.ell, ell_rpow]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ (D.b : ℝ) ^ (-c)) (le_max_left _ _) _).trans
      (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr1.le)
  have hdecay3 (m : ℕ) : (1 / 2 : ℝ) ^ (m + 1) ≤ r ^ m :=
    (pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ((le_max_right _ _).trans (le_max_right _ _)) _).trans
      (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr1.le)
  have hGood : ∀ᶠ m in atTop, r ^ m ≤ γ m ^ 3 ∧ γ m ≤ 1 :=
    (block_exp_eventually_le_cube hg0 hcf hr0 hr1 hsize).and
      (hγ0.eventually_le_const zero_lt_one)
  have hslinear : ∀ᶠ m in atTop, |s m| ≤ K' * γ m := by
    filter_upwards [hGood] with m ⟨hgm, hgm1⟩
    have hgm0 := (hγv m).1.le
    have hp2 : γ m ^ 2 ≤ γ m := pow_le_of_le_one hgm0 hgm1 (by decide)
    have hp3 : γ m ^ 3 ≤ γ m := pow_le_of_le_one hgm0 hgm1 (by decide)
    have he := (hdecay m).trans (hgm.trans hp3)
    refine (hSb m).trans ?_
    rw [div_eq_mul_inv, ← inv_pow, mul_pow, ← mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 3 * Cw ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left he hCb.le
    have h3 : Cw + 3 * Cw ^ 2 + Cb ≤ K' := by
      unfold K' incrementConstant
      linarith only [hK0, hI0, hCq, hCb, hP]
    nlinarith only [h1, h2, mul_le_mul_of_nonneg_right h3 hgm0]
  have hs₀ : Tendsto s atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have h := hγ0.const_mul K'
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => abs_nonneg _) hslinear
  have he₀ := discrepancy_tendsto_zero T hstiff hI hν hγ0 hs₀
  have hInc : ∀ᶠ m in atTop, |e (m + 1) - e m| ≤ E * γ m ^ 3 := by
    filter_upwards [hGood, hslinear] with m ⟨hgm, hgm1⟩ hsl
    exact discrepancy_increment_at T hstiff hI m hK0 hC1 hCw hCb hCq hK' hb' hgm hgm1
      (hdecay m) (hdecay1 m) (hdecay2 m) (hdecay3 m) hγv
      (hcomparable m (m + 1) (Nat.le_succ m)) (hincrements m) hsl J (hJ (m + 1)) (hConsLim m)
  exact discrepancy_tail hK0 hE (fun m => (hγv m).1.le) he₀ hcomparable hsum hGtail hInc

/-- Theorem 11.8, in the form of `BlockCumulant.Stmt`. -/
public theorem blockCumulant_of (h1 : Phi44.ConsecutiveCumulants.Stmt) (h2 : Phi44.WickMoments.Stmt)
    (h3 : Phi44.LevelLawChain.Stmt) (h4 : Phi44.InfraredBound.Stmt) (h5 : Phi44.FlowExports.Stmt)
    (h6 : Phi44.TunedTori.Stmt) (h7 : Phi44.CriticalFlow.Stmt) (h8 : Phi44.FlowStiffnessEq.Stmt)
    (h9 : Phi44.LatticeGreen.asymptotics.Stmt) (h10 : Phi44.GaussianReference.Stmt)
    (_h11 : Phi44.GaussianReference.alias.Stmt) (_h12 : Phi44.ReferenceChain.Stmt)
    (_h13 : Phi44.ReferenceChain.compose.Stmt) (_h14 : Phi44.TorusFourier.Stmt)
    (_h15 : Phi44.RiemannSum.ofCellOscillation.Stmt) : Phi44.BlockCumulant.Stmt := by
  have hI := blockIntegral_isFinitePositive
  have hI0 : 0 < blockIntegral := hI.2.2
  obtain ⟨Cq, hCq, hquad⟩ := blockGreen_fourth_compare h9
  apply setup_mono (setup_and setup_bounds (setup_and h1 (setup_and h2
    (setup_and (covariance_tuned_exports h5) (setup_and h6 (setup_and h7 h8))))))
  intro D ⟨⟨hb, ho, hQ, hθ⟩, ⟨c, hc, C1, hC1, hCons⟩, ⟨Cw, hCw, hWick⟩,
    ⟨Ce, hCe, hExp⟩, hTori, ⟨cf, hcf, Cf, hCf, hFlow⟩, hStiff⟩
  let B := Ce * Real.sqrt 6
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨Cb, hCb, hObs⟩ := block_observation_comparison h3 h4 hB
  obtain ⟨K, hK, hRates⟩ := block_flow_rate_constant hb hcf hCf
  let C := discrepancyConstant K C1 Cw Cb Cq
  have hC : 0 < C := by unfold C discrepancyConstant; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), small_le_one,
    hCons, hWick, hExp, hTori, hFlow, hStiff] with g hg hg₁ hg1 hg2 hg5 hg6 hg7 hg8
  have hg0 : 0 < g := hg
  obtain ⟨hfield, hstiff, hνlim⟩ := hg8
  refine ⟨hI, hfield, hstiff, fun m => blockAverage_pow_integrable_critical hfield D.b m 4, ?_⟩
  intro T
  have hν := hνlim T
  refine ⟨hν, ?_⟩
  let γ := T.critG
  let v := T.critNu
  let s := criticalBlockCumulant D g
  let J (m : ℕ) := ∑' x, blockGreenProfile (D.b ^ m) x ^ 4
  obtain ⟨_, _, hsize, hrec, _, hsum, htail, _⟩ := hg7.2 T
  obtain ⟨hγv, hγ0, hcomparable, hincrements, hGtail⟩ :=
    hRates hg0 hg₁ hsize hrec htail
  have hloc := (TunedTori.Stmt.tunedFlow hg6 T).2
  have hS (m : ℕ) : Tendsto (fun M => tunedBlockCumulant T M m) atTop (𝓝 (s m)) :=
    blockAverage_cum4_tendsto hloc D.b m
  have hMoment (M : ℕ) (hM : 1 ≤ M) :
      SubGaussianMoments D.b D.Q M Ce (T.lam M) g M := (hg5 T M hM 0 (Nat.zero_le _)).1
  have hObs' (m : ℕ) : ∀ᶠ M in atTop,
      |cum4 (T.law M m) (fun φ => φ 0) - tunedBlockCumulant T M m| ≤ Cb / (D.b : ℝ) ^ m := by
    filter_upwards [eventually_ge_atTop (max 1 m)] with M hM
    have hh : B / Real.sqrt 6 = Ce := by
      unfold B
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 6)]
    have hsub : SubGaussianMoments D.b D.Q M (B / Real.sqrt 6) (T.lam M) g M := by
      rw [hh]
      exact hMoment M ((le_max_left _ _).trans hM)
    exact hObs D.b D.Q M ho hQ.2.2.1 (T.lam M) g hg0 hsub m ((le_max_right _ _).trans hM)
  have hLevel (m : ℕ) : ∀ᶠ M in atTop,
      |cum4 (T.law M m) (fun φ => φ 0)| ≤ Cw * T.coup M m + 3 * (Cw * T.coup M m) ^ 2 := by
    obtain ⟨M₀, hM₀⟩ := hg2 T m
    filter_upwards [eventually_ge_atTop M₀] with M hM
    obtain ⟨hM', hm, hDom, _, hW⟩ := hM₀ M hM
    have hprob := (hDom.1 m hm).isProbabilityMeasure
    have hm6 := (hMoment M hM' 6 (by norm_num)).1 m hm 0
    have h6lp := (block_memLp_six_of_enorm (measurable_pi_apply 0) _ hm6).1
    let : IsProbabilityMeasure (T.law M m) := hprob
    let : IsProbabilityMeasure (levelLaw D.b D.Q M (T.lam M) g m) := hprob
    exact blockTuned_level_cum4_abs T M m Cw hprob
      (power_integrable (h6lp.mono_exponent (show (2 : ℝ≥0∞) ≤ 6 by norm_num)))
      (power_integrable (h6lp.mono_exponent (show (4 : ℝ≥0∞) ≤ 6 by norm_num))) hW
  have hSb (m : ℕ) : |s m| ≤ Cw * γ m + 3 * (Cw * γ m) ^ 2 + Cb / (D.b : ℝ) ^ m :=
    blockTuned_critical_abs T m Cw Cb (hS m) (hObs' m) (hLevel m)
  have hJ (m : ℕ) : |J m - blockIntegral| ≤ Cq / (D.b : ℝ) ^ m := by
    simpa only [J, Nat.cast_pow] using (hquad (D.b ^ m) ho.pow (pow_pos D.b_pos _)).2
  have hLim (m : ℕ) : Tendsto
      (fun M => latticeBlockIntegral D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m))
      atTop (𝓝 ((v m)⁻¹ ^ 4 * J m)) := by
    obtain ⟨M₀, hM₀⟩ := hg2 T m
    refine blockTuned_reference_tendsto h10 h9 T hb ho hQ hθ m
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hγv m).2.1) ?_
    exact (eventually_ge_atTop M₀).mono fun M hM => (hM₀ M hM).2.2.2.1
  have hConsLim (m : ℕ) :
      |s (m + 1) - s m + 6 * (v (m + 1) ^ 2 * γ (m + 1) - v m ^ 2 * γ m) *
        ((v (m + 1))⁻¹ ^ 4 * J (m + 1))| ≤
      C1 * (γ (m + 1) ^ 3 + D.ell (m + 1) ^ (-c) + (1 / 2 : ℝ) ^ (m + 1)) +
        (Cb / (D.b : ℝ) ^ (m + 1) + Cb / (D.b : ℝ) ^ m) := by
    obtain ⟨M₀, hM₀⟩ := hg1 T (m + 1) (by omega)
    refine blockTuned_consecutive_limit T m C1 c Cb hS hObs' (hLim (m + 1)) ?_
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have h := (hM₀ M hM).2.2.2.2.2.2
    rwa [show m + 1 - 1 = m by omega] at h
  exact discrepancy_from_limits T hb hg0 hstiff hI hν hc hcf hK hC1 hCw hCb hCq
    (fun m => (hsize m).1) hγv hγ0 hcomparable hincrements hsum hGtail hSb J hJ hConsLim

end Phi44.Proofs
