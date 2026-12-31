module

public import Phi44Eps.Statements.S9.Amplitude
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Phi44Eps.Proofs.S9.BackwardPath.Blend
import Phi44Eps.Proofs.S9.BackwardPath.HeatSums
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Weighted suprema of smooth random functions

Let `f_ω(t,·)`, `t ∈ [a,b]`, be smooth functions on `ℝ³` such that the moments of the maxima of the derivatives over unit balls have bounds that do not depend on the ball. Then `sup_{t,z} |D^k f(t,z)|/(1 + |z-b'|)`, `k ≤ 2`, has moments
of all orders `p ≥ 4`, since `∑_n (1+|n-b'|)^{-p}` is bounded (`exists_weightedSup`). This replaces the recursion for the moments of `e_r` in the paper's Lemma 9.11 (`paper/phi44eps.tex`, line 3232).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

variable {Ω : Type} [MeasurableSpace Ω]

/-- The partial derivatives of a random `C²` function are random variables. -/
theorem measurable_coordDeriv {f : Ω → Space → ℝ} (hf : ∀ ω, ContDiff ℝ 2 (f ω)) (hm : ∀ z, Measurable fun ω => f ω z) : ∀ {k : ℕ} (_ : k ≤ 2) (i : Fin k → Fin 3) (z : Space), Measurable fun ω => coordDeriv i (f ω) z
  | 0, _, i, z => by simpa only [coordDeriv, iteratedFDeriv_zero_apply] using hm z
  | k + 1, hk, i, z => by
    have IH := measurable_coordDeriv hf hm (by omega : k ≤ 2) (Fin.tail i)
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => ((n : ℝ) + 1) * (coordDeriv (Fin.tail i) (f ω) (z + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single (i 0) 1) - coordDeriv (Fin.tail i) (f ω) z))
      (fun n => ((IH _).sub (IH _)).const_mul _) (tendsto_pi_nhds.2 fun ω => ?_)
    have hd : DifferentiableAt ℝ (coordDeriv (Fin.tail i) (f ω)) z := by
      have h1 := (hf ω).differentiable_iteratedFDeriv (m := k) (by exact_mod_cast (by omega : k < 2)) z
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space) ℝ fun j => EuclideanSpace.single (Fin.tail i j) (1 : ℝ)).differentiableAt).comp z h1
    rw [coordDeriv_succ (n := 2) (hf ω) (by exact_mod_cast (by omega : k < 2)) i z]
    have h2 := (hd.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single (i 0) (1 : ℝ))).tendsto_slope_zero
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), .of_forall fun n => ?_⟩
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (inv_pos.2 this).ne'
    refine (h2.comp h3).congr fun n => ?_
    simp only [Function.comp_apply, inv_inv, smul_eq_mul]

/-- The sum of `(1 + |n - b|)^{-4}` over the sites. -/
theorem exists_tsum_weight_le : ∃ S : ℝ, 0 ≤ S ∧ ∀ (b : Space) (p : ℕ), 4 ≤ p → ∑' n : Site, ENNReal.ofReal ((1 + ‖siteToSpace n - b‖)⁻¹) ^ p ≤ ENNReal.ofReal S := by
  have h4 : Integrable fun p : Space => (1 + ‖p‖) ^ (-(4 : ℝ)) := integrable_one_add_norm (by simp; norm_num)
  refine ⟨16 * ∫ p : Space, (1 + ‖p‖) ^ (-(4 : ℝ)), mul_nonneg (by norm_num) (integral_nonneg fun p => by positivity), fun b p hp => ?_⟩
  have e (w : Space) : (1 + ‖w‖) ^ (-(4 : ℝ)) = ((1 + ‖w‖)⁻¹) ^ 4 := by
    have h0 : 0 < 1 + ‖w‖ := by positivity
    rw [Real.rpow_neg h0.le, inv_pow]
    congr 1
    exact_mod_cast Real.rpow_natCast (1 + ‖w‖) 4
  refine (tsum_le_lintegral (g := fun w => ENNReal.ofReal (16 * (1 + ‖w - b‖) ^ (-(4 : ℝ)))) fun z w hzw => ?_).trans ?_
  · have h0 : 0 < 1 + ‖siteToSpace z - b‖ := by positivity
    have h0' : 0 < 1 + ‖w - b‖ := by positivity
    have h1 : (1 + ‖siteToSpace z - b‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg (siteToSpace z - b)])
    have h2 : (1 + ‖siteToSpace z - b‖)⁻¹ ≤ 2 * (1 + ‖w - b‖)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h0', inv_mul_le_iff₀ h0]
      have := norm_sub_le_norm_sub_add_norm_sub w (siteToSpace z) b
      nlinarith [norm_nonneg (siteToSpace z - b)]
    rw [← ENNReal.ofReal_pow (by positivity), e]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_of_le_one (by positivity) h1 hp).trans ((pow_le_pow_left₀ (by positivity) h2 4).trans_eq ?_))
    rw [mul_pow]
    norm_num
  · rw [lintegral_sub_right_eq_self (fun w : Space => ENNReal.ofReal (16 * (1 + ‖w‖) ^ (-(4 : ℝ)))) b, ← ofReal_integral_eq_lintegral_ofReal (h4.const_mul 16) (.of_forall fun w => by positivity), integral_const_mul]

private theorem exists_site_lt (z : Space) : ∃ n : Site, ‖z - siteToSpace n‖ < 1 := by
  refine ⟨fun k => round (z k), ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_three]
  have h (k : Fin 3) : ‖(z - siteToSpace fun k => round (z k)) k‖ ^ 2 ≤ 1 / 4 := by
    have h1 : ‖(z - siteToSpace fun k => round (z k)) k‖ ≤ 1 / 2 := abs_sub_round (z k)
    calc _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by norm_num
  linarith [h 0, h 1, h 2]

theorem iSup_pow_le_tsum {ι : Type*} (f : ι → ℝ≥0∞) {p : ℕ} (hp : p ≠ 0) : (⨆ i, f i) ^ p ≤ ∑' i, f i ^ p := by
  rw [ENNReal.iSup_pow_of_ne_zero hp]
  exact iSup_le fun i => ENNReal.le_tsum (f := fun i => f i ^ p) i

/-- The directions of the partial derivatives of order at most two. -/
abbrev Dirs : Type := (k : Fin 3) × (Fin k → Fin 3)

/-- The maximum of a partial derivative over a dense sequence of times and points of the unit ball at `n`. -/
private noncomputable def localMax {a b : ℝ} (τ : ℕ → Icc a b) (M : Ω → ℝ → Space → ℝ) (i : Dirs) (n : Site) (ω : Ω) : ℝ≥0∞ := by
  classical exact ⨆ l, ⨆ j, if ‖TopologicalSpace.denseSeq Space j - siteToSpace n‖ ≤ 1 then ENNReal.ofReal |coordDeriv i.2 (M ω (τ l)) (TopologicalSpace.denseSeq Space j)| else 0

private theorem measurable_localMax {a b : ℝ} (τ : ℕ → Icc a b) {M : Ω → ℝ → Space → ℝ} (hm : ∀ r z, Measurable fun ω => M ω r z) (hs : ∀ ω, ∀ r ∈ Icc a b, ContDiff ℝ 2 (M ω r)) (i : Dirs) (n : Site) :
    Measurable (localMax τ M i n) := by
  unfold localMax
  refine Measurable.iSup fun l => Measurable.iSup fun j => ?_
  split_ifs
  · have h1 : Measurable fun ω => coordDeriv i.2 (M ω (τ l)) (TopologicalSpace.denseSeq Space j) := measurable_coordDeriv (fun ω => hs ω _ (τ l).2) (hm _) (by omega) i.2 _
    exact (continuous_abs.measurable.comp h1).ennreal_ofReal
  · exact measurable_const

omit [MeasurableSpace Ω] in
private theorem localMax_le {a b : ℝ} (τ : ℕ → Icc a b) (M : Ω → ℝ → Space → ℝ) (i : Dirs) (n : Site) (ω : Ω) :
    localMax τ M i n ω ≤ ⨆ r ∈ Icc a b, ⨆ z ∈ Metric.closedBall (siteToSpace n) 1, ENNReal.ofReal ‖iteratedFDeriv ℝ i.1 (M ω r) z‖ := by
  unfold localMax
  refine iSup_le fun l => iSup_le fun j => ?_
  split_ifs with h
  · refine le_trans (ENNReal.ofReal_le_ofReal (abs_coordDeriv_le _ _ _)) ?_
    exact le_iSup₂_of_le (τ l : ℝ) (τ l).2 (le_iSup₂_of_le (TopologicalSpace.denseSeq Space j) (by rwa [Metric.mem_closedBall, dist_eq_norm]) le_rfl)
  · exact zero_le

omit [MeasurableSpace Ω] in
/-- The maximum over the dense set is the maximum. -/
private theorem le_localMax {a b : ℝ} {τ : ℕ → Icc a b} (hτ : DenseRange τ) {M : Ω → ℝ → Space → ℝ} (hc : ∀ ω, ∀ k : ℕ, ContinuousOn (fun i : ℝ × Space => iteratedFDeriv ℝ k (M ω i.1) i.2) (Icc a b ×ˢ univ))
    (i : Dirs) (n : Site) (ω : Ω) {t : ℝ} (ht : t ∈ Icc a b) {z : Space} (hz : ‖z - siteToSpace n‖ < 1) : ENNReal.ofReal |coordDeriv i.2 (M ω t) z| ≤ localMax τ M i n ω := by
  by_contra hlt
  rw [not_le] at hlt
  have hcd : Continuous fun x : Icc a b × Space => ENNReal.ofReal |coordDeriv i.2 (M ω x.1) x.2| := by
    have h1 : Continuous fun x : Icc a b × Space => iteratedFDeriv ℝ i.1 (M ω x.1) x.2 :=
      (hc ω i.1).comp_continuous (f := fun x : Icc a b × Space => ((x.1 : ℝ), x.2)) (by fun_prop) fun x => ⟨x.1.2, mem_univ _⟩
    have h2 : Continuous fun x : Icc a b × Space => coordDeriv i.2 (M ω x.1) x.2 :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i.1 => Space) ℝ fun j => EuclideanSpace.single (i.2 j) (1 : ℝ)).continuous.comp h1
    exact ENNReal.continuous_ofReal.comp h2.abs
  have hdist : Continuous fun x : Icc a b × Space => ‖x.2 - siteToSpace n‖ := (continuous_snd.sub continuous_const).norm
  have hopen : IsOpen ({x : Icc a b × Space | localMax τ M i n ω < ENNReal.ofReal |coordDeriv i.2 (M ω x.1) x.2|} ∩ {x | ‖x.2 - siteToSpace n‖ < 1}) :=
    (isOpen_lt continuous_const hcd).inter (isOpen_lt hdist continuous_const)
  have hd : DenseRange (Prod.map τ (TopologicalSpace.denseSeq Space)) := hτ.prodMap (TopologicalSpace.denseRange_denseSeq _)
  obtain ⟨⟨l, j⟩, h1, h2⟩ := hd.exists_mem_open hopen ⟨(⟨t, ht⟩, z), hlt, hz⟩
  refine absurd (show localMax τ M i n ω < ENNReal.ofReal |coordDeriv i.2 (M ω (τ l)) (TopologicalSpace.denseSeq Space j)| from h1) (not_lt.2 ?_)
  unfold localMax
  refine le_iSup₂_of_le l j ?_
  rw [ite_eq_left (show ‖TopologicalSpace.denseSeq Space j - siteToSpace n‖ ≤ 1 from h2.le)]

/-- The sum over the balls. -/
private theorem lintegral_iSup_le {P : Measure Ω} {S : ℝ} (hsum : ∀ (b : Space) (p : ℕ), 4 ≤ p → ∑' n : Site, ENNReal.ofReal ((1 + ‖siteToSpace n - b‖)⁻¹) ^ p ≤ ENNReal.ofReal S) {Y : Dirs → Site → Ω → ℝ≥0∞} (hYm : ∀ i n, Measurable (Y i n))
    {A : Dirs → ℝ} (hA : ∀ i, 0 ≤ A i) {p : ℕ} (hp : 4 ≤ p) (hY : ∀ i n, ∫⁻ ω, Y i n ω ^ p ∂P ≤ ENNReal.ofReal (A i)) (b' : Space) :
    ∫⁻ ω, (18 * ⨆ x : Dirs × Site, Y x.1 x.2 ω * ENNReal.ofReal ((1 + ‖siteToSpace x.2 - b'‖)⁻¹)) ^ p ∂P ≤ ENNReal.ofReal (18 ^ p * ((∑ i, A i) * S)) := by
  have hp0 : p ≠ 0 := by omega
  let w : Site → ℝ≥0∞ := fun n => ENNReal.ofReal ((1 + ‖siteToSpace n - b'‖)⁻¹)
  have hm (x : Dirs × Site) : Measurable fun ω => Y x.1 x.2 ω ^ p * w x.2 ^ p := ((hYm x.1 x.2).pow_const p).mul_const _
  have hm' : Measurable fun ω => ∑' x : Dirs × Site, Y x.1 x.2 ω ^ p * w x.2 ^ p := Measurable.tsum hm
  have e18 : (18 : ℝ≥0∞) ^ p = ENNReal.ofReal (18 ^ p) := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  calc _ ≤ ∫⁻ ω, 18 ^ p * ∑' x : Dirs × Site, Y x.1 x.2 ω ^ p * w x.2 ^ p ∂P := by
        refine lintegral_mono fun ω => ?_
        dsimp only
        rw [mul_pow]
        exact mul_le_mul_right ((iSup_pow_le_tsum _ hp0).trans_eq (tsum_congr fun _ => mul_pow _ _ _)) _
    _ = 18 ^ p * ∑' x : Dirs × Site, (∫⁻ ω, Y x.1 x.2 ω ^ p ∂P) * w x.2 ^ p := by
        rw [lintegral_const_mul _ hm', lintegral_tsum fun x => (hm x).aemeasurable]
        congr 1
        exact tsum_congr fun x => lintegral_mul_const _ ((hYm x.1 x.2).pow_const p)
    _ ≤ 18 ^ p * ∑' x : Dirs × Site, ENNReal.ofReal (A x.1) * w x.2 ^ p :=
        mul_le_mul_right (ENNReal.tsum_le_tsum fun x : Dirs × Site => mul_le_mul_left (hY x.1 x.2) _) _
    _ ≤ 18 ^ p * ((∑ i, ENNReal.ofReal (A i)) * ENNReal.ofReal S) := by
        refine mul_le_mul_right ?_ _
        rw [ENNReal.tsum_prod', tsum_fintype, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (hsum b' p hp) _
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hA i, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => hA i), e18, ← ENNReal.ofReal_mul (by positivity)]

omit [MeasurableSpace Ω] in
/-- The pointwise bound. -/
private theorem jet_le_iSup {f : Space → ℝ} {Y : Dirs → Site → ℝ≥0∞} (hY : ∀ i n z, ‖z - siteToSpace n‖ < 1 → ENNReal.ofReal |coordDeriv i.2 f z| ≤ Y i n) (b' : Space) (k : ℕ) (hk : k ≤ 2) (z : Space) :
    ENNReal.ofReal ‖iteratedFDeriv ℝ k f z‖ ≤ (18 * ⨆ x : Dirs × Site, Y x.1 x.2 * ENNReal.ofReal ((1 + ‖siteToSpace x.2 - b'‖)⁻¹)) * ENNReal.ofReal (1 + ‖z - b'‖) := by
  obtain ⟨n, hn⟩ := exists_site_lt z
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Fin k → Fin 3 => |coordDeriv i f z|
  have h1 := hY ⟨⟨k, by omega⟩, i₀⟩ n z hn
  have h7 := le_iSup (fun x : Dirs × Site => Y x.1 x.2 * ENNReal.ofReal ((1 + ‖siteToSpace x.2 - b'‖)⁻¹)) (⟨⟨k, by omega⟩, i₀⟩, n)
  dsimp only at h1 h7
  generalize Y ⟨⟨k, by omega⟩, i₀⟩ n = y at h1 h7
  have h2 := norm_iteratedFDeriv_le hi₀
  have h3 : (3 : ℝ) ^ k ≤ 9 := (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
  have h4 : ‖iteratedFDeriv ℝ k f z‖ ≤ 9 * |coordDeriv i₀ f z| := h2.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have h5 : 0 < 1 + ‖siteToSpace n - b'‖ := by positivity
  have h6 : 1 ≤ ENNReal.ofReal ((1 + ‖siteToSpace n - b'‖)⁻¹) * ENNReal.ofReal (2 * (1 + ‖z - b'‖)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, inv_mul_eq_div, one_le_div h5]
    have := norm_sub_le_norm_sub_add_norm_sub (siteToSpace n) z b'
    rw [norm_sub_rev (siteToSpace n) z] at this
    linarith [norm_nonneg (z - b')]
  calc _ ≤ 9 * y := by
        refine (ENNReal.ofReal_le_ofReal h4).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right h1 _
    _ ≤ 9 * (y * (ENNReal.ofReal ((1 + ‖siteToSpace n - b'‖)⁻¹) * ENNReal.ofReal (2 * (1 + ‖z - b'‖)))) := mul_le_mul_right (le_mul_of_one_le_right zero_le h6) _
    _ = 18 * (y * ENNReal.ofReal ((1 + ‖siteToSpace n - b'‖)⁻¹)) * ENNReal.ofReal (1 + ‖z - b'‖) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, show (18 : ℝ≥0∞) = 9 * 2 by norm_num]
        ring
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right h7 _) _

/-- **The weighted supremum of the derivatives.** -/
theorem exists_weightedSup (C : ℕ → ℕ → ℝ) : ∃ C' : ℕ → ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ℝ → Space → ℝ) (a b : ℝ), a ≤ b → (∀ r z, Measurable fun ω => M ω r z) →
    (∀ ω, ∀ r ∈ Icc a b, ContDiff ℝ 2 (M ω r)) → (∀ ω, ∀ k : ℕ, ContinuousOn (fun i : ℝ × Space => iteratedFDeriv ℝ k (M ω i.1) i.2) (Icc a b ×ˢ univ)) →
    (∀ (k p : ℕ) (z₀ : Space), ∫⁻ ω, (⨆ r ∈ Icc a b, ⨆ z ∈ Metric.closedBall z₀ 1, ENNReal.ofReal ‖iteratedFDeriv ℝ k (M ω r) z‖) ^ p ∂P ≤ ENNReal.ofReal (C k p)) → ∀ b' : Space,
      ∃ W : Ω → ℝ≥0∞, Measurable W ∧ (∀ p, 4 ≤ p → ∫⁻ ω, W ω ^ p ∂P ≤ ENNReal.ofReal (C' p)) ∧
        ∀ ω, ∀ t ∈ Icc a b, ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k (M ω t) z‖ ≤ W ω * ENNReal.ofReal (1 + ‖z - b'‖) := by
  obtain ⟨S, -, hsum⟩ := exists_tsum_weight_le
  refine ⟨fun p => 18 ^ p * ((∑ i : Dirs, |C i.1 p|) * S), ?_⟩
  intro Ω _ P M a b hab hm hs hc hmom b'
  have hne : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → Icc a b, DenseRange τ := ⟨_, TopologicalSpace.denseRange_denseSeq _⟩
  have hYm := measurable_localMax τ hm hs
  have hY (p : ℕ) (i : Dirs) (n : Site) : ∫⁻ ω, localMax τ M i n ω ^ p ∂P ≤ ENNReal.ofReal |C i.1 p| :=
    (lintegral_mono fun ω => pow_le_pow_left₀ zero_le (localMax_le τ M i n ω) p).trans ((hmom i.1 p _).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  have hle (ω : Ω) (t : ℝ) (ht : t ∈ Icc a b) (i : Dirs) (n : Site) (z : Space) (hz : ‖z - siteToSpace n‖ < 1) := le_localMax hτ hc i n ω ht hz
  generalize localMax τ M = Y at hYm hY hle
  exact ⟨fun ω => 18 * ⨆ x : Dirs × Site, Y x.1 x.2 ω * ENNReal.ofReal ((1 + ‖siteToSpace x.2 - b'‖)⁻¹), (Measurable.iSup fun x : Dirs × Site => (hYm x.1 x.2).mul_const _).const_mul _,
    fun p hp => lintegral_iSup_le hsum hYm (fun _ => abs_nonneg _) hp (hY p) b', fun ω t ht k hk z => jet_le_iSup (Y := fun i n => Y i n ω) (hle ω t ht) b' k hk z⟩

end Phi44Eps.Proofs.BackPath
