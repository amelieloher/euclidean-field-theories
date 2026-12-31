module

public import Phi44.Proofs.S1314.Generator.BoxSmooth
public import Phi44.Proofs.S1314.TorusRev.Wiener.Basic
import Phi44.Proofs.P1.DynExist.Chaining
import Phi44.Proofs.S1314.Generator.Ito.GaussianFourth
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Fourth moments of the sup norm of the driving path on a finite time interval. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Phi44.Proofs.DynExist
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.Generator

open Phi44.Proofs.Generator.Ito Phi44.Proofs.TorusRev.Wiener

variable {ι : Type*} [Fintype ι]

private abbrev pathCoord (i : ι) (w : WienerPath ι) (r : ℝ) : ℝ := w r.toNNReal i

private theorem grid_lintegral (i : ι) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ∫⁻ w, ‖Dn (pathCoord i w) T n‖ₑ ^ 4 ∂wienerMeasure ι ≤
      (ouGauss4 * ENNReal.ofReal T ^ 2) * (2⁻¹ : ℝ≥0∞) ^ n := by
  let δ : ℝ := T / (2 : ℝ) ^ n
  let Δ (k : ℕ) (w : WienerPath ι) :=
    pathCoord i w (((k : ℝ) + 1) * T / 2 ^ n) - pathCoord i w ((k : ℝ) * T / 2 ^ n)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hm (k : ℕ) : Measurable (Δ k) :=
    (measurable_eval_coord _ _).sub (measurable_eval_coord _ _)
  have hstep (k : ℕ) :
      ∫⁻ w, ‖Δ k w‖ₑ ^ 4 ∂wienerMeasure ι = ouGauss4 * ENNReal.ofReal δ ^ 2 := by
    let s : ℝ := (k : ℝ) * T / 2 ^ n
    let t : ℝ := ((k : ℝ) + 1) * T / 2 ^ n
    have hs : 0 ≤ s := by dsimp only [s]; positivity
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    have hts : t - s = δ := by dsimp only [t, s, δ]; ring
    have hmap := map_increment_coord ι i (s := s.toNNReal) (t := t.toNNReal)
      (Real.toNNReal_mono (sub_nonneg.mp (hts.trans_ge hδ)))
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht, hts] at hmap
    change (wienerMeasure ι).map (Δ k) = _ at hmap
    rw [← lintegral_map (f := fun z : ℝ => ‖z‖ₑ ^ 4) (by fun_prop) (hm k), hmap,
      lintegral_enorm_pow_four_gaussianReal]
    rfl
  calc
    _ ≤ ∫⁻ w, ∑ k ∈ Finset.range (2 ^ n), ‖Δ k w‖ₑ ^ 4 ∂wienerMeasure ι := by
      apply lintegral_mono
      intro w
      change ‖Dn (pathCoord i w) T n‖ₑ ^ 4 ≤ ∑ k ∈ Finset.range (2 ^ n), ‖Δ k w‖ₑ ^ 4
      rw [show ‖Dn (pathCoord i w) T n‖ₑ = ENNReal.ofReal (Dn (pathCoord i w) T n) from
        Real.enorm_eq_ofReal (Dn_nonneg _ _ _), ← ENNReal.ofReal_pow (Dn_nonneg _ _ _)]
      have he (k : ℕ) : ‖Δ k w‖ₑ ^ 4 = ENNReal.ofReal (Δ k w ^ 4) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      simp_rw [he]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact Dn_pow_four_le _ _ _
    _ = _ := by
      rw [lintegral_finsetSum _ (fun k _ => (hm k).enorm.pow_const _)]
      simp only [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hδ' : ENNReal.ofReal δ = ENNReal.ofReal T * (2⁻¹ : ℝ≥0∞) ^ n := by
        unfold δ
        rw [div_eq_mul_inv, ← inv_pow, ENNReal.ofReal_mul hT, ENNReal.ofReal_pow (by positivity)]
        rw [show ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num]
      rw [hδ', mul_pow, pow_two ((2⁻¹ : ℝ≥0∞) ^ n)]
      have hc : (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ n = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_pow]
      calc
        _ = ((2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ n) *
            (ouGauss4 * ENNReal.ofReal T ^ 2 * (2⁻¹ : ℝ≥0∞) ^ n) := by ac_rfl
        _ = _ := by rw [hc, one_mul]

private theorem coordinate_majorant (i : ι) {T : ℝ} (hT : 0 < T) :
    ∃ G : WienerPath ι → ℝ, MemLp G 4 (wienerMeasure ι) ∧
      ∀ᵐ w ∂wienerMeasure ι, ∀ s ∈ Icc 0 T, ‖pathCoord i w s‖ ≤ G w := by
  let Q (n : ℕ) (w : WienerPath ι) := Dn (pathCoord i w) T n
  have hQ (n : ℕ) : Measurable (Q n) := by
    let Δ (k : ℕ) (w : WienerPath ι) :=
      |pathCoord i w (((k : ℝ) + 1) * T / 2 ^ n) - pathCoord i w ((k : ℝ) * T / 2 ^ n)|
    have hm (k : ℕ) : Measurable (Δ k) := by
      unfold Δ pathCoord
      exact continuous_abs.measurable.comp
        ((measurable_eval_coord (κ := ι) _ i).sub (measurable_eval_coord (κ := ι) _ i))
    let hs : (Finset.range (2 ^ n)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos n)⟩
    have hh := Finset.measurable_sup' hs (f := Δ) (fun k _ => hm k)
    convert hh using 1
    funext w
    exact (Finset.sup'_apply hs Δ w).symm
  let c := (ouGauss4 * ENNReal.ofReal T ^ 2) ^ (1 / 4 : ℝ)
  let r := (2⁻¹ : ℝ≥0∞) ^ (1 / 4 : ℝ)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ouGauss4_lt_top.ne (by simp))
  have hr : r < 1 := by
    dsimp only [r]
    exact ENNReal.rpow_lt_one (by norm_num) (by norm_num)
  have hbound (n : ℕ) : eLpNorm (Q n) 4 (wienerMeasure ι) ≤ c * r ^ n := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hQ n).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact (ENNReal.rpow_le_rpow (grid_lintegral i hT.le n) (by norm_num)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul,
        mul_comm (n : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast])
  have ht : (∑' n, c * r ^ n) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')
  have ht' : (∑' n, eLpNorm (Q n) 4 (wienerMeasure ι)) ≠ ∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum hbound).trans_lt ht.lt_top)
  have hLp (n : ℕ) : MemLp (Q n) 4 (wienerMeasure ι) := by
    have hn : eLpNorm (Q n) 4 (wienerMeasure ι) < ∞ :=
      (ENNReal.le_tsum (f := fun k => eLpNorm (Q k) 4 (wienerMeasure ι)) n).trans_lt ht'.lt_top
    exact hn
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let A (n : ℕ) := (hLp n).toLp (Q n)
  have ha : (∑' n, ‖A n‖ₑ) ≠ ∞ := by simpa only [A, Lp.enorm_toLp] using ht'
  refine ⟨⇑(∑' n, A n), Lp.memLp _, ?_⟩
  filter_upwards [Lp.hasSum_coeFn_tsum ha, ae_all_iff.2 (fun n => (hLp n).coeFn_toLp),
    start_wienerMeasure ι] with w hw he h0
  have hm : HasSum (fun n => Q n w) ((∑' n, A n) w) := hw.congr_fun (fun n => (he n).symm)
  intro s hs
  have hc₁ : Continuous (pathCoord i w) :=
    (PiLp.continuous_apply 2 _ i).comp (w.continuous.comp continuous_real_toNNReal)
  have hb₀ : pathCoord i w 0 = 0 := by simp [pathCoord, h0]
  have hchain := abs_le_chainSup hb₀ hT hc₁.continuousOn hs
  have hN (N : ℕ) : (∑ n ∈ Finset.range (N + 1), Q n w) ≤ (∑' n, A n) w := by
    rw [← hm.tsum_eq]
    exact hm.summable.sum_le_tsum _ (fun _ _ => Dn_nonneg _ _ _)
  have hnon : 0 ≤ (∑' n, A n) w := hm.tsum_eq ▸ tsum_nonneg fun n => Dn_nonneg _ _ _
  exact (ENNReal.ofReal_le_ofReal_iff hnon).mp (by
    rw [Real.norm_eq_abs]
    exact hchain.trans (iSup_le fun n => ENNReal.ofReal_le_ofReal (hN n)))

/-- The box driver restricted to the time interval has finite fourth moment in the
sup norm under the Wiener law. -/
public theorem boxForcingOn_memLp_four (S : Finset Site) {T : ℝ} (hT : 0 < T) :
    MemLp (fun w : WienerPath S => ‖boxForcingOn w T‖) 4 (wienerMeasure S) := by
  classical
  choose G hG hbound using fun i : S => coordinate_majorant i hT
  have hsum : MemLp (fun w => ∑ i : S, G i w) 4 (wienerMeasure S) :=
    by
      have hh := memLp_finsetSum' Finset.univ (fun i _ => hG i)
      convert hh using 1
      funext w
      exact (Finset.sum_apply w Finset.univ G).symm
  have hcont : Continuous (fun w : WienerPath S => boxForcingOn w T) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hEval : Continuous (fun p : WienerPath S × ℝ≥0 => p.1 p.2) := continuous_eval
    exact (hEval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_subtype_val |>.comp continuous_snd))).sub
      (hEval.comp (continuous_fst.prodMk continuous_const))
  apply hsum.mono hcont.norm.aestronglyMeasurable
  filter_upwards [ae_all_iff.2 hbound, start_wienerMeasure S] with w hw h₀
  have hnon (i : S) : 0 ≤ G i w := (norm_nonneg _).trans (hw i 0 ⟨le_rfl, hT.le⟩)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hnon i)]
  apply (ContinuousMap.norm_le _ (Finset.sum_nonneg fun i _ => hnon i)).2
  intro s
  change ‖w (s : ℝ).toNNReal - w 0‖ ≤ _
  rw [h₀, sub_zero, ← (EuclideanSpace.basisFun S ℝ).toBasis.sum_repr (w (s : ℝ).toNNReal)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖(EuclideanSpace.basisFun S ℝ).repr (w (s : ℝ).toNNReal) i •
    EuclideanSpace.basisFun S ℝ i‖ ≤ G i w
  rw [norm_smul, EuclideanSpace.basisFun_repr, (EuclideanSpace.basisFun S ℝ).norm_eq_one, mul_one]
  exact hw i s s.2

end Phi44.Proofs.Generator
