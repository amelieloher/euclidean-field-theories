module

public import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 2.4(i) of the SHF paper, and the limit of `γ(v)`

Source: `paper-shf/sections/02-setting.tex:183-189` (Proposition 2.4(i), (ii)), proof at
`02-setting.tex:201-203`:

"(i) This is Lemma 2.3(d) with `Ψ(g) = g` and `Ψ(g) = g²`.
(ii) By [ALstrong, Lemma 5.2], `-C ≤ γ(v)T - E[G_T] ≤ CT^{3/5}`, so `|E[G_T]/T - γ(v)| ≤ CT^{-2/5}`
for all `v ≤ 1` and `T ≥ 2`: the limit in `T` is uniform in `v`. By (i), `E[G_T]/T → E[G^*_T]/T`
as `v → 0` for each `T`. Hence for `v, v' ≤ 1` the difference `|γ(v) - γ(v')|` is at most
`2CT^{-2/5}` plus a quantity that tends to zero as `v, v' → 0`, so `γ(v)` has a limit `γ_*`, and
`|E[G^*_T]/T - γ_*| ≤ CT^{-2/5}`."

Lean form: along a sequence `v_k → 0` as in `Transfer.partSequence.Stmt`.
[ALstrong, Lemma 5.2] is Lemma 9.3 of the original paper (`KPZ.Deficit.Stmt`, proved as `KPZ.deficit_bounds`)
at the window `𝔉_±(1)`, which holds in units of `R_*` for `v ≤ 1` (`Strong.starWindow`). The
argument of (ii) is the real-analysis lemma `exists_tendsto_of_uniform`. Lemma 2.3(d) is the
hypothesis `KernelLimit.partMoments.Stmt`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.Transfer

/-- `|a - gT| ≤ CT^{3/5}` gives `|a/T - g| ≤ CT^{-2/5}`. -/
public theorem abs_div_sub_le {a g C T : ℝ} (hT : 0 < T)
    (h : |a - g * T| ≤ C * T ^ (3 / 5 : ℝ)) : |a / T - g| ≤ C * T ^ (-(2 / 5) : ℝ) := by
  have he : a / T - g = (a - g * T) / T := by field_simp
  rw [he, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  calc |a - g * T| ≤ C * T ^ (3 / 5 : ℝ) := h
    _ = C * T ^ (-(2 / 5) : ℝ) * T := by
        rw [mul_assoc, ← Real.rpow_add_one hT.ne']
        norm_num

/-- `CT^{-2/5} → 0`. -/
public theorem tendsto_mul_rpow_neg_two_fifths (C : ℝ) :
    Tendsto (fun T : ℝ => C * T ^ (-(2 / 5) : ℝ)) atTop (𝓝 0) := by
  simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul C

/-- **The argument of Proposition 2.4(ii).** If `|m_k(T) - γ_k T| ≤ CT^{3/5}` for all `T ≥ 2` and
all large `k`, and `m_k(T) → M(T)` for each `T ≥ 2`, then `γ_k` has a limit `g`, and
`|M(T) - gT| ≤ CT^{3/5}` for `T ≥ 2`. -/
public theorem exists_tendsto_of_uniform {γ : ℕ → ℝ} {m : ℕ → ℝ → ℝ} {M : ℝ → ℝ} {C : ℝ}
    (hm : ∀ T, 2 ≤ T → Tendsto (fun k => m k T) atTop (𝓝 (M T)))
    (hb : ∀ᶠ k in atTop, ∀ T, 2 ≤ T → |m k T - γ k * T| ≤ C * T ^ (3 / 5 : ℝ)) :
    ∃ g, Tendsto γ atTop (𝓝 g) ∧ ∀ T, 2 ≤ T → |M T - g * T| ≤ C * T ^ (3 / 5 : ℝ) := by
  have hcauchy : CauchySeq γ := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨T, hTε, hT⟩ := (((tendsto_mul_rpow_neg_two_fifths C).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and (eventually_ge_atTop 2)).exists
    have hT0 : 0 < T := by linarith
    have hconv : Tendsto (fun k => m k T / T) atTop (𝓝 (M T / T)) := (hm T hT).div_const T
    have hev := (hconv.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 8))).and hb
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    refine ⟨K, fun n hn => ?_⟩
    obtain ⟨hn1, hn2⟩ := hK n hn
    obtain ⟨hK1, hK2⟩ := hK K le_rfl
    have a1 := abs_div_sub_le hT0 (hn2 T hT)
    have a2 := abs_div_sub_le hT0 (hK2 T hT)
    rw [Real.dist_eq] at hn1 hK1
    rw [Real.dist_eq]
    obtain ⟨a1l, a1r⟩ := abs_le.1 a1
    obtain ⟨a2l, a2r⟩ := abs_le.1 a2
    obtain ⟨b1l, b1r⟩ := abs_lt.1 hn1
    obtain ⟨b2l, b2r⟩ := abs_lt.1 hK1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g, hg, fun T hT => ?_⟩
  have hlim : Tendsto (fun k => |m k T - γ k * T|) atTop (𝓝 |M T - g * T|) :=
    ((hm T hT).sub (hg.mul_const T)).abs
  exact le_of_tendsto hlim (hb.mono fun k hk => hk T hT)

/-- `|M(T) - gT| ≤ CT^{3/5}` for `T ≥ 2` gives `M(T)/T → g`. -/
public theorem tendsto_div_of_bound {M : ℝ → ℝ} {g C : ℝ}
    (hb : ∀ T, 2 ≤ T → |M T - g * T| ≤ C * T ^ (3 / 5 : ℝ)) :
    Tendsto (fun T => M T / T) atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_
    (tendsto_mul_rpow_neg_two_fifths C)
  filter_upwards [eventually_ge_atTop 2] with T hT
  rw [Real.norm_eq_abs]
  exact abs_div_sub_le (by linarith) (hb T hT)

/-- The deficit bounds of [ALstrong, Lemma 5.2] in units of `R_*`, for `0 < v ≤ 1`, in the form
`|E[G_T] - γ(v)T| ≤ CT^{3/5}`, with `E[G_T]/T → γ(v)`. -/
public theorem exists_deficit_bound (η : Mollifier) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ v : ℝ, 0 < v → v ≤ 1 →
      Tendsto (fun T => meanHeight η (refCutoff v) v P ξ T / T) atTop
        (𝓝 (velocity η (refCutoff v) v P ξ)) ∧
      ∀ T : ℝ, 2 ≤ T →
        -C ≤ velocity η (refCutoff v) v P ξ * T - meanHeight η (refCutoff v) v P ξ T ∧
        velocity η (refCutoff v) v P ξ * T - meanHeight η (refCutoff v) v P ξ T ≤
          C * T ^ (3 / 5 : ℝ) ∧
        |meanHeight η (refCutoff v) v P ξ T - velocity η (refCutoff v) v P ξ * T| ≤
          C * T ^ (3 / 5 : ℝ) := by
  obtain ⟨C, hC, hdef⟩ := KPZ.deficit_bounds η (max 1 1) (le_max_left _ _)
  refine ⟨C, hC, fun Ω _ P _ ξ hξ v hv hv1 => ?_⟩
  obtain ⟨-, hlim, -, -, hD, -⟩ := hdef Ω P ξ hξ (refCutoff v) v (Strong.starWindow 1 v hv hv1).2.1
  refine ⟨hlim, fun T hT => ?_⟩
  obtain ⟨hD1, hD2⟩ := hD T hT
  unfold deficit at hD1 hD2
  have hT1 : 1 ≤ T ^ (3 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨hD1, hD2, ?_⟩
  rw [abs_sub_comm, abs_le]
  constructor <;> nlinarith

section Seq

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- The smoothing triple `(1, 0, T)` for `T > 2`. -/
@[expose] public def tripleOne (T : ℝ) (hT : 2 < T) : SmoothingTriple :=
  ⟨(1, 0, T), one_pos, by linarith⟩

/-- **Proposition 2.4(i), the means.** `E[G_T] → E[G^*_T]` for `T ≥ 2`. -/
public theorem tendsto_meanHeight (hd : KernelLimit.partMoments.Stmt)
    (h : RefSeqLimit η v N P Z) (T : ℝ) (hT : 2 ≤ T) :
    Tendsto (fun k => meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T) atTop
      (𝓝 (∫ ω, flowGain Z 1 0 T 0 0 ω ∂P)) := by
  rcases hT.lt_or_eq with hT2 | rfl
  · refine (tendsto_mean_variance hd h (tripleOne T hT2) 0 0).1.congr fun k => ?_
    unfold meanHeight
    exact integral_congr_ae ((ae_smoothedGain_one_eq (Real.exp_pos _) (h.1 k).le
      (N.white k).toIsWhiteNoise hT).mono fun ω hω => hω 0 0)
  · have h0 : ∫ ω, flowGain Z 1 0 2 0 0 ω ∂P = 0 := by
      simp [flowGain_of_not_lt Z (show ¬ (0 : ℝ) + 2 * 1 < 2 by norm_num)]
    rw [h0]
    simp only [meanHeight_of_le_two (N.white _).toIsWhiteNoise le_rfl]
    exact tendsto_const_nhds

/-- **Proposition 2.4(i), the sizes.** `A_v(T) → A_*(T)` for `T ≥ 2`. -/
public theorem tendsto_twoEndedGrowthSize (hd : KernelLimit.partMoments.Stmt)
    (h : RefSeqLimit η v N P Z) (T : ℝ) (hT : 2 ≤ T) :
    Tendsto (fun k => twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T) atTop
      (𝓝 (flowSize P Z 1 T)) := by
  rcases hT.lt_or_eq with hT2 | rfl
  · have hA : flowSize P Z 1 T = 1 + Real.sqrt (variance (flowGain Z 1 0 T 0 0) P) := by
      unfold flowSize
      rw [ite_eq_left (by linarith)]
    rw [hA]
    refine ((tendsto_mean_variance hd h (tripleOne T hT2) 0 0).2.sqrt.const_add 1).congr
      fun k => ?_
    unfold twoEndedGrowthSize
    change 1 + Real.sqrt (variance (smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) 1 0 T 0 0)
      (N.P k)) = _
    rw [variance_congr ((ae_smoothedGain_one_eq (show 0 < refCutoff (v k) from Real.exp_pos _)
      (h.1 k).le (N.white k).toIsWhiteNoise hT).mono fun ω hω => hω 0 0)]
  · rw [flowSize_of_le_two P Z le_rfl]
    simp only [Strong.twoEndedGrowthSize_eq_one (N.white _).toIsWhiteNoise le_rfl]
    exact tendsto_const_nhds

/-- **Proposition 2.4(ii), the limit of `γ(v)`.** Along the sequence, `γ(v_k)` converges, to the
free energy `γ_*` of `Z`, and `|E[G^*_T] - γ_* T| ≤ CT^{3/5}` for `T ≥ 2`, with the constant of
`exists_deficit_bound`. -/
public theorem tendsto_velocity (hd : KernelLimit.partMoments.Stmt)
    (h : RefSeqLimit η v N P Z) :
    Tendsto (fun k => velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k)) atTop
      (𝓝 (flowFreeEnergy P Z 1)) ∧
    Tendsto (fun T => (∫ ω, flowGain Z 1 0 T 0 0 ω ∂P) / T) atTop (𝓝 (flowFreeEnergy P Z 1)) := by
  obtain ⟨C, -, hdef⟩ := exists_deficit_bound η
  have hb : ∀ᶠ k in atTop, ∀ T, 2 ≤ T →
      |meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T -
        velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) * T| ≤ C * T ^ (3 / 5 : ℝ) := by
    filter_upwards [h.eventually_le_one] with k hk T hT
    exact ((hdef (N.Ω k) (N.P k) (N.ξ k) (N.white k) (v k) (h.1 k) hk).2 T hT).2.2
  obtain ⟨g, hg, hbound⟩ := exists_tendsto_of_uniform (tendsto_meanHeight hd h) hb
  have hM := tendsto_div_of_bound hbound
  have heq : flowFreeEnergy P Z 1 = g := hM.limUnder_eq
  rw [heq]
  exact ⟨hg, hM⟩

end Seq

/-- **Proposition 2.4(i)** (`p.transfer`, `paper-shf/sections/02-setting.tex:183-189`), given
Lemma 2.3(d) (`KernelLimit.partMoments.Stmt`). -/
public theorem _root_.KPZ.SHF.transfer_partSequence_of (hd : KernelLimit.partMoments.Stmt) :
    Transfer.partSequence.Stmt := by
  intro η v hv hv0 N Ω _ P _ Z hZ hconv
  have h : RefSeqLimit η v N P Z := ⟨hv, hv0, hZ, hconv⟩
  refine ⟨fun T hT => ⟨tendsto_meanHeight hd h T hT, tendsto_twoEndedGrowthSize hd h T hT, ?_⟩,
    (tendsto_velocity hd h).1⟩
  exact ((tendsto_twoEndedGrowthSize hd h T hT).const_mul T).sqrt

end KPZ.SHF.Transfer
