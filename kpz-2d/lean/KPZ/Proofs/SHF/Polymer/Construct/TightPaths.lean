module

public import KPZ.Proofs.SHF.Polymer.Construct.Dyadic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The Kolmogorov–Chentsov tightness criterion on `C([a, c], ℝ²)`

Source: `paper-shf/sections/07-polymer.tex:52-56` (Step 2 of the proof of Theorem E(a): "the laws
of the position at the time `1` converge. By the criterion of Kolmogorov and Chentsov
[Kallenberg, Corollary 16.9] the laws `𝐏̄^v_T`, `v ≤ 1`, are tight on `𝒞`"; the moment bound is
`E|Y_{u'} - Y_u|⁴ ≤ C A_v(T)² (u' - u)²`).

`isTightMeasureSet_of_moment`: a set `S` of measures on `C([a, c], ℝ²)` (`a < c`) is tight if
the laws of the position at the time `a` are tight and `∫ |X_t - X_s|⁴ dμ ≤ C (t - s)²` for all
`μ ∈ S` and `a ≤ s ≤ t ≤ c`.

Proof: by Markov's inequality the probability that an increment over a dyadic interval of level
`n` exceeds `rⁿ`, `r = 7/8`, is at most `C ((c-a)/2ⁿ)² r^{-4n}`; summed over the `2ⁿ` intervals
this is `C (c-a)² qⁿ`, `q = 2048/2401 < 1`. Off these events (for `n ≥ N`) and off
`{|X_a| > R}`, the path lies in `modulusSet` (bounded, with modulus `ρ_m → 0` at the scales
`(c-a)/2ᵐ`, by dyadic chaining, `Construct/Dyadic.lean`), which is compact by Arzelà–Ascoli.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF.PolymerConstruct

variable {a c : ℝ}

/-- The paths bounded by `B` whose modulus at the scale `(c - a)/2ᵐ` is at most `ρ m`,
`m ≥ N`. -/
def modulusSet (a c B : ℝ) (ρ : ℕ → ℝ) (N : ℕ) : Set (PathOn a c) :=
  {X | (∀ t, ‖X t‖ ≤ B) ∧ ∀ m ≥ N, ∀ s t : Icc a c, dist (s : ℝ) t ≤ (c - a) / 2 ^ m →
    dist (X s) (X t) ≤ ρ m}

/-- **Arzelà–Ascoli** for `modulusSet`. -/
theorem isCompact_modulusSet (hac : a < c) (B : ℝ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (N : ℕ) : IsCompact (modulusSet a c B ρ N) := by
  set F : Set (Icc a c → Plane) :=
    (⋂ t, {f | ‖f t‖ ≤ B}) ∩ ⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ s : Icc a c, ⋂ t : Icc a c,
      ⋂ (_ : dist (s : ℝ) t ≤ (c - a) / 2 ^ m), {f | dist (f s) (f t) ≤ ρ m} with hF
  have hmemF : ∀ f, f ∈ F ↔ (∀ t, ‖f t‖ ≤ B) ∧ ∀ m ≥ N, ∀ s t : Icc a c,
      dist (s : ℝ) t ≤ (c - a) / 2 ^ m → dist (f s) (f t) ≤ ρ m := by
    intro f
    simp only [hF, mem_inter_iff, mem_iInter, mem_ofPred_eq, ge_iff_le]
  -- a small scale for every `ε`
  have hsmall : ∀ ε > 0, ∃ m ≥ N, ρ m < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := ((hρ.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
    exact ⟨m, hm.2, hm.1⟩
  have hdpos : ∀ m : ℕ, 0 < (c - a) / 2 ^ m := fun m => by
    have := sub_pos.2 hac
    positivity
  -- the elements of `F` are continuous
  have hcont : ∀ f ∈ F, Continuous f := by
    intro f hf
    rw [hmemF] at hf
    refine Metric.continuous_iff.2 fun t ε hε => ?_
    obtain ⟨m, hmN, hm⟩ := hsmall ε hε
    refine ⟨(c - a) / 2 ^ m, hdpos m, fun s hs => ?_⟩
    have := hf.2 m hmN s t (by rw [← Subtype.dist_eq]; exact hs.le)
    linarith
  have himage : ContinuousMap.toFun '' modulusSet a c B ρ N = F := by
    ext f
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact (hmemF _).2 hX
    · intro hf
      exact ⟨⟨f, hcont f hf⟩, (hmemF f).1 hf, rfl⟩
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · rw [himage]
    have hsub : F ⊆ univ.pi fun _ => Metric.closedBall (0 : Plane) B := by
      intro f hf t _
      rw [hmemF] at hf
      simpa using hf.1 t
    refine (isCompact_univ_pi fun _ => isCompact_closedBall _ _).of_isClosed_subset ?_ hsub
    refine (isClosed_iInter fun t => isClosed_le ((continuous_apply t).norm) continuous_const).inter
      (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun s =>
        isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const)
  · intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨m, hmN, hm⟩ := hsmall ε hε
    refine ⟨(c - a) / 2 ^ m, hdpos m, fun s hs X => ?_⟩
    have := X.2.2 m hmN t s (by rw [← Subtype.dist_eq, dist_comm]; exact hs.le)
    exact lt_of_le_of_lt this hm

/-- Markov's inequality for an increment, from the fourth moment. -/
theorem measure_dist_gt_le (h : a ≤ c) {μ : Measure (PathOn a c)} {s t C l : ℝ} (hl : 0 < l)
    (hmom : ∫⁻ X, edist (evalPath h X s) (evalPath h X t) ^ 4 ∂μ ≤
      ENNReal.ofReal (C * (t - s) ^ 2)) :
    μ {X | l < dist (evalPath h X s) (evalPath h X t)} ≤
      ENNReal.ofReal (C * (t - s) ^ 2 / l ^ 4) := by
  have hcont : Continuous fun X : PathOn a c => edist (evalPath h X s) (evalPath h X t) ^ 4 :=
    (ENNReal.continuous_pow 4).comp ((continuous_eval_const _).edist (continuous_eval_const _))
  have hsub : {X : PathOn a c | l < dist (evalPath h X s) (evalPath h X t)} ⊆
      {X | ENNReal.ofReal (l ^ 4) ≤ edist (evalPath h X s) (evalPath h X t) ^ 4} := by
    intro X hX
    simp only [mem_ofPred_eq] at hX ⊢
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hl.le hX.le 4)
  have hl4 : 0 < l ^ 4 := by positivity
  calc μ {X | l < dist (evalPath h X s) (evalPath h X t)}
      ≤ μ {X | ENNReal.ofReal (l ^ 4) ≤ edist (evalPath h X s) (evalPath h X t) ^ 4} :=
        measure_mono hsub
    _ ≤ (∫⁻ X, edist (evalPath h X s) (evalPath h X t) ^ 4 ∂μ) / ENNReal.ofReal (l ^ 4) :=
        meas_ge_le_lintegral_div hcont.measurable.aemeasurable
          (by simpa using hl4) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * (t - s) ^ 2) / ENNReal.ofReal (l ^ 4) :=
        ENNReal.div_le_div_right hmom _
    _ = ENNReal.ofReal (C * (t - s) ^ 2 / l ^ 4) := (ENNReal.ofReal_div_of_pos hl4).symm

/-- The arithmetic of the dyadic level `n`: `2ⁿ C ((c-a)/2ⁿ)² / ((7/8)ⁿ)⁴ = C (c-a)² qⁿ`. -/
theorem dyadic_sum_eq (C : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n * (C * ((c - a) / 2 ^ n) ^ 2 / ((7 / 8 : ℝ) ^ n) ^ 4) =
      C * (c - a) ^ 2 * (2048 / 2401 : ℝ) ^ n := by
  have h2 : (2 : ℝ) ^ n * ((7 / 8 : ℝ) ^ n) ^ 4 ≠ 0 := by positivity
  have e : (2048 / 2401 : ℝ) ^ n * ((2 : ℝ) ^ n * ((7 / 8 : ℝ) ^ n) ^ 4) = 1 := by
    rw [← pow_mul, mul_comm n 4, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  rw [eq_div_of_mul_eq h2 e, div_pow]
  field_simp

/-- **The Kolmogorov–Chentsov tightness criterion** on `C([a, c], ℝ²)`. -/
theorem isTightMeasureSet_of_moment (hac : a < c) (h : a ≤ c) {S : Set (Measure (PathOn a c))}
    (h0 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ μ ∈ S, μ {X | R < ‖evalPath h X a‖} ≤ ε)
    {C : ℝ} (hmom : ∀ μ ∈ S, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ c →
      ∫⁻ X, edist (evalPath h X s) (evalPath h X t) ^ 4 ∂μ ≤ ENNReal.ofReal (C * (t - s) ^ 2)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with hεtop | hεtop
  · exact ⟨∅, isCompact_empty, fun μ _ => hεtop ▸ le_top⟩
  set C' : ℝ := max C 0 with hC'
  set r : ℝ := 7 / 8 with hr
  have hr0 : 0 ≤ r := by norm_num [hr]
  have hr1 : r < 1 := by norm_num [hr]
  set u : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (C' * (c - a) ^ 2 * (2048 / 2401 : ℝ) ^ n)
    with hu
  have hsum : ∑' n, u n ≠ ⊤ := by
    have hs : Summable fun n : ℕ => C' * (c - a) ^ 2 * (2048 / 2401 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [hu, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_sum_nat_add u hsum).eventually (ge_mem_nhds hε2)).exists
  obtain ⟨R, hR⟩ := h0 _ hε2
  set ρ : ℕ → ℝ := fun m => r ^ m + 2 * (r ^ (m + 1) / (1 - r)) with hρ
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h2 : Tendsto (fun m : ℕ => r ^ (m + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    simpa using h1.add ((h2.div_const (1 - r)).const_mul 2)
  set B : ℝ := R + (2 ^ N * r ^ N + r ^ (N + 1) / (1 - r)) with hB
  refine ⟨modulusSet a c B ρ N, isCompact_modulusSet hac B hρlim N, fun μ hμ => ?_⟩
  -- the bad events
  set E : ∀ k : ℕ, Fin (2 ^ (k + N)) → Set (PathOn a c) := fun k j =>
    {X | r ^ (k + N) < dist (evalPath h X (dyad a c (k + N) j))
      (evalPath h X (dyad a c (k + N) (j + 1)))} with hE
  have hsub : (modulusSet a c B ρ N)ᶜ ⊆
      {X | R < ‖evalPath h X a‖} ∪ ⋃ k, ⋃ j, E k j := by
    intro X hX
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_exists, not_lt, hE] at hcon
    apply hX
    have hf : ∀ n ≥ N, ∀ j < 2 ^ n, dist (evalPath h X (dyad a c n j))
        (evalPath h X (dyad a c n (j + 1))) ≤ r ^ n := by
      intro n hn j hj
      obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
      exact hcon.2 k ⟨j, hj⟩
    have hfc : Continuous (evalPath h X) := X.continuous.comp continuous_projIcc
    have hval : ∀ s : Icc a c, evalPath h X s = X s := fun s => by
      simp [evalPath, Set.projIcc_val]
    refine ⟨fun t => ?_, fun m hm s t hst => ?_⟩
    · have hd := dist_start_le_of_dyadic hac hfc hr0 hr1 hf t.2
      rw [hval t] at hd
      have ha : ‖evalPath h X a‖ ≤ R := hcon.1
      calc ‖X t‖ ≤ ‖evalPath h X a‖ + dist (evalPath h X a) (X t) := by
            rw [dist_comm, dist_eq_norm]
            exact norm_le_norm_add_norm_sub' _ _ |>.trans (by rw [add_comm])
        _ ≤ B := by rw [hB]; linarith
    · have hf' : ∀ n ≥ m, ∀ j < 2 ^ n, dist (evalPath h X (dyad a c n j))
          (evalPath h X (dyad a c n (j + 1))) ≤ r ^ n := fun n hn => hf n (le_trans hm hn)
      have := dist_le_of_dyadic hac hfc hr0 hr1 hf' s.2 t.2
        (by rw [abs_sub_comm, ← Real.dist_eq]; exact hst)
      rwa [hval s, hval t] at this
  -- the measure of each bad event
  have hEk : ∀ k, ∑' j, μ (E k j) ≤ u (k + N) := by
    intro k
    set n := k + N
    have hl : 0 < r ^ n := by positivity
    have hj : ∀ j : Fin (2 ^ n), μ (E k j) ≤
        ENNReal.ofReal (C' * ((c - a) / 2 ^ n) ^ 2 / (r ^ n) ^ 4) := by
      intro j
      have hjle : (j : ℕ) + 1 ≤ 2 ^ n := j.2
      have hs := dyad_mem (a := a) (c := c) hac (n := n) (j := j) (by omega)
      have ht := dyad_mem (a := a) (c := c) hac (n := n) (j := j + 1) hjle
      have hst : dyad a c n j ≤ dyad a c n (j + 1) := by
        have := dyad_succ_sub (a := a) (c := c) n j
        have : 0 < (c - a) / 2 ^ n := by have := sub_pos.2 hac; positivity
        linarith
      have hm := hmom μ hμ _ _ hs.1 hst ht.2
      have hm' : ∫⁻ X, edist (evalPath h X (dyad a c n j)) (evalPath h X (dyad a c n (j + 1))) ^ 4
          ∂μ ≤ ENNReal.ofReal (C' * (dyad a c n (j + 1) - dyad a c n j) ^ 2) :=
        hm.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      have := measure_dist_gt_le h hl hm'
      rwa [dyad_succ_sub] at this
    calc ∑' j, μ (E k j) = ∑ j : Fin (2 ^ n), μ (E k j) := tsum_fintype _
      _ ≤ ∑ _j : Fin (2 ^ n), ENNReal.ofReal (C' * ((c - a) / 2 ^ n) ^ 2 / (r ^ n) ^ 4) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * (C' * ((c - a) / 2 ^ n) ^ 2 / (r ^ n) ^ 4)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity)]
          norm_cast
      _ = u n := by rw [hu, hr, dyadic_sum_eq]
  calc μ (modulusSet a c B ρ N)ᶜ ≤ μ ({X | R < ‖evalPath h X a‖} ∪ ⋃ k, ⋃ j, E k j) :=
        measure_mono hsub
    _ ≤ μ {X | R < ‖evalPath h X a‖} + ∑' k, ∑' j, μ (E k j) := by
        refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
        exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => measure_iUnion_le _)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hR μ hμ) ((ENNReal.tsum_le_tsum hEk).trans hN)
    _ = ε := ENNReal.add_halves ε

end KPZ.SHF.PolymerConstruct
