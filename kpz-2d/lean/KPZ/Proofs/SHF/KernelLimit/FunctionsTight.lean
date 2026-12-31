module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
public import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.Foundations.LimitExtraction.TightOfModulus
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Tightness of the gains as random continuous functions (SHF paper, Lemma 2.3(c))

Source: the proof of Lemma 2.3(c), `paper-shf/sections/02-setting.tex:164-168`: the gains are
semiconvex, so their moduli of continuity on a ball are controlled by their values at finitely
many points, which are bounded in `L¹` by (a).

* `abs_sub_le_of_convexOn`: a convex function `h` on `ℝ² × ℝ²` is Lipschitz on `B(0, M+1)` with the
  constant `2 (2|h(0)| + ∑_v |h(v)|)`, the sum over the vertices of the cube `[-(M+3), M+3]⁴`
  (the upper bound at the vertices, `ConvexOn.exists_ge_of_mem_convexHull`; the lower bound
  `h(w) ≥ 2h(0) - h(-w)`; Mathlib's `ConvexOn.lipschitzOnWith_of_abs_le`).
* `isTightMeasureSet_gainSlice`: the laws of the gains `G^b_{s,t}` of the mollified flows along
  `v_k → 0` are tight in `KernelSlice` (`Foundations.tightOfModulus`), from the Markov bounds at
  finitely many points.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace KPZ.SHF

/-- The vertices of the cube `[-r, r]⁴`. -/
private def cubeVertices (r : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ => {-(r : ℤ), (r : ℤ)}

private theorem exists_pairCoords_le (w : Plane × Plane) :
    ∃ w₄ : Fin 4 → ℝ, pairCoords w₄ = w ∧ ∀ i, |w₄ i| ≤ ‖w‖ := by
  refine ⟨Fin.append (fun i => w.1 i) (fun i => w.2 i), ?_, fun i => ?_⟩
  · apply Prod.ext
    · apply WithLp.ofLp_injective
      funext i
      exact Fin.append_left _ _ i
    · apply WithLp.ofLp_injective
      funext i
      exact Fin.append_right _ _ i
  · refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le w.1 j).trans (norm_fst_le w)
    · rw [Fin.append_right, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le w.2 j).trans (norm_snd_le w)

variable {h : Plane × Plane → ℝ}

/-- A convex function on the ball of radius `r` is at most its values at the vertices. -/
private theorem le_sum_vertices (hh : ConvexOn ℝ univ h) (r : ℕ) {w : Plane × Plane}
    (hw : ‖w‖ ≤ r) : h w ≤ ∑ m ∈ cubeVertices r, |h (gridPoint m)| := by
  obtain ⟨w₄, rfl, hb⟩ := exists_pairCoords_le w
  have hH : ConvexOn ℝ univ (h ∘ pairCoords) := by
    simpa only [preimage_univ] using hh.comp_linearMap pairCoords
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hmem : w₄ ∈ convexHull ℝ (Set.pi univ fun _ => ({-(r : ℝ), (r : ℝ)} : Set ℝ)) := by
    refine mem_convexHull_pi fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (by linarith)]
    have := abs_le.1 ((hb i).trans hw)
    exact ⟨this.1, this.2⟩
  obtain ⟨v, hv, hwv⟩ := hH.exists_ge_of_mem_convexHull (subset_univ _) hmem
  let m : Fin 4 → ℤ := fun i => if v i = r then (r : ℤ) else -(r : ℤ)
  have hvm : v = fun i => ((m i : ℤ) : ℝ) := funext fun i => by
    by_cases h2 : v i = r
    · simp [m, h2]
    · rcases hv i (mem_univ i) with h1 | h1
      · simp [m, h1]
      · exact absurd h1 h2
  have hmV : m ∈ cubeVertices r := Fintype.mem_piFinset.2 fun i => by
    simp only [m]
    split_ifs <;> simp
  calc h (pairCoords w₄) = (h ∘ pairCoords) w₄ := rfl
    _ ≤ (h ∘ pairCoords) v := hwv
    _ = h (gridPoint m) := by rw [hvm]; rfl
    _ ≤ |h (gridPoint m)| := le_abs_self _
    _ ≤ ∑ m ∈ cubeVertices r, |h (gridPoint m)| :=
        Finset.single_le_sum (f := fun m => |h (gridPoint m)|) (fun _ _ => abs_nonneg _) hmV

/-- The two-sided bound on the ball of radius `r`. -/
private theorem abs_le_vertices (hh : ConvexOn ℝ univ h) (r : ℕ) {w : Plane × Plane}
    (hw : ‖w‖ ≤ r) : |h w| ≤ 2 * |h 0| + ∑ m ∈ cubeVertices r, |h (gridPoint m)| := by
  have hup := le_sum_vertices hh r hw
  have hdown := le_sum_vertices hh r (w := -w) (by rwa [norm_neg])
  have hmid := hh.2 (mem_univ w) (mem_univ (-w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_neg, add_neg_cancel, smul_eq_mul, smul_eq_mul] at hmid
  have h0 := neg_abs_le (h 0)
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg (h 0)]

/-- **The modulus of a convex function** on the closed ball of radius `M + 1`. -/
private theorem abs_sub_le_of_convexOn (hh : ConvexOn ℝ univ h) (M : ℕ) {x y : Plane × Plane}
    (hx : x ∈ closedBall (0 : Plane × Plane) ((M : ℝ) + 1))
    (hy : y ∈ closedBall (0 : Plane × Plane) ((M : ℝ) + 1)) :
    |h x - h y| ≤
      2 * (2 * |h 0| + ∑ m ∈ cubeVertices (M + 3), |h (gridPoint m)|) * dist x y := by
  set A := 2 * |h 0| + ∑ m ∈ cubeVertices (M + 3), |h (gridPoint m)|
  have hA : 0 ≤ A := by positivity
  have hL := (hh.subset (subset_univ _) (convex_ball (0 : Plane × Plane) ((M + 3 : ℕ) : ℝ))).lipschitzOnWith_of_abs_le
    one_pos (M := A) fun a ha => abs_le_vertices hh (M + 3) (by
      rw [dist_zero_right] at ha
      exact ha.le)
  have hsub : closedBall (0 : Plane × Plane) ((M : ℝ) + 1) ⊆
      ball (0 : Plane × Plane) (((M + 3 : ℕ) : ℝ) - 1) :=
    closedBall_subset_ball (by push_cast; linarith)
  have hd := hL.dist_le_mul x (hsub hx) y (hsub hy)
  rw [Real.dist_eq, div_one, Real.coe_toNNReal _ (by positivity)] at hd
  exact hd

/-- A threshold `T > 0` with `B / T ≤ ε`. -/
private theorem exists_threshold {B : ℝ} (hB : 0 ≤ B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ENNReal.ofReal (B / T) ≤ ε := by
  set e := min ε 1
  have he : 0 < e.toReal :=
    ENNReal.toReal_pos (lt_min hε one_pos).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
      (min_le_right _ _))
  refine ⟨(B + 1) / e.toReal, by positivity, ?_⟩
  calc ENNReal.ofReal (B / ((B + 1) / e.toReal)) ≤ ENNReal.ofReal e.toReal := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
    _ = e := ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    _ ≤ ε := min_le_left _ _

private theorem badSet_measurable (M : ℕ) (u r : ℝ) :
    MeasurableSet {f : KernelSlice | ∃ x ∈ closedBall (0 : Plane × Plane) ((M : ℝ) + 1),
      ∃ y ∈ closedBall (0 : Plane × Plane) ((M : ℝ) + 1), dist x y ≤ r ∧ u < |f x - f y|} := by
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  rintro f ⟨x, hx, y, hy, hxy, hf⟩
  have hc : Continuous (fun g : KernelSlice => |g x - g y|) :=
    ((continuous_eval_const x).sub (continuous_eval_const y)).abs
  have ho : IsOpen {g : KernelSlice | u < |g x - g y|} := isOpen_lt continuous_const hc
  exact Filter.mem_of_superset (ho.mem_nhds hf) (fun g hg => ⟨x, hx, y, hy, hxy, hg⟩)

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence}

/-- The Markov bound for a finite sum of the gains at given points. -/
private theorem eventually_measure_sum_ge_le (hv : ∀ k, 0 < v k) (hv0 : Tendsto v atTop (𝓝 0))
    (q : SmoothingTriple) (V : Finset (Fin 4 → ℤ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ T : ℝ, 0 < T →
      N.P k {ω | T ≤ 2 * |flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 0 0 ω| +
        ∑ m ∈ V, |flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 (gridPoint m).1
          (gridPoint m).2 ω|} ≤ ENNReal.ofReal (B / T) := by
  have hpt : ∀ p : Plane × Plane, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      eLpNorm (flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 p.1 p.2) 1 (N.P k) ≤
        ENNReal.ofReal B := fun p => by
    simpa only [ENNReal.ofReal_one] using
      eventually_eLpNorm_flowGain_le η v hv hv0 N q p.1 p.2 le_rfl
  choose B hB hev using hpt
  refine ⟨2 * B 0 + ∑ m ∈ V, B (gridPoint m),
    add_nonneg (by linarith [hB 0]) (Finset.sum_nonneg fun m _ => hB _), ?_⟩
  filter_upwards [hev 0, (Filter.eventually_all_finset V).2 fun m _ => hev (gridPoint m)]
    with k hk0 hkV T hT
  set G := fun p : Plane × Plane => flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 p.1 p.2
  have hGm : ∀ p, Measurable (G p) := fun p =>
    measurable_flowGain_of (measurable_flowKernel_seqFlow η v hv N k q p.1 p.2)
  have hS : Measurable fun ω => 2 * ‖G 0 ω‖ₑ + ∑ m ∈ V, ‖G (gridPoint m) ω‖ₑ :=
    ((hGm 0).enorm.const_mul 2).add (Finset.measurable_sum _ fun m _ => (hGm _).enorm)
  calc N.P k {ω | T ≤ 2 * |G 0 ω| + ∑ m ∈ V, |G (gridPoint m) ω|}
      ≤ N.P k {ω | ENNReal.ofReal T ≤ 2 * ‖G 0 ω‖ₑ + ∑ m ∈ V, ‖G (gridPoint m) ω‖ₑ} := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq] at hω ⊢
        refine (ENNReal.ofReal_le_ofReal hω).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
        simp only [Real.enorm_eq_ofReal_abs]
    _ ≤ (∫⁻ ω, 2 * ‖G 0 ω‖ₑ + ∑ m ∈ V, ‖G (gridPoint m) ω‖ₑ ∂N.P k) / ENNReal.ofReal T :=
        meas_ge_le_lintegral_div hS.aemeasurable (ENNReal.ofReal_pos.2 hT).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * B 0 + ∑ m ∈ V, B (gridPoint m)) / ENNReal.ofReal T := by
        gcongr
        rw [lintegral_add_left ((hGm 0).enorm.const_mul 2), lintegral_const_mul _ (hGm 0).enorm,
          lintegral_finsetSum _ fun m _ => (hGm _).enorm, ENNReal.ofReal_add (by
            have := hB 0; positivity) (Finset.sum_nonneg fun m _ => hB _),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_sum_of_nonneg fun m _ => hB _]
        gcongr with m hm
        · rw [← eLpNorm_one_eq_lintegral_enorm (hGm 0).aestronglyMeasurable]
          exact hk0
        · rw [← eLpNorm_one_eq_lintegral_enorm (hGm _).aestronglyMeasurable]
          exact hkV m hm
    _ = ENNReal.ofReal ((2 * B 0 + ∑ m ∈ V, B (gridPoint m)) / T) :=
        (ENNReal.ofReal_div_of_pos hT).symm

/-- **Tightness of the gains** of the mollified flows as random continuous functions. -/
public theorem isTightMeasureSet_gainSlice (hv : ∀ k, 0 < v k) (hv0 : Tendsto v atTop (𝓝 0))
    (q : SmoothingTriple) :
    IsTightMeasureSet (range fun k => (N.P k).map (gainSlice (seqFlow η v N k) q)) := by
  have hm : ∀ k, Measurable (gainSlice (seqFlow η v N k) q) := fun k =>
    measurable_gainSlice fun x y => measurable_flowKernel_seqFlow η v hv N k q x y
  have hgood := fun k => ae_iff.1 (ae_mem_goodSet_seqFlow η v hv N k q)
  let μ : ℕ → ProbabilityMeasure KernelSlice := fun k =>
    ⟨(N.P k).map (gainSlice (seqFlow η v N k) q), inferInstance⟩
  change IsTightMeasureSet (range fun k => (μ k : Measure KernelSlice))
  apply Foundations.tightOfModulus (Plane × Plane) μ
  · -- the values at the origin
    intro ε hε
    obtain ⟨M₀, hM₀, hev⟩ := eventually_measure_abs_flowGain_ge_le η v hv hv0 N q 0 0
    obtain ⟨R, hR, hRε⟩ := exists_threshold hM₀ hε
    refine ⟨R, ?_⟩
    filter_upwards [hev] with k hk
    have ho : MeasurableSet {f : KernelSlice | R < |f 0|} :=
      (isOpen_lt continuous_const (continuous_eval_const 0).abs).measurableSet
    change (N.P k).map (gainSlice (seqFlow η v N k) q) {f : KernelSlice | R < |f 0|} ≤ ε
    rw [Measure.map_apply (hm k) ho]
    refine (measure_mono fun ω hω => ?_).trans ((hk R hR).trans hRε)
    simp only [mem_preimage, mem_ofPred_eq, gainSlice_apply] at hω ⊢
    split_ifs at hω
    · exact hω.le
    · simp only [abs_zero] at hω
      linarith
  · -- the moduli
    intro M u ε hu hε
    set V := cubeVertices (M + 3)
    obtain ⟨B, hB, hev⟩ := eventually_measure_sum_ge_le (η := η) (N := N) hv hv0 q V
    obtain ⟨T, hT, hTε⟩ := exists_threshold hB hε
    set φ := gainShift q
    set Cφ := 2 * |φ 0| + ∑ m ∈ V, |φ (gridPoint m)|
    have hCφ : 0 ≤ Cφ := by positivity
    obtain ⟨δ₀, hδ₀, hφ⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall (0 : Plane × Plane) ((M : ℝ) + 1)).uniformContinuousOn_of_continuous
        (continuous_gainShift q).continuousOn) (u / 2) (by positivity)
    set δ := min (δ₀ / 2) (u / (4 * (T + Cφ) + 1))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev] with k hk
    change (N.P k).map (gainSlice (seqFlow η v N k) q) _ ≤ ε
    rw [Measure.map_apply (hm k) (badSet_measurable M u δ)]
    set G := fun p : Plane × Plane => flowGain (seqFlow η v N k) q.1.1 q.1.2.1 q.1.2.2 p.1 p.2
    refine (measure_mono (t := {ω | ¬ ω ∈ goodSet (seqFlow η v N k) q} ∪
      {ω | T ≤ 2 * |G 0 ω| + ∑ m ∈ V, |G (gridPoint m) ω|}) fun ω hω => ?_).trans
      ((measure_union_le _ _).trans ?_)
    · by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hcon
      obtain ⟨hgω, hST⟩ := hcon
      obtain ⟨x, hx, y, hy, hxy, hbad⟩ := hω
      simp only [gainSlice_apply, ite_eq_left hgω] at hbad
      have hGx := flowGain_eq_of_good hgω x
      have hGy := flowGain_eq_of_good hgω y
      set hc := convexPart (seqFlow η v N k) q ω
      have hmod := abs_sub_le_of_convexOn (convexOn_convexPart hgω) M hx hy
      have hpt : ∀ p, |hc p| ≤ |G p ω| + |φ p| := fun p => by
        have := flowGain_eq_of_good hgω p
        have e : hc p = G p ω - φ p := by simp only [G, this]; ring
        rw [e]
        exact abs_sub _ _
      have hA : 2 * |hc 0| + ∑ m ∈ V, |hc (gridPoint m)| ≤
          (2 * |G 0 ω| + ∑ m ∈ V, |G (gridPoint m) ω|) + Cφ := by
        have h1 := hpt 0
        have h2 : ∑ m ∈ V, |hc (gridPoint m)| ≤
            ∑ m ∈ V, |G (gridPoint m) ω| + ∑ m ∈ V, |φ (gridPoint m)| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun m _ => hpt _
        simp only [Cφ]
        linarith
      have hφxy := hφ x hx y hy (lt_of_le_of_lt hxy (lt_of_le_of_lt (min_le_left _ _)
        (half_lt_self hδ₀)))
      rw [Real.dist_eq] at hφxy
      have hdist : dist x y ≤ u / (4 * (T + Cφ) + 1) := hxy.trans (min_le_right _ _)
      have hfrac : 2 * (T + Cφ) * (u / (4 * (T + Cφ) + 1)) ≤ u / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hsplit : |G x ω - G y ω| ≤ |hc x - hc y| + |φ x - φ y| := by
        simp only [G, hGx, hGy]
        calc |hc x + φ x - (hc y + φ y)| = |(hc x - hc y) + (φ x - φ y)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hA' : 2 * |hc 0| + ∑ m ∈ V, |hc (gridPoint m)| ≤ T + Cφ := by linarith
      have hmod' : |hc x - hc y| ≤ 2 * (T + Cφ) * (u / (4 * (T + Cφ) + 1)) :=
        hmod.trans (by gcongr)
      change u < |G x ω - G y ω| at hbad
      linarith
    · rw [hgood k, zero_add]
      exact (hk T hT).trans hTε

end KPZ.SHF
