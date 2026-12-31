module

public import SigmaModel.Statements.Bg.Complex.Wave
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel bound and uniqueness for weak waves

`SigmaModel.Bg.WaveBound.proof` proves the bound used at L5983–L5987 and L7423.
The proof uses resolvent regularization.

-/

public section

open scoped InnerProductSpace Topology
open MeasureTheory Set Filter RCLike

namespace SigmaModel.Bg
namespace WaveProof

variable {𝕜 E K : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- The form resolvent `(1 + sH)⁻¹`. -/
private theorem exists_resolvent (G : Submodule 𝕜 (WithLp 2 (E × K)))
    (hG : IsClosed (G : Set (WithLp 2 (E × K))))
    (s : ℝ) (hs : 0 < s) : ∃ R : E →L[𝕜] E, ∀ g, ∃ d : K, WithLp.toLp 2 (R g, d) ∈ G ∧
      ∀ w ∈ G, ⟪R g, w.fst⟫_𝕜 + (s : 𝕜) * ⟪d, w.snd⟫_𝕜 = ⟪g, w.fst⟫_𝕜 := by
  set c : ℝ := Real.sqrt s with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr hs
  have hcs : c * c = s := Real.mul_self_sqrt hs.le
  have hc𝕜 : (c : 𝕜) ≠ 0 := by exact_mod_cast hc0.ne'
  -- the graph with the second component divided by `c`
  let T : WithLp 2 (E × K) →L[𝕜] WithLp 2 (E × K) :=
    (WithLp.prodContinuousLinearEquiv 2 𝕜 E K).symm.toContinuousLinearMap ∘L
      ((ContinuousLinearMap.id 𝕜 E).prodMap ((c : 𝕜)⁻¹ • ContinuousLinearMap.id 𝕜 K)) ∘L
      (WithLp.prodContinuousLinearEquiv 2 𝕜 E K).toContinuousLinearMap
  have hT (a : E) (b : K) : T (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (a, (c : 𝕜)⁻¹ • b) :=
    rfl
  let Gs : Submodule 𝕜 (WithLp 2 (E × K)) := G.comap T.toLinearMap
  have hGs : IsClosed (Gs : Set (WithLp 2 (E × K))) := hG.preimage T.continuous
  have : CompleteSpace Gs := hGs.completeSpace_coe
  let inl : E →L[𝕜] WithLp 2 (E × K) :=
    (WithLp.prodContinuousLinearEquiv 2 𝕜 E K).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl 𝕜 E K
  refine ⟨WithLp.fstL 2 𝕜 E K ∘L Gs.starProjection ∘L inl, fun g => ?_⟩
  set u := Gs.starProjection (inl g) with hu
  have hmem : u ∈ Gs := Gs.starProjection_apply_mem _
  have horth : ∀ w ∈ Gs, ⟪u, w⟫_𝕜 = ⟪inl g, w⟫_𝕜 := by
    intro w hw
    have h := Submodule.starProjection_inner_eq_zero (K := Gs) (inl g) w hw
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  refine ⟨(c : 𝕜)⁻¹ • u.snd, hmem, fun w hw => ?_⟩
  have hw' : WithLp.toLp 2 (w.fst, (c : 𝕜) • w.snd) ∈ Gs := by
    change T _ ∈ G
    rw [hT, smul_smul, inv_mul_cancel₀ hc𝕜, one_smul]
    exact hw
  have h : ⟪u.fst, w.fst⟫_𝕜 + ⟪u.snd, (c : 𝕜) • w.snd⟫_𝕜 =
      ⟪g, w.fst⟫_𝕜 + ⟪(0 : K), (c : 𝕜) • w.snd⟫_𝕜 := horth _ hw'
  rw [inner_zero_left, add_zero, inner_smul_right] at h
  rw [inner_smul_left, map_inv₀, conj_ofReal, ← mul_assoc, ← h]
  have : (s : 𝕜) * (c : 𝕜)⁻¹ = c := by rw [← hcs]; push_cast; field_simp
  rw [this]
  rfl

omit [CompleteSpace E] in
/-- A nonnegative energy with the work inequality controls the speed. -/
private theorem speed_le_integral {F : ℝ → E} (hF : Continuous F)
    (En speed work : ℝ → ℝ) (initial : ℝ) (hInitial : 0 ≤ initial)
    (hVle : ∀ u, speed u ^ 2 ≤ En u)
    (hEn : ∀ u, HasDerivAt En (2 * work u) u)
    (hWork : ∀ u, work u ≤ speed u * ‖F u‖)
    (hEn0 : En 0 ≤ initial ^ 2) (u : ℝ) (hu : 0 ≤ u) :
    speed u ≤ initial + ∫ r in (0 : ℝ)..u, ‖F r‖ := by
  let N : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, ‖F r‖
  have hN (r : ℝ) : HasDerivAt N ‖F r‖ r :=
    intervalIntegral.integral_hasDerivAt_right (hF.norm.intervalIntegrable _ _)
      hF.norm.aestronglyMeasurable.stronglyMeasurableAtFilter hF.norm.continuousAt
  change speed u ≤ initial + N u
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hE0 (r : ℝ) : 0 ≤ En r := (sq_nonneg _).trans (hVle r)
  have hSqrt (r : ℝ) : speed r ≤ Real.sqrt (En r + ε ^ 2) :=
    Real.le_sqrt_of_sq_le ((hVle r).trans (by have := sq_nonneg ε; linarith))
  have hS (r : ℝ) : HasDerivAt (fun r => N r - Real.sqrt (En r + ε ^ 2))
      (‖F r‖ - 2 * work r / (2 * Real.sqrt (En r + ε ^ 2))) r :=
    (hN r).sub (((hEn r).add_const _).sqrt (by have := hE0 r; positivity))
  have hmono : Monotone fun r => N r - Real.sqrt (En r + ε ^ 2) := by
    refine monotone_of_deriv_nonneg (fun r => (hS r).differentiableAt) fun r => ?_
    have hq : 0 < Real.sqrt (En r + ε ^ 2) :=
      Real.sqrt_pos.mpr (by have := hE0 r; positivity)
    rw [(hS r).deriv, sub_nonneg, mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ hq]
    rw [mul_comm ‖F r‖]
    exact (hWork r).trans (mul_le_mul_of_nonneg_right (hSqrt r) (norm_nonneg _))
  have h1 := hmono hu
  have h2 : Real.sqrt (En 0 + ε ^ 2) ≤ initial + ε :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h3 := hSqrt u
  have h4 : N 0 = 0 := by simp [N]
  simp only [h4] at h1
  linarith

omit [CompleteSpace K] in
/-- Two resolvent applications put the weak wave in a differentiable class for the energy bound. -/
private theorem regularized_bound (G : Submodule 𝕜 (WithLp 2 (E × K)))
    (v : E) (F Z : ℝ → E) (hF : Continuous F) (hZ : IsWave G 0 v F Z)
    (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : 0 < s) (R : E →L[𝕜] E)
    (hR : ∀ g, ∃ d : K, WithLp.toLp 2 (R g, d) ∈ G ∧
      ∀ w ∈ G, ⟪R g, w.fst⟫_𝕜 + (s : 𝕜) * ⟪d, w.snd⟫_𝕜 = ⟪g, w.fst⟫_𝕜)
    (hR1 : ∀ g, ‖R g‖ ≤ ‖g‖) :
    ‖R (R (Z t))‖ ≤ t * ‖v‖ + ∫ u in (0 : ℝ)..t, (t - u) * ‖F u‖ := by
  set M := t * ‖v‖ + ∫ u in (0 : ℝ)..t, (t - u) * ‖F u‖ with hM
  have hs𝕜 : (s : 𝕜) ≠ 0 := by exact_mod_cast hs.ne'
  let A : E →L[𝕜] E := (s : 𝕜)⁻¹ • (ContinuousLinearMap.id 𝕜 E - R)
  have hA (g : E) : A g = (s : 𝕜)⁻¹ • (g - R g) := rfl
  have hAR (g : E) : A (R g) = R (A g) := by rw [hA, hA, map_smul, map_sub]
  have hgen (g : E) : ∃ d : K, WithLp.toLp 2 (R g, d) ∈ G ∧ GraphAdjoint G d (A g) := by
    obtain ⟨d, h1, h2⟩ := hR g
    refine ⟨d, h1, fun w hw => ?_⟩
    rw [hA, inner_smul_left, inner_sub_left, ← h2 w hw, map_inv₀, conj_ofReal]
    field_simp
    ring
  have hsym (f g : E) : ⟪R f, g⟫_𝕜 = ⟪f, R g⟫_𝕜 := by
    obtain ⟨d, h1, h2⟩ := hR f
    obtain ⟨d', h1', h2'⟩ := hR g
    have e1 : ⟪R f, R g⟫_𝕜 + (s : 𝕜) * ⟪d, d'⟫_𝕜 = ⟪f, R g⟫_𝕜 := h2 _ h1'
    have e2 : ⟪R g, R f⟫_𝕜 + (s : 𝕜) * ⟪d', d⟫_𝕜 = ⟪g, R f⟫_𝕜 := h2' _ h1
    have e3 := congrArg (starRingEnd 𝕜) e2
    rw [map_add, map_mul, conj_ofReal, inner_conj_symm, inner_conj_symm, inner_conj_symm] at e3
    rw [← e3, ← e1]
  have hAsym (f g : E) : ⟪A f, g⟫_𝕜 = ⟪f, A g⟫_𝕜 := by
    rw [hA, hA, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hsym,
      map_inv₀, conj_ofReal]
  let g : ℝ → E := fun u => R (F u) - A (Z u)
  have hg : Continuous g := (R.continuous.comp hF).sub (A.continuous.comp hZ.cont)
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let W₁ : ℝ → E := fun u => R v + ∫ r in (0 : ℝ)..u, g r
  have hW₁ (u : ℝ) : HasDerivAt W₁ (g u) u :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  have hW₁c : Continuous W₁ := continuous_iff_continuousAt.mpr fun u => (hW₁ u).continuousAt
  let W : ℝ → E := fun u => ∫ r in (0 : ℝ)..u, W₁ r
  have hW (u : ℝ) : HasDerivAt W (W₁ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hW₁c.intervalIntegrable _ _)
      hW₁c.aestronglyMeasurable.stronglyMeasurableAtFilter hW₁c.continuousAt
  have hinner (f : E) {Y : ℝ → E} {y : E} {u : ℝ} (h : HasDerivAt Y y u) :
      HasDerivAt (fun r => ⟪f, Y r⟫_𝕜) ⟪f, y⟫_𝕜 u :=
    ((innerSL 𝕜 f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u h
  have hWZ (u : ℝ) : W u = R (Z u) := by
    refine ext_inner_left 𝕜 fun f => ?_
    obtain ⟨d, h1, h2⟩ := hgen f
    obtain ⟨p, p1, p2, p3, p4⟩ := hZ.weak _ _ d h1 h2
    have e1 : ∀ r, ⟪f, W₁ r⟫_𝕜 - p r = ⟪f, W₁ 0⟫_𝕜 - p 0 := by
      have hd (r : ℝ) : HasDerivAt (fun r => ⟪f, W₁ r⟫_𝕜 - p r) 0 r := by
        refine ((hinner f (hW₁ r)).sub (p2 r)).congr_deriv ?_
        change ⟪f, R (F r) - A (Z r)⟫_𝕜 - _ = 0
        rw [inner_sub_right, hsym, hAsym]; ring
      exact fun r =>
        is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) r 0
    have e2 (r : ℝ) : ⟪f, W₁ r⟫_𝕜 = p r := by
      have := e1 r
      rwa [p4, show W₁ 0 = R v by simp [W₁], hsym, sub_self, sub_eq_zero] at this
    have hd (r : ℝ) : HasDerivAt (fun r => ⟪f, W r⟫_𝕜 - ⟪R f, Z r⟫_𝕜) 0 r :=
      ((hinner f (hW r)).sub (p1 r)).congr_deriv (by rw [e2, sub_self])
    have := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) u 0
    rw [p3, show W 0 = 0 by simp [W], inner_zero_right, inner_zero_right,
      sub_zero, sub_eq_zero] at this
    rw [this, hsym]
  -- the energy
  let N : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, ‖F r‖
  have hN (u : ℝ) : HasDerivAt N ‖F u‖ u :=
    intervalIntegral.integral_hasDerivAt_right (hF.norm.intervalIntegrable _ _)
      hF.norm.aestronglyMeasurable.stronglyMeasurableAtFilter hF.norm.continuousAt
  let En : ℝ → ℝ := fun u =>
    re ⟪R (W₁ u), R (W₁ u)⟫_𝕜 + re ⟪A (W u), R (W u)⟫_𝕜
  have hpos (u : ℝ) : 0 ≤ re ⟪A (W u), R (W u)⟫_𝕜 := by
    obtain ⟨d, h1, h2⟩ := hgen (W u)
    have : ⟪A (W u), R (W u)⟫_𝕜 = ⟪d, d⟫_𝕜 := h2 _ h1
    rw [this]; exact inner_self_nonneg
  have hVle (u : ℝ) : ‖R (W₁ u)‖ ^ 2 ≤ En u := by
    have := hpos u; rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]; simp only [En]; linarith
  have hcl (T : E →L[𝕜] E) {Y : ℝ → E} {y : E} {u : ℝ} (h : HasDerivAt Y y u) :
      HasDerivAt (fun r => T (Y r)) (T y) u :=
    (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u h
  have hip {Y Y' : ℝ → E} {y y' : E} {u : ℝ} (h : HasDerivAt Y y u) (h' : HasDerivAt Y' y' u) :
      HasDerivAt (fun r => re ⟪Y r, Y' r⟫_𝕜) (re (⟪Y u, y'⟫_𝕜 + ⟪y, Y' u⟫_𝕜)) u :=
    (reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt u (h.inner 𝕜 h')
  have hEn (u : ℝ) : HasDerivAt En (2 * re ⟪R (W₁ u), R (R (F u))⟫_𝕜) u := by
    refine ((hip (hcl R (hW₁ u)) (hcl R (hW₁ u))).add
      (hip (hcl A (hW u)) (hcl R (hW u)))).congr_deriv ?_
    have e1 : R (g u) = R (R (F u)) - A (W u) := by
      change R (R (F u) - A (Z u)) = _
      rw [map_sub, ← hAR, hWZ]
    have e2 : ⟪A (W₁ u), R (W u)⟫_𝕜 = ⟪R (W₁ u), A (W u)⟫_𝕜 := by
      rw [hAsym, hAR, ← hsym]
    rw [e1, e2, inner_sub_right, inner_sub_left]
    simp only [map_add, map_sub]
    rw [inner_re_symm (R (R (F u))) (R (W₁ u)), inner_re_symm (A (W u)) (R (W₁ u))]
    ring
  have hEn0 : En 0 ≤ ‖v‖ ^ 2 := by
    simp only [En, show W 0 = 0 by simp [W], show W₁ 0 = R v by simp [W₁], map_zero,
      inner_zero_left, add_zero]
    rw [inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hR1 _).trans (hR1 _)) 2
  have hwork (u : ℝ) :
      re ⟪R (W₁ u), R (R (F u))⟫_𝕜 ≤ ‖R (W₁ u)‖ * ‖F u‖ :=
    (re_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((hR1 _).trans (hR1 _)) (norm_nonneg _))
  have hvel (u : ℝ) (hu : 0 ≤ u) : ‖R (W₁ u)‖ ≤ ‖v‖ + N u :=
    speed_le_integral hF En (fun u => ‖R (W₁ u)‖)
      (fun u => re ⟪R (W₁ u), R (R (F u))⟫_𝕜) ‖v‖ (norm_nonneg _) hVle hEn hwork hEn0 u hu
  -- integration of the velocity
  let Q : ℝ → ℝ := fun u => u * ‖v‖ + (u * N u - ∫ r in (0 : ℝ)..u, r * ‖F r‖)
  have hQ (u : ℝ) : HasDerivAt Q (‖v‖ + N u) u := by
    have hc : Continuous fun r => r * ‖F r‖ := continuous_id.mul hF.norm
    refine (((hasDerivAt_id u).mul_const ‖v‖).add (((hasDerivAt_id u).mul (hN u)).sub
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt))).congr_deriv ?_
    simp only [id]; ring
  have hQM : Q t = M := by
    have : ∫ u in (0 : ℝ)..t, (t - u) * ‖F u‖ = t * N t - ∫ r in (0 : ℝ)..t, r * ‖F r‖ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · exact intervalIntegral.integral_congr fun u _ => by ring
      · exact (continuous_const.mul hF.norm).intervalIntegrable _ _
      · exact (continuous_id.mul hF.norm).intervalIntegrable _ _
    rw [hM, this]
  have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun u => R (W u)) (f' := fun u => R (W₁ u))
    (a := 0) (b := t) (fun u _ => (hcl R (hW u)).continuousAt.continuousWithinAt)
    (fun u _ => (hcl R (hW u)).hasDerivWithinAt)
    (B := Q) (B' := fun u => ‖v‖ + N u) (by simp [W, Q]) hQ
    (fun u hu => hvel u hu.1) (x := t) ⟨ht, le_rfl⟩
  rwa [hWZ, hQM] at hfin

/-- Pass from the regularized estimate to the weak solution by density of the form domain. -/
private theorem forward_bound (G : Submodule 𝕜 (WithLp 2 (E × K)))
    (hG : IsClosed (G : Set (WithLp 2 (E × K))))
    (hD : Dense {f : E | ∃ d : K, WithLp.toLp 2 (f, d) ∈ G})
    (v : E) (F Z : ℝ → E) (hF : Continuous F) (hZ : IsWave G 0 v F Z)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖Z t‖ ≤ t * ‖v‖ + ∫ u in (0 : ℝ)..t, (t - u) * ‖F u‖ := by
  set M := t * ‖v‖ + ∫ u in (0 : ℝ)..t, (t - u) * ‖F u‖
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, hf, ⟨d, hd⟩⟩ := Metric.dense_iff.mp hD (Z t) (ε / 8) (by positivity)
  let s : ℝ := (ε / 8 / (‖d‖ + 1)) ^ 2
  have hq0 : 0 < ε / 8 / (‖d‖ + 1) := by positivity
  have hs : 0 < s := by positivity
  obtain ⟨R, hR⟩ := exists_resolvent G hG s hs
  have hen (g : E) : ∃ d' : K, WithLp.toLp 2 (R g, d') ∈ G ∧
      ‖R g‖ ^ 2 + s * ‖d'‖ ^ 2 = re ⟪g, R g⟫_𝕜 ∧
      ∀ w ∈ G, ⟪R g, w.fst⟫_𝕜 + (s : 𝕜) * ⟪d', w.snd⟫_𝕜 = ⟪g, w.fst⟫_𝕜 := by
    obtain ⟨d', h1, h2⟩ := hR g
    refine ⟨d', h1, ?_, h2⟩
    have h3 : ⟪R g, R g⟫_𝕜 + (s : 𝕜) * ⟪d', d'⟫_𝕜 = ⟪g, R g⟫_𝕜 := h2 _ h1
    have := congrArg re h3
    rwa [map_add, re_ofReal_mul, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at this
  have hR1 (g : E) : ‖R g‖ ≤ ‖g‖ := by
    obtain ⟨d', -, h1, -⟩ := hen g
    have h2 := re_inner_le_norm (𝕜 := 𝕜) g (R g)
    have h3 : ‖R g‖ * ‖R g‖ ≤ ‖g‖ * ‖R g‖ := by
      have := mul_nonneg hs.le (sq_nonneg ‖d'‖)
      nlinarith
    rcases (norm_nonneg (R g)).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h3 h
  have hclose : ‖f - R f‖ ≤ ε / 8 := by
    obtain ⟨d', h1, h2, h3⟩ := hen f
    have e1 : ⟪R f, f⟫_𝕜 + (s : 𝕜) * ⟪d', d⟫_𝕜 = ⟪f, f⟫_𝕜 := h3 _ hd
    have e2 := congrArg re e1
    rw [map_add, re_ofReal_mul, inner_self_eq_norm_sq] at e2
    have e3 := norm_sub_sq (𝕜 := 𝕜) f (R f)
    have e4 := inner_re_symm (𝕜 := 𝕜) f (R f)
    have e5 := re_inner_le_norm (𝕜 := 𝕜) d' d
    have e6 : ‖f - R f‖ ^ 2 ≤ s * ‖d‖ ^ 2 := by
      have : ‖f - R f‖ ^ 2 = s * (re ⟪d', d⟫_𝕜 - ‖d'‖ ^ 2) := by linarith
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hs.le
      nlinarith [sq_nonneg (‖d'‖ - ‖d‖), sq_nonneg ‖d'‖, sq_nonneg ‖d‖]
    have e7 : s * ‖d‖ ^ 2 ≤ (ε / 8) ^ 2 := by
      have : s * ‖d‖ ^ 2 = (ε / 8 * (‖d‖ / (‖d‖ + 1))) ^ 2 := by simp only [s]; field_simp
      rw [this]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : ‖d‖ / (‖d‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    exact le_of_sq_le_sq (e6.trans e7) (by positivity)
  have hb : ‖R (R (Z t))‖ ≤ M := regularized_bound G v F Z hF hZ t ht s hs R hR hR1
  have hf' : ‖f - Z t‖ < ε / 8 := by rwa [Metric.mem_ball, dist_eq_norm] at hf
  have h1 : ‖Z t - R (Z t)‖ ≤ 3 * (ε / 8) := by
    have e : Z t - R (Z t) = (f - R f) - (f - Z t) + R (f - Z t) := by rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (f - R f) (f - Z t)
    have := hR1 (f - Z t)
    linarith
  have h2 : ‖R (Z t) - R (R (Z t))‖ ≤ 3 * (ε / 8) := by
    rw [← map_sub]
    exact (hR1 _).trans h1
  have e : Z t = (Z t - R (Z t)) + (R (Z t) - R (R (Z t))) + R (R (Z t)) := by abel
  rw [e]
  have h3 := norm_add₃_le
    (a := Z t - R (Z t)) (b := R (Z t) - R (R (Z t))) (c := R (R (Z t)))
  linarith

omit [CompleteSpace E] [CompleteSpace K] in
private theorem reverse_time {G : Submodule 𝕜 (WithLp 2 (E × K))} {x v : E} {F Z : ℝ → E}
    (h : IsWave G x v F Z) :
    IsWave G x (-v) (fun t => F (-t)) (fun t => Z (-t)) where
  cont := h.cont.comp continuous_neg
  weak f g d h1 h2 := by
    obtain ⟨p, p1, p2, p3, p4⟩ := h.weak f g d h1 h2
    refine ⟨fun t => -p (-t), fun t => ?_, fun t => ?_, by simpa using p3, by simp [p4]⟩
    · exact ((p1 (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
    · exact ((p2 (-t)).scomp t (hasDerivAt_neg t)).neg.congr_deriv (by simp)

omit [CompleteSpace E] [CompleteSpace K] in
private theorem difference {G : Submodule 𝕜 (WithLp 2 (E × K))} {x v : E} {F Z Z' : ℝ → E}
    (h : IsWave G x v F Z) (h' : IsWave G x v F Z') :
    IsWave G 0 0 0 (fun t => Z t - Z' t) where
  cont := h.cont.sub h'.cont
  weak f g d h1 h2 := by
    obtain ⟨p, p1, p2, p3, p4⟩ := h.weak f g d h1 h2
    obtain ⟨q, q1, q2, q3, q4⟩ := h'.weak f g d h1 h2
    simp only [inner_sub_right]
    exact ⟨fun t => p t - q t, fun t => (p1 t).sub (q1 t),
      fun t => ((p2 t).sub (q2 t)).congr_deriv (by simp),
      by simp [p3, q3], by simp [p4, q4]⟩

private theorem bound_and_uniqueness : WaveBound.Stmt := by
  intro 𝕜 E K _ _ _ _ _ _ _ G hG hD x v F hF
  have pos {F : ℝ → E} (hF : Continuous F) {v : E} {Z} (h : IsWave G 0 v F Z) {t : ℝ}
      (ht : 0 ≤ t) :
      ‖Z t‖ ≤ |t| * ‖v‖ + |∫ u in (0 : ℝ)..t, |t - u| * ‖F u‖| := by
    refine (forward_bound G hG hD v F Z hF h t ht).trans ?_
    rw [abs_of_nonneg ht]
    refine add_le_add le_rfl (le_trans (le_of_eq ?_) (le_abs_self _))
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht] at hu
    simp only [abs_of_nonneg (sub_nonneg.mpr hu.2)]
  have all {F : ℝ → E} (hF : Continuous F) {v : E} {Z} (h : IsWave G 0 v F Z) (t : ℝ) :
      ‖Z t‖ ≤ |t| * ‖v‖ + |∫ u in (0 : ℝ)..t, |t - u| * ‖F u‖| := by
    rcases le_total 0 t with ht | ht
    · exact pos hF h ht
    · have h1 := pos (hF.comp continuous_neg) (reverse_time h) (neg_nonneg.mpr ht)
      simp only [neg_neg, norm_neg, abs_neg] at h1
      have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := -t) (fun u => |t - u| * ‖F u‖)
      simp only [neg_neg, neg_zero] at h2
      have h3 : ∫ u in (0 : ℝ)..-t, |-t - u| * ‖F (-u)‖ =
          ∫ u in t..(0 : ℝ), |t - u| * ‖F u‖ := by
        rw [← h2]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [show -t - u = -(t - -u) by ring, abs_neg]
      simp only [Function.comp_def] at h1
      rwa [h3, intervalIntegral.integral_symm, abs_neg] at h1
  refine ⟨fun Z h t => all hF h t, fun Z Z' h h' => funext fun t => ?_⟩
  have := all (F := 0) continuous_const (difference h h') t
  simp only [norm_zero, mul_zero, Pi.zero_apply, intervalIntegral.integral_zero,
    abs_zero, add_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end WaveProof

theorem WaveBound.proof : WaveBound.Stmt := WaveProof.bound_and_uniqueness

end SigmaModel.Bg
