module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import SigmaModel.Proofs.Grad.CompactLift.Energy
public import SigmaModel.Proofs.Grad.CompactLift.Poincare

/-!
Uniqueness for the first Witten equation with a smooth potential and an integrable weight,
with no convexity: two solutions whose sources are opposite are opposite almost everywhere.

The target of this part, `GradCompactLift.Stmt` (Paper 2), takes an arbitrary response `u`
and assumes no convexity of the unbounded-mass potential. This theorem identifies `u` with the
response of the conditional coupling.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option hygiene false in
local notation "X" => EuclidCoords ι d
set_option hygiene false in
local notation "κ" => EuclidCoord ι d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {b : ℝ} {W : X → ℝ} {δ : κ → X → ℝ} {D : κ → κ → X → ℝ}

/-! ## Local square integrability -/

omit [DecidableEq ι] in
/-- A function which is square integrable after every compact cutoff. -/
private theorem integrable_cut_mul {f g : X → ℝ}
    (hf : ∀ χ : X → ℝ, Continuous χ → HasCompactSupport χ → MemLp (fun z => χ z * f z) 2 volume)
    (hg : Continuous g) (hgc : HasCompactSupport g) : Integrable (fun z => g z * f z) := by
  classical
  obtain ⟨M, -, hcut⟩ := exists_cutoff (ι := ι) (d := d)
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : X)
  obtain ⟨χ, hχ, hχc, -, hχ1, -⟩ := hcut (|R| + 1) (by positivity)
  have h := (hf χ hχ.continuous hχc).integrable_mul (hg.memLp_of_hasCompactSupport hgc (p := 2))
  refine h.congr (Eventually.of_forall fun z => ?_)
  rw [Pi.mul_apply]
  by_cases hz : z ∈ tsupport g
  · have h1 : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz)
    have h2 : χ z = 1 :=
      (hχ1 z (lt_of_le_of_lt (h1.trans (le_abs_self R)) (by linarith))).self_of_nhds
    rw [h2, one_mul, mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hz]

omit [DecidableEq ι] in
private theorem memLp_ball {f : X → ℝ}
    (hf : ∀ χ : X → ℝ, Continuous χ → HasCompactSupport χ → MemLp (fun z => χ z * f z) 2 volume)
    (R : ℝ) : MemLp f 2 (volume.restrict (closedBall (0 : X) R)) := by
  classical
  obtain ⟨M, -, hcut⟩ := exists_cutoff (ι := ι) (d := d)
  obtain ⟨χ, hχ, hχc, -, hχ1, -⟩ := hcut (|R| + 1) (by positivity)
  refine ((hf χ hχ.continuous hχc).restrict (closedBall (0 : X) R)).ae_eq ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
  have h1 : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have h2 : χ z = 1 :=
    (hχ1 z (lt_of_le_of_lt (h1.trans (le_abs_self R)) (by linarith))).self_of_nhds
  rw [h2, one_mul]

private theorem tendsto_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {g : α → ℝ} (h : L2Tendsto μ f g) :
    Tendsto (fun n => ∫ z, (f n z - g z) ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 := h.sub (l2Tendsto_const h.memLim)
  have h2 := h1.integral_mul h1
  simp only [sub_self, mul_zero, integral_zero] at h2
  simpa only [sq] using h2

private theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {t : ℝ} (ht : 0 < t) :
    |∫ z, f z * g z ∂μ| ≤ (t * ∫ z, f z ^ 2 ∂μ + t⁻¹ * ∫ z, g z ^ 2 ∂μ) / 2 := by
  have i1 := (hf.integrable_sq.const_mul t).add (hg.integrable_sq.const_mul t⁻¹)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf.integrable_sq.const_mul t) (hg.integrable_sq.const_mul t⁻¹),
    ← integral_div]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i1.div_const 2) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ t⁻¹ * (t * f z - g z) ^ 2 := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)
  have h2 : 0 ≤ t⁻¹ * (t * f z + g z) ^ 2 := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)
  have e1 : t⁻¹ * (t * f z - g z) ^ 2 = t * f z ^ 2 + t⁻¹ * g z ^ 2 - 2 * (f z * g z) := by
    field_simp
    ring
  have e2 : t⁻¹ * (t * f z + g z) ^ 2 = t * f z ^ 2 + t⁻¹ * g z ^ 2 + 2 * (f z * g z) := by
    field_simp
    ring
  constructor
  · linarith
  · linarith

private theorem integral_sub_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ∫ z, (f z - g z) ^ 2 ∂μ ≤
      2 * (∫ z, (f z - h z) ^ 2 ∂μ) + 2 * ∫ z, (g z - h z) ^ 2 ∂μ := by
  have i1 : Integrable (fun z => (f z - h z) ^ 2) μ := (hf.sub hh).integrable_sq
  have i2 : Integrable (fun z => (g z - h z) ^ 2) μ := (hg.sub hh).integrable_sq
  have i3 : Integrable (fun z => (f z - g z) ^ 2) μ := (hf.sub hg).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun z => ?_
  dsimp only
  nlinarith [sq_nonneg (f z - h z + (g z - h z))]

private theorem ae_tendsto_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {φ : ℕ → α → ℝ} (hφ : ∀ k, MemLp (φ k) 2 μ) {C : ℝ}
    (h : ∀ᶠ k in atTop, ∫ z, (φ (k + 1) z - φ k z) ^ 2 ∂μ ≤ C * (1 / 16 : ℝ) ^ k) :
    ∀ᵐ z ∂μ, ∃ l, Tendsto (fun k => φ k z) atTop (𝓝 l) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  set Δ : ℕ → α → ℝ := fun k z => φ (k + N + 1) z - φ (k + N) z with hΔ
  have hΔm (k : ℕ) : MemLp (Δ k) 2 μ := (hφ _).sub (hφ _)
  set A : ℝ := (μ.real univ + C) / 2 with hA
  have hbound (k : ℕ) : ∫ z, |Δ k z| ∂μ ≤ A * (1 / 4 : ℝ) ^ k := by
    have ht : (0 : ℝ) < (1 / 4) ^ (k + N) := by positivity
    have h1 := abs_integral_mul_le (μ := μ) (f := fun _ => (1 : ℝ)) (g := fun z => |Δ k z|)
      (memLp_const 1) (hΔm k).abs ht
    simp only [one_mul, one_pow, sq_abs, integral_const, smul_eq_mul, mul_one] at h1
    rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
    have h2 : ∫ z, Δ k z ^ 2 ∂μ ≤ C * (1 / 16 : ℝ) ^ (k + N) := hN _ (Nat.le_add_left _ _)
    have h3 : ((1 / 4 : ℝ) ^ (k + N))⁻¹ * (C * (1 / 16) ^ (k + N)) = C * (1 / 4) ^ (k + N) := by
      have e : (1 / 16 : ℝ) ^ (k + N) = (1 / 4) ^ (k + N) * (1 / 4) ^ (k + N) := by
        rw [← mul_pow]
        norm_num
      rw [e]
      field_simp
    have h4 : ∫ z, |Δ k z| ∂μ ≤ A * (1 / 4 : ℝ) ^ (k + N) := by
      refine h1.trans ?_
      have h5 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)
      rw [h3] at h5
      rw [hA]
      linarith
    have hA0 : 0 ≤ A := by
      have h6 := (integral_nonneg (μ := μ) fun z => abs_nonneg (Δ k z)).trans h4
      exact nonneg_of_mul_nonneg_left h6 ht
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ hA0)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  have hsum : ∑' k, ∫⁻ z, ‖Δ k z‖ₑ ∂μ ≠ ⊤ := by
    have h1 : Summable fun k => ∫ z, |Δ k z| ∂μ :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) hbound
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A)
    have h2 (k : ℕ) : ∫⁻ z, ‖Δ k z‖ₑ ∂μ = ENNReal.ofReal (∫ z, |Δ k z| ∂μ) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm ((hΔm k).integrable one_le_two)]
      rfl
    simp only [h2]
    exact h1.tsum_ofReal_ne_top
  have hm (k : ℕ) : AEMeasurable (fun z => ‖Δ k z‖ₑ) μ := (hΔm k).aestronglyMeasurable.enorm
  rw [← lintegral_tsum hm] at hsum
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hsum] with z hz
  have hc : CauchySeq fun k => φ (k + N) z := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top (fun k => ‖Δ k z‖ₑ) (fun k => ?_) hz.ne
    rw [edist_comm, edist_eq_enorm_sub, hΔ, Nat.succ_eq_add_one, Nat.add_right_comm]
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨l, (tendsto_add_atTop_iff_nat N).mp hl⟩

/-! ## The approximating sequence and its potential -/

local notation "∂" => Bg.coordDeriv

private theorem exists_sequence (h : HomSol b W δ D) :
    ∃ v : ℕ → κ → X → ℝ, (∀ k a, ContDiff ℝ ∞ (v k a)) ∧ ∀ R : ℝ, ∀ᶠ k : ℕ in atTop,
      (∀ c, ∫ z in closedBall (0 : X) R, (v k c z - δ c z) ^ 2 ≤ (1 / 16 : ℝ) ^ k) ∧
      ∀ c a, ∫ z in closedBall (0 : X) R, (∂ a (v k c) z - D c a z) ^ 2 ≤ (1 / 16 : ℝ) ^ k := by
  classical
  obtain ⟨M, -, hcut⟩ := exists_cutoff (ι := ι) (d := d)
  have step (k : ℕ) : ∃ w : κ → X → ℝ, ∃ χ : X → ℝ, (∀ a, ContDiff ℝ ∞ (w a)) ∧
      (∀ z, ‖z‖ < k + 1 → χ =ᶠ[𝓝 z] 1) ∧
      (∀ c, Integrable (fun z => (w c z - χ z * δ c z) ^ 2) ∧
        ∫ z, (w c z - χ z * δ c z) ^ 2 ≤ (1 / 16 : ℝ) ^ k) ∧
      ∀ c a, Integrable (fun z => (∂ a (w c) z - (χ z * D c a z + ∂ a χ z * δ c z)) ^ 2) ∧
        ∫ z, (∂ a (w c) z - (χ z * D c a z + ∂ a χ z * δ c z)) ^ 2 ≤ (1 / 16 : ℝ) ^ k := by
    obtain ⟨χ, hχ, hχc, -, hχ1, -⟩ := hcut (k + 1) (by positivity)
    obtain ⟨w, K, -, -, hw, -, hlim, hdlim⟩ := exists_approx h hχ hχc
    have hpos : (0 : ℝ) < (1 / 16) ^ k := by positivity
    have e1 : ∀ᶠ n in atTop, ∀ c, ∫ z, (w n c z - χ z * δ c z) ^ 2 ≤ (1 / 16 : ℝ) ^ k :=
      eventually_all.mpr fun c => (tendsto_sq (hlim c)).eventually_le_const hpos
    have e2 : ∀ᶠ n in atTop, ∀ c a,
        ∫ z, (∂ a (w n c) z - (χ z * D c a z + ∂ a χ z * δ c z)) ^ 2 ≤ (1 / 16 : ℝ) ^ k :=
      eventually_all.mpr fun c => eventually_all.mpr fun a =>
        (tendsto_sq (hdlim c a)).eventually_le_const hpos
    obtain ⟨n, h1, h2⟩ := (e1.and e2).exists
    refine ⟨w n, χ, hw n, hχ1, fun c => ⟨?_, h1 c⟩, fun c a => ⟨?_, h2 c a⟩⟩
    · exact (((hlim c).mem n).sub (hlim c).memLim).integrable_sq
    · exact (((hdlim c a).mem n).sub (hdlim c a).memLim).integrable_sq
  choose v χ hv hχ1 h1 h2 using step
  refine ⟨v, hv, fun R => ?_⟩
  filter_upwards [eventually_ge_atTop ⌈R⌉₊] with k hk
  have hRk : R < k + 1 := by
    have : R ≤ k := (Nat.le_ceil R).trans (by exact_mod_cast hk)
    linarith
  have hon (z : X) (hz : z ∈ closedBall (0 : X) R) : χ k z = 1 ∧ ∀ a, ∂ a (χ k) z = 0 := by
    have h3 := hχ1 k z (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hRk)
    refine ⟨h3.self_of_nhds, fun a => ?_⟩
    unfold Bg.coordDeriv
    rw [h3.fderiv_eq]
    simp [Pi.one_def]
  refine ⟨fun c => ?_, fun c a => ?_⟩
  · have he : ∫ z in closedBall (0 : X) R, (v k c z - δ c z) ^ 2 =
        ∫ z in closedBall (0 : X) R, (v k c z - χ k z * δ c z) ^ 2 :=
      setIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz => by
        simp only [(hon z hz).1, one_mul]
    rw [he]
    exact (setIntegral_le_integral (h1 k c).1 (ae_of_all _ fun _ => sq_nonneg _)).trans (h1 k c).2
  · have he : ∫ z in closedBall (0 : X) R, (∂ a (v k c) z - D c a z) ^ 2 =
        ∫ z in closedBall (0 : X) R,
          (∂ a (v k c) z - (χ k z * D c a z + ∂ a (χ k) z * δ c z)) ^ 2 :=
      setIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz => by
        simp only [(hon z hz).1, (hon z hz).2 a, one_mul, zero_mul, add_zero]
    rw [he]
    exact (setIntegral_le_integral (h2 k c a).1 (ae_of_all _ fun _ => sq_nonneg _)).trans
      (h2 k c a).2

/-- The potentials of the approximants converge, and their gradients converge to the field. -/
private theorem exists_potential (h : HomSol b W δ D)
    (hsym : ∀ᵐ z : X, ∀ a c, D c a z = D a c z) :
    ∃ Φ : ℕ → X → ℝ, ∃ φ : X → ℝ, (∀ k, ContDiff ℝ ∞ (Φ k)) ∧
      (∀ᵐ z : X, Tendsto (fun k => Φ k z) atTop (𝓝 (φ z))) ∧
      ∀ R : ℝ, ∀ c, ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
        ∫ z in closedBall (0 : X) R, (∂ c (Φ k) z - δ c z) ^ 2 ≤ C * (1 / 16 : ℝ) ^ k := by
  classical
  obtain ⟨v, hv, hlim⟩ := exists_sequence h
  set Φ : ℕ → X → ℝ := fun k => potential (v k) with hΦ
  have hΦs (k : ℕ) : ContDiff ℝ ∞ (Φ k) := contDiff_potential (hv k)
  have hmem (f : X → ℝ) (hf : Continuous f) (R : ℝ) :
      MemLp f 2 (volume.restrict (closedBall (0 : X) R)) := by
    refine memLp_ball (fun χ hχ hχc => ?_) R
    exact (hχ.mul hf).memLp_of_hasCompactSupport hχc.mul_right
  have hδ (c : κ) (R : ℝ) : MemLp (δ c) 2 (volume.restrict (closedBall (0 : X) R)) :=
    memLp_ball (h.memδ c) R
  have hD (c a : κ) (R : ℝ) : MemLp (D c a) 2 (volume.restrict (closedBall (0 : X) R)) :=
    memLp_ball (h.memD c a) R
  have hfin (R : ℝ) : IsFiniteMeasure (volume.restrict (closedBall (0 : X) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  -- convergence of the potentials
  have hae (R : ℕ) : ∀ᶠ z in ae (volume.restrict (closedBall (0 : X) R)),
      ∃ l, Tendsto (fun k => Φ k z) atTop (𝓝 l) := by
    have := hfin R
    obtain ⟨C, hC0, hC, -⟩ := @potential_L2 (EuclidCoord ι d) _ _ R
    refine ae_tendsto_of_sq_le (fun k => hmem _ (hΦs k).continuous _)
      (C := C * (Fintype.card κ * 4)) ?_
    have h1 := hlim (max R 1)
    filter_upwards [h1, (tendsto_add_atTop_nat 1).eventually h1] with k hk hk1
    have h2 (z : X) : Φ (k + 1) z - Φ k z =
        potential (fun a z => v (k + 1) a z - v k a z) z :=
      potential_sub (fun a => (hv _ a).continuous) (fun a => (hv _ a).continuous) z
    simp only [h2]
    refine (hC _ fun a => ((hv _ a).continuous).sub (hv _ a).continuous).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (integral_sub_sq_le (hmem _ (hv _ a).continuous _) (hmem _ (hv _ a).continuous _)
      (hδ a _)).trans ?_
    have h3 : (1 / 16 : ℝ) ^ (k + 1) ≤ (1 / 16) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    linarith [hk.1 a, hk1.1 a]
  have hall : ∀ᵐ z : X, ∃ l, Tendsto (fun k => Φ k z) atTop (𝓝 l) := by
    have h1 : ∀ᵐ z : X, ∀ R : ℕ, z ∈ closedBall (0 : X) R →
        ∃ l, Tendsto (fun k => Φ k z) atTop (𝓝 l) :=
      ae_all_iff.mpr fun R => (ae_restrict_iff' isClosed_closedBall.measurableSet).mp (hae R)
    filter_upwards [h1] with z hz
    exact hz ⌈‖z‖⌉₊ (mem_closedBall_zero_iff.mpr (Nat.le_ceil _))
  refine ⟨Φ, fun z => limUnder atTop fun k => Φ k z, hΦs, ?_, fun R c => ?_⟩
  · filter_upwards [hall] with z hz using tendsto_nhds_limUnder hz
  -- convergence of the gradients
  obtain ⟨C, hC0, -, hC⟩ := @potential_L2 (EuclidCoord ι d) _ _ R
  refine ⟨2 + 2 * (C * (Fintype.card κ * 4)), ?_⟩
  filter_upwards [hlim R, hlim (max R 1)] with k hk hk'
  set E : X → ℝ := fun z => potentialError (v k) c z / volume.real (closedBall (0 : X) 1)
    with hE
  have hd (z : X) : ∂ c (Φ k) z = v k c z + E z := coordDeriv_potential (hv k) c z
  have hEc : Continuous E := by
    have h1 : E = fun z => ∂ c (Φ k) z - v k c z := funext fun z => by rw [hd]; ring
    rw [h1]
    exact (contDiff_coordDeriv (hΦs k) c).continuous.sub (hv k c).continuous
  have hEb : ∫ z in closedBall (0 : X) R, E z ^ 2 ≤
      C * (Fintype.card κ * 4) * (1 / 16 : ℝ) ^ k := by
    refine (hC (v k) (hv k) c).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a _ => ?_
    have m1 : MemLp (∂ c (v k a)) 2 (volume.restrict (closedBall (0 : X) (max R 1))) :=
      hmem _ (contDiff_coordDeriv (hv k a) c).continuous _
    have m2 : MemLp (∂ a (v k c)) 2 (volume.restrict (closedBall (0 : X) (max R 1))) :=
      hmem _ (contDiff_coordDeriv (hv k c) a).continuous _
    refine (integral_sub_sq_le m1 m2 (hD a c _)).trans ?_
    have h2 : ∫ z in closedBall (0 : X) (max R 1), (∂ a (v k c) z - D a c z) ^ 2 =
        ∫ z in closedBall (0 : X) (max R 1), (∂ a (v k c) z - D c a z) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hsym] with z hz
      rw [hz c a]
    rw [h2]
    linarith [hk'.2 a c, hk'.2 c a]
  have he : (fun z => (∂ c (Φ k) z - δ c z) ^ 2) =
      fun z => ((v k c z - δ c z) - (-E z)) ^ 2 := by
    funext z
    rw [hd]
    ring
  have m1 : MemLp (fun z => v k c z - δ c z) 2 (volume.restrict (closedBall (0 : X) R)) :=
    (hmem _ (hv k c).continuous R).sub (hδ c R)
  have m2 : MemLp (fun z => -E z) 2 (volume.restrict (closedBall (0 : X) R)) :=
    (hmem _ hEc R).neg
  rw [he]
  refine (integral_sub_sq_le m1 m2 MemLp.zero).trans ?_
  simp only [Pi.zero_apply, sub_zero, neg_sq]
  linarith [hk.1 c]

/-! ## The conclusion -/

private theorem coordDeriv_weight (hW : ContDiff ℝ ∞ W) (a : κ) (z : X) :
    ∂ a (weight b W) z = -b * ∂ a W z * weight b W z := by
  have he := (((hW.differentiable (by simp) z).hasFDerivAt).const_mul (-b)).exp
  change fderiv ℝ (weight b W) z (Pi.single a 1) = _
  unfold weight
  rw [he.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [← Bg.coordDeriv]
  ring

/-- A closed and coclosed field is orthogonal to the gradients. -/
private theorem orthogonal (h : HomSol b W δ D)
    (hco : ∀ᵐ z : X, ∑ a, D a a z = b * ∑ a, ∂ a W z * δ a z)
    {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, ∑ a, weight b W z * δ a z * ∂ a ψ z = 0 := by
  have hρ : ContDiff ℝ ∞ (weight b W) := (contDiff_const.mul h.smooth).exp
  set χ : X → ℝ := fun z => ψ z * weight b W z with hχ
  have hχs : ContDiff ℝ ∞ χ := hψ.mul hρ
  have hχc : HasCompactSupport χ := hψc.mul_right
  have hdW (a : κ) : Continuous (∂ a W) := (contDiff_coordDeriv h.smooth a).continuous
  have i1 (a : κ) : Integrable (fun z => D a a z * χ z) :=
    (integrable_cut_mul (h.memD a a) hχs.continuous hχc).congr
      (Eventually.of_forall fun z => mul_comm _ _)
  have i2 (a : κ) : Integrable (fun z => weight b W z * δ a z * ∂ a ψ z) :=
    (integrable_cut_mul (h.memδ a) (hρ.continuous.mul (contDiff_coordDeriv hψ a).continuous)
      (hasCompactSupport_coordDeriv hψc a).mul_left).congr
      (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
  have i3 (a : κ) : Integrable (fun z => b * (∂ a W z * δ a z * χ z)) :=
    ((integrable_cut_mul (h.memδ a) ((hdW a).mul hχs.continuous) hχc.mul_left).congr
      (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)).const_mul b
  have e1 (a : κ) : ∫ z, D a a z * χ z =
      (∫ z, b * (∂ a W z * δ a z * χ z)) - ∫ z, weight b W z * δ a z * ∂ a ψ z := by
    rw [h.weak a a χ hχs hχc]
    have h1 : (fun z => δ a z * ∂ a χ z) = fun z =>
        weight b W z * δ a z * ∂ a ψ z - b * (∂ a W z * δ a z * χ z) := by
      funext z
      rw [hχ, coordDeriv_mul (hψ.differentiable (by simp) z) (hρ.differentiable (by simp) z),
        coordDeriv_weight h.smooth]
      ring
    rw [h1, integral_sub (i2 a) (i3 a)]
    ring
  have e2 : ∫ z, ∑ a, D a a z * χ z = ∫ z, ∑ a, b * (∂ a W z * δ a z * χ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hco] with z hz
    rw [← Finset.sum_mul, hz, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [integral_finsetSum _ fun a _ => i1 a, integral_finsetSum _ fun a _ => i3 a] at e2
  simp only [e1, Finset.sum_sub_distrib] at e2
  rw [integral_finsetSum _ fun a _ => i2 a]
  linarith

/-- The only weighted square integrable solution of the homogeneous equation is zero. -/
theorem HomSol.ae_zero (h : HomSol b W δ D) (hρi : Integrable (weight b W))
    (hint : ∀ c, Integrable (fun z => weight b W z * δ c z ^ 2)) :
    ∀ᵐ z : X, ∀ c, δ c z = 0 := by
  classical
  have hcc := h.closed_coclosed hint
  obtain ⟨Φ, φ, hΦ, hlim, hgrad⟩ := exists_potential h (hcc.mono fun _ h => h.1)
  obtain ⟨M, hM0, hcut⟩ := exists_cutoff (ι := ι) (d := d)
  have hρ : Continuous (weight b W) := (Real.continuous_exp.comp
    (continuous_const.mul h.smooth.continuous))
  have hρ0 (z : X) : 0 < weight b W z := Real.exp_pos _
  -- `δ` is measurable and `ρ |δ|` is integrable
  have hδm (c : κ) : AEStronglyMeasurable (δ c) volume := by
    have h1 := (hint c).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z => weight b W z * δ c z) volume := by
      have h3 (n : ℕ) : AEStronglyMeasurable (δ c)
          (volume.restrict (closedBall (0 : X) n)) :=
        (memLp_ball (h.memδ c) n).aestronglyMeasurable
      have h4 : AEStronglyMeasurable (δ c)
          (volume.restrict (⋃ n : ℕ, closedBall (0 : X) n)) :=
        AEStronglyMeasurable.iUnion h3
      have h5 : (⋃ n : ℕ, closedBall (0 : X) n) = univ :=
        eq_univ_of_forall fun z => mem_iUnion.mpr
          ⟨⌈‖z‖⌉₊, mem_closedBall_zero_iff.mpr (Nat.le_ceil _)⟩
      rw [h5, Measure.restrict_univ] at h4
      exact hρ.aestronglyMeasurable.mul h4
    exact (hρ.aestronglyMeasurable.inv₀.mul h2).congr (Eventually.of_forall fun z => by
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [inv_mul_cancel_left₀ (hρ0 z).ne'])
  have habs (c : κ) : Integrable (fun z => weight b W z * |δ c z|) := by
    refine Integrable.mono' ((hρi.add (hint c)).div_const 2)
      (hρ.aestronglyMeasurable.mul (hδm c).norm) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (hρ0 z), Pi.add_apply]
    have h1 := mul_nonneg (hρ0 z).le (sq_nonneg (|δ c z| - 1))
    rw [sub_sq, sq_abs] at h1
    nlinarith
  have hφm : AEStronglyMeasurable φ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hΦ k).continuous.aestronglyMeasurable)
      hlim
  set F : X → ℝ := fun z => weight b W z * (∑ a, δ a z ^ 2) / (1 + φ z ^ 2) with hF
  have hF0 (z : X) : 0 ≤ F z := div_nonneg (mul_nonneg (hρ0 z).le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hFi : Integrable F := by
    have h1 : Integrable (fun z => ∑ a, weight b W z * δ a z ^ 2) :=
      integrable_finsetSum _ fun a _ => hint a
    refine h1.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have h2 : AEStronglyMeasurable (fun z => weight b W z * (∑ a, δ a z ^ 2)) volume :=
        hρ.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
          (hδm a).pow 2)
      exact (h2.aemeasurable.div ((hφm.aemeasurable.pow_const 2).const_add 1)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z), ← Finset.mul_sum]
      exact div_le_self (mul_nonneg (hρ0 z).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (by nlinarith [sq_nonneg (φ z)])
  set N : ℝ := ∑ a, ∫ z, weight b W z * |δ a z| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ => integral_nonneg fun z =>
    mul_nonneg (hρ0 z).le (abs_nonneg _)
  -- the estimate with one cutoff
  have key (r : ℝ) (hr : 0 < r) :
      ∫ z in closedBall (0 : X) (r / 2), F z ≤ Real.pi / 2 * (M / r) * N := by
    obtain ⟨χ, hχ, hχc, hχ01, hχ1, hχd⟩ := hcut r hr
    obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : X)
    set B : Set X := closedBall 0 R with hB
    have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
    have hχB (z : X) (hz : z ∉ B) : χ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hz (hR h)
    have hfin : IsFiniteMeasure (volume.restrict B) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    have hdχ (a : κ) : Continuous (∂ a χ) := (contDiff_coordDeriv hχ a).continuous
    set P : ℕ → X → ℝ := fun k z =>
      ∑ a, weight b W z * δ a z * ∂ a χ z * Real.arctan (Φ k z) with hP
    set g : κ → ℕ → X → ℝ := fun a k z =>
      weight b W z * χ z * δ a z / (1 + Φ k z ^ 2) with hg
    set g0 : κ → X → ℝ := fun a z => weight b W z * χ z * δ a z / (1 + φ z ^ 2) with hg0
    set G : κ → X → ℝ := fun a z => weight b W z * χ z * δ a z with hG
    have hGm (a : κ) : MemLp (G a) 2 volume := by
      have h1 := h.memδ a (fun z => weight b W z * χ z) (hρ.mul hχ.continuous) hχc.mul_left
      exact h1
    have hgm (a : κ) (u : X → ℝ) (hu : AEStronglyMeasurable u volume) :
        MemLp (fun z => G a z / (1 + u z ^ 2)) 2 volume := by
      refine (hGm a).mono ?_ (Eventually.of_forall fun z => ?_)
      · exact ((hGm a).aestronglyMeasurable.aemeasurable.div
          ((hu.aemeasurable.pow_const 2).const_add 1)).aestronglyMeasurable
      · rw [norm_div, Real.norm_of_nonneg (show 0 ≤ 1 + u z ^ 2 by positivity)]
        exact div_le_self (norm_nonneg _) (by nlinarith [sq_nonneg (u z)])
    have hPi (a : κ) (u : X → ℝ) (hu : AEStronglyMeasurable u volume) :
        Integrable (fun z => weight b W z * δ a z * ∂ a χ z * Real.arctan (u z)) := by
      have h1 : Integrable (fun z => weight b W z * ∂ a χ z * δ a z) :=
        integrable_cut_mul (h.memδ a) (hρ.mul (hdχ a)) (hasCompactSupport_coordDeriv hχc a).mul_left
      refine (h1.mul_bdd (c := Real.pi / 2)
        (Real.continuous_arctan.comp_aestronglyMeasurable hu)
        (Eventually.of_forall fun z => ?_)).congr (Eventually.of_forall fun z => by ring)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    -- the identity for the `k`-th test function
    have hid (k : ℕ) : (∫ z, P k z) + ∑ a, ∫ z in B, g a k z * ∂ a (Φ k) z = 0 := by
      have hψ : ContDiff ℝ ∞ (fun z => χ z * Real.arctan (Φ k z)) :=
        hχ.mul (Real.contDiff_arctan.comp (hΦ k))
      have h1 := orthogonal h (hcc.mono fun _ h => h.2) hψ hχc.mul_right
      have hder (a : κ) (z : X) : weight b W z * δ a z *
          ∂ a (fun z => χ z * Real.arctan (Φ k z)) z =
          weight b W z * δ a z * ∂ a χ z * Real.arctan (Φ k z) + g a k z * ∂ a (Φ k) z := by
        have h2 : DifferentiableAt ℝ (fun z => Real.arctan (Φ k z)) z :=
          (((hΦ k).differentiable (by simp) z)).arctan
        have h3 : ∂ a (fun z => Real.arctan (Φ k z)) z =
            1 / (1 + Φ k z ^ 2) * ∂ a (Φ k) z := by
          unfold Bg.coordDeriv
          rw [fderiv_arctan ((hΦ k).differentiable (by simp) z), smul_apply, smul_eq_mul]
        rw [coordDeriv_mul (hχ.differentiable (by simp) z) h2, h3, hg]
        ring
      have i2 (a : κ) : Integrable (fun z => g a k z * ∂ a (Φ k) z) := by
        have h4 : Integrable (fun z => (weight b W z * χ z * (∂ a (Φ k) z / (1 + Φ k z ^ 2))) *
            δ a z) := by
          refine integrable_cut_mul (h.memδ a) ((hρ.mul hχ.continuous).mul ?_)
            (hχc.mul_left.mul_right)
          exact (contDiff_coordDeriv (hΦ k) a).continuous.div
            (continuous_const.add ((hΦ k).continuous.pow 2)) fun z => by positivity
        refine h4.congr (Eventually.of_forall fun z => ?_)
        simp only [hg]
        ring
      have h5 (a : κ) : ∫ z in B, g a k z * ∂ a (Φ k) z = ∫ z, g a k z * ∂ a (Φ k) z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          simp only [hg, hχB z hz, mul_zero, zero_mul, zero_div]
      simp only [h5]
      have i1 (a : κ) := hPi a (Φ k) (hΦ k).continuous.aestronglyMeasurable
      have hPint : Integrable (P k) := integrable_finsetSum _ fun a _ => i1 a
      rw [← integral_finsetSum _ fun a _ => i2 a,
        ← integral_add hPint (integrable_finsetSum _ fun a _ => i2 a), ← h1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hP, hder, Finset.sum_add_distrib]
    -- passing to the limit
    set P0 : X → ℝ := fun z => ∑ a, weight b W z * δ a z * ∂ a χ z * Real.arctan (φ z) with hP0
    have hPb (u : X → ℝ) (z : X) :
        ‖∑ a, weight b W z * δ a z * ∂ a χ z * Real.arctan (u z)‖ ≤
          Real.pi / 2 * (M / r) * ∑ a, weight b W z * |δ a z| := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hρ0 z)]
      have h1 : |Real.arctan (u z)| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have h2 := mul_le_mul (hχd a z) h1 (abs_nonneg _) (div_nonneg hM0 hr.le)
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (hρ0 z).le (abs_nonneg (δ a z)))
      refine (le_of_eq (by ring)).trans (h3.trans_eq (by ring))
    have hbi : Integrable (fun z => Real.pi / 2 * (M / r) * ∑ a, weight b W z * |δ a z|) :=
      (integrable_finsetSum _ fun a _ => habs a).const_mul _
    have tP : Tendsto (fun k => ∫ z, P k z) atTop (𝓝 (∫ z, P0 z)) := by
      refine tendsto_integral_of_dominated_convergence _ (fun k => ?_) hbi
        (fun k => Eventually.of_forall fun z => hPb (Φ k) z) ?_
      · exact (integrable_finsetSum _ fun a _ =>
          hPi a (Φ k) (hΦ k).continuous.aestronglyMeasurable).aestronglyMeasurable
      · filter_upwards [hlim] with z hz
        exact tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul
          ((Real.continuous_arctan.tendsto _).comp hz)
    have tg (a : κ) : Tendsto (fun k => ∫ z in B, g a k z * ∂ a (Φ k) z) atTop
        (𝓝 (∫ z in B, g0 a z * δ a z)) := by
      have mδ : MemLp (δ a) 2 (volume.restrict B) := memLp_ball (h.memδ a) R
      have mg (k : ℕ) : MemLp (g a k) 2 (volume.restrict B) :=
        (hgm a (Φ k) (hΦ k).continuous.aestronglyMeasurable).restrict B
      have md (k : ℕ) : MemLp (fun z => ∂ a (Φ k) z - δ a z) 2 (volume.restrict B) := by
        refine MemLp.sub (memLp_ball (fun χ hχ hχc => ?_) R) mδ
        exact (hχ.mul (contDiff_coordDeriv (hΦ k) a).continuous).memLp_of_hasCompactSupport
          hχc.mul_right
      have t1 : Tendsto (fun k => ∫ z in B, g a k z * δ a z) atTop
          (𝓝 (∫ z in B, g0 a z * δ a z)) := by
        refine tendsto_integral_of_dominated_convergence (fun z => |G a z| * |δ a z|)
          (fun k => (mg k).aestronglyMeasurable.mul mδ.aestronglyMeasurable)
          (((hGm a).restrict B).abs.integrable_mul mδ.abs) (fun k => ?_) ?_
        · refine Eventually.of_forall fun z => ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simp only [hg, hG]
          rw [abs_div, abs_of_pos (show 0 < 1 + Φ k z ^ 2 by positivity)]
          exact div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg (Φ k z)])
        · filter_upwards [ae_restrict_of_ae hlim] with z hz
          refine (Tendsto.div tendsto_const_nhds ((hz.pow 2).const_add 1) ?_).mul_const _
          positivity
      have t2 : Tendsto (fun k => ∫ z in B, g a k z * (∂ a (Φ k) z - δ a z)) atTop (𝓝 0) := by
        obtain ⟨C, hC⟩ := hgrad R a
        set S : ℝ := ∫ z in B, G a z ^ 2 with hS
        have hgS (k : ℕ) : ∫ z in B, g a k z ^ 2 ≤ S := by
          refine integral_mono (mg k).integrable_sq ((hGm a).restrict B).integrable_sq
            fun z => ?_
          refine sq_le_sq.mpr ?_
          simp only [hg, hG]
          rw [abs_div, abs_of_pos (show 0 < 1 + Φ k z ^ 2 by positivity)]
          exact div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg (Φ k z)])
        have hb : ∀ᶠ k : ℕ in atTop,
            ‖∫ z in B, g a k z * (∂ a (Φ k) z - δ a z)‖ ≤ (S + C) / 2 * (1 / 4 : ℝ) ^ k := by
          filter_upwards [hC] with k hk
          have ht : (0 : ℝ) < (1 / 4) ^ k := by positivity
          refine (abs_integral_mul_le (mg k) (md k) ht).trans ?_
          have e : (1 / 16 : ℝ) ^ k = (1 / 4) ^ k * (1 / 4) ^ k := by
            rw [← mul_pow]
            norm_num
          have h1 := mul_le_mul_of_nonneg_left (hgS k) ht.le
          have h2 := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr ht.le)
          have h3 : ((1 / 4 : ℝ) ^ k)⁻¹ * (C * (1 / 16) ^ k) = C * (1 / 4) ^ k := by
            rw [e]
            field_simp
          rw [h3] at h2
          linarith
        refine squeeze_zero_norm' hb ?_
        have h4 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
          (by norm_num)).const_mul ((S + C) / 2)
        rwa [mul_zero] at h4
      have t3 := t1.add t2
      rw [add_zero] at t3
      refine t3.congr fun k => ?_
      have i1 : Integrable (fun z => g a k z * δ a z) (volume.restrict B) :=
        (mg k).integrable_mul mδ
      have i2 : Integrable (fun z => g a k z * (∂ a (Φ k) z - δ a z)) (volume.restrict B) :=
        (mg k).integrable_mul (md k)
      rw [← integral_add i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
    have hlimit : (∫ z, P0 z) + ∑ a, ∫ z in B, g0 a z * δ a z = 0 := by
      have t := tP.add (tendsto_finsetSum Finset.univ fun a _ => tg a)
      simp only [hid] at t
      exact tendsto_nhds_unique t tendsto_const_nhds
    -- the bound
    have hsum : ∑ a, ∫ z in B, g0 a z * δ a z = ∫ z, χ z * F z := by
      have i1 (a : κ) : Integrable (fun z => g0 a z * δ a z) (volume.restrict B) :=
        ((hgm a φ hφm).restrict B).integrable_mul (memLp_ball (h.memδ a) R)
      rw [← integral_finsetSum _ fun a _ => i1 a,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (f := fun z => χ z * F z)
          fun z hz => by rw [hχB z hz, zero_mul]]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hg0, hF, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hχF : Integrable (fun z => χ z * F z) := by
      refine hFi.bdd_mul (c := 1) hχ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (hχ01 z).1]
      exact (hχ01 z).2
    have h1 : ∫ z in closedBall (0 : X) (r / 2), F z ≤ ∫ z, χ z * F z := by
      have h2 : ∫ z in closedBall (0 : X) (r / 2), F z =
          ∫ z in closedBall (0 : X) (r / 2), χ z * F z :=
        setIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz => by
          have h3 : ‖z‖ < r :=
            lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (half_lt_self hr)
          rw [(hχ1 z h3).self_of_nhds, Pi.one_apply, one_mul]
      rw [h2]
      exact setIntegral_le_integral hχF
        (Eventually.of_forall fun z => mul_nonneg (hχ01 z).1 (hF0 z))
    have h4 : ‖∫ z, P0 z‖ ≤ Real.pi / 2 * (M / r) * N := by
      refine (norm_integral_le_of_norm_le hbi (Eventually.of_forall fun z => hPb φ z)).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum _ fun a _ => habs a]
    rw [hsum] at hlimit
    have h5 := neg_le_abs (∫ z, P0 z)
    rw [← Real.norm_eq_abs] at h5
    linarith
  -- let the cutoff grow
  have hball (s : ℕ) : ∀ᵐ z : X, z ∈ closedBall (0 : X) s → F z = 0 := by
    have h1 : ∫ z in closedBall (0 : X) s, F z ≤ 0 := by
      have h2 : Tendsto (fun r : ℝ => Real.pi / 2 * (M / r) * N) atTop (𝓝 0) := by
        have h3 := ((tendsto_const_nhds (x := M)).div_atTop tendsto_id).const_mul (Real.pi / 2)
        have h4 := h3.mul_const N
        simpa only [id_eq, mul_zero, zero_mul] using h4
      refine ge_of_tendsto h2 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * s : ℝ)] with r hr hrs
      refine le_trans ?_ (key r hr)
      exact setIntegral_mono_set hFi.integrableOn (Eventually.of_forall hF0)
        (closedBall_subset_closedBall (by linarith)).eventuallyLE
    have h5 : ∫ z in closedBall (0 : X) s, F z = 0 :=
      le_antisymm h1 (integral_nonneg hF0)
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hF0) hFi.integrableOn] at h5
    exact (ae_restrict_iff' isClosed_closedBall.measurableSet).mp h5
  filter_upwards [ae_all_iff.mpr hball] with z hz c
  have h1 := hz ⌈‖z‖⌉₊ (mem_closedBall_zero_iff.mpr (Nat.le_ceil _))
  have h2 : ∑ a, δ a z ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp h1 with h3 | h3
    · exact (mul_eq_zero.mp h3).resolve_left (hρ0 z).ne'
    · nlinarith [sq_nonneg (φ z)]
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2 c (Finset.mem_univ c))

end SigmaModel.GradCompactLift
