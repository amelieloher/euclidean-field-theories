module

public import YMFlow.M3.Proofs.VacuumGraphs.CritData
public import YMFlow.M3.Proofs.VacuumGraphs.NearInt
public import YMFlow.M3.Proofs.VacuumGraphs.Transport
public import YMFlow.M3.Proofs.VacuumGraphs.Frozen
public import YMFlow.Lib.Laplace.RQ16
public import YMFlow.Lib.Laplace.RY1
public import YMFlow.Lib.Misc.Misc02

/-!
# The expansion of the Laplace integral at a critical point

`expand_lapI`: for a `LapSetup` of the region, at a coarse field `exp B` and its critical point `U`, minus the
logarithm of the integral is `βΦ(U,V) - d log s + const + β⁻¹ graphSumT + O(β^{-3/2})`, `s = β^{-1/2}`: the part
outside the chart ball is smaller by `O(s⁶)` in the logarithm (`lapSetup_region_at`), the part inside is
`near_integral`, with `lap_log` and `critData`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Og expSU_logSU_of_Og jfld Aabs)
open YMFlow.Lib.Laplace (Comp IntLab Tme cc_eq dMat jfld_Aabs_zero jfld_Tme kMat lfld)

open YMFlow YMFlow.Lib.Laplace MeasureTheory Filter Topology Set Metric Matrix
open scoped Classical

variable {N : ℕ} {TT : Type}

/-- The sum of the two errors. -/
theorem expand_combine {x IR lR Φ M Z g s C₁ C₂ d : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 < M) (hlR : 0 < lR)
    (hIR : IR = M * Real.exp (-((s ^ 2)⁻¹ * Φ)) * lR)
    (h1 : |Real.log IR - Real.log x| ≤ C₁ * s ^ 6)
    (h2 : |-Real.log lR - (-(d * Real.log s) + -Real.log Z + s ^ 2 * g)| ≤ C₂ * s ^ 3) :
    |-Real.log x - ((s ^ 2)⁻¹ * Φ + -d * Real.log s + (-Real.log M - Real.log Z) + s ^ 2 * g)| ≤
      (|C₁| + C₂) * s ^ 3 := by
  have hl : Real.log IR = Real.log M - (s ^ 2)⁻¹ * Φ + Real.log lR := by
    rw [hIR, Real.log_mul (by positivity) hlR.ne', Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have e : -Real.log x - ((s ^ 2)⁻¹ * Φ + -d * Real.log s + (-Real.log M - Real.log Z) + s ^ 2 * g) =
      (Real.log IR - Real.log x) + (-Real.log lR - (-(d * Real.log s) + -Real.log Z + s ^ 2 * g)) := by
    rw [hl]; ring
  have h6 : s ^ 6 ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have h1' : C₁ * s ^ 6 ≤ |C₁| * s ^ 3 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1.trans h1') h2)

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) {Lc : ℕ+}
  {U : Field (Torus (K.fineSide Lc)) (SU N)} {tg : GaugeTarget (Torus (K.fineSide Lc)) N TT}
  {G : GaugeKernels (Torus (K.fineSide Lc)) N TT}

/-- The conditions of the chart hold near `0`. -/
theorem eventually_chart_good (H : HaarChart N) {c' a : ℝ} (hUO : ∀ e, U e ∈ Og N)
    (hlogU : ∀ e, ‖logSU (U e)‖ < 2 * c') (ha : 4 * a < K.δ₀) (hUa : ∀ e, absSU (U e) ≤ a) (hac : a < c')
    [Fintype (Comp tg)] (σ : IntLab K.b (K.fineSide Lc) N ≃ Comp tg)
    (hr : (kMat tg G U * dMat K.b U 0) * invMat K.b tg G U = 1) (hU : ∀ e, inTreeT K.b e → U e = 1)
    {Y : (FreeLinkT K.b (K.fineSide Lc) N → ℝ) → (FreeLinkT K.b (K.fineSide Lc) N → ℝ)}
    (hY0 : Y 0 = Aabs (b := K.b) U 0) (hYc : ContinuousAt Y 0) :
    ∀ᶠ t in 𝓝 (0 : FreeLinkT K.b (K.fineSide Lc) N → ℝ),
      (∀ e, ‖jfld K.b (K.fineSide Lc) N (Y t) e‖ < 2 * c') ∧
      (∀ e, absSU (expSU (jfld K.b (K.fineSide Lc) N (Y t) e)) < c') ∧
      (∀ e, ‖lfld K.b tg G U t e‖ < H.r) ∧
      (∀ p, absSU (hol (expMul (lfld K.b tg G U t) U) p) ≤ K.δ₀) ∧
      ((kMat tg G U * dMat K.b U (lfld K.b tg G U t)).submatrix σ id).det ≠ 0 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have hl : Tendsto (lfld K.b tg G U) (𝓝 0) (𝓝 0) :=
    (lfld K.b tg G U).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)
  have hjY : ∀ e, Tendsto (fun t => jfld K.b (K.fineSide Lc) N (Y t) e) (𝓝 0) (𝓝 (logSU (U e))) := fun e => by
    have h1 := ((jfld K.b (K.fineSide Lc) N).continuous_of_finiteDimensional.tendsto (Y 0)).comp hYc.tendsto
    rw [hY0, jfld_Aabs_zero U hU] at h1
    exact ((continuous_apply e).tendsto _).comp h1
  have E1 : ∀ᶠ t in 𝓝 0, ∀ e, ‖jfld K.b (K.fineSide Lc) N (Y t) e‖ < 2 * c' :=
    eventually_all.2 fun e => (hjY e).norm.eventually (gt_mem_nhds (hlogU e))
  have E2 : ∀ᶠ t in 𝓝 0, ∀ e, absSU (expSU (jfld K.b (K.fineSide Lc) N (Y t) e)) < c' := by
    refine eventually_all.2 fun e => ?_
    have hc : Continuous fun X : Lie N => absSU (expSU X) :=
      YMFlow.Lib.Misc.continuous_absSU.comp YMFlow.Lib.SUChart.continuous_expSU
    refine ((hc.tendsto _).comp (hjY e)).eventually (gt_mem_nhds ?_)
    rw [expSU_logSU_of_Og (hUO e)]
    exact (hUa e).trans_lt hac
  have E3 : ∀ᶠ t in 𝓝 0, ∀ e, ‖lfld K.b tg G U t e‖ < H.r := by
    filter_upwards [hl.eventually (ball_mem_nhds 0 H.r_pos)] with t ht e
    exact (norm_le_pi_norm _ e).trans_lt (mem_ball_zero_iff.1 ht)
  have hdc : ContinuousAt (fun A => ((kMat tg G U * dMat K.b U A).submatrix σ id).det) 0 := by
    refine (contDiffAt_det fun i j => ?_).continuousAt
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
    exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (contDiffAt_gaugeDKer U k j.1)
  have E5 := hl.eventually (hdc.eventually_ne (det_kD0_ne σ hr))
  filter_upwards [E1, E2, E3, hl.eventually (eventually_small_hol hN U ha hUa), E5] with t h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The centre of the setup is `T⁻¹(Â(0))`, from the data of a critical point. -/
theorem centre_eq (H : HaarChart N) (θ : ContDiffBump (0 : Lie N)) {c' r₀ r₁ ρS cH : ℝ}
    {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c' c')
      (kcSet K.b (K.fineSide Lc) N (2 * c')) r₀ r₁ ρS cH) (hθ : 2 * c' ≤ θ.rIn)
    {B : Field (Torus Lc) (Lie N)} (hB : B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r₁)
    (hU : ∀ e, inTreeT K.b e → U e = 1) (hUO : ∀ e, U e ∈ Og N) (hUr : ∀ e, ‖logSU (U e)‖ < H.r)
    (hUs : ‖(fun e => logSU (U e) : Field (Torus (K.fineSide Lc)) (Lie N))‖ ≤ K.δ₀ / 4)
    (hlogU : ∀ e, ‖logSU (U e)‖ < 2 * c')
    (hcrit : ∀ e, ¬ inTreeT K.b e → ∀ X : Lie N,
      HasDerivAt (fun s : ℝ => torusPhi K (W 0) (expMul (s • atLink e X) U) (expField B)) 0 0) :
    cc B = (Tme K.b (K.fineSide Lc) N).symm (Aabs (b := K.b) U 0) := by
  set jC := LinearMap.toContinuousLinearMap (jfld K.b (K.fineSide Lc) N)
  have hFa : DifferentiableAt ℝ
      (fun w => torusPhi K (W 0) (expField (jfld K.b (K.fineSide Lc) N w)) (expField B)) (Aabs (b := K.b) U 0) := by
    have h1 := (contDiffAt_Fphi H K (W 0) Lc (jC (Aabs (b := K.b) U 0), B)
      (by rw [show jC (Aabs (b := K.b) U 0) = fun e => logSU (U e) from jfld_Aabs_zero U hU]; exact hUs)
      ).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun w => (jC w, B)) (Aabs (b := K.b) U 0) :=
      jC.differentiableAt.prodMk (differentiableAt_const B)
    have h3 := DifferentiableAt.comp (g := YMFlow.Lib.Taylor.Fphi K (W 0) Lc) (f := fun w => (jC w, B)) _ h1 h2
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    show torusPhi K (W 0) (expField (jfld K.b (K.fineSide Lc) N w)) (expField B) = _
    rw [YMFlow.Lib.Taylor.torusPhi_eq_Fphi]
    rfl
  have hd : DifferentiableAt ℝ (fun A => torusPhi K (W 0) (expMul A U) (expField B)) 0 :=
    (contDiffAt_phi_expMul H K (W 0) U hUO hUs B).differentiableAt (by simp)
  exact cc_eq K (W 0) H θ S hB hU hUO hUr (fun e => (hlogU e).trans_le hθ) (fun e => (hlogU e).le) hFa
    (fderiv_jfld_zero hd hcrit)

/-- **The expansion at a critical point.** -/
theorem expand_lapI (H : HaarChart N) (θ : ContDiffBump (0 : Lie N)) {c' a r₀ r₁ ρS cH : ℝ}
    {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
    (S : LapSetup (phiT K (W 0) Lc θ) cc (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c' c')
      (kcSet K.b (K.fineSide Lc) N (2 * c')) r₀ r₁ ρS cH) (hθ : 2 * c' ≤ θ.rIn)
    {B : Field (Torus Lc) (Lie N)} (hB : B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r₁)
    (hU : ∀ e, inTreeT K.b e → U e = 1) (hUO : ∀ e, U e ∈ Og N) (hUr : ∀ e, ‖logSU (U e)‖ < H.r)
    (hUs : ‖(fun e => logSU (U e) : Field (Torus (K.fineSide Lc)) (Lie N))‖ ≤ K.δ₀ / 4)
    (hlogU : ∀ e, ‖logSU (U e)‖ < 2 * c') (ha : 4 * a < K.δ₀) (hUa : ∀ e, absSU (U e) ≤ a) (hac : a < c')
    (hcrit : ∀ e, ¬ inTreeT K.b e → ∀ X : Lie N,
      HasDerivAt (fun s : ℝ => torusPhi K (W 0) (expMul (s • atLink e X) U) (expField B)) 0 0)
    (hcH : 0 < cH) (hH : _root_.YMFlow.M2.HessGeT (critHessT K (W 0) (expField B) U) cH)
    [Fintype (Comp tg)] (σ : IntLab K.b (K.fineSide Lc) N ≃ Comp tg)
    (hr : (kMat tg G U * dMat K.b U 0) * invMat K.b tg G U = 1) :
    ∃ A₁ A₀ C s₁ : ℝ, 0 < s₁ ∧ ∀ s, 0 < s → s ≤ s₁ →
      |-Real.log (lapI (phiT K (W 0) Lc θ) (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c' c') B s) -
        ((s ^ 2)⁻¹ * A₁ + -(Fintype.card (FreeLinkT K.b (K.fineSide Lc) N) : ℝ) * Real.log s + A₀ +
          s ^ 2 * graphSumT K (W 0) (W 1) (W 2) H (expField B) U tg G 2 le_rfl)| ≤ C * s ^ 3 := by
  obtain ⟨⟨ρ₀, hρ₀, hLD⟩, hcoef⟩ :=
    critData K (W 0) (W 1) (W 2) (tg := tg) (G := G) H hU hUO hUs B ha hUa hcrit hcH hH σ hr
  obtain ⟨Y, g, c₁, ρ, hc₁, hρ, hY0, hYc, hY, hinj, hopen⟩ :=
    exists_chart (Lc := Lc) (b := K.b) (tg := tg) (G := G) H rfl hU hUO hUr hr σ
  obtain ⟨ρg, hρg, hgood⟩ := Metric.mem_nhds_iff.1
    (eventually_chart_good K H hUO hlogU ha hUa hac σ hr hU hY0 hYc)
  set ρ' := min ρ₀ (min ρ ρg)
  have hρ' : 0 < ρ' := lt_min hρ₀ (lt_min hρ hρg)
  have h1 : ρ' ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : ball (0 : FreeLinkT K.b (K.fineSide Lc) N → ℝ) ρ' ⊆ ball 0 ρg :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  set T := Tme K.b (K.fineSide Lc) N
  set R' : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) := T ⁻¹' (Y '' ball 0 ρ')
  have hR'o : IsOpen R' := (hopen ρ' h1).preimage continuous_Tme
  have hR'R : R' ⊆ regionR K.b (K.fineSide Lc) N c' c' := by
    rintro y ⟨t, ht, hty⟩ f
    have hext : YMFlow.Lib.SUChart.coordE (FreeT K.b (K.fineSide Lc)) N y f = jfld K.b (K.fineSide Lc) N (Y t) f.1 := by
      rw [← extL_free, ← jfld_Tme, hty]
    have hg := hgood (h2 ht)
    rw [hext]
    exact ⟨(hg.1 f.1).le, (hg.2.1 f.1).le⟩
  have hcB : cc B ∈ R' := by
    show T (cc B) ∈ Y '' ball 0 ρ'
    rw [centre_eq K W H θ S hθ hB hU hUO hUr hUs hlogU hcrit, MeasurableEquiv.apply_symm_apply]
    exact ⟨0, mem_ball_self hρ', hY0⟩
  obtain ⟨ρ'', hρ'', hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hR'o.mem_nhds hcB)
  obtain ⟨s₁, C₁, hs₁, hreg⟩ := lapSetup_region_at S hB hR'o.measurableSet hR'R hρ'' hball
  obtain ⟨C₂, s₂, hs₂, hlap⟩ := lap_log (hLD ρ' hρ' (min_le_left _ _))
  have hM : 0 < c₁ * H.J 0 ^ Fintype.card (Link (Torus (K.fineSide Lc))) :=
    mul_pos hc₁ (pow_pos (H.J_pos 0 (mem_ball_self H.r_pos)) _)
  refine ⟨torusPhi K (W 0) (expMul 0 U) (expField B),
    -Real.log (c₁ * H.J 0 ^ Fintype.card (Link (Torus (K.fineSide Lc)))) -
      Real.log (Zlap (fN K (W 0) (W 1) (W 2) H (expField B) U tg G)
        (uE K (W 0) (W 1) (W 2) H (expField B) U tg G) (wE K (W 0) (W 1) (W 2) H (expField B) U tg G)),
    |C₁| + C₂, min 1 (min s₁ s₂), lt_min one_pos (lt_min hs₁ hs₂), fun s hs hss => ?_⟩
  have hnear := near_integral K W H θ B σ (ρ := ρ') (fun t ht => hY t (ball_subset_ball h1 ht))
    (hinj.mono (ball_subset_ball h1)) (hopen ρ' h1)
    (fun t ht => by
      obtain ⟨g1, -, g3, g4, g5⟩ := hgood (h2 ht)
      exact ⟨fun e => (g1 e).le.trans hθ, g3, g4, g5⟩) hs
  obtain ⟨hl0, hl1⟩ := hlap s hs (hss.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [hcoef] at hl1
  exact expand_combine hs (hss.trans (min_le_left _ _)) hM hl0 hnear
    (hreg s ⟨hs, hss.trans ((min_le_right _ _).trans (min_le_left _ _))⟩).2 hl1

end YMFlow.M3.Proofs.VacuumGraphs
