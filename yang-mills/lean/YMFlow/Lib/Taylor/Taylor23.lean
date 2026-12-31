module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Derivative
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Step
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor20

/-!
# YMFlow.Lib.Taylor.Taylor23

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.BypartsP.TermRho`
- `YMFlow.M2.Proofs.CovOps.Lg`
- `YMFlow.M2.Proofs.CriticalField.Curve`
- `YMFlow.M2.Proofs.TreePolyN.GradA`
- `YMFlow.M2.Proofs.TreePolyN.Norm`
- `YMFlow.M2.Proofs.CovOps.Chart`
- `YMFlow.M2.Proofs.CriticalField.Exact`
- `YMFlow.M2.Proofs.QuadEven.Grad`
- `YMFlow.M2.Proofs.HeatGauss.Deriv`
- `YMFlow.M2.Proofs.TreePolyN.GradB`
- `YMFlow.M2.Proofs.CovOps.HessT`
- `YMFlow.M2.Proofs.CriticalField.Cut`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set Metric
variable {N : ℕ} {ε : ℝ}

theorem ellR_apply (K : Construction N ε) {Lf Lc : ℕ+} (f : Link (Torus Lc)) (Q : EF N Lf Lc) :
    ellR K f Q = (fun e => Q.1 (blockLink K f e.1), Q.2 f) := rfl

theorem norm_ellR_le (K : Construction N ε) {Lf Lc : ℕ+} (f : Link (Torus Lc)) :
    ‖(ellR K f : EF N Lf Lc →L[ℝ] (YMFlow.Lib.Taylor.Cc K × Lie N))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Q => ?_
  rw [one_mul, ellR_apply, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_) ?_
  · exact (norm_le_pi_norm Q.1 _).trans (norm_fst_le Q)
  · exact (norm_le_pi_norm Q.2 _).trans (norm_snd_le Q)

open Classical in
/-- The weight of the `ρ`-term of `f` in the direction `e'`. -/
def lamR (K : Construction N ε) {Lf Lc : ℕ+} (e' : Link (Torus Lf)) (f : Link (Torus Lc)) : ℝ :=
  if ∃ e ∈ YMFlow.Lib.Taylor.XB K, blockLink K f e = e' then 1 else 0

theorem norm_ellR_iota_le (K : Construction N ε) {Lf Lc : ℕ+} (e' : Link (Torus Lf))
    (f : Link (Torus Lc)) (Z : Lie N) : ‖ellR K f (iotaE Lc e' Z)‖ ≤ lamR K e' f * ‖Z‖ := by
  classical
  unfold lamR
  rw [ellR_apply, iotaE_apply, Prod.norm_def]
  split_ifs with h
  · rw [one_mul]
    refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_) (by simp)
    by_cases he : blockLink K f e.1 = e'
    · simp only [he]; simp
    · simp [he]
  · rw [zero_mul]
    push Not at h
    refine max_le (le_of_eq (norm_eq_zero.2 ?_)) (by simp)
    funext e
    simp [h e.1 e.2]

theorem proj_coarseZ (K : Construction N ε) {Lf Lc : ℕ+} (h : (Lf : ℕ) = K.b * Lc) (y : Pt (Torus Lc)) :
    proj Lf (coarseZ K.b (liftPt y)) = coarsePt h y := by
  funext i
  simp [proj, coarseZ, coarsePt, liftPt]

theorem blockLink_inj (K : Construction N ε) {Lf Lc : ℕ+} (h : (Lf : ℕ) = K.b * Lc) (e : Link ℤ)
    {f f' : Link (Torus Lc)} (hf : blockLink (Lf := Lf) K f e = blockLink K f' e) : f.1 = f'.1 := by
  have h1 := congrArg Prod.fst hf
  simp only [blockLink, projLink, YMFlow.Lib.Misc.proj_add, proj_coarseZ K h] at h1
  exact YMFlow.Lib.Critical.coarsePt_injective h (add_left_cancel h1)

theorem sum_lamR_le (K : Construction N ε) {Lf Lc : ℕ+} (h : (Lf : ℕ) = K.b * Lc) (e' : Link (Torus Lf)) :
    ∑ f : Link (Torus Lc), lamR K e' f ≤ 4 * (YMFlow.Lib.Taylor.XB K).card := by
  classical
  have h1 : ∑ f : Link (Torus Lc), lamR K e' f =
      ((Finset.univ.filter fun f : Link (Torus Lc) => ∃ e ∈ YMFlow.Lib.Taylor.XB K, blockLink K f e = e').card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [h1]
  have hsub : (Finset.univ.filter fun f : Link (Torus Lc) => ∃ e ∈ YMFlow.Lib.Taylor.XB K, blockLink K f e = e') ⊆
      (YMFlow.Lib.Taylor.XB K).biUnion fun e => Finset.univ.filter fun f : Link (Torus Lc) => blockLink K f e = e' := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨e, he, hfe⟩ := hf
    exact Finset.mem_biUnion.2 ⟨e, he, by simpa using hfe⟩
  have hcard : ∀ e ∈ YMFlow.Lib.Taylor.XB K,
      (Finset.univ.filter fun f : Link (Torus Lc) => blockLink K f e = e').card ≤ 4 := by
    intro e _
    rcases (Finset.univ.filter fun f : Link (Torus Lc) => blockLink K f e = e').eq_empty_or_nonempty
      with h0 | ⟨f₀, hf₀⟩
    · rw [h0]; simp
    · have hsub' : (Finset.univ.filter fun f : Link (Torus Lc) => blockLink K f e = e') ⊆
          (Finset.univ : Finset Dir).image fun d => (f₀.1, d) := by
        intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf hf₀
        have := blockLink_inj K h e (hf.trans hf₀.symm)
        exact Finset.mem_image.2 ⟨f.2, Finset.mem_univ _, by rw [← this]⟩
      refine (Finset.card_le_card hsub').trans (Finset.card_image_le.trans ?_)
      simp
  have := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard))
  rw [Finset.sum_const, smul_eq_mul] at this
  have h2 : ((Finset.univ.filter fun f : Link (Torus Lc) => ∃ e ∈ YMFlow.Lib.Taylor.XB K, blockLink K f e = e').card : ℝ)
      ≤ ((YMFlow.Lib.Taylor.XB K).card * 4 : ℕ) := by exact_mod_cast this
  push_cast at h2
  linarith

/-- The sum of the `ρ`-terms. -/
def rhoSum (K : Construction N ε) {Lf Lc : ℕ+} (Q : EF N Lf Lc) : ℝ :=
  ∑ f, YMFlow.rho (expField Q.2 f * (K.qLocal (expField Q.1) f)⁻¹)

theorem rhoSum_zero (K : Construction N ε) {Lf Lc : ℕ+} : rhoSum K (0 : EF N Lf Lc) = 0 := by
  have hN : N ≠ 0 := by have := K.two_le_N; omega
  unfold rhoSum
  refine Finset.sum_eq_zero fun f _ => ?_
  have h1 : expField (0 : EF N Lf Lc).2 f = 1 := by simp [expField, YMFlow.Lib.SUChart.expSU_zero']
  have h2 : K.qLocal (expField (0 : EF N Lf Lc).1) f = 1 := by
    unfold Construction.qLocal
    have : translate (coarseZ K.b (liftPt f.1)) (periodic Lf (expField (0 : EF N Lf Lc).1)) = 1 := by
      funext e; simp [translate, periodic, expField, YMFlow.Lib.SUChart.expSU_zero']
    rw [this, YMFlow.Lib.Misc.q_one]
  rw [h1, h2, inv_one, mul_one, YMFlow.Lib.Taylor.rho_one_Plaquette hN]

theorem rhoSum_nonneg (K : Construction N ε) {Lf Lc : ℕ+} (Q : EF N Lf Lc) : 0 ≤ rhoSum K Q :=
  Finset.sum_nonneg fun _ _ => (rho_mem_Icc _).1

/-- The first derivative of the `ρ`-terms vanishes at `0`. -/
theorem fderiv_rhoSum_zero (K : Construction N ε) {Lf Lc : ℕ+} :
    fderiv ℝ (fun Q : EF N Lf Lc => rhoSum K Q) 0 = 0 := by
  have hmin : IsLocalMin (fun Q : EF N Lf Lc => rhoSum K Q) 0 :=
    Filter.Eventually.of_forall fun Q => by
      simp only
      rw [rhoSum_zero]
      exact rhoSum_nonneg K Q
  exact hmin.fderiv_eq_zero

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem exists_lgc : ∃ L : YMFlow.Lib.SUChart.Mat N → Lie N, ContDiff ℝ 4 L ∧ ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M := by
  have h4 : ContDiffAt ℝ 4 (YMFlow.Lib.SUChart.lg N) 1 := YMFlow.Lib.SUChart.contDiffAt_lg.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h4.eventually (by decide))
  let φ : ContDiffBump (1 : YMFlow.Lib.SUChart.Mat N) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun M => φ M • YMFlow.Lib.SUChart.lg N M, contDiff_iff_contDiffAt.2 fun M => ?_, ?_⟩
  · by_cases hM : M ∈ Metric.ball (1 : YMFlow.Lib.SUChart.Mat N) r
    · exact (φ.contDiff.contDiffAt).smul (hball M hM)
    · have hc : M ∈ (Metric.closedBall (1 : YMFlow.Lib.SUChart.Mat N) (r / 2))ᶜ := by
        intro h
        apply hM
        exact Metric.closedBall_subset_ball (by linarith) h
      have hev : (fun M => φ M • YMFlow.Lib.SUChart.lg N M) =ᶠ[𝓝 M] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hc] with M' hM'
        have : φ M' = 0 := by
          apply Function.notMem_support.1
          rw [φ.support_eq]
          intro h
          exact hM' (Metric.ball_subset_closedBall h)
        rw [this, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [Metric.closedBall_mem_nhds (1 : YMFlow.Lib.SUChart.Mat N) (show (0 : ℝ) < r / 4 by positivity)]
      with M hM
    rw [φ.one_of_mem_closedBall hM, one_smul]

/-- A `C⁴` function on all matrices, equal to `lg` near `1`. -/
def lgc (N : ℕ) : YMFlow.Lib.SUChart.Mat N → Lie N := Classical.choose (exists_lgc (N := N))

theorem contDiff_lgc : ContDiff ℝ 4 (lgc N) := (Classical.choose_spec (exists_lgc (N := N))).1

theorem eventually_lgc : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), lgc N M = YMFlow.Lib.SUChart.lg N M :=
  (Classical.choose_spec (exists_lgc (N := N))).2

theorem eventually_expSU_lgc :
    ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), ∀ h : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      expSU (lgc N M) = ⟨M, h⟩ := by
  filter_upwards [eventually_lgc, YMFlow.Lib.SUChart.eventually_expSU_lg] with M h1 h2 h
  rw [h1, h2 h]

/-- The local Baker-Campbell-Hausdorff map `(a, b) ↦ log(exp a exp b)`, globally `C⁴`. -/
def bch (N : ℕ) (p : Lie N × Lie N) : Lie N :=
  lgc N (NormedSpace.exp p.1.mat * NormedSpace.exp p.2.mat)

theorem contDiff_bch : ContDiff ℝ 4 (bch N) :=
  contDiff_lgc.comp ((YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_fst)).mul
    (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_snd)))

theorem eventually_bch : ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), expSU (bch N p) = expSU p.1 * expSU p.2 := by
  have he : Continuous (NormedSpace.exp : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) := (YMFlow.Lib.SUChart.contDiff_exp_mat (n := 0)).continuous
  have hc : Continuous fun p : Lie N × Lie N => NormedSpace.exp p.1.mat * NormedSpace.exp p.2.mat :=
    (he.comp ((YMFlow.Lib.SUChart.iota N).continuous.comp continuous_fst)).mul
      (he.comp ((YMFlow.Lib.SUChart.iota N).continuous.comp continuous_snd))
  have ht : Tendsto (fun p : Lie N × Lie N => NormedSpace.exp p.1.mat * NormedSpace.exp p.2.mat)
      (𝓝 0) (𝓝 1) := by
    have := hc.tendsto 0
    simpa [YMFlow.Lib.SUChart.mat_zero, NormedSpace.exp_zero] using this
  filter_upwards [ht.eventually eventually_expSU_lgc] with p hp
  exact hp (expSU p.1 * expSU p.2).2

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem one_add_card_le (S : Finset (Link ℤ)) : 1 + (S.card : ℝ) ≤ 65 * (1 + (dOrigin S : ℝ)) ^ 4 := by
  have h := YMFlow.Lib.Graphs.card_le_ball_CriticalField S
  have h1 : (1 : ℝ) ≤ (1 + (dOrigin S : ℝ)) ^ 4 := one_le_pow₀ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ dOrigin S)])
  linarith

/-- **Uniform bounds of the W-terms.** -/
theorem wterm_bound (m n : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) (U₀ : Field ℤ (SU N))
      (β : Fin m → (S → Lie N) × (S → Lie N)) (v₀ : S → Lie N), ‖v₀‖ < δ → ∀ j ≤ n,
        ContDiffAt ℝ j (phiT (W.a S) S U₀ β) v₀ ∧
        ‖iteratedFDeriv ℝ j (phiT (W.a S) S U₀ β) v₀‖ ≤
          C * ((1 + (dOrigin S : ℝ)) ^ (4 * (m + n)) * (cNorm (W.a S) S (m + n)).toReal) * ∏ i, ‖β i‖ := by
  have h := fun j : ℕ => phiT_bound (N := N) m j
  choose δ C hδ hC hb using h
  set δm : ℝ := (Finset.range (n + 1)).inf' (by simp) δ with hδm
  have hδm0 : 0 < δm := (Finset.lt_inf'_iff _).2 fun j _ => hδ j
  have hδle : ∀ j ≤ n, δm ≤ δ j := fun j hj => Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  set Cm : ℝ := ∑ j ∈ Finset.range (n + 1), C j with hCm
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun j _ => hC j
  have hCle : ∀ j ≤ n, C j ≤ Cm := fun j hj =>
    Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_range.2 (by omega))
  refine ⟨δm, Cm * 65 ^ (m + n) * (m + n + 1), hδm0, by positivity, fun W S U₀ β v₀ hv₀ j hj => ?_⟩
  obtain ⟨hca, hbd⟩ := hb j S (W.a S) (W.dep S) (W.smooth S) U₀ β v₀ (hv₀.trans_le (hδle j hj))
  refine ⟨hca, hbd.trans ?_⟩
  set d : ℝ := (dOrigin S : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hP : 0 ≤ ∏ i, ‖β i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hcn := YMFlow.Lib.OneStep.cNorm_toReal_mono W S (show m + j ≤ m + n by omega)
  have hcn0 : 0 ≤ (cNorm (W.a S) S (m + j)).toReal := ENNReal.toReal_nonneg
  have hsum : ∑ i ∈ Finset.range (m + j + 1), ‖derivX (W.a S) S (expMul (extendZero S v₀) U₀) i‖ ≤
      (m + n + 1) * (cNorm (W.a S) S (m + n)).toReal := by
    calc ∑ i ∈ Finset.range (m + j + 1), ‖derivX (W.a S) S (expMul (extendZero S v₀) U₀) i‖
        ≤ ∑ _i ∈ Finset.range (m + j + 1), (cNorm (W.a S) S (m + n)).toReal :=
          Finset.sum_le_sum fun i hi => (norm_derivX_le W S _ (by have := Finset.mem_range.1 hi; omega))
      _ = (m + j + 1) * (cNorm (W.a S) S (m + n)).toReal := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (m + n + 1) * (cNorm (W.a S) S (m + n)).toReal := by
          gcongr
  have hS : (1 + (S.card : ℝ)) ^ (m + j) ≤ 65 ^ (m + n) * (1 + d) ^ (4 * (m + n)) := by
    have h1 : 1 + (S.card : ℝ) ≤ 65 * (1 + d) ^ 4 := one_add_card_le S
    have h2 : (1 : ℝ) ≤ 65 * (1 + d) ^ 4 := by nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + d) (n := 4)]
    calc (1 + (S.card : ℝ)) ^ (m + j) ≤ (65 * (1 + d) ^ 4) ^ (m + j) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ (65 * (1 + d) ^ 4) ^ (m + n) := pow_le_pow_right₀ h2 (by omega)
      _ = 65 ^ (m + n) * (1 + d) ^ (4 * (m + n)) := by rw [mul_pow, ← pow_mul]
  have hCj := hCle j hj
  calc C j * (1 + (S.card : ℝ)) ^ (m + j) *
        (∑ i ∈ Finset.range (m + j + 1), ‖derivX (W.a S) S (expMul (extendZero S v₀) U₀) i‖) * ∏ i, ‖β i‖
      ≤ Cm * (65 ^ (m + n) * (1 + d) ^ (4 * (m + n))) * ((m + n + 1) * (cNorm (W.a S) S (m + n)).toReal) *
          ∏ i, ‖β i‖ := by gcongr
    _ = _ := by ring

theorem iteratedDeriv_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {n : ℕ}
    (hφ : ContDiffAt ℝ n φ 0) (w : E) (t₀ : ℝ) {i : ℕ} (hi : i ≤ n) :
    iteratedDeriv i (fun s => φ ((s - t₀) • w)) t₀ = iteratedFDeriv ℝ i φ 0 (fun _ => w) := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight w with hL
  have e : (fun s => φ ((s - t₀) • w)) = fun s => (φ ∘ L) (s + -t₀) := by
    funext s; simp [hL, sub_eq_add_neg]
  have hφ' : ContDiffAt ℝ n φ (L 0) := by rw [map_zero]; exact hφ
  rw [e, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_add_right, add_neg_cancel,
    iteratedFDeriv_comp_right_at L hφ' (by exact_mod_cast hi), map_zero]
  simp [hL]

theorem abs_iteratedDeriv_line_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {n : ℕ}
    (hφ : ContDiffAt ℝ n φ 0) (w : E) (t₀ : ℝ) {i : ℕ} (hi : i ≤ n) :
    |iteratedDeriv i (fun s => φ ((s - t₀) • w)) t₀| ≤ ‖iteratedFDeriv ℝ i φ 0‖ * ‖w‖ ^ i := by
  rw [iteratedDeriv_line hφ w t₀ hi, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ i φ 0).le_opNorm _).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem contDiffAt_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {n : ℕ}
    (hφ : ContDiffAt ℝ n φ 0) (w : E) (t₀ : ℝ) : ContDiffAt ℝ n (fun s => φ ((s - t₀) • w)) t₀ := by
  have hl : ContDiff ℝ n (fun s : ℝ => (s - t₀) • w) := (contDiff_id.sub contDiff_const).smul contDiff_const
  have hφ' : ContDiffAt ℝ n φ ((t₀ - t₀) • w) := by rw [sub_self, zero_smul]; exact hφ
  exact hφ'.comp t₀ hl.contDiffAt

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Finset
variable {N : ℕ}

theorem toForm_apply {l : ℕ} (K : CKern (Link ℤ) N l) (es : Fin l → Link ℤ) (X : Fin l → Lie N) :
    CKern.toForm K es X = ∑ α : Fin l → LieIdx N, K (fun i => (es i, α i)) *
      ∏ i, inner ℝ (lieBasis N (α i)) (X i) := by
  simp only [CKern.toForm, _root_.sum_apply, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, innerSL_apply_apply, smul_eq_mul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Finset
open scoped ENNReal Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The tuples of slots as pairs of tuples of links and of indices. -/
def slotEquiv (m : ℕ) : (Fin m → Link ℤ) × (Fin m → LieIdx N) ≃ (Fin m → Slot N) :=
  (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Link ℤ) (fun _ => LieIdx N)).symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem lgc_one : lgc N 1 = 0 := by
  rw [eventually_lgc.self_of_nhds, YMFlow.Lib.SUChart.lg_one]

theorem bch_zero : bch N 0 = 0 := by
  simp [bch, YMFlow.Lib.SUChart.mat_zero, NormedSpace.exp_zero, lgc_one]

theorem mem_SU_of_mul {M : YMFlow.Lib.SUChart.Mat N} {V U : SU N} (h : (V : YMFlow.Lib.SUChart.Mat N) = M * (U : YMFlow.Lib.SUChart.Mat N)) :
    M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have : M = ((V * U⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N) := by
    have hU : (U : YMFlow.Lib.SUChart.Mat N) * ((U⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
    rw [Submonoid.coe_mul, h, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [this]
  exact (V * U⁻¹).2

theorem star_mul_SU {M : YMFlow.Lib.SUChart.Mat N} (hM : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) : star M * M = 1 :=
  Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.1 hM).1

theorem star_mem_SU {M : YMFlow.Lib.SUChart.Mat N} (h : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) :
    star M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at h ⊢
  exact ⟨Unitary.star_mem h.1, by rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, h.2, star_one]⟩

theorem mul_star_SU {M : YMFlow.Lib.SUChart.Mat N} (hM : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) : M * star M = 1 :=
  Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.1 hM).1

/-- **Smooth parametrisations.** -/
theorem contDiff_param {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)}
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S) (hdep : DependsOn f (S : Set (Link ℤ)))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → Field ℤ (SU N)) (M : E → S → YMFlow.Lib.SUChart.Mat N) (hM : ContDiff ℝ 4 M) (U : Field ℤ (SU N))
    (hV : ∀ x (l : S), ((V x l : SU N) : YMFlow.Lib.SUChart.Mat N) = M x l * (U l : YMFlow.Lib.SUChart.Mat N)) :
    ContDiff ℝ 4 (fun x => f (V x)) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  set U₀ := V x₀
  have hMSU : ∀ x (l : S), M x l ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := fun x l => mem_SU_of_mul (hV x l)
  set Ψ : E → S → Lie N := fun x l => lgc N (M x l * star (M x₀ l))
  have hcomp : ∀ l : S, ContDiff ℝ 4 (fun x => M x l * star (M x₀ l)) := fun l =>
    (contDiff_pi.1 hM l).mul contDiff_const
  have hΨ : ContDiff ℝ 4 Ψ := contDiff_pi.2 fun l => contDiff_lgc.comp (hcomp l)
  have hΨ0 : Ψ x₀ = 0 := funext fun l => by
    simp only [Ψ, mul_star_SU (hMSU x₀ l), lgc_one, Pi.zero_apply]
  have hch : ContDiffAt ℝ 4 (chart f S U₀) (Ψ x₀) := by
    rw [hΨ0]; exact (hf U₀).of_le (WithTop.coe_le_coe.2 le_top)
  refine (hch.comp x₀ hΨ.contDiffAt).congr_of_eventuallyEq ?_
  have hev : ∀ l : S, ∀ᶠ x in 𝓝 x₀, ∀ h : M x l * star (M x₀ l) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      expSU (lgc N (M x l * star (M x₀ l))) = ⟨_, h⟩ := by
    intro l
    have ht : Tendsto (fun x => M x l * star (M x₀ l)) (𝓝 x₀) (𝓝 1) := by
      have := (hcomp l).continuous.tendsto x₀
      rwa [mul_star_SU (hMSU x₀ l)] at this
    exact ht.eventually eventually_expSU_lgc
  filter_upwards [Filter.eventually_all.2 hev] with x hx
  show f (V x) = f (expMul (extendZero S (Ψ x)) U₀)
  apply hdep
  intro l hl
  have hmem : M x ⟨l, hl⟩ * star (M x₀ ⟨l, hl⟩) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
    Submonoid.mul_mem _ (hMSU x _) (star_mem_SU (hMSU x₀ _))
  simp only [expMul, extendZero, dif_pos (show l ∈ S from hl), Ψ]
  rw [hx ⟨l, hl⟩ hmem]
  apply Subtype.ext
  show ((V x l : SU N) : YMFlow.Lib.SUChart.Mat N) = M x ⟨l, hl⟩ * star (M x₀ ⟨l, hl⟩) * ((U₀ l : SU N) : YMFlow.Lib.SUChart.Mat N)
  rw [hV x ⟨l, hl⟩]
  have h0 := hV x₀ ⟨l, hl⟩
  simp only [U₀]
  rw [h0, Matrix.mul_assoc, ← Matrix.mul_assoc (star (M x₀ ⟨l, hl⟩)), star_mul_SU (hMSU x₀ _),
    Matrix.one_mul]

/-- The chart at every field is `C⁴` on all of `X → 𝔰𝔲(N)`. -/
theorem contDiff_chart {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)}
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S) (hdep : DependsOn f (S : Set (Link ℤ))) (U : Field ℤ (SU N)) :
    ContDiff ℝ 4 (chart f S U) := by
  refine contDiff_param hf hdep (fun a => expMul (extendZero S a) U) (fun a l => NormedSpace.exp (a l).mat)
    (contDiff_pi.2 fun l => YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_apply ℝ (Lie N) l)))
    U fun a l => ?_
  simp only [expMul, extendZero, dif_pos l.2]
  rfl

theorem norm_iteratedFDeriv_diag {S P Q : Type} [Fintype S] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {φ : P → Q} (hφ : ContDiff ℝ 4 φ) {i : ℕ} (hi : i ≤ 4)
    (w : S → P) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ l, ‖iteratedFDeriv ℝ i φ (w l)‖ ≤ C) :
    ‖iteratedFDeriv ℝ i (fun v : S → P => fun l => φ (v l)) w‖ ≤ C := by
  have hΦ : ContDiff ℝ 4 (fun v : S → P => fun l => φ (v l)) :=
    contDiff_pi.2 fun l => hφ.comp (contDiff_apply ℝ P l)
  refine ContinuousMultilinearMap.opNorm_le_bound hC0 fun h => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have e1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Q) l).iteratedFDeriv_comp_left
    hΦ.contDiffAt (x := w) (i := i) (by exact_mod_cast hi)
  have e2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => P) l).iteratedFDeriv_comp_right
    hφ w (i := i) (by exact_mod_cast hi)
  have e3 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Q) l) ∘
      (fun v : S → P => fun l => φ (v l)) = φ ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => P) l) :=
    rfl
  have e4 := congrArg (fun F => F h) e1
  simp only [e3, e2, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.proj_apply] at e4
  rw [← e4]
  refine ((iteratedFDeriv ℝ i φ (w l)).le_opNorm _).trans ?_
  exact mul_le_mul (hC l) (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    fun j _ => norm_le_pi_norm (h j) l) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC0

/-- A bound `≥ 1` for the derivatives of order at most four of `bch` at `0`. -/
def Cb (N : ℕ) : ℝ := 1 + ∑ i ∈ Finset.range 5, ‖iteratedFDeriv ℝ i (bch N) 0‖

theorem one_le_Cb : 1 ≤ Cb N :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem norm_bch_le {i : ℕ} (hi : i ≤ 4) : ‖iteratedFDeriv ℝ i (bch N) 0‖ ≤ Cb N := by
  have := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i (bch N) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (show i < 5 by omega))
  simp only [Cb]
  linarith

/-- The field `l ↦ exp(ℓ₁ x l) exp(ℓ₂ x l) U l` on `X`, `U` elsewhere. -/
def pfield {S : Finset (Link ℤ)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] (S → Lie N × Lie N)) (U : Field ℤ (SU N)) (x : E) : Field ℤ (SU N) :=
  fun l => if h : l ∈ S then expSU (ℓ x ⟨l, h⟩).1 * expSU (ℓ x ⟨l, h⟩).2 * U l else U l

theorem contDiff_pfield {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)}
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S) (hdep : DependsOn f (S : Set (Link ℤ)))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : E →L[ℝ] (S → Lie N × Lie N))
    (U : Field ℤ (SU N)) : ContDiff ℝ 4 (fun x => f (pfield ℓ U x)) := by
  refine contDiff_param hf hdep _ (fun x l => NormedSpace.exp (ℓ x l).1.mat * NormedSpace.exp (ℓ x l).2.mat)
    ?_ U fun x l => ?_
  · refine contDiff_pi.2 fun l => ?_
    have h1 : ContDiff ℝ 4 (fun x => ℓ x l) := (contDiff_apply ℝ _ l).comp ℓ.contDiff
    exact (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_fst.comp h1))).mul
      (YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_snd.comp h1)))
  · simp only [pfield, dif_pos l.2]
    rfl

/-- **The derivatives at `0` of a function of `pfield`.** -/
theorem norm_param_le {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)}
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S) (hdep : DependsOn f (S : Set (Link ℤ)))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : E →L[ℝ] (S → Lie N × Lie N))
    (U : Field ℤ (SU N)) {n : ℕ} (hn : n ≤ 4) {C D : ℝ} (hD : 0 ≤ D) (hℓ : ‖ℓ‖ ≤ D)
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i (chart f S U) 0‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun x => f (pfield ℓ U x)) 0‖ ≤ n.factorial * C * (Cb N * D) ^ n := by
  set Φ : (S → Lie N × Lie N) → (S → Lie N) := fun v l => bch N (v l)
  have hΦ : ContDiff ℝ 4 Φ := contDiff_pi.2 fun l => contDiff_bch.comp (contDiff_apply ℝ _ l)
  set Ψ : E → S → Lie N := Φ ∘ ℓ
  have hΨ : ContDiff ℝ 4 Ψ := hΦ.comp ℓ.contDiff
  have hΨ0 : Ψ 0 = 0 := funext fun l => by simp [Ψ, Φ, bch_zero]
  -- the function is the chart composed with `Ψ` near `0`
  have hev : (fun x => f (pfield ℓ U x)) =ᶠ[𝓝 0] chart f S U ∘ Ψ := by
    have hl : ∀ l : S, ∀ᶠ x in 𝓝 (0 : E), expSU (bch N (ℓ x l)) = expSU (ℓ x l).1 * expSU (ℓ x l).2 := by
      intro l
      have ht : Tendsto (fun x => ℓ x l) (𝓝 0) (𝓝 0) :=
        ((continuous_apply l).comp ℓ.continuous).tendsto' 0 0 (by simp)
      exact ht.eventually eventually_bch
    filter_upwards [Filter.eventually_all.2 hl] with x hx
    show f (pfield ℓ U x) = f (expMul (extendZero S (Ψ x)) U)
    apply hdep
    intro l hlS
    simp only [pfield, expMul, extendZero, dif_pos (show l ∈ S from hlS), Ψ, Φ, Function.comp_apply]
    rw [hx ⟨l, hlS⟩]
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  refine norm_iteratedFDeriv_comp_le (contDiff_chart hf hdep U) hΨ (by exact_mod_cast hn) 0
    (fun i hi => by rw [hΨ0]; exact hC i hi) fun i hi1 hi2 => ?_
  have e := ℓ.iteratedFDeriv_comp_right hΦ (0 : E) (i := i) (by exact_mod_cast hi2.trans hn)
  rw [show (Φ ∘ ℓ) = Ψ from rfl] at e
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_zero]
  have h1 : ‖iteratedFDeriv ℝ i Φ 0‖ ≤ Cb N :=
    norm_iteratedFDeriv_diag contDiff_bch (hi2.trans hn) 0 (zero_le_one.trans one_le_Cb)
      fun l => norm_bch_le (hi2.trans hn)
  have hCb := one_le_Cb (N := N)
  calc ‖iteratedFDeriv ℝ i Φ 0‖ * ‖ℓ‖ ^ i ≤ Cb N * D ^ i :=
        mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg ℓ) hℓ i) (by positivity) (by linarith)
    _ ≤ Cb N ^ i * D ^ i := by
        gcongr
        calc Cb N = Cb N ^ 1 := (pow_one _).symm
          _ ≤ Cb N ^ i := pow_le_pow_right₀ hCb hi1
    _ = (Cb N * D) ^ i := (mul_pow _ _ _).symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Ã = θ̃ X`. -/
def aT (b : ℕ) (X : Lie N) : Field ℤ (Lie N) := fun e => thB b e • X

theorem magTilde_eq (b : ℕ) (X : Lie N) (t : ℝ) : magTilde b X t = expMul (t • aT b X) 1 := by
  funext e
  simp only [magTilde, gaugeAct, cellTreeGaugeZ_magField]
  rw [YMFlow.Lib.Misc.magField_th1, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul]
  simp only [expMul, Pi.smul_apply, aT, smul_smul, Pi.one_apply, mul_one]
  congr 2; unfold thB; ring

theorem magTilde_shift (b : ℕ) (X : Lie N) (t t₀ : ℝ) :
    magTilde b X t = expMul ((t - t₀) • aT b X) (magTilde b X t₀) := by
  rw [magTilde_eq, magTilde_eq]
  funext e
  simp only [expMul, Pi.smul_apply, aT, smul_smul, Pi.one_apply, mul_one]
  rw [YMFlow.Lib.SUChart.expSU_mul_smul]
  congr 2; ring

theorem magTilde_zero (b : ℕ) (X : Lie N) : magTilde b X 0 = 1 := by
  rw [magTilde_eq, zero_smul]
  funext e; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']

theorem magTildeA1_eq (b : ℕ) (X : Lie N) (e : Link ℤ) : magTildeA1 b X e = aT b X e := by
  have hc : Tendsto (fun t : ℝ => t • aT b X e) (𝓝 0) (𝓝 0) := by
    have := (continuous_id.smul continuous_const).tendsto (0 : ℝ) (f := fun t : ℝ => t • aT b X e)
    simpa using this
  have hev : (fun t : ℝ => logSU (magTilde b X t e)) =ᶠ[𝓝 0] fun t => t • aT b X e := by
    filter_upwards [hc.eventually YMFlow.Lib.SUChart.eventually_logSU_expSU] with t ht
    rw [magTilde_eq]
    simp only [expMul, Pi.smul_apply, Pi.one_apply, mul_one]
    exact ht
  unfold magTildeA1
  rw [hev.deriv_eq]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (aT b X e)).deriv

theorem magField_eq_expMul (X : Lie N) (t : ℝ) (f : Link ℤ) : magField X t f = expSU (t • magA1 X f) := by
  simp only [magField, magA1]
  split_ifs <;> simp [smul_smul, YMFlow.Lib.SUChart.expSU_zero']

theorem taylorCoeff_zero_fun (n : ℕ) : taylorCoeff n (fun _ : ℝ => (0 : ℝ)) = 0 := by
  unfold taylorCoeff
  rw [iteratedDeriv_const]
  split_ifs <;> simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
open YMFlow YMFlow.M2.QuadEven
variable {N : ℕ}

/-- The gradient relation in the second argument. -/
theorem grad_relation (F : Form N 2) (hV : F.VanishesOnGrad) (e : Link ℤ) (y : Pt ℤ) (X0 X1 : Lie N) :
    ∑ i' : Dir, F ![e, (y - unit i', i')] ![X0, X1] = ∑ i' : Dir, F ![e, (y, i')] ![X0, X1] := by
  set A : Fin 2 → (Link ℤ →₀ Lie N) := fun _ => Finsupp.single e X0
  have hsingle : ∀ e' : Link ℤ, F.evalFin (Function.update A 1 (Finsupp.single e' X1)) =
      F ![e, e'] ![X0, X1] := by
    intro e'
    have hA : Function.update A 1 (Finsupp.single e' X1) =
        fun j => Finsupp.single (![e, e'] j) (![X0, X1] j) := by
      funext j
      fin_cases j <;> simp [A]
    rw [hA, Form.evalFin_single]
  have h := hV A 1 (Finsupp.single y X1)
  rw [gradFin_single, YMFlow.Lib.Gaussian.evalFin_update_sub, YMFlow.Lib.Gaussian.evalFin_update_sum, YMFlow.Lib.Gaussian.evalFin_update_sum] at h
  simp only [hsingle] at h
  linarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Finset
open YMFlow YMFlow.M2
variable {N : ℕ} {Co : Type} [Fintype Co]

/-- `F[B^d] = Σ_{c,α} F(c,α) Π_i ⟨u_{α_i}, B_{c_i}⟩`, the sum over all coarse slots. -/
def formE {d : ℕ} (F : CKern Co N d) (B : Co → Lie N) : ℝ :=
  ∑ c : Fin d → Co, ∑ α : Fin d → LieIdx N, F (fun i => (c i, α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (B (c i))

theorem formE_smul {d : ℕ} (F : CKern Co N d) (a : ℝ) (B : Co → Lie N) : formE F (a • B) = a ^ d * formE F B := by
  unfold formE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Pi.smul_apply, inner_smul_right, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Finset
variable {N : ℕ}

theorem toForm_zero {l : ℕ} : CKern.toForm (0 : CKern (Link ℤ) N l) = 0 := by
  funext es
  simp [CKern.toForm]

theorem toForm_symm {l : ℕ} (F : CKern (Link ℤ) N l)
    (hF : ∀ (s : Fin l → Slot N) (σ : Equiv.Perm (Fin l)), F (s ∘ σ) = F s) :
    (CKern.toForm F).IsSymm := by
  intro σ es X
  rw [toForm_apply, toForm_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun α => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  have h1 : (fun i => (es (σ i), α i)) = (fun j => (es j, α (σ.symm j))) ∘ σ := by
    funext i
    simp
  rw [h1, hF, ← Equiv.prod_comp σ (fun j => inner ℝ (lieBasis N (α (σ.symm j))) (X j))]
  simp

/-- The M1 polynomial with the forms of `P`. -/
def toPoly (P : ZPoly N) {d : ℕ} (hd : P.DegLE d) (hS : P.IsSymm) : Poly N d where
  coef l := CKern.toForm (P l)
  coef_eq_zero l hl := by rw [hd l hl]; exact toForm_zero
  symm l := toForm_symm (P l) fun s σ => hS l s σ

theorem wnorm_toPoly (P : ZPoly N) {d : ℕ} (hd : P.DegLE d) (hS : P.IsSymm) (ν : ℝ) :
    (toPoly P hd hS).wnorm ν ≤ ZPoly.wnorm ν P :=
  ENNReal.sum_le_tsum _

theorem eval_toPoly (P : ZPoly N) {d : ℕ} (hd : P.DegLE d) (hS : P.IsSymm)
    (hsum : ∀ l, Summable fun s : Fin l → Slot N => |P l s|) (B : Field ℤ (Lie N)) (M : ℝ)
    (hB : ∀ e, ‖B e‖ ≤ M) : (toPoly P hd hS).eval B = ZPoly.eval P B := by
  classical
  have hM : 0 ≤ M := (norm_nonneg _).trans (hB (0, 0))
  unfold Poly.eval ZPoly.eval
  rw [tsum_eq_sum (s := range (d + 1)) fun l hl => by
    rw [mem_range, not_lt] at hl
    simp [hd l (by omega)]]
  refine Finset.sum_congr rfl fun l _ => ?_
  set f := fun s : Fin l → Slot N => P l s * ∏ i, inner ℝ (lieBasis N (s i).2) (B (s i).1) with hfd
  have hf : Summable f := by
    refine Summable.of_norm_bounded ((hsum l).mul_right (M ^ l)) fun s => ?_
    rw [hfd, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    gcongr
    calc ∏ i, |inner ℝ (lieBasis N (s i).2) (B (s i).1)| ≤ ∏ _i : Fin l, M :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
            (abs_coord_le B (s i)).trans (hB _)
      _ = M ^ l := by simp
  let e : (Fin l → Link ℤ) × (Fin l → LieIdx N) ≃ (Fin l → Slot N) :=
    ⟨fun p i => (p.1 i, p.2 i), fun s => (fun i => (s i).1, fun i => (s i).2), fun _ => rfl,
      fun _ => rfl⟩
  have e1 : ∑' s, f s = ∑' p : (Fin l → Link ℤ) × (Fin l → LieIdx N), f (e p) := (e.tsum_eq f).symm
  have e2 : ∑' p : (Fin l → Link ℤ) × (Fin l → LieIdx N), f (e p) =
      ∑' es : Fin l → Link ℤ, ∑ α : Fin l → LieIdx N, f (e (es, α)) :=
    (((e.summable_iff.2 hf).hasSum).prod_fiberwise fun es => hasSum_fintype _).tsum_eq.symm
  rw [e1, e2]
  refine tsum_congr fun es => ?_
  change CKern.toForm (P l) es (fun i => B (es i)) = _
  rw [toForm_apply]
  rfl

theorem eval_polyRep {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) : PolyRep (ZPoly.eval P) d P := by
  classical
  intro Z A hZ
  unfold ZPoly.eval
  rw [tsum_eq_sum (s := range (d + 1)) fun l hl => by
    rw [mem_range, not_lt] at hl
    simp [hd l (by omega)]]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin m => Z) fun w hw => ?_]
  · rfl
  · rw [Fintype.mem_piFinset] at hw
    push Not at hw
    obtain ⟨j, hj⟩ := hw
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ j) (hZ _ hj))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The term `(p, S)` of `actionHess`. -/
def hterm_CovOps (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  dirDeriv (fun A => W.a q.2 (translate q.1 (expMul A U))) 0 ![e, e'] ![X', Y']

theorem actionHess_eq (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' Y' : Lie N) :
    actionHess W U e e' X' Y' = ∑' q, YMFlow.Lib.Taylor.hterm_CovOps W U e e' X' Y' q := rfl

/-- `X'` at the link `e`, in the coordinates of the links of `S` translated by `p`. -/
def rv_CovOps (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (X' : Lie N) : S → Lie N :=
  fun l => if ((l.1.1 + p, l.1.2) : Link ℤ) = e then X' else 0

/-- `τ ↦ τ₀ v + τ₁ w`. -/
def lin2 {S : Type} (v w : S → Lie N) : (Fin 2 → ℝ) →L[ℝ] (S → Lie N) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight v +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight w

theorem lin2_apply {S : Type} (v w : S → Lie N) (τ : Fin 2 → ℝ) : lin2 v w τ = τ 0 • v + τ 1 • w := rfl

theorem hterm_chart_CovOps (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) :
    YMFlow.Lib.Taylor.hterm_CovOps W U e e' X' Y' q = iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 (translate q.1 U)) 0
      ![YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X', YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e' Y'] := by
  obtain ⟨p, S⟩ := q
  have hc := contDiff_chart (W.smooth S) (W.dep S) (translate p U)
  have hfun : (fun τ : Fin 2 → ℝ => W.a S (translate p (expMul ((0 : Field ℤ (Lie N)) +
      ∑ i, τ i • atLink (![e, e'] i) (![X', Y'] i)) U))) =
      chart (W.a S) S (translate p U) ∘ lin2 (YMFlow.Lib.Taylor.rv_CovOps S p e X') (YMFlow.Lib.Taylor.rv_CovOps S p e' Y') := by
    funext τ
    show _ = W.a S (expMul (extendZero S (lin2 (YMFlow.Lib.Taylor.rv_CovOps S p e X') (YMFlow.Lib.Taylor.rv_CovOps S p e' Y') τ)) (translate p U))
    apply W.dep S
    intro l hl
    have hl' : l ∈ S := hl
    simp only [translate, expMul, extendZero, dif_pos hl', lin2_apply, Fin.sum_univ_two,
      Pi.add_apply, Pi.smul_apply, YMFlow.Lib.Taylor.rv_CovOps, atLink, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2
    split_ifs <;> simp
  unfold YMFlow.Lib.Taylor.hterm_CovOps dirDeriv
  simp only
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc 0 (by norm_num), map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp [lin2_apply]

theorem norm_rv_le_CovOps (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (X' : Lie N) : ‖YMFlow.Lib.Taylor.rv_CovOps S p e X'‖ ≤ ‖X'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
  simp only [YMFlow.Lib.Taylor.rv_CovOps]
  split_ifs <;> simp

theorem rv_eq_zero_CovOps (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (X' : Lie N)
    (he : ((e.1 - p, e.2) : Link ℤ) ∉ S) : YMFlow.Lib.Taylor.rv_CovOps S p e X' = 0 := by
  funext l
  simp only [YMFlow.Lib.Taylor.rv_CovOps, Pi.zero_apply]
  rw [if_neg]
  intro h
  apply he
  have : ((e.1 - p, e.2) : Link ℤ) = l.1 := by
    rw [← h]; simp
  rw [this]; exact l.2

theorem hterm_zero (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (h : ((e.1 - q.1, e.2) : Link ℤ) ∉ q.2 ∨ ((e'.1 - q.1, e'.2) : Link ℤ) ∉ q.2) :
    YMFlow.Lib.Taylor.hterm_CovOps W U e e' X' Y' q = 0 := by
  rw [YMFlow.Lib.Taylor.hterm_chart_CovOps]
  rcases h with h | h
  · rw [YMFlow.Lib.Taylor.rv_eq_zero_CovOps _ _ _ _ h]
    exact (iteratedFDeriv ℝ 2 _ 0).map_coord_zero 0 (by simp)
  · rw [YMFlow.Lib.Taylor.rv_eq_zero_CovOps _ _ _ _ h]
    exact (iteratedFDeriv ℝ 2 _ 0).map_coord_zero 1 (by simp)

/-- `|term| ≤ ‖a_S‖_{C²}‖X'‖‖Y'‖`. -/
theorem abs_hterm_le (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) :
    |YMFlow.Lib.Taylor.hterm_CovOps W U e e' X' Y' q| ≤ (cNorm (W.a q.2) q.2 2).toReal * (‖X'‖ * ‖Y'‖) := by
  rw [YMFlow.Lib.Taylor.hterm_chart_CovOps, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 (translate q.1 U)) 0).le_opNorm _).trans ?_
  have h1 : ‖iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 (translate q.1 U)) 0‖ ≤ (cNorm (W.a q.2) q.2 2).toReal :=
    norm_derivX_le W q.2 _ le_rfl
  have h2 : ∏ i : Fin 2, ‖(![YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X', YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e' Y'] : Fin 2 → (q.2 → Lie N)) i‖ ≤ ‖X'‖ * ‖Y'‖ := by
    rw [Fin.prod_univ_two]
    exact mul_le_mul (YMFlow.Lib.Taylor.norm_rv_le_CovOps _ _ _ _) (YMFlow.Lib.Taylor.norm_rv_le_CovOps _ _ _ _) (norm_nonneg _) (norm_nonneg _)
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ENNReal.toReal_nonneg

theorem hterm_symm (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) : YMFlow.Lib.Taylor.hterm_CovOps W U e e' X' Y' q = YMFlow.Lib.Taylor.hterm_CovOps W U e' e Y' X' q := by
  rw [YMFlow.Lib.Taylor.hterm_chart_CovOps, YMFlow.Lib.Taylor.hterm_chart_CovOps]
  have hc := contDiff_chart (W.smooth q.2) (W.dep q.2) (translate q.1 U)
  have hs := isSymmSndFDerivAt_iff_iteratedFDeriv.1 (hc.contDiffAt.isSymmSndFDerivAt (x := 0)
    (by simp; norm_num))
  have := congrArg (fun F => F ![YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e' Y', YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X']) hs
  simp only [ContinuousMultilinearMap.domDomCongr_apply] at this
  rw [← this]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The term is linear in the second Lie argument. -/
theorem hterm_sum_right (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' : Lie N)
    {κ : Type} (s : Finset κ) (a : κ → ℝ) (Y : κ → Lie N) (q : Pt ℤ × Finset (Link ℤ)) :
    YMFlow.Lib.Taylor.hterm_CovOps W U e e' X' (∑ k ∈ s, a k • Y k) q = ∑ k ∈ s, a k * YMFlow.Lib.Taylor.hterm_CovOps W U e e' X' (Y k) q := by
  simp only [YMFlow.Lib.Taylor.hterm_chart_CovOps]
  set M := iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 (translate q.1 U)) 0
  have hlin : ∀ w : q.2 → Lie N, M ![YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X', w] = M.curryRight ![YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X'] w := by
    intro w
    rw [ContinuousMultilinearMap.curryRight_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hrv : YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e' (∑ k ∈ s, a k • Y k) = ∑ k ∈ s, a k • YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e' (Y k) := by
    funext l
    simp only [YMFlow.Lib.Taylor.rv_CovOps, Finset.sum_apply, Pi.smul_apply]
    split_ifs <;> simp
  simp only [hlin, hrv, map_sum, map_smul, smul_eq_mul]

theorem hterm_sum_left (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (Y' : Lie N)
    {κ : Type} (s : Finset κ) (a : κ → ℝ) (X : κ → Lie N) (q : Pt ℤ × Finset (Link ℤ)) :
    YMFlow.Lib.Taylor.hterm_CovOps W U e e' (∑ k ∈ s, a k • X k) Y' q = ∑ k ∈ s, a k * YMFlow.Lib.Taylor.hterm_CovOps W U e e' (X k) Y' q := by
  rw [hterm_symm, hterm_sum_right]
  exact Finset.sum_congr rfl fun k _ => by rw [hterm_symm]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem taylorCoeffV_clm (L : E →L[ℝ] F) {γ : ℝ → E} {k : ℕ} (hγ : ContDiffAt ℝ k γ 0) :
    L (taylorCoeffV k γ) = taylorCoeffV k (fun t => L (γ t)) := by
  unfold taylorCoeffV
  rw [map_smul, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  have h := L.iteratedFDeriv_comp_left hγ (i := k) le_rfl
  have e : (fun t => L (γ t)) = L ∘ γ := rfl
  rw [e, h]
  rfl

theorem taylorCoeffV_real (g : ℝ → ℝ) (k : ℕ) : taylorCoeffV k g = taylorCoeff k g := by
  unfold taylorCoeffV taylorCoeff
  rw [smul_eq_mul, inv_mul_eq_div]

theorem taylorCoeffV_id (k : ℕ) : taylorCoeffV k (fun t : ℝ => t) = if k = 1 then 1 else 0 := by
  rw [taylorCoeffV_real]
  have h := taylorCoeff_pow_mul k 1 1
  simp only [pow_one, mul_one] at h
  exact h

theorem taylorCoeffV_prod {γ₁ : ℝ → E} {γ₂ : ℝ → F} {k : ℕ} (h₁ : ContDiffAt ℝ k γ₁ 0) (h₂ : ContDiffAt ℝ k γ₂ 0) :
    taylorCoeffV k (fun t => (γ₁ t, γ₂ t)) = (taylorCoeffV k γ₁, taylorCoeffV k γ₂) := by
  have h : ContDiffAt ℝ k (fun t => (γ₁ t, γ₂ t)) 0 := h₁.prodMk h₂
  refine Prod.ext ?_ ?_
  · have := taylorCoeffV_clm (ContinuousLinearMap.fst ℝ E F) h
    exact this
  · have := taylorCoeffV_clm (ContinuousLinearMap.snd ℝ E F) h
    exact this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The bounded Lie fields on `ℤ⁴`. -/
abbrev Linf (N : ℕ) : Type := lp (fun _ : Link ℤ => Lie N) ∞

/-- Evaluation at a link. -/
def evL (N : ℕ) (l : Link ℤ) : Linf N →L[ℝ] Lie N := lp.evalCLM ℝ (fun _ : Link ℤ => Lie N) ∞ l

theorem evL_apply (l : Link ℤ) (B : Linf N) : evL N l B = B l := rfl

/-- Restriction to the translate `S + p` of a finite set of links. -/
def piL (S : Finset (Link ℤ)) (p : Pt ℤ) : Linf N →L[ℝ] (S → Lie N) :=
  ContinuousLinearMap.pi fun l : S => evL N (l.1.1 + p, l.1.2)

theorem norm_magA1_le_CriticalField (X : Lie N) (hX : ‖X‖ = 1) (f : Link ℤ) :
    ‖magA1 X f‖ ≤ 1 * (1 + (pdist f.1 0 : ℝ)) ^ 1 := by
  simp only [magA1]
  split_ifs
  · rw [norm_smul, hX, mul_one, Real.norm_eq_abs, one_mul, pow_one]
    have := YMFlow.Lib.LatticeSym.natAbs_le_pdist_Fluctuation f.1 0
    rw [Nat.cast_natAbs] at this
    have h2 : |((f.1 0 : ℤ) : ℝ)| ≤ (pdist f.1 0 : ℝ) := by exact_mod_cast this
    linarith
  · rw [norm_zero]; positivity

end YMFlow.Lib.Taylor
