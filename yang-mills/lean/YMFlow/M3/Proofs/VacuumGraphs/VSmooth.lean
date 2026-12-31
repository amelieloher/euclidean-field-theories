module

public import YMFlow.M3.Proofs.VacuumGraphs.ChiD
public import YMFlow.Lib.Laplace.RQ17
public import YMFlow.Lib.Haar.RZ1
public import YMFlow.M3.Proofs.VacuumGraphs.KProj
public import YMFlow.Lib.Laplace.RQ8
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Laplace.RY1

/-!
# The vertex functions are smooth at `A = 0`

In the chart `A ↦ e^A U`, `e^A U = exp(Â(A))` with `Â(A)_e = log(e^{A_e}U_e)` near `0`; so `Φ(e^A U, V)` and
`W(e^A U)` are smooth at `0` (the library's `Fphi`, `contDiff_onTorus_exp`), `-log 𝔥` is smooth since `J > 0`
is smooth near `0`, and `-log|det 𝔨𝒟(A)|` since `𝒟_U(A)` is a partial derivative of the smooth `Γ` and
`det 𝔨𝒟(0) ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Og isOpen_Og expSU_logSU_of_Og lgam contDiffAt_lgam continuous_mulExp)
open YMFlow.Lib.Laplace (Comp IntLab dMat eventually_Og_mul kMat)

open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

/-- The absolute coordinates `Â(A)_e = log(e^{A_e}U_e)`. -/
def absF (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) :=
  fun e => lgam 1 (U e) (A e)

theorem contDiffAt_absF (U : Field (Torus L) (SU N)) {A : Field (Torus L) (Lie N)}
    (h : ∀ e, 1 * expSU (A e) * U e ∈ Og N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (absF U) A :=
  contDiffAt_pi.2 fun e => (contDiffAt_lgam (h e)).comp A
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e).contDiff.contDiffAt

theorem expMul_eq_absF (U : Field (Torus L) (SU N)) {A : Field (Torus L) (Lie N)}
    (h : ∀ e, 1 * expSU (A e) * U e ∈ Og N) : expMul A U = expField (absF U A) := by
  funext e
  rw [expField, absF, lgam, expSU_logSU_of_Og (h e), one_mul]
  rfl

theorem absF_zero (U : Field (Torus L) (SU N)) : absF U 0 = fun e => logSU (U e) := by
  funext e
  rw [absF, lgam, Pi.zero_apply, YMFlow.Lib.SUChart.expSU_zero', mul_one, one_mul]

/-- `W(e^A U)` is smooth at `0`. -/
theorem contDiffAt_onTorus_expMul (H : HaarChart N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (U : Field (Torus L) (SU N)) (hU : ∀ e, U e ∈ Og N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A : Field (Torus L) (Lie N) => W.onTorus (expMul A U)) 0 := by
  have h0 : ∀ e, 1 * expSU ((0 : Field (Torus L) (Lie N)) e) * U e ∈ Og N :=
    (eventually_Og_mul U hU).self_of_nhds
  have hc := (YMFlow.Lib.Laplace.contDiff_onTorus_exp H W L).contDiffAt.comp 0 (contDiffAt_absF U h0)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [eventually_Og_mul U hU] with A hA
  simp only [Function.comp_apply, expMul_eq_absF U hA]

/-- `Φ(e^A U, e^B)` is smooth at `0`. -/
theorem contDiffAt_phi_expMul (H : HaarChart N) {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε)
    (W0 : LocalAction N c Cj) {Lc : ℕ+} (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : ∀ e, U e ∈ Og N)
    (hUs : ‖(fun e => logSU (U e) : Field (Torus (K.fineSide Lc)) (Lie N))‖ ≤ K.δ₀ / 4)
    (B : Field (Torus Lc) (Lie N)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A : Field (Torus (K.fineSide Lc)) (Lie N) => torusPhi K W0 (expMul A U) (expField B)) 0 := by
  have h0 : ∀ e, 1 * expSU ((0 : Field (Torus (K.fineSide Lc)) (Lie N)) e) * U e ∈ Og N :=
    (eventually_Og_mul U hU).self_of_nhds
  have hF := YMFlow.Lib.Laplace.contDiffAt_Fphi H K W0 Lc (absF U 0, B) (by rw [absF_zero]; exact hUs)
  have hp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A : Field (Torus (K.fineSide Lc)) (Lie N) => (absF U A, B)) 0 :=
    (contDiffAt_absF U h0).prodMk contDiffAt_const
  have hc := hF.comp (f := fun A : Field (Torus (K.fineSide Lc)) (Lie N) => (absF U A, B)) 0 hp
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [eventually_Og_mul U hU] with A hA
  simp only [Function.comp_apply, expMul_eq_absF U hA, YMFlow.Lib.Taylor.torusPhi_eq_Fphi]

/-- `-log 𝔥(A) = Σ_e -log(J(A_e)/J(0))` is smooth at `0`. -/
theorem contDiffAt_logh (H : HaarChart N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A : Field (Torus L) (Lie N) => ∑ e, logUpsilonNeg H (A e)) 0 := by
  have hJ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H.J 0 :=
    H.J_smooth.contDiffAt (Metric.ball_mem_nhds 0 H.r_pos)
  have hJ0 : 0 < H.J 0 := H.J_pos 0 (Metric.mem_ball_self H.r_pos)
  have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logUpsilonNeg H) 0 := by
    unfold logUpsilonNeg
    exact ((hJ.div_const _).log (by positivity)).neg
  refine ContDiffAt.sum fun e _ => ?_
  exact ContDiffAt.comp (x := (0 : Field (Torus L) (Lie N))) (g := logUpsilonNeg H)
    (f := fun A : Field (Torus L) (Lie N) => A e) hl
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e).contDiff.contDiffAt

/-- The entries of `𝒟_U(A)` are smooth at `0`. -/
theorem contDiffAt_gaugeDKer (U : Field (Torus L) (SU N)) (i : FLabT L N) (φ : GLabT L N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A : Field (Torus L) (Lie N) => gaugeDKer U A i φ) 0 := by
  set v : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) := (Pi.single φ.1 (lieBasis N φ.2), 0)
  have hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gm2 U) (0, 0) :=
    contDiffAt_Gm U 0 0 (garg_mem_of_Bg U zero_mem_Bg_field)
  have hD : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (Gm2 U)) (0, 0) :=
    hG.fderiv_right (by simp)
  have hp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A : Field (Torus L) (Lie N) => ((0 : Pt (Torus L) → Lie N), A)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A : Field (Torus L) (Lie N) => fderiv ℝ (Gm2 U) ((0 : Pt (Torus L) → Lie N), A)) 0 :=
    hD.comp (f := fun A : Field (Torus L) (Lie N) => ((0 : Pt (Torus L) → Lie N), A)) 0 hp
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A : Field (Torus L) (Lie N) => fderiv ℝ (Gm2 U) ((0 : Pt (Torus L) → Lie N), A) v) 0 :=
    h1.clm_apply contDiffAt_const
  have h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A : Field (Torus L) (Lie N) =>
        inner ℝ (lieBasis N i.2) (fderiv ℝ (Gm2 U) ((0 : Pt (Torus L) → Lie N), A) v i.1)) 0 :=
    contDiffAt_const.inner ℝ
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) i.1).contDiff.contDiffAt.comp
        (0 : Field (Torus L) (Lie N)) h2)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [eventually_Bg (zero_mem_Bg_field (L := L) (N := N))] with A hA
  rw [gaugeDKer, ← DL_apply U A hA, DL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  simp only [v]
  convert rfl

theorem contDiffAt_det {ι : Type} [Fintype ι] [DecidableEq ι] {M : Field (Torus L) (Lie N) → Matrix ι ι ℝ}
    (h : ∀ i j, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => M A i j) 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => (M A).det) 0 := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)

/-- `-log|det 𝔨𝒟(A)|` is smooth at `0`. -/
theorem contDiffAt_negLogDet (U : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT)
    (G : GaugeKernels (Torus L) N TT) [Fintype (Comp tg)] (σ : IntLab b L N ≃ Comp tg)
    (hr : (kMat tg G U * dMat b U 0) * invMat b tg G U = 1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (negLogDetT tg G b U) 0 := by
  have hd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun A => ((kMat tg G U * dMat b U A).submatrix σ id).det) 0 := by
    refine contDiffAt_det fun i j => ?_
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
    exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (contDiffAt_gaugeDKer U k j.1)
  have hne := det_kD0_ne σ hr
  have e : negLogDetT tg G b U = fun A => -(Real.log (((kMat tg G U * dMat b U A).submatrix σ id).det ^ 2) / 2) := by
    funext A; rw [negLogDetT, gram_eq_sq σ]
  rw [e]
  exact (((hd.pow 2).log (by positivity)).div_const 2).neg

end YMFlow.M3.Proofs.VacuumGraphs
