module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Real.Pi.Bounds
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor01

/-!
# YMFlow.Lib.SUChart.SUChart09

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.LocalFn.Good`
- `YMFlow.M1.Proofs.F2_5.Ambient`
- `YMFlow.M1.Proofs.F2_5.Chart`
- `YMFlow.M1.Proofs.F2_5.Jac`
- `YMFlow.M1.Proofs.F2_5.Smooth`
- `YMFlow.M1.Proofs.F2_5.Sets`
- `YMFlow.M1.Proofs.Byparts.Chart`
- `YMFlow.M2.Proofs.LaplaceAsymp.CV.Link`
- `YMFlow.M2.Proofs.LaplaceAsymp.CV.Chart`
- `YMFlow.M1.Proofs.F2_5.Meas`
- `YMFlow.M1.Proofs.F2_5.Avg`
- `YMFlow.M1.Proofs.F2_5.Const`
- `YMFlow.M1.Proofs.F2_5.Final`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open YMFlow MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem goodSym_transInv (hL : _root_.YMFlow.Legendre.Stmt)
    (hK : _root_.YMFlow.Km.Stmt N ε K) (hLap : _root_.YMFlow.Facts.LaplacianStmt) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ m : ℕ, GoodSym Cq (Kseq K.params m).transInv := by
  obtain ⟨hcl, c, C, hc, hC, hall⟩ := hK
  refine ⟨C, hC, fun m => ?_⟩
  obtain ⟨η, ν, hη, -, hν, hm⟩ := hcl m
  have hcon := hL η hη (Kseq K.params m) (YMFlow.Lib.Misc.legHyp hη hν hm)
  obtain ⟨-, -, -, hSym⟩ := hall m
  refine ⟨fun k hk hk0 => (hcon.1 k hk hk0).2.2.2.2.1, fun i i' => hcon.2.2.1 i i', ?_⟩
  intro k hk hk0 v
  have hpos : 0 < hsq k := (hLap.2.2.2 k hk hk0).1
  obtain ⟨hT, -, hG, -⟩ := hSym k hpos.ne'
  rw [hT]
  have hG' : Ghat K.b K.r m (realK k) ≤ ((C * (hsq k)⁻¹ : ℝ) : ℂ) • (1 : Matrix Dir Dir ℂ) := by
    convert hG using 1
    simp only [smul_smul]
    push_cast
    rfl
  have := re_sandwich_le (YMFlow.Lib.Misc.piOf_herm (hvec k)) (YMFlow.Lib.Misc.piOf_idem (hvec k)) (by positivity) hG' v
  exact this

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The ambient local inverse of the matrix exponential: an open partial homeomorphism `φ` equal
to `exp`, whose inverse is `C^∞` at every point of `exp (ball 0 ρ)`, with small trace on `ball 0 ρ`. -/
theorem exists_ambient (N : ℕ) :
    ∃ (φ : OpenPartialHomeomorph (Mat N) (Mat N)) (ρ : ℝ), 0 < ρ ∧
      (∀ x ∈ Metric.ball (0 : Mat N) ρ, ‖Matrix.trace x‖ < 1) ∧ Metric.ball (0 : Mat N) ρ ⊆ φ.source ∧ (∀ x, φ x = NormedSpace.exp x) ∧
      ∀ x ∈ Metric.ball (0 : Mat N) ρ,
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ.symm (φ x) := by
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (NormedSpace.exp : Mat N → Mat N) 0 :=
    YMFlow.Lib.Taylor.contDiff_expM.contDiffAt
  have hf' : HasFDerivAt (NormedSpace.exp : Mat N → Mat N)
      ((ContinuousLinearEquiv.refl ℝ (Mat N) : Mat N ≃L[ℝ] Mat N) : Mat N →L[ℝ] Mat N) 0 :=
    hasFDerivAt_exp_zero
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hcd.toOpenPartialHomeomorph NormedSpace.exp hf' hn
  have hsrc : (0 : Mat N) ∈ φ.source := hcd.mem_toOpenPartialHomeomorph_source hf' hn
  obtain ⟨ρ1, hρ1, hb1⟩ := Metric.isOpen_iff.mp φ.open_source 0 hsrc
  have hU : IsOpen {x : Mat N | IsUnit (fderiv ℝ (NormedSpace.exp : Mat N → Mat N) x)} :=
    Units.isOpen.preimage (YMFlow.Lib.Taylor.contDiff_expM.continuous_fderiv (by simp))
  have h0 : (0 : Mat N) ∈ {x : Mat N | IsUnit (fderiv ℝ (NormedSpace.exp : Mat N → Mat N) x)} := by
    show IsUnit _
    rw [hf'.fderiv]
    exact (ContinuousLinearEquiv.refl ℝ (Mat N)).toUnit.isUnit
  obtain ⟨ρ2, hρ2, hb2⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hT : IsOpen {x : Mat N | ‖Matrix.trace x‖ < 1} :=
    isOpen_lt (continuous_norm.comp (Continuous.matrix_trace continuous_id)) continuous_const
  obtain ⟨ρ3, hρ3, hb3⟩ := Metric.isOpen_iff.mp hT 0 (by simp)
  refine ⟨φ, min ρ1 (min ρ2 ρ3), lt_min hρ1 (lt_min hρ2 hρ3), ?_, ?_, fun x => rfl, ?_⟩
  · intro x hx
    exact hb3 (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)
  · intro x hx
    exact hb1 (Metric.ball_subset_ball (min_le_left _ _) hx)
  · intro x hx
    have hx2 : x ∈ Metric.ball (0 : Mat N) ρ2 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
    have hx1 : x ∈ φ.source := hb1 (Metric.ball_subset_ball (min_le_left _ _) hx)
    obtain ⟨u, hu⟩ := hb2 hx2
    have hd : HasFDerivAt (NormedSpace.exp : Mat N → Mat N)
        ((ContinuousLinearEquiv.unitsEquiv ℝ (Mat N) u : Mat N ≃L[ℝ] Mat N) : Mat N →L[ℝ] Mat N) x := by
      have h1 := (YMFlow.Lib.Taylor.contDiff_expM.differentiable (by simp) x).hasFDerivAt
      have e : ((ContinuousLinearEquiv.unitsEquiv ℝ (Mat N) u : Mat N ≃L[ℝ] Mat N) :
          Mat N →L[ℝ] Mat N) = (u : Mat N →L[ℝ] Mat N) := ContinuousLinearMap.ext fun _ => rfl
      rw [e, hu]
      exact h1
    have hsx : φ.symm (φ x) = x := φ.left_inv hx1
    have := φ.contDiffAt_symm (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (φ.map_source hx1)
      (f₀' := ContinuousLinearEquiv.unitsEquiv ℝ (Mat N) u) (by rw [hsx]; exact hd)
      (by rw [hsx]; exact YMFlow.Lib.Taylor.contDiff_expM.contDiffAt)
    exact this

theorem pre_exists (N : ℕ) : Nonempty (Pre N) := by
  obtain ⟨φ, ρ, hρ, htr, hb, hφ, hsm⟩ := exists_ambient N
  obtain ⟨π, hπ⟩ := exists_proj N
  obtain ⟨K, hK, hKb⟩ : ∃ K : ℝ, 0 < K ∧ ∀ X : Lie N, ‖iota N X‖ ≤ K * ‖X‖ :=
    (iota N).bound
  set T0 : Set (Mat N) := φ '' Metric.ball 0 ρ with hT0
  have hT0o : IsOpen T0 := φ.isOpen_image_of_subset_source Metric.isOpen_ball hb
  set inv0 : Mat N → Lie N := fun M => π (φ.symm M) with hinv0
  have hsm0 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) inv0 T0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h1 := hsm x hx
    exact (π.contDiff.contDiffAt.comp _ h1).contDiffWithinAt
  have hcont : ContinuousOn inv0 T0 := hsm0.continuousOn
  have hr : 0 < ρ / K := div_pos hρ hK
  have hmemball : ∀ X : Lie N, ‖X‖ < ρ / K → iota N X ∈ Metric.ball (0 : Mat N) ρ := by
    intro X hX
    rw [mem_ball_zero_iff]
    calc ‖iota N X‖ ≤ K * ‖X‖ := hKb X
      _ < K * (ρ / K) := by gcongr
      _ = ρ := by field_simp
  have hexp : ∀ X : Lie N, ((expSU X : SU N) : Mat N) = φ (iota N X) := fun X => (hφ _).symm
  refine ⟨⟨ρ / K, hr, T0 ∩ inv0 ⁻¹' Metric.ball 0 (ρ / K), hcont.isOpen_inter_preimage hT0o
    Metric.isOpen_ball, inv0, hsm0.mono Set.inter_subset_left, ?_, ?_, ?_⟩⟩
  · intro X hX
    have hm := hmemball X hX
    have hsX : φ.symm (φ (iota N X)) = iota N X := φ.left_inv (hb hm)
    refine ⟨?_, ?_⟩
    · rw [hexp]; exact ⟨_, hm, rfl⟩
    · show inv0 (expSU X : Mat N) ∈ Metric.ball (0 : Lie N) (ρ / K)
      rw [hexp]
      simp only [hinv0, hsX, hπ]
      rwa [mem_ball_zero_iff]
  · intro X hX
    have hm := hmemball X hX
    have hsX : φ.symm (φ (iota N X)) = iota N X := φ.left_inv (hb hm)
    show π (φ.symm _) = X
    rw [hexp, hsX, hπ]
  · intro U hU
    obtain ⟨⟨Z, hZ, hZU⟩, hinv⟩ := hU
    have hZU' : NormedSpace.exp Z = (U : Mat N) := by rw [← hφ]; exact hZU
    have hmem : NormedSpace.exp Z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
      rw [hZU']; exact U.2
    have hs := star_eq_neg_of_exp hφ hb hZ hmem
    have htz := trace_eq_zero_of_exp hs (htr Z hZ) hmem
    let X : Lie N := ⟨Z, hs, htz⟩
    have hX : iota N X = Z := rfl
    have hsX : φ.symm (φ Z) = Z := φ.left_inv (hb hZ)
    have hinvU : inv0 U = X := by
      show π (φ.symm U) = X
      rw [← hZU, hsX, ← hX, hπ]
    refine ⟨X, ?_, Subtype.ext ?_⟩
    · rw [← hinvU]; simpa using hinv
    · show NormedSpace.exp Z = _
      exact hZU'

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} (P : Pre N)

/-- `g` times the exponential, as a smooth map into matrices. -/
theorem contDiff_mul_exp (g : SU N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lie N => ((g * expSU Y : SU N) : Mat N)) := by
  have : (fun Y : Lie N => ((g * expSU Y : SU N) : Mat N)) =
      fun Y => (g : Mat N) * NormedSpace.exp (iota N Y) := rfl
  rw [this]
  exact contDiff_const.mul (YMFlow.Lib.Taylor.contDiff_expM.comp (iota N).contDiff)

theorem rmap_contDiffAt {g : SU N} {Y : Lie N} (h : InT P (g⁻¹ * expSU Y)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Rmap P g) Y :=
  (P.inv_smooth.contDiffAt (P.T_open.mem_nhds h)).comp Y (contDiff_mul_exp g⁻¹).contDiffAt

theorem eventually_inT {g : SU N} {Y : Lie N} (h : InT P (g⁻¹ * expSU Y)) :
    ∀ᶠ Y' in 𝓝 Y, InT P (g⁻¹ * expSU Y') :=
  ((contDiff_mul_exp g⁻¹).continuous.continuousAt.eventually_mem (P.T_open.mem_nhds h))

theorem rmap_left_inv {g : SU N} {Y : Lie N} (hY : ‖Y‖ < P.r) (h : InT P (g⁻¹ * expSU Y)) :
    ∀ᶠ Y' in 𝓝 Y, Rmap P g⁻¹ (Rmap P g Y') = Y' := by
  have hb : Metric.ball (0 : Lie N) P.r ∈ 𝓝 Y :=
    Metric.isOpen_ball.mem_nhds (by simpa using hY)
  filter_upwards [eventually_inT P h, hb] with Y' h1 h2
  have h2' : ‖Y'‖ < P.r := by simpa using h2
  have hexp := (rmap_spec P h1).2
  unfold Rmap at hexp ⊢
  rw [hexp, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  exact P.inv_exp Y' h2'

theorem det_rmap_ne {g : SU N} {Y : Lie N} (hY : ‖Y‖ < P.r) (h : InT P (g⁻¹ * expSU Y)) :
    (fderiv ℝ (Rmap P g) Y).det ≠ 0 := by
  have hd1 : DifferentiableAt ℝ (Rmap P g) Y :=
    (rmap_contDiffAt P h).differentiableAt (by simp)
  have hX := (rmap_spec P h).2
  have hT2 : InT P ((g⁻¹)⁻¹ * expSU (Rmap P g Y)) := by
    rw [hX, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    exact P.mem_T Y hY
  have hd2 : DifferentiableAt ℝ (Rmap P g⁻¹) (Rmap P g Y) :=
    (rmap_contDiffAt P hT2).differentiableAt (by simp)
  have hc : fderiv ℝ (Rmap P g⁻¹ ∘ Rmap P g) Y =
      (fderiv ℝ (Rmap P g⁻¹) (Rmap P g Y)).comp (fderiv ℝ (Rmap P g) Y) := fderiv_comp Y hd2 hd1
  have hid : fderiv ℝ (Rmap P g⁻¹ ∘ Rmap P g) Y = ContinuousLinearMap.id ℝ (Lie N) := by
    have : (Rmap P g⁻¹ ∘ Rmap P g) =ᶠ[𝓝 Y] id := (rmap_left_inv P hY h)
    rw [this.fderiv_eq]
    exact fderiv_id
  have h1 : (fderiv ℝ (Rmap P g⁻¹) (Rmap P g Y)).det * (fderiv ℝ (Rmap P g) Y).det = 1 := by
    rw [← det_comp_eq, ← hc, hid]
    show LinearMap.det (LinearMap.id) = 1
    exact LinearMap.det_id
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

theorem fderiv_rmap_factor {g : SU N} {Y : Lie N} (h : InT P (g⁻¹ * expSU Y)) :
    fderiv ℝ (Rmap P g) Y =
      (fderiv ℝ (Rmap P ((expSU Y)⁻¹ * g)) 0).comp (fderiv ℝ (Rmap P (expSU Y)) Y) := by
  have hA : InT P ((expSU Y)⁻¹ * expSU Y) := by rw [inv_mul_cancel]; exact inT_one P
  have hdA : HasFDerivAt (Rmap P (expSU Y)) (fderiv ℝ (Rmap P (expSU Y)) Y) Y :=
    ((rmap_contDiffAt P hA).differentiableAt (by simp)).hasFDerivAt
  have hval : Rmap P (expSU Y) Y = 0 := by
    unfold Rmap
    rw [inv_mul_cancel]
    exact inv_one P
  have hinv : ((expSU Y)⁻¹ * g)⁻¹ = g⁻¹ * expSU Y := by rw [mul_inv_rev, inv_inv]
  have hB : InT P (((expSU Y)⁻¹ * g)⁻¹ * expSU 0) := by
    rw [YMFlow.Lib.SUChart.expSU_zero', mul_one, hinv]; exact h
  have hdB : HasFDerivAt (Rmap P ((expSU Y)⁻¹ * g)) (fderiv ℝ (Rmap P ((expSU Y)⁻¹ * g)) 0) 0 :=
    ((rmap_contDiffAt P hB).differentiableAt (by simp)).hasFDerivAt
  have hdB' : HasFDerivAt (Rmap P ((expSU Y)⁻¹ * g))
      (fderiv ℝ (Rmap P ((expSU Y)⁻¹ * g)) 0) (Rmap P (expSU Y) Y) := by
    rw [hval]; exact hdB
  have hcomp := hdB'.comp Y hdA
  have heq : Rmap P g =ᶠ[𝓝 Y] (Rmap P ((expSU Y)⁻¹ * g) ∘ Rmap P (expSU Y)) := by
    filter_upwards [eventually_inT P hA] with Y' hY'
    have hexp := (rmap_spec P hY').2
    simp only [Function.comp]
    unfold Rmap at hexp ⊢
    rw [hexp, hinv]
    congr 2
    simp only [mul_assoc, mul_inv_cancel_left]
  exact (hcomp.congr_of_eventuallyEq heq).fderiv

theorem abs_det_factor {g : SU N} {Y : Lie N} (h : InT P (g⁻¹ * expSU Y)) :
    |(fderiv ℝ (Rmap P g) Y).det| =
      |(fderiv ℝ (Rmap P ((expSU Y)⁻¹ * g)) 0).det| * |(fderiv ℝ (Rmap P (expSU Y)) Y).det| := by
  rw [fderiv_rmap_factor P h, det_comp_eq, abs_mul]

theorem contDiff_G : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : Lie N × Lie N => NormedSpace.exp (-(iota N p.1)) * NormedSpace.exp (iota N p.2)) := by
  refine ContDiff.mul ?_ ?_
  · exact YMFlow.Lib.Taylor.contDiff_expM.comp (((iota N).contDiff.comp contDiff_fst).neg)
  · exact YMFlow.Lib.Taylor.contDiff_expM.comp ((iota N).contDiff.comp contDiff_snd)

theorem contDiff_aMap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (aMap P) := by
  set W : Set (Lie N × Lie N) := (fun p : Lie N × Lie N =>
    NormedSpace.exp (-(iota N p.1)) * NormedSpace.exp (iota N p.2)) ⁻¹' P.T with hW
  have hWo : IsOpen W := P.T_open.preimage (contDiff_G).continuous
  have hFsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Fj P) W :=
    P.inv_smooth.comp (contDiff_G).contDiffOn (fun p hp => hp)
  have hF' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => fderiv ℝ (Fj P) p) W :=
    hFsm.fderiv_of_isOpen hWo (by simp)
  have hdiag : ∀ Y : Lie N, (Y, Y) ∈ W := by
    intro Y
    show NormedSpace.exp (-(iota N Y)) * NormedSpace.exp (iota N Y) ∈ P.T
    rw [exp_neg_mul_exp]
    exact inT_one P
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lie N => fderiv ℝ (Fj P) (Y, Y)) := by
    have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lie N => (Y, Y)) Set.univ :=
      (contDiff_id.prodMk contDiff_id).contDiffOn
    exact contDiffOn_univ.mp (hF'.comp h2 (fun Y _ => hdiag Y))
  have hEq : aMap P = fun Y => (fderiv ℝ (Fj P) (Y, Y)).comp (ContinuousLinearMap.inr ℝ (Lie N) (Lie N)) := by
    funext Y
    unfold aMap
    rw [rmap_expSU]
    have hd : DifferentiableAt ℝ (Fj P) (Y, Y) :=
      (hFsm.contDiffAt (hWo.mem_nhds (hdiag Y))).differentiableAt (by simp)
    exact ((hd.hasFDerivAt).comp Y (hasFDerivAt_prodMk_right Y Y)).fderiv
  rw [hEq]
  exact hc.clm_comp contDiff_const

theorem contDiff_det_aMap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => (aMap P Y).det) :=
  contDiff_det.comp (contDiff_aMap P)

theorem det_aMap_ne {Y : Lie N} (hY : ‖Y‖ < P.r) : (aMap P Y).det ≠ 0 := by
  apply det_rmap_ne P hY
  rw [inv_mul_cancel]
  exact inT_one P

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} (P : Pre N)

theorem continuous_expSU : Continuous (expSU : Lie N → SU N) := by
  refine Continuous.subtype_mk ?_ _
  exact (YMFlow.Lib.Taylor.contDiff_expM.comp (iota N).contDiff).continuous

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Metric
open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- The integrand on `su(N)` of a bounded measurable function is integrable. -/
theorem integrable_chart (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) {Ψ : SU N → ℝ}
    (hΨm : Measurable Ψ) {M : ℝ} (hΨb : ∀ V, |Ψ V| ≤ M) {Θ : Lie N → ℝ}
    (hΘ : ∀ X ∈ ball (0 : Lie N) H.r, Θ X = Ψ (expSU X) * H.J X)
    (hΘ0 : ∀ X : Lie N, ρ < ‖X‖ → Θ X = 0) : Integrable Θ := by
  rw [chart_eq_indicator H hρ hΘ hΘ0]
  have hsub : closedBall (0 : Lie N) ρ ⊆ ball 0 H.r := closedBall_subset_ball hρ
  have hJc : ContinuousOn H.J (closedBall (0 : Lie N) ρ) :=
    (H.J_smooth.continuousOn).mono hsub
  have hcpt : IsCompact (closedBall (0 : Lie N) ρ) := isCompact_closedBall 0 ρ
  obtain ⟨CJ, hCJ⟩ := hcpt.exists_bound_of_continuousOn hJc
  refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
  haveI : IsFiniteMeasure (volume.restrict (closedBall (0 : Lie N) ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcpt.measure_lt_top⟩
  refine Integrable.of_bound (C := M * CJ) ?_ ?_
  · exact ((hΨm.comp continuous_expSU.measurable).aestronglyMeasurable.restrict).mul
      (hJc.aestronglyMeasurable measurableSet_closedBall)
  · refine (ae_restrict_iff' measurableSet_closedBall).2 (Filter.Eventually.of_forall fun X hX => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hΨb _) (hCJ X hX) (norm_nonneg _) ((abs_nonneg _).trans (hΨb (expSU X)))

/-- Change of variables for lower integrals of bounded measurable nonnegative functions. -/
theorem lintegral_chart (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) {Ψ : SU N → ℝ}
    (hΨm : Measurable Ψ) {M : ℝ} (hΨb : ∀ V, |Ψ V| ≤ M) (hΨp : ∀ V, 0 ≤ Ψ V)
    (hΨ0 : ∀ V, V ∉ expSU '' ball (0 : Lie N) H.r → Ψ V = 0)
    {Θ : Lie N → ℝ} (hΘ : ∀ X ∈ ball (0 : Lie N) H.r, Θ X = Ψ (expSU X) * H.J X)
    (hΘ0 : ∀ X : Lie N, ρ < ‖X‖ → Θ X = 0) :
    ∫⁻ V, ENNReal.ofReal (Ψ V) ∂haarSU N = ∫⁻ X, ENNReal.ofReal (Θ X) := by
  haveI := isProbabilityMeasure_haarSU N
  have hΨi : Integrable Ψ (haarSU N) :=
    Integrable.of_bound hΨm.aestronglyMeasurable M (Filter.Eventually.of_forall fun V => by
      rw [Real.norm_eq_abs]; exact hΨb V)
  have hΘi := integrable_chart H hρ hΨm hΨb hΘ hΘ0
  have hΘp : ∀ X, 0 ≤ Θ X := by
    intro X
    rw [chart_eq_indicator H hρ hΘ hΘ0]
    refine Set.indicator_nonneg (fun X hX => mul_nonneg (hΨp _) (H.J_pos X ?_).le) X
    exact closedBall_subset_ball hρ hX
  rw [← ofReal_integral_eq_lintegral_ofReal hΨi (Filter.Eventually.of_forall hΨp),
    ← ofReal_integral_eq_lintegral_ofReal hΘi (Filter.Eventually.of_forall hΘp),
    integral_chart H hρ hΨi hΨ0 hΘ hΘ0]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem haar_restrict_exp (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) :
    (haarSU N).restrict (expSU '' closedBall 0 ρ) = (jMeas H ρ).map expSU := by
  set Bc : Set (Lie N) := closedBall 0 ρ with hBc
  have hBr : Bc ⊆ ball 0 H.r := closedBall_subset_ball hρ
  have hTm : MeasurableSet (expSU '' Bc) :=
    ((isCompact_closedBall 0 ρ).image continuous_expSU).isClosed.measurableSet
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply continuous_expSU.measurable hA, jMeas,
    withDensity_apply _ (continuous_expSU.measurable hA), Measure.restrict_restrict
      (continuous_expSU.measurable hA)]
  set S : Set (Lie N) := expSU ⁻¹' A ∩ Bc with hS
  have hSm : MeasurableSet S := (continuous_expSU.measurable hA).inter measurableSet_closedBall
  have hSB : S ⊆ Bc := inter_subset_right
  let f : SU N → ℝ := (A ∩ expSU '' Bc).indicator 1
  have hfi : Integrable f (haarSU N) := (integrable_const (1 : ℝ)).indicator (hA.inter hTm)
  have hf0 : ∀ V, V ∉ expSU '' ball (0 : Lie N) H.r → f V = 0 := by
    intro V hV
    refine Set.indicator_of_notMem (fun hmem => hV ?_) _
    exact image_mono hBr hmem.2
  have hcv := H.changeVariables f hfi hf0
  have hL : ∫ V, f V ∂(haarSU N) = (haarSU N).real (A ∩ expSU '' Bc) :=
    integral_indicator_one (hA.inter hTm)
  have hR : ∀ X ∈ ball (0 : Lie N) H.r, f (expSU X) * H.J X = S.indicator H.J X := by
    intro X hX
    by_cases hXS : X ∈ S
    · have : expSU X ∈ A ∩ expSU '' Bc := ⟨hXS.1, X, hXS.2, rfl⟩
      simp [f, this, hXS]
    · have : expSU X ∉ A ∩ expSU '' Bc := by
        rintro ⟨h1, Y, hY, hYX⟩
        exact hXS ⟨h1, expSU_injOn_ball H (hBr hY) hX hYX ▸ hY⟩
      simp [f, this, hXS]
  rw [hL, setIntegral_congr_fun measurableSet_ball hR, setIntegral_indicator hSm,
    Set.inter_eq_right.mpr (hSB.trans hBr)] at hcv
  have hint : IntegrableOn H.J S volume :=
    ((continuousOn_J H hρ).integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set hSB
  have hnn : 0 ≤ᵐ[volume.restrict S] H.J := by
    filter_upwards [ae_restrict_mem hSm] with X hX
    exact (H.J_pos X (hBr (hSB hX))).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← hcv, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem J_eq_of_chart (H H' : HaarChart N) {X : Lie N} (hX : ‖X‖ < min H.r H'.r) :
    H.J X = H'.J X := by
  obtain ⟨ρ, hXρ, hρm⟩ := exists_between hX
  have hρr : ρ < H.r := lt_of_lt_of_le hρm (min_le_left _ _)
  have hρr' : ρ < H'.r := lt_of_lt_of_le hρm (min_le_right _ _)
  set Bc : Set (Lie N) := closedBall 0 ρ with hBc
  have hBr : Bc ⊆ ball 0 H.r := closedBall_subset_ball hρr
  have hmap : (jMeas H ρ).map expSU = (jMeas H' ρ).map expSU := by
    rw [← haar_restrict_exp H hρr, ← haar_restrict_exp H' hρr']
  -- the two measures on the Lie algebra agree
  have hsupp : ∀ (G : HaarChart N) (S : Set (Lie N)), MeasurableSet S →
      jMeas G ρ S = jMeas G ρ (S ∩ Bc) := by
    intro G S hS
    rw [jMeas, withDensity_apply _ hS, withDensity_apply _ (hS.inter measurableSet_closedBall),
      Measure.restrict_restrict hS, Measure.restrict_restrict (hS.inter measurableSet_closedBall),
      inter_assoc, inter_self]
  have hEq : jMeas H ρ = jMeas H' ρ := by
    ext S hS
    have hSm : MeasurableSet (S ∩ Bc) := hS.inter measurableSet_closedBall
    have hIm : MeasurableSet (expSU '' (S ∩ Bc)) :=
      hSm.image_of_continuousOn_injOn continuous_expSU.continuousOn
        ((expSU_injOn_ball H).mono (inter_subset_right.trans hBr))
    have hpre : expSU ⁻¹' (expSU '' (S ∩ Bc)) ∩ Bc = S ∩ Bc := by
      ext Y
      constructor
      · rintro ⟨⟨Z, hZ, hZY⟩, hY⟩
        exact (expSU_injOn_ball H (hBr hZ.2) (hBr hY) hZY) ▸ hZ
      · intro hY
        exact ⟨⟨Y, hY, rfl⟩, hY.2⟩
    have key : ∀ G : HaarChart N, jMeas G ρ (S ∩ Bc) = ((jMeas G ρ).map expSU) (expSU '' (S ∩ Bc)) := by
      intro G
      rw [Measure.map_apply continuous_expSU.measurable hIm,
        hsupp G _ (continuous_expSU.measurable hIm), hpre]
    rw [hsupp H S hS, hsupp H' S hS, key H, key H', hmap]
  have hae := (withDensity_eq_iff_of_sigmaFinite
    ((ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuousOn_J H hρr).aemeasurable measurableSet_closedBall)))
    ((ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuousOn_J H' hρr').aemeasurable measurableSet_closedBall)))).1 hEq
  have hae' : H.J =ᵐ[volume.restrict (ball (0 : Lie N) ρ)] H'.J := by
    have h1 := ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hae
    filter_upwards [h1, ae_restrict_mem measurableSet_ball] with Y hY hYm
    have h2 := H.J_pos Y (ball_subset_ball hρr.le hYm)
    have h3 := H'.J_pos Y (ball_subset_ball hρr'.le hYm)
    exact (ENNReal.ofReal_eq_ofReal_iff h2.le h3.le).1 hY
  refine Measure.eqOn_open_of_ae_eq hae' isOpen_ball ((continuousOn_J H hρr).mono ball_subset_closedBall)
    ((continuousOn_J H' hρr').mono ball_subset_closedBall) ?_
  simpa using hXρ

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Metric Set
variable {N : ℕ}

theorem integral_pi_haar (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) (ι : Type) [Fintype ι]
    (g : (ι → SU N) → ℝ) (hg : AEStronglyMeasurable g (Measure.pi fun _ : ι => haarSU N))
    (hsupp : ∀ x, x ∉ univ.pi (fun _ : ι => expSU '' closedBall (0 : Lie N) ρ) → g x = 0) :
    ∫ x, g x ∂(Measure.pi fun _ : ι => haarSU N) =
      ∫ y : EuclideanSpace ℝ (ι × LieIdx N),
        (∏ i, (closedBall (0 : Lie N) ρ).indicator H.J (coordE ι N y i)) *
          g (fun i => expSU (coordE ι N y i)) := by
  set T : Set (ι → SU N) := univ.pi fun _ : ι => expSU '' closedBall (0 : Lie N) ρ with hT
  set Jc : Lie N → ℝ := (closedBall (0 : Lie N) ρ).indicator H.J with hJc
  haveI : SigmaFinite ((jMeas H ρ).map expSU) := by
    rw [← haar_restrict_exp H hρ]; infer_instance
  haveI : SigmaFinite (jMeas H ρ) := by
    rw [jMeas_eq]; infer_instance
  have hmeas : (Measure.pi fun _ : ι => haarSU N).restrict T =
      (Measure.pi fun _ : ι => jMeas H ρ).map (fun X i => expSU (X i)) := by
    rw [hT, Measure.restrict_pi_pi, Measure.pi_map_pi (fun _ => continuous_expSU.aemeasurable)]
    congr 1
    funext i
    exact haar_restrict_exp H hρ
  have hΨ : Measurable fun (X : ι → Lie N) i => expSU (X i) :=
    measurable_pi_lambda _ fun i => continuous_expSU.measurable.comp (measurable_pi_apply i)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, hmeas,
    integral_map hΨ.aemeasurable (by rw [← hmeas]; exact hg.restrict)]
  have hpi : (Measure.pi fun _ : ι => jMeas H ρ) =
      (Measure.pi fun _ : ι => (volume : Measure (Lie N))).withDensity
        fun X => ∏ i, ENNReal.ofReal (Jc (X i)) := by
    rw [jMeas_eq]
    exact pi_withDensity_ofReal volume Jc (measurable_Jc H hρ) (Jc_nonneg H hρ) (integrable_Jc H hρ)
  have hprod : Measurable fun X : ι → Lie N => ∏ i, ENNReal.ofReal (Jc (X i)) :=
    Finset.measurable_prod _ fun i _ =>
      ENNReal.measurable_ofReal.comp ((measurable_Jc H hρ).comp (measurable_pi_apply i))
  rw [hpi, integral_withDensity_eq_integral_toReal_smul hprod
    (Filter.Eventually.of_forall fun X => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top)]
  rw [← (measurePreserving_coordE (N := N) ι).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (Jc_nonneg H hρ _)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} (P : Pre N)

theorem isOpen_D (g : SU N) : IsOpen {Y : Lie N | InT P (g⁻¹ * expSU Y)} :=
  (isOpen_InT P).preimage (continuous_const.mul continuous_expSU)

theorem measurableSet_image_exp {E : Set (Lie N)} (hE : MeasurableSet E)
    (hEB : E ⊆ Metric.ball 0 P.r) : MeasurableSet (expSU '' E) :=
  hE.image_of_continuousOn_injOn continuous_expSU.continuousOn ((injOn_expSU P).mono hEB)

theorem vol_step1 (g : SU N) {E : Set (Lie N)} (hE : MeasurableSet E) (hEB : E ⊆ Metric.ball 0 P.r) :
    volume (Metric.ball 0 P.r ∩ {X | g * expSU X ∈ expSU '' E}) =
      ∫⁻ Y in E ∩ {Y | InT P (g⁻¹ * expSU Y)}, ENNReal.ofReal |(fderiv ℝ (Rmap P g) Y).det| := by
  have hs : MeasurableSet (E ∩ {Y | InT P (g⁻¹ * expSU Y)}) :=
    hE.inter (isOpen_D P g).measurableSet
  have hf' : ∀ Y ∈ E ∩ {Y | InT P (g⁻¹ * expSU Y)},
      HasFDerivWithinAt (Rmap P g) (fderiv ℝ (Rmap P g) Y)
        (E ∩ {Y | InT P (g⁻¹ * expSU Y)}) Y := by
    intro Y hY
    exact (((rmap_contDiffAt P hY.2).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  have hinj : Set.InjOn (Rmap P g) (E ∩ {Y | InT P (g⁻¹ * expSU Y)}) := by
    intro Y1 hY1 Y2 hY2 h
    have e1 := (rmap_spec P hY1.2).2
    have e2 := (rmap_spec P hY2.2).2
    rw [h] at e1
    have : expSU Y1 = expSU Y2 := mul_left_cancel (e1.symm.trans e2)
    exact injOn_expSU P (hEB hY1.1) (hEB hY2.1) this
  rw [← image_rmap_eq P g E]
  exact (lintegral_abs_det_fderiv_eq_addHaar_image volume hs hf' hinj).symm

theorem indicator_eq (g : SU N) (Y : Lie N) :
    {Y | InT P (g⁻¹ * expSU Y)}.indicator
        (fun Y => ENNReal.ofReal |(fderiv ℝ (Rmap P g) Y).det|) Y =
      cW P ((expSU Y)⁻¹ * g) * aW P Y := by
  by_cases hD : InT P (g⁻¹ * expSU Y)
  · have hinv : ((expSU Y)⁻¹ * g)⁻¹ = g⁻¹ * expSU Y := by rw [mul_inv_rev, inv_inv]
    have hc : cW P ((expSU Y)⁻¹ * g) =
        ENNReal.ofReal |(fderiv ℝ (Rmap P ((expSU Y)⁻¹ * g)) 0).det| := by
      unfold cW
      rw [Set.indicator_of_mem]
      show InT P _
      rw [hinv]; exact hD
    rw [Set.indicator_of_mem (show Y ∈ {Y | InT P (g⁻¹ * expSU Y)} from hD), hc, aW,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_det_factor P hD]
    rfl
  · have hinv : ((expSU Y)⁻¹ * g)⁻¹ = g⁻¹ * expSU Y := by rw [mul_inv_rev, inv_inv]
    have hc : cW P ((expSU Y)⁻¹ * g) = 0 := by
      unfold cW
      rw [Set.indicator_of_notMem]
      show ¬ InT P _
      rw [hinv]; exact hD
    rw [Set.indicator_of_notMem (show Y ∉ {Y | InT P (g⁻¹ * expSU Y)} from hD), hc, zero_mul]

theorem vol_step2 (g : SU N) {E : Set (Lie N)} (hE : MeasurableSet E) (hEB : E ⊆ Metric.ball 0 P.r) :
    volume (Metric.ball 0 P.r ∩ {X | g * expSU X ∈ expSU '' E}) =
      ∫⁻ Y in E, cW P ((expSU Y)⁻¹ * g) * aW P Y := by
  rw [vol_step1 P g hE hEB]
  have hD := (isOpen_D P g).measurableSet
  have : ∫⁻ Y in E ∩ {Y | InT P (g⁻¹ * expSU Y)}, ENNReal.ofReal |(fderiv ℝ (Rmap P g) Y).det| =
      ∫⁻ Y in E, {Y | InT P (g⁻¹ * expSU Y)}.indicator
        (fun Y => ENNReal.ofReal |(fderiv ℝ (Rmap P g) Y).det|) Y := by
    rw [lintegral_indicator hD, Measure.restrict_restrict hD, Set.inter_comm]
  rw [this]
  exact setLIntegral_congr_fun hE (fun Y _ => indicator_eq P g Y)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology MeasureTheory Measure
open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} (P : Pre N)

theorem measurable_aW : Measurable (aW P) := by
  unfold aW
  exact ENNReal.measurable_ofReal.comp
    ((continuous_abs.comp (contDiff_det_aMap P).continuous).measurable)

theorem contDiff_QG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : Mat N × Lie N => p.1 * NormedSpace.exp (iota N p.2)) :=
  contDiff_fst.mul (YMFlow.Lib.Taylor.contDiff_expM.comp ((iota N).contDiff.comp contDiff_snd))

theorem continuousOn_fderiv_rmap :
    ContinuousOn (fun h : SU N => fderiv ℝ (Rmap P h) 0) {h : SU N | InT P h⁻¹} := by
  set W : Set (Mat N × Lie N) :=
    (fun p : Mat N × Lie N => p.1 * NormedSpace.exp (iota N p.2)) ⁻¹' P.T with hW
  have hWo : IsOpen W := P.T_open.preimage contDiff_QG.continuous
  have hQsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Qj P) W :=
    P.inv_smooth.comp contDiff_QG.contDiffOn (fun p hp => hp)
  have hQ' : ContinuousOn (fun p => fderiv ℝ (Qj P) p) W :=
    hQsm.continuousOn_fderiv_of_isOpen hWo (by simp)
  have hmap : ∀ h ∈ {h : SU N | InT P h⁻¹}, (((h⁻¹ : SU N) : Mat N), (0 : Lie N)) ∈ W := by
    intro h hh
    show ((h⁻¹ : SU N) : Mat N) * NormedSpace.exp (iota N 0) ∈ P.T
    rw [map_zero, NormedSpace.exp_zero, mul_one]
    exact hh
  have hc : Continuous (fun h : SU N => (((h⁻¹ : SU N) : Mat N), (0 : Lie N))) :=
    (continuous_subtype_val.comp continuous_inv).prodMk continuous_const
  have h1 : ContinuousOn (fun h : SU N => fderiv ℝ (Qj P) (((h⁻¹ : SU N) : Mat N), (0 : Lie N)))
      {h : SU N | InT P h⁻¹} := hQ'.comp hc.continuousOn hmap
  have h2 := h1.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ (Mat N) (Lie N)))
  refine h2.congr fun h hh => ?_
  have hd : DifferentiableAt ℝ (Qj P) (((h⁻¹ : SU N) : Mat N), (0 : Lie N)) :=
    (hQsm.contDiffAt (hWo.mem_nhds (hmap h hh))).differentiableAt (by simp)
  have := ((hd.hasFDerivAt).comp 0 (hasFDerivAt_prodMk_right ((h⁻¹ : SU N) : Mat N) (0 : Lie N)))
  exact this.fderiv

theorem measurable_cW : Measurable (cW P) := by
  have hV : MeasurableSet {h : SU N | InT P h⁻¹} :=
    ((isOpen_InT P).preimage continuous_inv).measurableSet
  have hf : ContinuousOn (fun h : SU N => ENNReal.ofReal |(fderiv ℝ (Rmap P h) 0).det|)
      {h : SU N | InT P h⁻¹} :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (continuous_abs.comp_continuousOn (contDiff_det.continuous.comp_continuousOn
        (continuousOn_fderiv_rmap P)))
  classical
  have := hf.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const hV
  convert this using 1
  funext h
  unfold cW
  by_cases hh : h ∈ {h : SU N | InT P h⁻¹}
  · rw [Set.indicator_of_mem hh, Set.piecewise_eq_of_mem _ _ _ hh]
  · rw [Set.indicator_of_notMem hh, Set.piecewise_eq_of_notMem _ _ _ hh]

theorem main_identity {E : Set (Lie N)} (hE : MeasurableSet E) (hEB : E ⊆ Metric.ball 0 P.r) :
    volume (Metric.ball (0 : Lie N) P.r) * haarSU N (expSU '' E) =
      (∫⁻ g, cW P g ∂(haarSU N)) * ∫⁻ Y in E, aW P Y := by
  haveI := isProbabilityMeasure_haarSU N
  haveI : IsHaarMeasure (haarSU N) := inferInstance
  set S := expSU '' E with hSdef
  have hS : MeasurableSet S := measurableSet_image_exp P hE hEB
  have hB : MeasurableSet (Metric.ball (0 : Lie N) P.r) := Metric.isOpen_ball.measurableSet
  have hmeas : Measurable (fun p : Lie N × SU N =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 * expSU p.1)) :=
    (Measurable.indicator measurable_const hS).comp
      (continuous_snd.mul (continuous_expSU.comp continuous_fst)).measurable
  -- Step B
  have hB1 : volume (Metric.ball (0 : Lie N) P.r) * haarSU N S =
      ∫⁻ X in Metric.ball (0 : Lie N) P.r, ∫⁻ g, S.indicator (fun _ => (1 : ℝ≥0∞)) (g * expSU X) ∂(haarSU N) := by
    simp_rw [lintegral_exp_slice S hS]
    rw [setLIntegral_const, mul_comm]
  have hB2 : ∫⁻ X in Metric.ball (0 : Lie N) P.r, ∫⁻ g, S.indicator (fun _ => (1 : ℝ≥0∞)) (g * expSU X) ∂(haarSU N) =
      ∫⁻ g, ∫⁻ X in Metric.ball (0 : Lie N) P.r, S.indicator (fun _ => (1 : ℝ≥0∞)) (g * expSU X) ∂volume ∂(haarSU N) :=
    lintegral_lintegral_swap hmeas.aemeasurable
  -- Step C
  have hC : ∀ g : SU N, ∫⁻ X in Metric.ball (0 : Lie N) P.r,
      S.indicator (fun _ => (1 : ℝ≥0∞)) (g * expSU X) ∂volume =
        ∫⁻ Y in E, cW P ((expSU Y)⁻¹ * g) * aW P Y := by
    intro g
    have hT : MeasurableSet {X : Lie N | g * expSU X ∈ S} :=
      hS.preimage (continuous_const.mul continuous_expSU).measurable
    have : (fun X => S.indicator (fun _ => (1 : ℝ≥0∞)) (g * expSU X)) =
        {X : Lie N | g * expSU X ∈ S}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext X
      by_cases h : g * expSU X ∈ S <;> simp [Set.indicator, h]
    rw [this, lintegral_indicator_const hT, one_mul, Measure.restrict_apply hT, Set.inter_comm]
    exact vol_step2 P g hE hEB
  -- Step D
  have hD : ∫⁻ g, ∫⁻ Y in E, cW P ((expSU Y)⁻¹ * g) * aW P Y ∂volume ∂(haarSU N) =
      ∫⁻ Y in E, ∫⁻ g, cW P ((expSU Y)⁻¹ * g) * aW P Y ∂(haarSU N) ∂volume := by
    apply lintegral_lintegral_swap
    have : Measurable (fun p : SU N × Lie N => cW P ((expSU p.2)⁻¹ * p.1) * aW P p.2) :=
      ((measurable_cW P).comp
        ((continuous_inv.comp (continuous_expSU.comp continuous_snd)).mul continuous_fst).measurable).mul
        ((measurable_aW P).comp measurable_snd)
    exact this.aemeasurable
  have hF : ∀ Y : Lie N, ∫⁻ g, cW P ((expSU Y)⁻¹ * g) * aW P Y ∂(haarSU N) = (∫⁻ g, cW P g ∂(haarSU N)) * aW P Y := by
    intro Y
    have hne : aW P Y ≠ ∞ := ENNReal.ofReal_ne_top
    rw [lintegral_mul_const' (aW P Y) _ hne, lintegral_mul_left_eq_self (cW P)]
  rw [hB1, hB2]
  simp_rw [hC]
  rw [hD]
  simp_rw [hF]
  rw [lintegral_const_mul _ (measurable_aW P)]

theorem exists_det_bounds : ∃ m M : ℝ, 0 < m ∧
    ∀ Y : Lie N, ‖Y‖ ≤ P.r / 2 → m ≤ |(aMap P Y).det| ∧ |(aMap P Y).det| ≤ M := by
  have hK : IsCompact (Metric.closedBall (0 : Lie N) (P.r / 2)) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : Lie N) (P.r / 2)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by linarith [P.r_pos])⟩
  have hc : ContinuousOn (fun Y : Lie N => |(aMap P Y).det|)
      (Metric.closedBall (0 : Lie N) (P.r / 2)) :=
    (continuous_abs.comp (contDiff_det_aMap P).continuous).continuousOn
  obtain ⟨Y1, hY1, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨Y2, hY2, hmax⟩ := hK.exists_isMaxOn hne hc
  have hY1r : ‖Y1‖ < P.r := by
    have : ‖Y1‖ ≤ P.r / 2 := by simpa using hY1
    linarith [P.r_pos]
  refine ⟨|(aMap P Y1).det|, |(aMap P Y2).det|, abs_pos.mpr (det_aMap_ne P hY1r), fun Y hY => ?_⟩
  have hYm : Y ∈ Metric.closedBall (0 : Lie N) (P.r / 2) := by simpa using hY
  exact ⟨hmin hYm, hmax hYm⟩

theorem cW_integral_ne : (∫⁻ g, cW P g ∂(haarSU N)) ≠ 0 ∧ (∫⁻ g, cW P g ∂(haarSU N)) ≠ ∞ := by
  haveI := isProbabilityMeasure_haarSU N
  haveI : IsHaarMeasure (haarSU N) := inferInstance
  obtain ⟨m, M, hm, hmM⟩ := exists_det_bounds P
  have hE : MeasurableSet (Metric.ball (0 : Lie N) (P.r / 2)) := Metric.isOpen_ball.measurableSet
  have hmain := main_identity P hE (ball_half_sub P)
  set I0 := ∫⁻ Y in Metric.ball (0 : Lie N) (P.r / 2), aW P Y with hI0
  have hvolpos : 0 < volume (Metric.ball (0 : Lie N) (P.r / 2)) :=
    Metric.measure_ball_pos _ _ (by linarith [P.r_pos])
  have hvolfin : volume (Metric.ball (0 : Lie N) (P.r / 2)) < ∞ := measure_ball_lt_top
  have hlow : ENNReal.ofReal m * volume (Metric.ball (0 : Lie N) (P.r / 2)) ≤ I0 := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hE fun Y hY => ?_
    exact ENNReal.ofReal_le_ofReal (hmM Y (le_of_lt (by simpa using hY))).1
  have hup : I0 ≤ ENNReal.ofReal M * volume (Metric.ball (0 : Lie N) (P.r / 2)) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hE fun Y hY => ?_
    exact ENNReal.ofReal_le_ofReal (hmM Y (le_of_lt (by simpa using hY))).2
  have hI0ne : I0 ≠ 0 := by
    have : 0 < ENNReal.ofReal m * volume (Metric.ball (0 : Lie N) (P.r / 2)) :=
      ENNReal.mul_pos (by simpa using hm) hvolpos.ne'
    exact (lt_of_lt_of_le this hlow).ne'
  have hI0top : I0 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolfin.ne) hup
  have hopen : IsOpen (expSU '' Metric.ball (0 : Lie N) (P.r / 2)) :=
    isOpen_image_exp P Metric.isOpen_ball (ball_half_sub P)
  have hμpos : 0 < haarSU N (expSU '' Metric.ball (0 : Lie N) (P.r / 2)) :=
    hopen.measure_pos _ ⟨expSU 0, 0, by simp [P.r_pos], rfl⟩
  have hLpos : volume (Metric.ball (0 : Lie N) P.r) * haarSU N (expSU '' Metric.ball (0 : Lie N) (P.r / 2)) ≠ 0 :=
    mul_ne_zero (Metric.measure_ball_pos _ _ P.r_pos).ne' hμpos.ne'
  have hLfin : volume (Metric.ball (0 : Lie N) P.r) * haarSU N (expSU '' Metric.ball (0 : Lie N) (P.r / 2)) ≠ ∞ :=
    ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _)
  rw [hmain] at hLpos hLfin
  refine ⟨left_ne_zero_of_mul hLpos, fun h => hLfin ?_⟩
  rw [h, ENNReal.top_mul hI0ne]

theorem kappa_pos : 0 < kappa P := by
  have h := cW_integral_ne P
  have hv := (Metric.measure_ball_pos (volume : Measure (Lie N)) (0 : Lie N) P.r_pos).ne'
  unfold kappa
  apply div_pos
  · exact ENNReal.toReal_pos h.1 h.2
  · exact ENNReal.toReal_pos hv measure_ball_lt_top.ne

theorem measure_exp_image {E : Set (Lie N)} (hE : MeasurableSet E) (hEB : E ⊆ Metric.ball 0 P.r) :
    haarSU N (expSU '' E) = ∫⁻ Y in E, ENNReal.ofReal (kappa P * |(aMap P Y).det|) := by
  have hmain := main_identity P hE hEB
  have hv0 := (Metric.measure_ball_pos (volume : Measure (Lie N)) (0 : Lie N) P.r_pos).ne'
  have hvt : volume (Metric.ball (0 : Lie N) P.r) ≠ ∞ := measure_ball_lt_top.ne
  have hC := cW_integral_ne P
  have hkap : ENNReal.ofReal (kappa P) =
      (∫⁻ g, cW P g ∂(haarSU N)) / volume (Metric.ball (0 : Lie N) P.r) := by
    unfold kappa
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hv0 hvt), ENNReal.ofReal_toReal hC.2,
      ENNReal.ofReal_toReal hvt]
  have h1 : haarSU N (expSU '' E) =
      (∫⁻ g, cW P g ∂(haarSU N)) / volume (Metric.ball (0 : Lie N) P.r) * ∫⁻ Y in E, aW P Y := by
    calc haarSU N (expSU '' E) = (volume (Metric.ball (0 : Lie N) P.r))⁻¹ *
          (volume (Metric.ball (0 : Lie N) P.r) * haarSU N (expSU '' E)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hv0 hvt, one_mul]
      _ = (volume (Metric.ball (0 : Lie N) P.r))⁻¹ * ((∫⁻ g, cW P g ∂(haarSU N)) * ∫⁻ Y in E, aW P Y) := by
          rw [hmain]
      _ = _ := by rw [ENNReal.div_eq_inv_mul, mul_assoc]
  rw [h1, ← hkap]
  have : (fun Y => ENNReal.ofReal (kappa P * |(aMap P Y).det|)) =
      fun Y => ENNReal.ofReal (kappa P) * aW P Y := by
    funext Y
    rw [ENNReal.ofReal_mul (kappa_pos P).le]
    rfl
  rw [this, lintegral_const_mul _ (measurable_aW P)]

theorem continuous_Jfun : Continuous (Jfun P) :=
  continuous_const.mul (continuous_abs.comp (contDiff_det_aMap P).continuous)

theorem Jfun_nonneg (Y : Lie N) : 0 ≤ Jfun P Y :=
  mul_nonneg (kappa_pos P).le (abs_nonneg _)

theorem Jfun_pos {Y : Lie N} (hY : ‖Y‖ < P.r) : 0 < Jfun P Y :=
  mul_pos (kappa_pos P) (abs_pos.mpr (det_aMap_ne P hY))

theorem contDiffAt_Jfun {Y : Lie N} (hY : ‖Y‖ < P.r) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Jfun P) Y :=
  contDiffAt_const.mul (ContDiffAt.abs (contDiff_det_aMap P).contDiffAt (det_aMap_ne P hY))

theorem map_expSU_eq :
    ((volume.restrict (Metric.ball (0 : Lie N) P.r)).withDensity
        (fun Y => ENNReal.ofReal (Jfun P Y))).map expSU =
      (haarSU N).restrict (expSU '' Metric.ball (0 : Lie N) P.r) := by
  ext S hS
  have hpre : MeasurableSet (expSU ⁻¹' S) := hS.preimage continuous_expSU.measurable
  have hB : MeasurableSet (Metric.ball (0 : Lie N) P.r) := Metric.isOpen_ball.measurableSet
  rw [Measure.map_apply continuous_expSU.measurable hS, Measure.restrict_apply hS,
    withDensity_apply _ hpre, Measure.restrict_restrict hpre]
  have hset : S ∩ expSU '' Metric.ball (0 : Lie N) P.r =
      expSU '' (expSU ⁻¹' S ∩ Metric.ball (0 : Lie N) P.r) := by
    ext y
    constructor
    · rintro ⟨hyS, X, hX, rfl⟩
      exact ⟨X, ⟨hyS, hX⟩, rfl⟩
    · rintro ⟨X, ⟨hXS, hX⟩, rfl⟩
      exact ⟨hXS, X, hX, rfl⟩
  rw [hset, measure_exp_image P (hpre.inter hB) Set.inter_subset_right]
  rfl

theorem change_vars (f : SU N → ℝ) (hf : Integrable f (haarSU N))
    (h0 : ∀ V, V ∉ expSU '' Metric.ball (0 : Lie N) P.r → f V = 0) :
    ∫ V, f V ∂(haarSU N) =
      ∫ X in Metric.ball (0 : Lie N) P.r, f (expSU X) * Jfun P X := by
  have hB : MeasurableSet (Metric.ball (0 : Lie N) P.r) := Metric.isOpen_ball.measurableSet
  have hJm : Measurable (fun Y => ENNReal.ofReal (Jfun P Y)) :=
    ENNReal.measurable_ofReal.comp (continuous_Jfun P).measurable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← map_expSU_eq P,
    integral_map continuous_expSU.aemeasurable]
  · rw [integral_withDensity_eq_integral_toReal_smul hJm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Jfun_nonneg P X), mul_comm]
  · rw [map_expSU_eq P]
    exact hf.1.mono_measure Measure.restrict_le_self

theorem bounds_Jfun : ∃ c C : ℝ, 0 < c ∧ ∀ X : Lie N, ‖X‖ ≤ P.r / 2 →
    c ≤ Jfun P X ∧ ‖fderiv ℝ (fun Y => Real.log (Jfun P Y)) X‖ ≤ C := by
  obtain ⟨m, M, hm, hmM⟩ := exists_det_bounds P
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => Real.log (Jfun P Y))
      (Metric.ball (0 : Lie N) P.r) := by
    intro Y hY
    have hY' : ‖Y‖ < P.r := by simpa using hY
    exact ((Real.contDiffAt_log.mpr (Jfun_pos P hY').ne').comp Y (contDiffAt_Jfun P hY')).contDiffWithinAt
  have hcont : ContinuousOn (fun Y => fderiv ℝ (fun Y => Real.log (Jfun P Y)) Y)
      (Metric.ball (0 : Lie N) P.r) :=
    hsm.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hsub : Metric.closedBall (0 : Lie N) (P.r / 2) ⊆ Metric.ball 0 P.r :=
    Metric.closedBall_subset_ball (by linarith [P.r_pos])
  have hcont2 : ContinuousOn (fun Y => ‖fderiv ℝ (fun Y => Real.log (Jfun P Y)) Y‖)
      (Metric.closedBall (0 : Lie N) (P.r / 2)) :=
    by
    have h3 := hcont.mono hsub
    exact (continuous_norm (E := Lie N →L[ℝ] ℝ)).comp_continuousOn h3
  obtain ⟨Y0, -, hY0⟩ := (isCompact_closedBall (0 : Lie N) (P.r / 2)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by linarith [P.r_pos])⟩ hcont2
  have hC : ∀ X ∈ Metric.closedBall (0 : Lie N) (P.r / 2),
      ‖fderiv ℝ (fun Y => Real.log (Jfun P Y)) X‖ ≤ ‖fderiv ℝ (fun Y => Real.log (Jfun P Y)) Y0‖ :=
    fun X hX => hY0 hX
  set C := ‖fderiv ℝ (fun Y => Real.log (Jfun P Y)) Y0‖
  refine ⟨kappa P * m, C, mul_pos (kappa_pos P) hm, fun X hX => ?_⟩
  refine ⟨?_, hC X (by simpa using hX)⟩
  exact mul_le_mul_of_nonneg_left (hmM X hX).1 (kappa_pos P).le

theorem haarChart_nonempty (N : ℕ) : Nonempty (HaarChart N) := by
  obtain ⟨P⟩ := pre_exists N
  exact ⟨HaarChart.mk P.r P.r_pos (Jfun P)
    (fun Y hY => (contDiffAt_Jfun P (by simpa using hY)).contDiffWithinAt)
    (fun Y hY => Jfun_pos P (by simpa using hY))
    (isOpen_image_exp P Metric.isOpen_ball subset_rfl)
    (fun M => P.inv M)
    (fun X hX => P.inv_exp X (by simpa using hX))
    (fun X hX => P.inv_smooth.contDiffAt (P.T_open.mem_nhds (P.mem_T X (by simpa using hX))))
    (fun f hf h0 => change_vars P f hf h0)
    (bounds_Jfun P)⟩

end YMFlow.Lib.SUChart
