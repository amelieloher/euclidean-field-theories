module

public import YMFlow.M3.Proofs.Retained.TorH
public import YMFlow.Lib.Critical.RY6
public import YMFlow.Lib.Laplace.RY1
public import YMFlow.Lib.Laplace.RQ18

/-!
# x.retained, stage E8: the centre of Laplace's method is the critical field

`cc_gB`: near `B = 0` the centre `cc(B)` of the Laplace setup is `log U_*(exp B)`. `cc_gam`: the same along the lines `s ↦ sA`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace YMFlow.Lib.Haar
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

section One

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {Lc : ℕ+}

theorem jfld_Tl_all {b : ℕ} {L : ℕ+} (y : EuclideanSpace ℝ (FreeT b L × LieIdx N)) : jfld b L N (Tl b L N y) = extL b L y := by
  funext e
  by_cases he : inTreeT b e
  · rw [jfld_tree _ he]
    show (0 : Lie N) = if h : inTreeT b e then 0 else _
    rw [dif_pos he]
  · exact jfld_Tl y ⟨e, he⟩

/-- At a critical field the derivative in the free coordinates is zero. -/
theorem crit_fd {r : ℝ} {V : Field (Torus Lc) (SU N)} {U : Field (Torus (K.fineSide Lc)) (SU N)} (h : IsCriticalT K W0 r V U) :
    fderiv ℝ (fun w => torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N w) U) V) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun w => torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N w) U) V) 0
  swap
  · exact fderiv_zero_of_not_differentiableAt hd
  have h1 : ∀ p : FreeLinkT K.b (K.fineSide Lc) N,
      fderiv ℝ (fun w => torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N w) U) V) 0 (Pi.single p 1) = 0 := fun p => by
    have hl : HasDerivAt (fun s : ℝ => s • (Pi.single p 1 : FreeLinkT K.b (K.fineSide Lc) N → ℝ)) (Pi.single p 1) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single p 1 : FreeLinkT K.b (K.fineSide Lc) N → ℝ)
      rwa [one_smul] at this
    have hd' : HasFDerivAt (fun w => torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N w) U) V)
        (fderiv ℝ (fun w => torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N w) U) V) 0)
        ((0 : ℝ) • (Pi.single p 1 : FreeLinkT K.b (K.fineSide Lc) N → ℝ)) := by
      rw [zero_smul]; exact hd.hasFDerivAt
    have h2 := hd'.comp_hasDerivAt (0 : ℝ) hl
    refine h2.unique ((h.2.2 p.1.1 p.2 (lieBasis N p.1.2)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    show torusPhi K W0 (expMul (jfld K.b (K.fineSide Lc) N (s • Pi.single p 1)) U) V = _
    rw [map_smul, jfld_single]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← Finset.univ_sum_single v, map_sum, _root_.zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [show (Pi.single p (v p) : FreeLinkT K.b (K.fineSide Lc) N → ℝ) = v p • Pi.single p 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, h1, smul_zero]

variable {θ : ContDiffBump (0 : Lie N)}
  {cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}
  {A : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) × Field (Torus Lc) (Lie N) × ℝ → ℝ}
  {R : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))} {a r₀ r₁ ρ₀ lam : ℝ}

/-- The action in the free coordinates is differentiable where the cutoff is one. -/
theorem phi_diff (S : LapSetup (phiT K W0 Lc θ) cc A R (kcSet K.b (K.fineSide Lc) N a) r₀ r₁ ρ₀ lam) (B : Field (Torus Lc) (Lie N))
    {w₀ : FreeLinkT K.b (K.fineSide Lc) N → ℝ} (hw : ∀ e, ‖jfld K.b (K.fineSide Lc) N w₀ e‖ < θ.rIn) :
    DifferentiableAt ℝ (fun w => torusPhi K W0 (expField (jfld K.b (K.fineSide Lc) N w)) (expField B)) w₀ := by
  set T := Tl K.b (K.fineSide Lc) N
  have h1 : DifferentiableAt ℝ (fun y => phiT K W0 Lc θ (y, B)) (T.symm w₀) :=
    ((S.hφ.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const B))).differentiableAt
  have h2 := (phiT_eventually K W0 Lc θ (y := T.symm w₀) (fun f => by
    rw [← jfld_Tl_all, ContinuousLinearEquiv.apply_symm_apply]; exact hw f.1) B).differentiableAt_iff.1 h1
  have h3 := h2.comp w₀ T.symm.differentiableAt
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  show _ = YMFlow.Lib.Taylor.Fphi K W0 Lc (extL K.b (K.fineSide Lc) (T.symm w), B)
  rw [← jfld_Tl_all, ContinuousLinearEquiv.apply_symm_apply]
  exact YMFlow.Lib.Taylor.torusPhi_eq_Fphi K W0 Lc _ B

/-- The centre at a small critical field. -/
theorem cc_crit (H : HaarChart N) (S : LapSetup (phiT K W0 Lc θ) cc A R (kcSet K.b (K.fineSide Lc) N a) r₀ r₁ ρ₀ lam) {r : ℝ}
    {U : Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)} (hB : B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r₁)
    (hc : IsCriticalT K W0 r (expField B) U) (hUO : ∀ e, U e ∈ Og N) (hs : ∀ e, ‖logSU (U e)‖ < min H.r (min θ.rIn a)) :
    extL K.b (K.fineSide Lc) (cc B) = fun e => logSU (U e) := by
  have hU : ∀ e, inTreeT K.b e → U e = 1 := hc.2.1.1
  have e1 := jfld_Aabs_zero (b := K.b) U hU
  have h1 : ∀ e, ‖logSU (U e)‖ < θ.rIn := fun e => (hs e).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  rw [cc_eq K W0 H θ S hB hU hUO (fun e => (hs e).trans_le (min_le_left _ _)) h1
    (fun e => ((hs e).trans_le ((min_le_right _ _).trans (min_le_right _ _))).le)
    (phi_diff S B fun e => by rw [e1]; exact h1 e) (crit_fd hc), ← jfld_Tme, MeasurableEquiv.apply_symm_apply, e1]

end One

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

/-- **The centre is `log U_*(exp B)`.** -/
theorem cc_gB (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (H : HaarChart N) (m : ℕ) {θ : ContDiffBump (0 : Lie N)}
    {cc : Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
    {A : EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N) × Field (Torus (Lc m)) (Lie N) × ℝ → ℝ}
    {R : Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N))} {a r₀ r₁ ρ₀ lam : ℝ} (ha : 0 < a)
    (S : LapSetup (phiT K W0 (Lc m) θ) cc A R (kcSet K.b (K.fineSide (Lc m)) N a) r₀ r₁ ρ₀ lam) :
    ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), extL K.b (K.fineSide (Lc m)) (cc B) = gB K UT m B := by
  have hp : 0 < min H.r (min θ.rIn a) := lt_min H.r_pos (lt_min θ.rIn_pos ha)
  have hg : ∀ e, Tendsto (fun B => gB K UT m B e) (𝓝 0) (𝓝 (0 : Lie N)) := fun e => by
    have h1 := ((continuous_apply e).tendsto _).comp (h.gB_smooth m).continuousAt.tendsto
    rw [h.gB_zero H] at h1
    exact h1
  have h1 : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ∀ e, expSU (gB K UT m B e) ∈ Og N ∧ ‖gB K UT m B e‖ < min H.r (min θ.rIn a) :=
    eventually_all.2 fun e => (hg e).eventually (((small_Og H).mono fun Z hZ => hZ.2.2).and (by
      filter_upwards [ball_mem_nhds (0 : Lie N) hp] with Z hZ using mem_ball_zero_iff.1 hZ))
  filter_upwards [h1, h.gB_exp m, h.near_B m, closedBall_mem_nhds (0 : Field (Torus (Lc m)) (Lie N)) (S.hr₀.trans S.hr)] with B b1 b2 b3 b4
  exact cc_crit H S b4 (h.famT m _ b3) (fun e => by rw [← congrFun b2 e]; exact (b1 e).1) fun e => (b1 e).2

/-- The same along a line. -/
theorem cc_gam (m : ℕ)
    {cc : Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
    (hc : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), extL K.b (K.fineSide (Lc m)) (cc B) = gB K UT m B)
    (A : ∀ m, Field (Torus (Lc m)) (Lie N)) :
    ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide (Lc m)) (cc (s • A m)) = gam K UT A m s := by
  have h1 : Tendsto (fun s : ℝ => s • A m) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun s : ℝ => s • A m := continuous_id.smul continuous_const
    have h3 := h2.tendsto 0
    rwa [zero_smul] at h3
  exact h1.eventually hc

end YMFlow.M3.Proofs.Retained
