module

public import YMFlow.M3.Proofs.VacuumGraphs.Transport
public import YMFlow.M3.Proofs.VacuumGraphs.Chart
public import YMFlow.M3.Proofs.VacuumGraphs.NearData
public import YMFlow.M3.Proofs.VacuumGraphs.LapDataOf
public import YMFlow.M3.Proofs.VacuumGraphs.GaugeInv
public import YMFlow.Lib.Laplace.RQ16
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The Laplace integral near the critical point (B:21-27, B:35-39)

On the image of a small ball under the chart `Y`, the integral of (e.laplace) is
`c exp(-βΦ(U,V)) ∫ exp(-(β f_N + u_E + β⁻¹ w_E))` over the ball in the free coordinates (`near_integral`): the
change of variables `y = Y(t)`, `exp(j Y(t)) = g(t)·(e^{Π_𝔨 j t}U)`, the gauge invariance of `Φ`, `W₁`, `W₂` and the
density of Haar measure.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (jfld)
open YMFlow.Lib.Laplace (Comp IntLab Tme dMat jfld_Tme kMat lfld)

open YMFlow YMFlow.Lib.Laplace MeasureTheory Filter Topology Set Metric Matrix
open scoped Classical

variable {N : ℕ} {TT : Type}

/-- The integrand after the change of variables. -/
theorem near_algebra {P D c₁ Q d J0n lh ld w1 w2 φ Φ s : ℝ} (hs : 0 < s) (hjac : P * D = c₁ * (Q * d))
    (hQ : Q = J0n * Real.exp (-lh)) (hd : d = Real.exp (-ld)) :
    D * (P * Real.exp (-(w1 + s ^ 2 * w2)) * Real.exp (-(φ / s ^ 2))) =
      c₁ * J0n * Real.exp (-((s ^ 2)⁻¹ * Φ)) *
        Real.exp (-((s ^ 2)⁻¹ * (φ - Φ) + (w1 + lh + ld) + ((s ^ 2)⁻¹)⁻¹ * w2)) := by
  have e : Real.exp (-lh) * Real.exp (-ld) * (Real.exp (-(w1 + s ^ 2 * w2)) * Real.exp (-(φ / s ^ 2))) =
      Real.exp (-((s ^ 2)⁻¹ * Φ)) *
        Real.exp (-((s ^ 2)⁻¹ * (φ - Φ) + (w1 + lh + ld) + ((s ^ 2)⁻¹)⁻¹ * w2)) := by
    simp only [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc _ = P * D * (Real.exp (-(w1 + s ^ 2 * w2)) * Real.exp (-(φ / s ^ 2))) := by ring
    _ = c₁ * J0n * (Real.exp (-lh) * Real.exp (-ld) *
        (Real.exp (-(w1 + s ^ 2 * w2)) * Real.exp (-(φ / s ^ 2)))) := by rw [hjac, hQ, hd]; ring
    _ = _ := by rw [e]; ring

/-- `Π_e J(X_e) = J(0)^n exp(log 𝔥(X))`. -/
theorem prod_J_eq {L : ℕ+} (H : HaarChart N) {X : Field (Torus L) (Lie N)} (hX : ∀ e, ‖X e‖ < H.r) :
    ∏ e, H.J (X e) = H.J 0 ^ Fintype.card (Link (Torus L)) * Real.exp (-∑ e, logUpsilonNeg H (X e)) := by
  have hJ0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hJ : 0 < H.J (X e) := H.J_pos _ (mem_ball_zero_iff.2 (hX e))
  rw [logUpsilonNeg, neg_neg, Real.exp_log (by positivity)]
  field_simp

variable {L : ℕ+} {b : ℕ} {U : Field (Torus L) (SU N)} {tg : GaugeTarget (Torus L) N TT}
  {G : GaugeKernels (Torus L) N TT}

/-- `|det 𝔨𝒟(A)| = exp(log|det|)`. -/
theorem abs_det_eq [Fintype (Comp tg)] (σ : IntLab b L N ≃ Comp tg) {A : Field (Torus L) (Lie N)}
    (hne : ((kMat tg G U * dMat b U A).submatrix σ id).det ≠ 0) :
    |((kMat tg G U * dMat b U A).submatrix σ id).det| = Real.exp (-negLogDetT tg G b U A) := by
  rw [negLogDetT, gram_eq_sq σ, neg_neg, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
    Real.exp_log_eq_abs hne]

/-- The integral over `{‖x‖_∞ < ρ}` in the Euclidean coordinates. -/
theorem integral_RE {ι : Type} [Fintype ι] (ρ : ℝ) (g : (ι → ℝ) → ℝ) :
    ∫ x in RE (ι := ι) ρ, g x.ofLp = ∫ t in ball (0 : ι → ℝ) ρ, g t := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) g (ball (0 : ι → ℝ) ρ)
  rw [← h]
  have e : RE (ι := ι) ρ = (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹' ball (0 : ι → ℝ) ρ := by
    ext x
    show ‖x.ofLp‖ < ρ ↔ x.ofLp ∈ ball (0 : ι → ℝ) ρ
    rw [mem_ball_zero_iff]
  rw [e]
  rfl

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) {Lc : ℕ+}

theorem wRest_three (s : ℝ) (y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) :
    wRest K W Lc s y = (W 1).onTorus (expField (extL K.b (K.fineSide Lc) y)) +
      s ^ 2 * (W 2).onTorus (expField (extL K.b (K.fineSide Lc) y)) := by
  unfold wRest
  rw [Fin.sum_univ_three]
  simp

variable {U : Field (Torus (K.fineSide Lc)) (SU N)} {tg : GaugeTarget (Torus (K.fineSide Lc)) N TT}
  {G : GaugeKernels (Torus (K.fineSide Lc)) N TT}

/-- The integrand of (e.laplace) at the chart `Y(t)`, with the Jacobian. -/
theorem near_point (H : HaarChart N) (θ : ContDiffBump (0 : Lie N)) (B : Field (Torus Lc) (Lie N))
    [Fintype (Comp tg)] (σ : IntLab K.b (K.fineSide Lc) N ≃ Comp tg)
    {t Yt : FreeLinkT K.b (K.fineSide Lc) N → ℝ} {g : Gauge (Torus (K.fineSide Lc)) N} {c₁ D : ℝ}
    (hjac : (∏ f : FreeT K.b (K.fineSide Lc), H.J (jfld K.b (K.fineSide Lc) N Yt f.1)) * D =
      c₁ * ((∏ e, H.J (lfld K.b tg G U t e)) *
        |((kMat tg G U * dMat K.b U (lfld K.b tg G U t)).submatrix σ id).det|))
    (hexp : expField (jfld K.b (K.fineSide Lc) N Yt) = gaugeAct g (expMul (lfld K.b tg G U t) U))
    (hg : ∀ x, InCoarseT K.b x → g x = 1) (hcut : ∀ e, ‖jfld K.b (K.fineSide Lc) N Yt e‖ ≤ θ.rIn)
    (hr : ∀ e, ‖lfld K.b tg G U t e‖ < H.r)
    (hhol : ∀ p, absSU (hol (expMul (lfld K.b tg G U t) U) p) ≤ K.δ₀)
    (hne : ((kMat tg G U * dMat K.b U (lfld K.b tg G U t)).submatrix σ id).det ≠ 0) {s : ℝ} (hs : 0 < s) :
    D * (ampT H K W Lc θ ((Tme K.b (K.fineSide Lc) N).symm Yt, B, s) *
        Real.exp (-(phiT K (W 0) Lc θ ((Tme K.b (K.fineSide Lc) N).symm Yt, B) / s ^ 2))) =
      c₁ * H.J 0 ^ Fintype.card (Link (Torus (K.fineSide Lc))) *
        Real.exp (-((s ^ 2)⁻¹ * torusPhi K (W 0) (expMul 0 U) (expField B))) *
        Real.exp (-((s ^ 2)⁻¹ * fN K (W 0) (W 1) (W 2) H (expField B) U tg G (WithLp.toLp 2 t) +
          uE K (W 0) (W 1) (W 2) H (expField B) U tg G (WithLp.toLp 2 t) +
          ((s ^ 2)⁻¹)⁻¹ * wE K (W 0) (W 1) (W 2) H (expField B) U tg G (WithLp.toLp 2 t))) := by
  have hext : extL K.b (K.fineSide Lc) ((Tme K.b (K.fineSide Lc) N).symm Yt) =
      jfld K.b (K.fineSide Lc) N Yt := by
    rw [← jfld_Tme, MeasurableEquiv.apply_symm_apply]
  have hpc : prodCut θ ((Tme K.b (K.fineSide Lc) N).symm Yt) = 1 :=
    prodCut_eq_one θ fun f => by rw [hext]; exact hcut f.1
  have hphi : phiT K (W 0) Lc θ ((Tme K.b (K.fineSide Lc) N).symm Yt, B) =
      torusPhi K (W 0) (expMul (lfld K.b tg G U t) U) (expField B) := by
    simp only [phiT, hpc, one_mul, hext]
    rw [← YMFlow.Lib.Taylor.torusPhi_eq_Fphi, hexp, torusPhi_gaugeAct K (W 0) g hg _ hhol]
  have hW : ∀ h, (W h).onTorus (expField (jfld K.b (K.fineSide Lc) N Yt)) =
      (W h).onTorus (expMul (lfld K.b tg G U t) U) := fun h => by
    rw [hexp, YMFlow.Lib.Critical.onTorus_gaugeAct]
  rw [hphi]
  simp only [ampT, hpc, one_mul, wRest_three, hext, hW]
  exact near_algebra hs hjac (prod_J_eq H hr) (abs_det_eq σ hne)

/-- **The integral near the critical point.** -/
theorem near_integral (H : HaarChart N) (θ : ContDiffBump (0 : Lie N)) (B : Field (Torus Lc) (Lie N))
    [Fintype (Comp tg)] (σ : IntLab K.b (K.fineSide Lc) N ≃ Comp tg)
    {Y : (FreeLinkT K.b (K.fineSide Lc) N → ℝ) → (FreeLinkT K.b (K.fineSide Lc) N → ℝ)}
    {g : (FreeLinkT K.b (K.fineSide Lc) N → ℝ) → Gauge (Torus (K.fineSide Lc)) N} {c₁ ρ : ℝ}
    (hY : ∀ t ∈ ball (0 : FreeLinkT K.b (K.fineSide Lc) N → ℝ) ρ, HasFDerivAt Y (fderiv ℝ Y t) t ∧
      (∏ f : FreeT K.b (K.fineSide Lc), H.J (jfld K.b (K.fineSide Lc) N (Y t) f.1)) * |(fderiv ℝ Y t).det| =
        c₁ * ((∏ e, H.J (lfld K.b tg G U t e)) *
          |((kMat tg G U * dMat K.b U (lfld K.b tg G U t)).submatrix σ id).det|) ∧
      expField (jfld K.b (K.fineSide Lc) N (Y t)) = gaugeAct (g t) (expMul (lfld K.b tg G U t) U) ∧
      ∀ x, InCoarseT K.b x → g t x = 1)
    (hinj : InjOn Y (ball 0 ρ)) (hopen : IsOpen (Y '' ball 0 ρ))
    (hgood : ∀ t ∈ ball (0 : FreeLinkT K.b (K.fineSide Lc) N → ℝ) ρ,
      (∀ e, ‖jfld K.b (K.fineSide Lc) N (Y t) e‖ ≤ θ.rIn) ∧ (∀ e, ‖lfld K.b tg G U t e‖ < H.r) ∧
      (∀ p, absSU (hol (expMul (lfld K.b tg G U t) U) p) ≤ K.δ₀) ∧
      ((kMat tg G U * dMat K.b U (lfld K.b tg G U t)).submatrix σ id).det ≠ 0) {s : ℝ} (hs : 0 < s) :
    lapI (phiT K (W 0) Lc θ) (ampT H K W Lc θ) (Tme K.b (K.fineSide Lc) N ⁻¹' (Y '' ball 0 ρ)) B s =
      c₁ * H.J 0 ^ Fintype.card (Link (Torus (K.fineSide Lc))) *
        Real.exp (-((s ^ 2)⁻¹ * torusPhi K (W 0) (expMul 0 U) (expField B))) *
        lapInt (fN K (W 0) (W 1) (W 2) H (expField B) U tg G) (uE K (W 0) (W 1) (W 2) H (expField B) U tg G)
          (wE K (W 0) (W 1) (W 2) H (expField B) U tg G) (RE ρ) ((s ^ 2)⁻¹) := by
  set T := Tme K.b (K.fineSide Lc) N
  set F : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) → ℝ := fun y =>
    ampT H K W Lc θ (y, B, s) * Real.exp (-(phiT K (W 0) Lc θ (y, B) / s ^ 2))
  have e1 : lapI (phiT K (W 0) Lc θ) (ampT H K W Lc θ) (T ⁻¹' (Y '' ball 0 ρ)) B s =
      ∫ w in Y '' ball 0 ρ, F (T.symm w) := by
    rw [← integral_indicator hopen.measurableSet, ← integral_Tme]
    unfold lapI
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show (T ⁻¹' (Y '' ball 0 ρ)).indicator F y = (Y '' ball 0 ρ).indicator (fun w => F (T.symm w)) (T y)
    by_cases hy : T y ∈ Y '' ball 0 ρ
    · have hy' : y ∈ T ⁻¹' (Y '' ball 0 ρ) := hy
      rw [indicator_of_mem hy', indicator_of_mem hy, MeasurableEquiv.symm_apply_apply]
    · have hy' : y ∉ T ⁻¹' (Y '' ball 0 ρ) := hy
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  rw [e1, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun t ht => (hY t ht).1.hasFDerivWithinAt) hinj]
  unfold lapInt
  rw [← integral_const_mul]
  set g' : (FreeLinkT K.b (K.fineSide Lc) N → ℝ) → ℝ := fun t =>
    c₁ * H.J 0 ^ Fintype.card (Link (Torus (K.fineSide Lc))) *
        Real.exp (-((s ^ 2)⁻¹ * torusPhi K (W 0) (expMul 0 U) (expField B))) *
        Real.exp (-((s ^ 2)⁻¹ * fN K (W 0) (W 1) (W 2) H (expField B) U tg G (WithLp.toLp 2 t) +
          uE K (W 0) (W 1) (W 2) H (expField B) U tg G (WithLp.toLp 2 t) +
          ((s ^ 2)⁻¹)⁻¹ * wE K (W 0) (W 1) (W 2) H (expField B) U tg G (WithLp.toLp 2 t)))
  refine Eq.trans ?_ (integral_RE ρ g').symm
  refine setIntegral_congr_fun measurableSet_ball fun t ht => ?_
  obtain ⟨-, h2, h3, h4⟩ := hY t ht
  obtain ⟨k1, k2, k3, k4⟩ := hgood t ht
  exact near_point K W H θ B σ h2 h3 h4 k1 k2 k3 k4 hs

end YMFlow.M3.Proofs.VacuumGraphs
