module

public import YMFlow.M456.Statements.Local
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Misc.Misc04

/-!
# l.movingmoments, Step 1: the covariance of `Z_p` is a multiple of the identity (13:257)

"A constant gauge transformation conjugates every~$Z_p$, and it preserves~$\mu_m$. So $Z_p$ has … covariance
… a multiple of the identity, by the irreducibility of the adjoint representation": the covariance form
`B(X,Y) = E[⟨Z,X⟩⟨Z,Y⟩]` of a continuous `Z` whose law is invariant under conjugation is `λ⟨X,Y⟩`
(M1 Commutant (2)), so `d E[⟨Z,u_a⟩²] = E|Z|²` for every element `u_a` of the basis, `d = dim 𝔰𝔲(N)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

section Cov

variable {μ : Measure (Field (Torus L) (SU N))} [IsFiniteMeasure μ]

theorem integrable_inner_mul {Zf : Field (Torus L) (SU N) → Lie N} (hZ : Continuous Zf) (X Y : Lie N) :
    Integrable (fun U => inner ℝ (Zf U) X * inner ℝ (Zf U) Y) μ :=
  integrable_of_continuous ((hZ.inner continuous_const).mul (hZ.inner continuous_const)) μ

/-- The covariance form `B(X,Y) = E[⟨Z,X⟩⟨Z,Y⟩]`. -/
def covForm (μ : Measure (Field (Torus L) (SU N))) [IsFiniteMeasure μ] {Zf : Field (Torus L) (SU N) → Lie N}
    (hZ : Continuous Zf) : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => ∫ U, inner ℝ (Zf U) X * inner ℝ (Zf U) Y ∂μ)
    (fun X X' Y => by
      simp only [inner_add_right, add_mul]
      exact integral_add (integrable_inner_mul hZ X Y) (integrable_inner_mul hZ X' Y))
    (fun c X Y => by
      simp only [real_inner_smul_right, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun X Y Y' => by
      simp only [inner_add_right, mul_add]
      exact integral_add (integrable_inner_mul hZ X Y) (integrable_inner_mul hZ X Y'))
    (fun c X Y => by
      simp only [real_inner_smul_right, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext U
      ring)

theorem covForm_apply {Zf : Field (Torus L) (SU N) → Lie N} (hZ : Continuous Zf) (X Y : Lie N) :
    covForm μ hZ X Y = ∫ U, inner ℝ (Zf U) X * inner ℝ (Zf U) Y ∂μ := rfl

/-- `d E[⟨Z,u_a⟩²] = E|Z|²` for a continuous `Z` whose covariance form is invariant under conjugation. -/
theorem card_mul_integral_sq (hC : Commutant.Stmt N) {Zf : Field (Torus L) (SU N) → Lie N}
    (hZ : Continuous Zf)
    (hinv : ∀ (V : SU N) (X Y : Lie N), ∫ U, inner ℝ (Zf U) (adSU V X) * inner ℝ (Zf U) (adSU V Y) ∂μ =
      ∫ U, inner ℝ (Zf U) X * inner ℝ (Zf U) Y ∂μ) (a : LieIdx N) :
    (Fintype.card (LieIdx N) : ℝ) * ∫ U, inner ℝ (Zf U) (lieBasis N a) ^ 2 ∂μ = ∫ U, ‖Zf U‖ ^ 2 ∂μ := by
  obtain ⟨c, hc⟩ := hC.2.1 (covForm μ hZ) fun V X Y => by
    rw [covForm_apply, covForm_apply]; exact hinv V X Y
  have hb : ∀ b : LieIdx N, ∫ U, inner ℝ (Zf U) (lieBasis N b) ^ 2 ∂μ = c := by
    intro b
    have h := hc (lieBasis N b) (lieBasis N b)
    rw [covForm_apply, real_inner_self_eq_norm_sq, (lieBasis N).orthonormal.1 b] at h
    simp only [sq] at h ⊢
    rw [h]; ring
  have hn : ∀ U, ‖Zf U‖ ^ 2 = ∑ b : LieIdx N, inner ℝ (Zf U) (lieBasis N b) ^ 2 := by
    intro U
    rw [← real_inner_self_eq_norm_sq, ← (lieBasis N).sum_inner_mul_inner (Zf U) (Zf U)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm (lieBasis N b) (Zf U), sq]
  simp only [hn]
  rw [integral_finsetSum _ fun b _ => integrable_of_continuous ((hZ.inner continuous_const).pow 2) μ]
  simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Cov

/-- The covariance form of a variable conjugated by constant gauge transformations under a law
invariant under them is invariant under conjugation (13:257). -/
theorem covForm_inv {μ : Measure (Field (Torus L) (SU N))} (z : Pt (Torus L))
    (hμ : ∀ g : Gauge (Torus L) N, μ.map (gaugeAct g) = μ) {Zf : Field (Torus L) (SU N) → Lie N}
    (hZ : Continuous Zf) (hcov : ∀ (g : Gauge (Torus L) N) U, Zf (gaugeAct g U) = adSU (g z) (Zf U))
    (V : SU N) (X Y : Lie N) :
    ∫ U, inner ℝ (Zf U) (adSU V X) * inner ℝ (Zf U) (adSU V Y) ∂μ =
      ∫ U, inner ℝ (Zf U) X * inner ℝ (Zf U) Y ∂μ := by
  set g : Gauge (Torus L) N := fun _ => V
  have hc : Continuous (fun U => inner ℝ (Zf U) (adSU V X) * inner ℝ (Zf U) (adSU V Y)) :=
    (hZ.inner continuous_const).mul (hZ.inner continuous_const)
  conv_lhs => rw [← hμ g]
  rw [integral_map (YMFlow.Lib.Misc.continuous_gaugeAct g).measurable.aemeasurable hc.aestronglyMeasurable]
  congr 1
  funext U
  rw [hcov g U]
  simp only [g, YMFlow.Lib.SUChart.ad_inner]

/-- x.sixth (13:203) with `|V| = (2ρ(V))^{1/2}`: `|Z_p|² ≤ 2αρ(U(p))`. -/
theorem norm_sq_rootedPlaq_le (hT : Sixth.TreeClaims N) {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r)
    (hL : 4 * r < (L : ℕ)) {α : ℝ} (hα : 0 ≤ α) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q)
    (U : Field (Torus L) (SU N)) :
    ‖rootedPlaq α z r U (plaqAt z q)‖ ^ 2 ≤ 2 * α * rho (hol U (plaqAt z q)) := by
  have h := (hT.1 L z r hr hL).2.2.2.1 α hα U q hq
  have hρ := (YMFlow.Lib.Misc.rho_mem_Icc' (hol U (plaqAt z q))).1
  have h2 : ‖rootedPlaq α z r U (plaqAt z q)‖ ^ 2 ≤ (Real.sqrt α * absSU (hol U (plaqAt z q))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, absSU, Real.sq_sqrt hα, Real.sq_sqrt (by linarith)] at h2
  linarith

/-- **Step 1, the inequality** (13:257): `d E[⟨Z_p,u_a⟩²] ≤ 2α E ρ(U(p))` under a law invariant under
the gauge transformations. -/
theorem card_mul_integral_sq_le (hC : Commutant.Stmt N) (hT : Sixth.TreeClaims N)
    {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    (hμ : ∀ g : Gauge (Torus L) N, μ.map (gaugeAct g) = μ) {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r)
    (hL : 4 * r < (L : ℕ)) {α : ℝ} (hα : 0 ≤ α) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q)
    (hZ : Continuous fun U : Field (Torus L) (SU N) => rootedPlaq α z r U (plaqAt z q))
    (hρ : Continuous fun U : Field (Torus L) (SU N) => rho (hol U (plaqAt z q))) (a : LieIdx N) :
    (Fintype.card (LieIdx N) : ℝ) * ∫ U, inner ℝ (rootedPlaq α z r U (plaqAt z q)) (lieBasis N a) ^ 2 ∂μ ≤
      2 * α * ∫ U, rho (hol U (plaqAt z q)) ∂μ := by
  rw [card_mul_integral_sq hC hZ (covForm_inv z hμ hZ (fun g U => (hT.1 L z r hr hL).2.1 α g U q hq)) a,
    ← integral_const_mul]
  exact integral_mono (integrable_of_continuous (hZ.norm.pow 2) μ)
    (integrable_of_continuous (continuous_const.mul hρ) μ) fun U => norm_sq_rootedPlaq_le hT hr hL hα hq U

end YMFlow.M456.Proofs.MovingMoments
