module

public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Proofs.CubeGauge.Path
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Misc.Misc10

/-!
# Statement 5.11 (CubeGauge): the first derivative of `q` along a ray

For `A` a field of the Lie algebra, `t ↦ q_i(exp(tA))` has derivative `D chart_{exp(tA)}(0)[A]`.
-/

@[expose] public section

namespace YMFlow.M1.CubeGauge

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The matrix entries of an element of `SU(N)`, as an element of the normed space `Fin N → Fin N → ℂ`. -/
def ent (W : SU N) : Fin N → Fin N → ℂ := fun s u => (W : Matrix (Fin N) (Fin N) ℂ) s u

theorem extendZero_smul (X : Finset (Link ℤ)) (a : X → Lie N) (s : ℝ) :
    extendZero X (s • a) = s • extendZero X a := by
  funext e
  by_cases h : e ∈ X <;> simp [extendZero, h]

theorem expMul_ray (X : Finset (Link ℤ)) (a : X → Lie N) (t0 s : ℝ) :
    expMul (extendZero X (s • a)) (expField (t0 • extendZero X a)) =
      expField ((t0 + s) • extendZero X a) := by
  funext e
  simp only [expMul, expField, extendZero_smul, Pi.smul_apply]
  rw [add_comm, Lib.SUChart.expSU_mul_smul]

/-- A bound on the hol of a field with bounded links. -/
theorem hol_le (F : Lib.Misc.SUAbs N) {R : Type} [CommRing R] (U : Field R (SU N)) (p : Plaq R) (r : ℝ)
    (h : ∀ k, absSU (U (p.links k)) ≤ r) : absSU (hol U p) ≤ 4 * r := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  unfold hol
  have a1 := F.sub (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) * (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹)
    (U (p.1, p.2.1.2))⁻¹
  have a2 := F.sub (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2)) (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
  have a3 := F.sub (U (p.1, p.2.1.1)) (U (p.1 + unit p.2.1.1, p.2.1.2))
  rw [F.inv] at a1 a2
  linarith

/-- On the ray `t ↦ exp(tA)`, `A = extendZero X a` with every link of `A` of norm at most `r`, `4 r ≤ δ₀`: the derivative of
`t ↦ q_i(exp(tA))` is the derivative of the chart at `exp(tA)` in the direction `a`, of norm at most `Cq 1 ‖a‖`. -/
theorem ray_deriv (K : Construction N ε) (F : Lib.Misc.SUAbs N)
    (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖) (i : Dir) (X : Finset (Link ℤ)) (hXe : X = ballLinks (K.R₀ * K.b)) (a : X → Lie N)
    (r : ℝ) (hr : ∀ e, ‖extendZero X a e‖ ≤ r) (hsmall : 4 * r ≤ K.δ₀) (t0 : ℝ) (h0 : 0 ≤ t0)
    (h1 : t0 ≤ 1) :
    HasDerivAt (fun t : ℝ => ent (K.q i (expField (t • extendZero X a))))
      (fderiv ℝ (chartSU (K.q i) X (expField (t0 • extendZero X a))) 0 a) t0 ∧
    ‖fderiv ℝ (chartSU (K.q i) X (expField (t0 • extendZero X a))) 0 a‖ ≤ K.Cq 1 * ‖a‖ := by
  set A := extendZero X a with hA
  set U0 : Field ℤ (SU N) := expField (t0 • A) with hU0
  have hlink : ∀ e, absSU (U0 e) ≤ r := fun e => by
    refine (hexp _).trans ?_
    calc ‖(t0 • A) e‖ = t0 * ‖A e‖ := by rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg h0]
      _ ≤ 1 * r := mul_le_mul h1 (hr e) (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  have hhol : ∀ p : Plaq ℤ, absSU (hol U0 p) ≤ 4 * r := fun p => hol_le F U0 p r fun k => hlink _
  obtain ⟨δ₁, hδ₁, hsm⟩ := K.q_smooth
  have hsmooth := hsm i U0 (fun p _ => lt_of_le_of_lt ((hhol p).trans hsmall) hδ₁)
  rw [← hXe] at hsmooth
  have hdiff : DifferentiableAt ℝ (chartSU (K.q i) X U0) 0 :=
    hsmooth.differentiableAt (by simp)
  have hq := K.q_bound i U0 (fun p _ => (hhol p).trans hsmall) 1
  rw [← hXe, norm_iteratedFDeriv_one] at hq
  have hγ : HasDerivAt (fun t : ℝ => (t - t0) • a) a t0 := by
    simpa using ((hasDerivAt_id t0).sub_const t0).smul_const a
  have hc0 : HasFDerivAt (chartSU (K.q i) X U0) (fderiv ℝ (chartSU (K.q i) X U0) 0)
      ((fun t : ℝ => (t - t0) • a) t0) := by
    simpa using hdiff.hasFDerivAt
  have hcomp := hc0.comp_hasDerivAt t0 hγ
  have hg : (fun t : ℝ => ent (K.q i (expField (t • A)))) =
      (chartSU (K.q i) X U0) ∘ (fun t : ℝ => (t - t0) • a) := by
    funext t
    show _ = ent (K.q i (expMul (extendZero X ((t - t0) • a)) (expField (t0 • extendZero X a))))
    rw [expMul_ray X a t0 (t - t0), add_sub_cancel]
  refine ⟨hg ▸ hcomp, ?_⟩
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))

theorem expField_zero : expField (0 : Field ℤ (Lie N)) = 1 := by
  funext e; simp [expField, Lib.SUChart.expSU_zero']

theorem Cq_nonneg (K : Construction N ε) (F : Lib.Misc.SUAbs N) (i : Dir) : 0 ≤ K.Cq 1 := by
  refine (norm_nonneg _).trans (K.q_bound i 1 (fun p _ => ?_) 1)
  have : hol (1 : Field ℤ (SU N)) p = 1 := by simp [hol]
  rw [this, F.one]; exact K.δ₀_pos.le

/-- `q_i(V) - q_i(1)` is at most `Cq 1 · Clog · ρ` in every entry, if `|V_f| ≤ ρ` on the links near `(0,i)`. -/
theorem q_close (K : Construction N ε) (F : Lib.Misc.SUAbs N) (Clog : ℝ) (hC : 0 < Clog) (hCq : 0 ≤ K.Cq 1)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Clog * absSU V)
    (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖) (i : Dir) (V : Field ℤ (SU N)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hV : ∀ f ∈ ballLinks (K.R₀ * K.b), absSU (V f) ≤ ρ) (hsmall : 4 * (Clog * ρ) ≤ K.δ₀) :
    ‖ent (K.q i V) - ent (K.q i 1)‖ ≤ K.Cq 1 * (Clog * ρ) := by
  choose lg hlg using hlog
  set X := ballLinks (K.R₀ * K.b) with hX
  let a : X → Lie N := fun f => lg (V f.1)
  have hAe : ∀ e, ‖extendZero X a e‖ ≤ Clog * ρ := by
    intro e
    by_cases he : e ∈ X
    · have : extendZero X a e = lg (V e) := by simp [extendZero, he, a]
      rw [this]
      exact (hlg _).2.trans (mul_le_mul_of_nonneg_left (hV e he) hC.le)
    · have : extendZero X a e = 0 := by simp [extendZero, he]
      rw [this, norm_zero]; exact mul_nonneg hC.le hρ
  have ha : ‖a‖ ≤ Clog * ρ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hρ)).mpr fun f => ?_
    have := hAe f.1
    simpa [extendZero, f.2, a] using this
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => ent (K.q i (expField (t • extendZero X a))))
    (f' := fun t => fderiv ℝ (chartSU (K.q i) X (expField (t • extendZero X a))) 0 a)
    (s := Set.Icc (0 : ℝ) 1) (C := K.Cq 1 * (Clog * ρ))
    (fun t ht => (ray_deriv K F hexp i X hX a (Clog * ρ) hAe hsmall t ht.1 ht.2).1.hasDerivWithinAt)
    (fun t ht => ((ray_deriv K F hexp i X hX a (Clog * ρ) hAe hsmall t ht.1 ht.2).2).trans
      (mul_le_mul_of_nonneg_left ha hCq))
    (convex_Icc 0 1) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h1 : K.q i (expField ((1 : ℝ) • extendZero X a)) = K.q i V := by
    refine K.q_local i _ _ fun e he => ?_
    have heX : e ∈ X := Lib.Misc.mem_ballLinks_of_ldist e i _ he
    have : extendZero X a e = lg (V e) := by simp [extendZero, heX, a]
    simp [expField, this, (hlg (V e)).1]
  have h0 : K.q i (expField ((0 : ℝ) • extendZero X a)) = K.q i 1 := by
    rw [zero_smul, expField_zero]
  beta_reduce at hmv
  simp only [sub_zero, norm_one, mul_one] at hmv
  rw [h1, h0] at hmv
  exact hmv

end YMFlow.M1.CubeGauge
