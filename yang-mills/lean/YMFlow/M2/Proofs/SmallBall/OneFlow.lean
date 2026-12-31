module

public import YMFlow.M2.Proofs.SmallBall.Assemble
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Basics

/-!
# SmallBall, helper: Lemma 7.6 for one flow and one level, above the threshold

The hypotheses `c1`-`c7` are the inequalities of "`β_m ≥ C̄`" in the variable `u = log β` (they hold for
`u ≥ U₀`); the proof applies them at `u = log β_m` and `u = log β_{m-1}`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ} {ε : ℝ}

/-- The data of the cube gauge of Statement 5.11 for the constant `CG`. -/
@[expose] def CubeGaugeBody (K : Construction N ε) (CG : ℝ) : Prop :=
  ∀ (Lc Lf : ℕ+) (h : (Lf : ℕ) = K.b * Lc) (z : Pt (Torus Lf)) (d : ℕ),
    1 ≤ d → 2 * d < (Lf : ℕ) →
    ∃ gt : Field (Torus Lf) (SU N) → Gauge (Torus Lf) N, Continuous gt ∧
      ∀ (δ : ℝ) (U : Field (Torus Lf) (SU N)), 0 ≤ δ →
        (∀ p : Plaq (Torus Lf), PlaqWithin (CubeGauge.InCornerCube z d) p → absSU (hol U p) ≤ δ) →
        (∀ f ∈ linksWithin (CubeGauge.InCornerCube z d), absSU (gaugeAct (gt U) U f) ≤ 3 * d * δ) ∧
        (CG * d * δ ≤ 1 → ∀ e : Link (Torus Lc),
          (∀ x : Pt (Torus Lf), pdist x (coarsePt h e.1) ≤ (K.R₀ + 2) * K.b →
            CubeGauge.InCornerCube z d x) →
          (∀ ω ω' : Ω Lc, K.Q h U ω e = K.Q h U ω' e) ∧
          (∀ ω ω' : Ω Lc, K.Q h (gaugeAct (gt U) U) ω e = K.Q h (gaugeAct (gt U) U) ω' e) ∧
          ∀ ω : Ω Lc,
            K.Q h (gaugeAct (gt U) U) ω e =
                gt U (coarsePt h e.1) * K.Q h U ω e * (gt U (coarsePt h e.tgt))⁻¹ ∧
              absSU (K.Q h (gaugeAct (gt U) U) ω e) ≤ CG * d * δ)

/-- The numbers of one flow: `α ≤ γ ≤ 2α`, `1 ≤ x ≤ y ≤ 2x`. -/
theorem flow_numbers {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def (m + 1)) {U₀ : ℝ}
    (c1 : ∀ u ≥ U₀, 1 ≤ u) (hα1 : Real.exp U₀ ≤ F.βs (m + 1))
    (hα2 : 2 * (kappa N * Real.log K.b) ≤ F.βs (m + 1)) :
    0 < F.βs (m + 1) ∧ F.βs (m + 1) ≤ F.βs m ∧ F.βs m ≤ 2 * F.βs (m + 1) ∧
      U₀ ≤ Real.log (F.βs (m + 1)) ∧ 1 ≤ Real.log (F.βs (m + 1)) ∧
      Real.log (F.βs (m + 1)) ≤ Real.log (F.βs m) ∧
      Real.log (F.βs m) ≤ 2 * Real.log (F.βs (m + 1)) := by
  have hα0 : 0 < F.βs (m + 1) := lt_of_lt_of_le (Real.exp_pos _) hα1
  have hxU : U₀ ≤ Real.log (F.βs (m + 1)) := (Real.le_log_iff_exp_le hα0).2 hα1
  obtain ⟨hαγ, hγ2⟩ := drift_bounds F m hm hα2
  have hx1 := c1 _ hxU
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hy2 : Real.log (F.βs m) ≤ Real.log 2 + Real.log (F.βs (m + 1)) := by
    rw [← Real.log_mul (by norm_num) hα0.ne']
    exact Real.log_le_log (lt_of_lt_of_le hα0 hαγ) hγ2
  exact ⟨hα0, hαγ, hγ2, hxU, hx1, Real.log_le_log hα0 hαγ, by linarith⟩

/-- `2 d̃ < L_{m}` (Statement 2.13 and the threshold `c2`). -/
theorem side_bound {K : Construction N ε} (hSide : Side.Stmt N ε K) (F : Flow K) (m : ℕ)
    (hm : F.Def (m + 1)) {C₁ x dt D : ℝ} (hx : x = Real.log (F.βs (m + 1)))
    (hα0 : 0 < F.βs (m + 1)) (hαγ : F.βs (m + 1) ≤ F.βs m) (hdt : dt ≤ C₁ * x ^ D)
    (c2 : 2 * C₁ * x ^ D <
      Real.exp ((Real.exp x / 2 - K.βstar - kappa N * Real.log K.b) / kappa N)) :
    2 * dt < ((F.side m : ℕ) : ℝ) := by
  obtain ⟨-, hs1, hs2⟩ := hSide F m hm.prev
  have hκ : 0 < kappa N := by
    unfold kappa
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := K.two_le_N; omega)
    positivity
  have hex : Real.exp x = F.βs (m + 1) := by rw [hx, Real.exp_log hα0]
  have h3 : Real.exp ((Real.exp x / 2 - K.βstar - kappa N * Real.log K.b) / kappa N) ≤
      Real.exp ((F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hκ.le)
    rw [hex]; linarith
  linarith

end YMFlow.M2.Proofs.SmallBall
