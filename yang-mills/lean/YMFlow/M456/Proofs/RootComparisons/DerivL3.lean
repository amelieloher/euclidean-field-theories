module

public import YMFlow.M456.Proofs.RootComparisons.DerivGrad
public import YMFlow.M456.Proofs.RootComparisons.Curl
public import YMFlow.M456.Proofs.RootComparisons.Hess
import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: (e.rootderivative) in `L³`

The gradient is measurable in the field (its coordinates are derivatives along lines of continuous functions),
and the pointwise bound with Hölder (`L³ ≤ L⁶`) and the `L⁶` bounds of the plaquette and of the links of `p`
gives the `L³` bound.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow YMFlow.M456 MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal

variable {N : ℕ} {L : ℕ+}

theorem continuous_phi_line (z : Pt (Torus L)) (r : ℕ) (p : Plaq (Torus L)) (ξ : Lie N)
    (A : Field (Torus L) (Lie N)) :
    Continuous fun U : Field (Torus L) (SU N) => Fpxi z r p ξ (expMul A (rootedField z r U)) := by
  unfold Fpxi
  have h1 : Continuous fun U : Field (Torus L) (SU N) =>
      hol (rootedField z r (expMul A (rootedField z r U))) p :=
    (YMFlow.Lib.Misc.continuous_hol p).comp
      ((YMFlow.Lib.Graphs.continuous_rootedField z r).comp
        ((continuous_expMul A).comp (YMFlow.Lib.Graphs.continuous_rootedField z r)))
  exact (YMFlow.Lib.Taylor.skewCLM.continuous.comp (continuous_subtype_val.comp h1)).inner continuous_const

theorem measurable_gradCoord {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq1 : InCube 0 r q.1) (ξ : Lie N) (ε'' : Link (Torus L)) (Y : Lie N) :
    Measurable fun U : Field (Torus L) (SU N) => fderiv ℝ (fun X : Lie N =>
      Fpxi z r (plaqAt z q) ξ (expMul (atLink ε'' X) (rootedField z r U))) 0 Y := by
  refine YMFlow.Lib.Taylor.measurable_of_hasDerivAt
    (q := fun U (t : ℝ) => Fpxi z r (plaqAt z q) ξ (expMul (atLink ε'' (t • Y)) (rootedField z r U)))
    (fun t => (continuous_phi_line z r _ ξ _).measurable) (fun U => ?_)
  have := (differentiableAt_phi hL z hq1 ξ ε'' (rootedField z r U)).hasFDerivAt.comp_hasDerivAt_of_eq
    (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).smul_const Y) (by simp)
  rw [one_smul] at this
  exact this

theorem norm_eq_sqrt_coord (v : Lie N) : ‖v‖ = Real.sqrt (∑ a, inner ℝ v (lieBasis N a) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq,
    ← (lieBasis N).sum_inner_mul_inner v v]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, real_inner_comm (lieBasis N a) v]

theorem measurable_rootderiv {r : ℕ} (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq1 : InCube 0 r q.1) (ξ : Lie N) (e' : Link ℤ) (σ : ℝ) :
    Measurable fun U : Field (Torus L) (SU N) =>
      ‖lieGrad (Fpxi z r (plaqAt z q) ξ) (rootedField z r U) (linkAt z e') - σ • ξ‖ := by
  have e : (fun U : Field (Torus L) (SU N) =>
      ‖lieGrad (Fpxi z r (plaqAt z q) ξ) (rootedField z r U) (linkAt z e') - σ • ξ‖) =
      fun U => Real.sqrt (∑ a, (fderiv ℝ (fun X : Lie N =>
        Fpxi z r (plaqAt z q) ξ (expMul (atLink (linkAt z e') X) (rootedField z r U))) 0 (lieBasis N a) -
          σ * inner ℝ ξ (lieBasis N a)) ^ 2) := by
    funext U
    rw [norm_eq_sqrt_coord]
    simp only [inner_sub_left, inner_lieGrad, real_inner_smul_left]
  rw [e]
  exact (Finset.measurable_sum _ fun a _ =>
    ((measurable_gradCoord hL z hq1 ξ (linkAt z e') (lieBasis N a)).sub measurable_const).pow_const 2).sqrt

/-- The pointwise majorant of (e.rootderivative) in terms of `|U(p)|` and the links of `p` in the tree gauge. -/
theorem rootderiv_maj (hN : 0 < N) (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hT : Sixth.TreeClaims N) {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq : PlaqWithin (InCube 0 r) q) {e' : Link ℤ} (he' : InBox r e') (a : LieIdx N)
    (U : Field (Torus L) (SU N)) :
    ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U) (linkAt z e') -
        curlTest q e' • lieBasis N a‖ ≤
      Cpr N * N * ((8 * r + 1) * absSU (hol U (plaqAt z q)) +
        2 * ∑ k, absSU (rootedField z r U (linkAt z (q.links k)))) := by
  have h := rootderiv_pointwise hT hr hL z hq he' ((lieBasis N).orthonormal.1 a) U
  rw [YMFlow.Lib.Taylor.norm_sub_one_eq hN, absSU_hol_rooted hconj] at h
  have e : ∑ k, ‖Lib.SUChart.mat (rootedField z r U ((plaqAt z q).links k)) - 1‖ =
      Real.sqrt N * ∑ k, absSU (rootedField z r U (linkAt z (q.links k))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [plaqAt_links, YMFlow.Lib.Taylor.norm_sub_one_eq hN]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  calc Cpr N * Real.sqrt N * ((8 * r + 1) * (Real.sqrt N * absSU (hol U (plaqAt z q))) +
        2 * (Real.sqrt N * ∑ k, absSU (rootedField z r U (linkAt z (q.links k)))))
      = Cpr N * (Real.sqrt N * Real.sqrt N) * ((8 * r + 1) * absSU (hol U (plaqAt z q)) +
        2 * ∑ k, absSU (rootedField z r U (linkAt z (q.links k)))) := by ring
    _ = _ := by rw [hs]

/-- (e.rootderivative) in `L³`. -/
theorem rootderiv_L3 (hN : 0 < N) (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    (hT : Sixth.TreeClaims N) {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < (L : ℕ)) (z : Pt (Torus L)) {q : Plaq ℤ}
    (hq : PlaqWithin (InCube 0 r) q) {e' : Link ℤ} (he' : InBox r e') (a : LieIdx N) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hp : LpLe μ 6 (fun U => absSU (hol U (plaqAt z q))) B)
    (hl : ∀ f : Link ℤ, InBox r f → LpLe μ 6 (fun U => absSU (rootedField z r U (linkAt z f))) B') :
    LpLe μ 3 (fun U => ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U) (linkAt z e') -
        curlTest q e' • lieBasis N a‖)
      (Cpr N * N * ((8 * r + 1) * B + 8 * B')) := by
  refine ⟨(measurable_rootderiv hL z (hq 0).1 _ e' _).aestronglyMeasurable, ?_⟩
  set c := Cpr N * N
  have hc : 0 ≤ c := mul_nonneg Cpr_nonneg (Nat.cast_nonneg N)
  set A1 : Field (Torus L) (SU N) → ℝ := fun U => (8 * r + 1) * absSU (hol U (plaqAt z q))
  set S : Field (Torus L) (SU N) → ℝ := fun U => ∑ k, absSU (rootedField z r U (linkAt z (q.links k)))
  have hS := eLpNorm_fsum_le (μ := μ) (p := 6) (by norm_num)
    (fun (k : Fin 4) U => absSU (rootedField z r U (linkAt z (q.links k))))
    (fun k => (hl _ (hq k)).1) (fun k => (hl _ (hq k)).2)
  have hA1m : AEStronglyMeasurable A1 μ := hp.1.const_mul _
  have hS2m : AEStronglyMeasurable (fun U => 2 * S U) μ := hS.1.const_mul _
  have hgm : AEStronglyMeasurable (fun U => c * (A1 U + 2 * S U)) μ := (hA1m.add hS2m).const_mul _
  have h1 : eLpNorm (fun U => ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U)
      (linkAt z e') - curlTest q e' • lieBasis N a‖) 3 μ ≤ eLpNorm (fun U => c * (A1 U + 2 * S U)) 3 μ :=
    eLpNorm_le_of_le fun U => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact rootderiv_maj hN hconj hT hr hL z hq he' a U
  have h2 := eLpNorm_le_of_exp_le (μ := μ) (p := 3) (q := 6) (by norm_num) hgm
  have h3 := eLpNorm_const_mul_le (μ := μ) (p := 6) c fun U => A1 U + 2 * S U
  have h4 := eLpNorm_add_le (p := 6) hA1m hS2m (by norm_num)
  have h5 := eLpNorm_const_mul_le (μ := μ) (p := 6) (8 * r + 1) fun U => absSU (hol U (plaqAt z q))
  have h6 := eLpNorm_const_mul_le (μ := μ) (p := 6) 2 S
  refine h1.trans (h2.trans (h3.trans ?_))
  rw [abs_of_nonneg hc]
  have h7 : eLpNorm (fun U => A1 U + 2 * S U) 6 μ ≤
      ENNReal.ofReal (8 * r + 1) * ENNReal.ofReal B + ENNReal.ofReal 2 * (4 * ENNReal.ofReal B') := by
    refine h4.trans (add_le_add ?_ ?_)
    · refine h5.trans ?_
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_right hp.2 _
    · refine h6.trans ?_
      rw [abs_of_nonneg (by norm_num)]
      refine mul_le_mul_right (hS.2.trans (le_of_eq ?_)) _
      simp
  refine (mul_le_mul_right h7 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hc]
  congr 1
  ring

end YMFlow.M456.Proofs.RootComparisons
