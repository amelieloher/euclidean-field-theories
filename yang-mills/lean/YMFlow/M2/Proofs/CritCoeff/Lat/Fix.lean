module
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import YMFlow.M2.Proofs.CritCoeff.Loc.Log
public import YMFlow.Defs.Deriv
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Torus
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import YMFlow.Defs.LocalTerms
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Critical.Critical02
import YMFlow.Lib.Critical.Critical05

/-!
# The data of the contraction on a lattice

`FlatData`: at the flat field the gradient vanishes and the second derivative is a scalar kernel `M` with an exponentially
decaying inverse `Γ` and a positive lower bound. The constants are the same for all lattices. Then the gradient is the
data of a contraction (`FixData`), in the variables `(A,(a,B))` and in the variables `(A,B)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁}

/-- The family at the flat field: the gradient vanishes, the second derivative has a bounded inverse `Γ` and a
positive lower bound. -/
structure FlatData (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (L : Lib.Critical.Lat R Rc) (G cM : ℝ)
    (Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) : Prop where
  grad0 : ∀ e, (Lib.Critical.latFam K W D.KJ D.CQ L).gradAt e 0 = 0
  G_nonneg : 0 ≤ G
  norm_Γ : ‖Γ‖ ≤ G
  left : Γ.comp (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad 0) = ContinuousLinearMap.id ℝ _
  right : (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad 0).comp Γ = ContinuousLinearMap.id ℝ _
  pos : ∀ (s : Finset L.Fr) (A : L.Fr → Lie N), cM * ∑ e ∈ s, ‖A e‖ ^ 2 ≤
    ∑ e ∈ s, ∑ e' ∈ s, inner ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).hk 0 e' e (A e)) (A e')

section

variable {D : Lib.Critical.JetC K h} {L : Lib.Critical.Lat R Rc} {G cM : ℝ} {Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)}

theorem latFam_grad_zero (F : FlatData K W D L G cM Γ) : (Lib.Critical.latFam K W D.KJ D.CQ L).grad 0 = 0 := by
  ext1; funext e
  rw [(Lib.Critical.latFam_good K W D L).grad_apply (Lib.Critical.zero_mem D L), F.grad0]
  rfl

/-- **The contraction data** for the gradient in the variables `(A,(a,B))`. -/
theorem FlatData.fix2 (F : FlatData K W D L G cM Γ) : Lib.Critical.FixData (Lib.Critical.latFam K W D.KJ D.CQ L).grad D.ρ (Lib.Critical.gM K W D 1) (Lib.Critical.gM K W D 2) G Γ := by
  have hT := Lib.Critical.latFam_good K W D L
  have hb := hT.grad_bound (Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg)
    fun k e => (Lib.Critical.latFam_sum W D.KJ_nonneg D.CQ_nonneg L k e).2
  exact ⟨D.ρ_pos, hT.grad_smooth.1, fun z hz => hb z hz 1, fun z hz => hb z hz 2, latFam_grad_zero F,
    F.G_nonneg, F.norm_Γ, F.left, F.right⟩

/-- **The contraction data** in the variables `(A,B)`. -/
theorem FlatData.fix1 (F : FlatData K W D L G cM Γ) : Lib.Critical.FixData (Lib.Critical.gAB K W D L) D.ρ (Lib.Critical.gM K W D 1) (Lib.Critical.gM K W D 2) G Γ := by
  have F2 := F.fix2
  have hn : ‖(L.emb N : _ →L[ℝ] L.ZP N)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, Lib.Critical.norm_emb]
  have hit : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : Lib.Critical.FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞) D.ρ,
      ‖iteratedFDeriv ℝ k (Lib.Critical.gAB K W D L) z‖ ≤ ‖iteratedFDeriv ℝ k (Lib.Critical.latFam K W D.KJ D.CQ L).grad (L.emb N z)‖ :=
    fun k z hz => Lib.Critical.norm_iter_comp_clm_le hn ((F2.contDiffAt (Lib.Critical.emb_mem hz)).of_le (by exact_mod_cast le_top))
  have h0 : Lib.Critical.dx (Lib.Critical.gAB K W D L) 0 = Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad 0 := by
    rw [Lib.Critical.dx_gAB (Metric.mem_ball_self D.ρ_pos), map_zero]
  refine ⟨D.ρ_pos, F2.smooth.comp (L.emb N).contDiff.contDiffOn fun z hz => Lib.Critical.emb_mem hz,
    fun z hz => (hit 1 z hz).trans (F2.d1 _ (Lib.Critical.emb_mem hz)), fun z hz => (hit 2 z hz).trans (F2.d2 _ (Lib.Critical.emb_mem hz)), ?_,
    F2.G_nonneg, F2.norm_Γ, by rw [h0]; exact F2.left, by rw [h0]; exact F2.right⟩
  show (Lib.Critical.latFam K W D.KJ D.CQ L).grad (L.emb N 0) = 0
  rw [map_zero, F2.zero]

/-! ## The radii -/

/-- The constraints on the radii, the same for all lattices. -/
structure Rad (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (G cM r ρB : ℝ) : Prop where
  r_pos : 0 < r
  ρB_pos : 0 < ρB
  lt : 2 * r + ρB < D.ρ
  contr : G * (Lib.Critical.gM K W D 2 * (2 * r + ρB)) ≤ 1 / 2
  small : G * (Lib.Critical.gM K W D 1 * ρB) ≤ r / 4
  pos : Lib.Critical.decM K W D.KJ D.CQ 3 * (2 * r + ρB) ≤ cM / 2
  contr3 : G * (Lib.Critical.decM K W D.KJ D.CQ 3 * (2 * r + ρB)) ≤ 1 / 2

theorem exists_rad (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) {G cM : ℝ} (hG : 0 ≤ G)
    (hcM : 0 < cM) : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ K.δ₀ / 16 ∧ ∀ r, 0 < r → r ≤ c₀ → ∃ ρB, Rad K W D G cM r ρB := by
  have h1 := Lib.Critical.gM_nonneg K W D 1
  have h2 := Lib.Critical.gM_nonneg K W D 2
  have h3 := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 3
  set M₁ := Lib.Critical.gM K W D 1
  set M₂ := Lib.Critical.gM K W D 2
  set M₃ := Lib.Critical.decM K W D.KJ D.CQ 3
  have hδ := K.δ₀_pos
  have hρ := D.ρ_pos
  have p2 : 0 < 6 * (G * M₂ + 1) := by positivity
  have p3 : 0 < 6 * (M₃ + 1) := by positivity
  have p1 : 0 < 4 * (G * M₁ + 1) := by positivity
  have p4 : 0 < G + 1 := by linarith
  set cM' := min cM (1 / (G + 1))
  have q0 : 0 < cM' := lt_min hcM (by positivity)
  have q1 : cM' ≤ cM := min_le_left _ _
  have q2 : (G + 1) * cM' ≤ 1 := by
    have := min_le_right cM (1 / (G + 1))
    rw [le_div_iff₀ p4] at this; linarith
  refine ⟨min (min (D.ρ / 6) (1 / (6 * (G * M₂ + 1)))) (min (cM' / (6 * (M₃ + 1))) (K.δ₀ / 16)),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)),
    (min_le_right _ _).trans (min_le_right _ _), fun r hr hrc => ?_⟩
  have a1 : r ≤ D.ρ / 6 := hrc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : r ≤ 1 / (6 * (G * M₂ + 1)) := hrc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : r ≤ cM' / (6 * (M₃ + 1)) := hrc.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [le_div_iff₀ p2] at a2
  rw [le_div_iff₀ p3] at a3
  have b0 : 0 < r / (4 * (G * M₁ + 1)) := by positivity
  have b1 : r / (4 * (G * M₁ + 1)) ≤ r := div_le_self hr.le (by nlinarith [mul_nonneg hG h1])
  have b2 : r / (4 * (G * M₁ + 1)) * (4 * (G * M₁ + 1)) = r := by field_simp
  set ρB := r / (4 * (G * M₁ + 1))
  have b3 : 2 * r + ρB ≤ 3 * r := by linarith
  refine ⟨ρB, hr, b0, by linarith, ?_, ?_, ?_, ?_⟩
  · calc G * (M₂ * (2 * r + ρB)) ≤ G * (M₂ * (3 * r)) := by gcongr
      _ ≤ 1 / 2 := by nlinarith
  · nlinarith
  · calc M₃ * (2 * r + ρB) ≤ M₃ * (3 * r) := by gcongr
      _ ≤ cM / 2 := by nlinarith
  · have t1 : M₃ * (3 * r) ≤ cM' / 2 := by nlinarith
    calc G * (M₃ * (2 * r + ρB)) ≤ G * (M₃ * (3 * r)) := by gcongr
      _ ≤ G * (cM' / 2) := by gcongr
      _ ≤ 1 / 2 := by nlinarith

theorem Rad.radii {r ρB : ℝ} (F : FlatData K W D L G cM Γ) (hr : Rad K W D G cM r ρB) : Lib.Critical.FixData.Radii (F.fix1) r ρB :=
  ⟨hr.r_pos, hr.ρB_pos, hr.lt, hr.contr, hr.small⟩

end

end YMFlow.M2.Proofs.CritCoeff
