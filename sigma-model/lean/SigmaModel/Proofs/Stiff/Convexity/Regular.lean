module

public import SigmaModel.Proofs.Stiff.Convexity.Blocks
public import SigmaModel.Proofs.Stiff.Convexity.Spin
public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets
public import SigmaModel.Proofs.Spin.Auxiliary.ChartJets

/-!
# The regular potential of the conditional integral

P2:L2465–2472, L2528–2536. The potential is a smooth function of the truncated coordinates
plus the precision quadratic form, and its remainder is the one read by `ConditionalTaylor`.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Filter Set SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology Matrix

variable {g : Grid} {d : ℕ}

/-- One field with its frame, and the domain facts which make the potential smooth. -/
structure Setup (g : Grid) (d : ℕ) where
  D : ConditionalData g d
  V : Config g.Y (d+1)
  e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)
  predict_ne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0
  perp : ∀ x a, inner ℝ (D.pred V x) (e x a) = 0
  tau_pos : 0 < D.tests.τ
  tau_lt : D.tests.τ < 1
  smoothU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  domain : ∀ z, ∃ q : Config g.X (d+1), (∀ x, (q x : Amb (d+1)) = D.q V (fun x => e x) z x) ∧
    q ∈ chart D.tests.τ ∧ ∀ Y, g.mean D.φ q Y ≠ 0

namespace Setup

variable (S : Setup g d)

/-- The frame in the form used by the definitions. -/
@[expose] def E : Frame d g.X := fun x => S.e x

theorem norm_pred (x : g.X) : ‖S.D.pred S.V x‖ = 1 := by
  change ‖‖g.predict S.D.φ S.D.incoming.K S.V x‖⁻¹ •
    g.predict S.D.φ S.D.incoming.K S.V x‖ = 1
  rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (S.predict_ne x))]

/-- The truncated coordinates of all sites. -/
@[expose] noncomputable def cutMap (z : EuclidCoords g.X d) : g.X → Amb d :=
  fun x => cutCoord S.D.trunc S.D.tests.τ (siteL x z)

/-- The predicted directions for ambient coarse variables. -/
@[expose] noncomputable def predAt (p : g.Y → Amb (d+1)) (x : g.X) : Amb (d+1) :=
  hat (∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (p Y))

/-- The transported frame for ambient coarse variables. -/
@[expose] noncomputable def frameAt (p : g.Y → Amb (d+1)) (x : g.X) (w : Amb d) : Amb (d+1) :=
  transport (S.D.pred S.V x) (S.predAt p x) (S.e x w)

/-- The spins for ambient coarse variables and truncated coordinates. -/
@[expose] noncomputable def spinMap (r : (g.Y → Amb (d+1)) × (g.X → Amb d)) :
    g.X → Amb (d+1) :=
  fun x => Real.sqrt (1 - ‖r.2 x‖ ^ 2) • S.predAt r.1 x + S.frameAt r.1 x (r.2 x)

/-- The potential without the quadratic form, on ambient coarse variables. -/
@[expose] noncomputable def outer (r : (g.Y → Amb (d+1)) × (g.X → Amb d)) : ℝ :=
  normalizedExtension S.D.incoming.U (S.spinMap r) +
    (∑ Y, ‖hat (r.1 Y) - hat (∑ x, g.Q S.D.φ Y x • hat (S.spinMap r x))‖ ^ 2 / 2) -
    (∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y *
      inner ℝ (S.frameAt r.1 x (r.2 x)) (S.frameAt r.1 y (r.2 y))) / 2 +
    (∑ x, Real.log (1 - ‖r.2 x‖ ^ 2)) / (2 * S.D.b)

/-- The coarse field as an ambient point. -/
@[expose] def base : g.Y → Amb (d+1) := fun Y => (S.V Y : Amb (d+1))

theorem predAt_base (x : g.X) : S.predAt S.base x = S.D.pred S.V x := by
  unfold predAt base
  simp only [CompactMinimumTools.hat_coe]
  rfl

theorem frameAt_base (x : g.X) (w : Amb d) : S.frameAt S.base x w = S.e x w := by
  rw [frameAt, predAt_base, transport, S.perp x w, zero_div, zero_smul, sub_zero]

theorem spinMap_base (z : EuclidCoords g.X d) (x : g.X) :
    S.spinMap (S.base, S.cutMap z) x = S.D.q S.V S.E z x := by
  simp only [spinMap, predAt_base, frameAt_base]
  rfl

theorem norm_cutMap (z : EuclidCoords g.X d) (x : g.X) : ‖S.cutMap z x‖ ≤ S.D.tests.τ/16 :=
  norm_cut_le _ S.tau_pos _

theorem quad_eq (w : g.X → Amb d) :
    S.D.quad S.E w = (∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y *
      inner ℝ (S.e x (w x)) (S.e y (w y))) / 2 := rfl

/-- The potential is the outer function of the truncated coordinates plus the form. -/
theorem W_eq (z : EuclidCoords g.X d) :
    S.D.W S.V S.E z = S.outer (S.base, S.cutMap z) + S.D.quad S.E (euclidSite z) := by
  obtain ⟨q, hq, _, _⟩ := S.domain z
  have hspin : S.spinMap (S.base, S.cutMap z) = fun x => (q x : Amb (d+1)) := by
    funext x
    rw [spinMap_base, hq]
    rfl
  have hQ : S.D.q S.V S.E z = fun x => (q x : Amb (d+1)) := funext fun x => (hq x).symm
  have h1 : normalizedExtension (fun q => S.D.incoming.U q + g.Wzero S.D.φ q S.V)
      (S.D.q S.V S.E z) = S.D.incoming.U q + g.Wzero S.D.φ q S.V := by
    rw [hQ]
    exact CompactLocalCentres.normalizedExtension_coe _ q
  have h2 : (∑ Y, ‖hat (S.base Y) -
      hat (∑ x, g.Q S.D.φ Y x • hat (S.spinMap (S.base, S.cutMap z) x))‖ ^ 2 / 2) =
      g.Wzero S.D.φ q S.V := by
    unfold Grid.Wzero Grid.noiseChord Grid.mean
    rw [hspin]
    simp only [base, CompactMinimumTools.hat_coe]
  have h3 : (∑ x, ∑ y, g.A S.D.φ S.D.incoming.K x y *
      inner ℝ (S.frameAt S.base x (S.cutMap z x)) (S.frameAt S.base y (S.cutMap z y))) / 2 =
      S.D.quad S.E (S.cutMap z) := by
    simp only [frameAt_base]
    rfl
  unfold outer
  rw [h2, h3, hspin, CompactLocalCentres.normalizedExtension_coe]
  unfold ConditionalData.W
  change normalizedExtension _ (S.D.q S.V S.E z) + S.D.quad S.E (euclidSite z) -
    S.D.quad S.E (S.cutMap z) +
    (∑ x, Real.log (1 - ‖S.cutMap z x‖ ^ 2)) / (2 * S.D.b) = _
  rw [h1]
  ring

theorem predAt_contDiffAt (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p => S.predAt p x) S.base := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : g.Y → Amb (d+1) =>
      ∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (p Y)) S.base := by
    refine ContDiffAt.sum fun Y _ => ContDiffAt.const_smul _ ?_
    have h : ContDiffAt ℝ (⊤ : ℕ∞) hat (S.base Y) :=
      CompactMinimumTools.hat_contDiffAt (ne_zero_of_mem_unit_sphere (S.V Y))
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : g.Y → Amb (d+1) => p Y) S.base :=
      contDiffAt_apply ℝ (Amb (d+1)) Y S.base
    exact ContDiffAt.comp (f := fun p : g.Y → Amb (d+1) => p Y) S.base h hp
  have h2 : (∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (S.base Y)) =
      g.predict S.D.φ S.D.incoming.K S.V x := by
    simp only [base, CompactMinimumTools.hat_coe]
    rfl
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) hat
      (∑ Y, g.P S.D.φ S.D.incoming.K x Y • hat (S.base Y)) := by
    rw [h2]
    exact CompactMinimumTools.hat_contDiffAt (S.predict_ne x)
  exact h3.comp S.base h1

end Setup

end SigmaModel.ConditionalConvexity
