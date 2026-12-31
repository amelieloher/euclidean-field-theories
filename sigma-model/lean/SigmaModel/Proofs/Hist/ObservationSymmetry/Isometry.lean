module

public import SigmaModel.Defs.Moves.Match
public import SigmaModel.Proofs.Compact.LocalCentres.RefOrientation
public import SigmaModel.Proofs.Ends.Geometry

/-!
# The geometry of one symmetry of the reference grid (for `HistoryObservationSymmetry.Stmt`)

P2:L1078–1082, L1864, L2993. Each generator of `Grid.Symmetry` on a regular grid preserves
both distances on the fine and on the coarse torus, commutes with the block index and the
averaging weights, and carries the reference centres and the reference energy.
-/

public section

namespace SigmaModel.HistoryObservationSymmetry

open Compact CompactLocalCentres

/-- What one symmetry `(σ, f)` of the reference grid preserves. -/
structure GridIsometry {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (τ : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (σ : g.Y ≃ g.Y) (f : g.X ≃ g.X) : Prop where
  fine_dist : ∀ x y, siteDist (f x) (f y) = siteDist x y
  fine_max : ∀ x y, siteMaxDist (f x) (f y) = siteMaxDist x y
  coarse_dist : ∀ x y, siteDist (σ x) (σ y) = siteDist x y
  coarse_max : ∀ x y, siteMaxDist (σ x) (σ y) = siteMaxDist x y
  index : ∀ x, g.index (f x) = σ (g.index x)
  weight : ∀ Y x, g.Q φ (σ Y) (f x) = g.Q φ Y x
  centre : ∀ V ∈ chart (4 * τ), ∀ x, S (V ∘ σ) x = S V (f x)
  energy : ∀ q ∈ chart τ, U (q ∘ f) = U q

private theorem valMinAbs_sub_comm {R : ℕ} (a b : ZMod R) :
    (a - b).valMinAbs.natAbs = (b - a).valMinAbs.natAbs := by
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

private theorem translate_dist {R : ℕ} (a : Site R R) {f : Site R R ≃ Site R R}
    (h : ∀ x, f x = x + a) (x y : Site R R) :
    siteDist (f x) (f y) = siteDist x y ∧ siteMaxDist (f x) (f y) = siteMaxDist x y := by
  simp [siteDist, siteMaxDist, h]

private theorem reflect_dist {R : ℕ} (c : ZMod R) {f : Site R R ≃ Site R R}
    (h : ∀ x, f x = (c - x.1, x.2)) (x y : Site R R) :
    siteDist (f x) (f y) = siteDist x y ∧ siteMaxDist (f x) (f y) = siteMaxDist x y := by
  have e : (c - x.1 - (c - y.1)).valMinAbs.natAbs = (x.1 - y.1).valMinAbs.natAbs := by
    rw [sub_sub_sub_cancel_left, valMinAbs_sub_comm]
  simp only [siteDist, siteMaxDist, h, e, and_self]

private theorem swap_dist {R : ℕ} {f : Site R R ≃ Site R R} (h : ∀ x, f x = (x.2, x.1))
    (x y : Site R R) :
    siteDist (f x) (f y) = siteDist x y ∧ siteMaxDist (f x) (f y) = siteMaxDist x y := by
  simp only [siteDist, siteMaxDist, h]
  exact ⟨Nat.add_comm _ _, max_comm _ _⟩

/-- Every generator of `Grid.Symmetry` is a `GridIsometry` of the reference data. -/
theorem gridIsometry {n : ℕ} {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    {φ : ℝ → ℝ} (hφ : IsBump φ) {τ : ℝ}
    {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n}
    (hS : g.ReferenceCentres τ S) (hU : ReferenceSymmetry τ U)
    {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} (h : g.Symmetry σ f) :
    GridIsometry g φ τ U S σ f := by
  rcases h with ⟨a, hσ, hf⟩ | ⟨hσ, hf⟩ | ⟨hσ, hf⟩
  · have hσ' : σ = Equiv.addRight a := Equiv.ext hσ
    have hf' : f = fineTranslate g a := by
      refine Equiv.ext fun x => ?_
      rw [hf]
      simp [fineTranslate]
    have hQ := regular_Q_translate g φ hg hr a
    exact
      { fine_dist := fun x y => (translate_dist _ hf x y).1
        fine_max := fun x y => (translate_dist _ hf x y).2
        coarse_dist := fun x y => (translate_dist _ hσ x y).1
        coarse_max := fun x y => (translate_dist _ hσ x y).2
        index := fun x => by rw [hσ, hf', fineTranslate_index g hg hr]
        weight := fun Y x => by
          rw [hσ', hf']
          exact congrFun (congrFun hQ Y) x
        centre := fun V hV x => by
          rw [show V ∘ σ = fun Y => V (Y + a) from funext fun Y => congrArg V (hσ Y), hf]
          exact hS.1 a V hV x
        energy := fun q hq => by
          rw [show q ∘ f = fun x => q (x + _) from funext fun x => congrArg q (hf x)]
          exact hU.1 _ q hq }
  · have hσ' : σ = coarseReflect g := Equiv.ext hσ
    have hf' : f = fineReflect g := Equiv.ext hf
    have hσ'' : ∀ x, σ x = (0 - x.1, x.2) := fun x => by rw [hσ, zero_sub]
    have hQ := regular_Q_reflect g φ hφ hg hr
    have horient : f = fineOrient g (true, false, false) := by
      refine Equiv.ext fun x => ?_
      rw [hf]
      rfl
    have hcoarse : σ = orientSite g.coarse (true, false, false) := by
      refine Equiv.ext fun x => ?_
      rw [hσ]
      rfl
    exact
      { fine_dist := fun x y => (reflect_dist _ hf x y).1
        fine_max := fun x y => (reflect_dist _ hf x y).2
        coarse_dist := fun x y => (reflect_dist _ hσ'' x y).1
        coarse_max := fun x y => (reflect_dist _ hσ'' x y).2
        index := fun x => by rw [hcoarse, horient, fineOrient_index g hg hr]
        weight := fun Y x => by
          rw [hσ', hf']
          exact congrFun (congrFun hQ Y) x
        centre := fun V hV x => by
          rw [show V ∘ σ = fun Y => V (-Y.1, Y.2) from funext fun Y => congrArg V (hσ Y), hf]
          exact hS.2.1 V hV x
        energy := fun q hq => by
          -- the fine reflection is a reflection followed by a translation
          let c : g.X := ((g.L : ZMod g.fine) - 1, 0)
          have hc : q ∘ Equiv.addRight c ∈ chart τ :=
            chart_pullback_of_adjacent _ (fun y μ => by
              rw [(translate_dist c (f := Equiv.addRight c) (fun _ => rfl) _ _).1]
              exact Bg.PathGeometry.dist_step_le (y, μ)) q hq
          have e : q ∘ f = fun x : g.X => (q ∘ Equiv.addRight c) (-x.1, x.2) := by
            funext x
            refine congrArg q ?_
            rw [hf]
            refine Prod.ext ?_ (add_zero _).symm
            change (g.L : ZMod g.fine) - 1 - x.1 = -x.1 + ((g.L : ZMod g.fine) - 1)
            abel
          rw [e, hU.2.1 _ hc]
          exact hU.1 c q hq }
  · have hσ' : σ = Equiv.prodComm _ _ := Equiv.ext hσ
    have hf' : f = Equiv.prodComm _ _ := Equiv.ext hf
    have hQ := regular_Q_swap g φ
    exact
      { fine_dist := fun x y => (swap_dist hf x y).1
        fine_max := fun x y => (swap_dist hf x y).2
        coarse_dist := fun x y => (swap_dist hσ x y).1
        coarse_max := fun x y => (swap_dist hσ x y).2
        index := fun x => by
          rw [hσ', hf', index_regular g hr, index_regular g hr]
          rfl
        weight := fun Y x => by
          rw [hσ', hf']
          exact congrFun (congrFun hQ Y) x
        centre := fun V hV x => by
          rw [show V ∘ σ = fun Y => V (Y.2, Y.1) from funext fun Y => congrArg V (hσ Y), hf]
          exact hS.2.2 V hV x
        energy := fun q hq => by
          rw [show q ∘ f = fun x => q (x.2, x.1) from funext fun x => congrArg q (hf x)]
          exact hU.2.2 q hq }

end SigmaModel.HistoryObservationSymmetry
