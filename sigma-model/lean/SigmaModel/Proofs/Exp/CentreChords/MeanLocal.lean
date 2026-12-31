module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# The centre only reads local rows and windows (L1378–L1384)

Both summations in the centre use finite stencils. Equal free sets near a site determine
its windows, while only the rows through those windows enter the projected source.
-/

public section

namespace SigmaModel.CentreChords

open ObsEnergy

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

theorem covK_far (s : StepState n G G') {x y : G} (h : (X.range : ℝ) < X.T.dist x y) :
    X.covK s.B s.m x y = 0 := by
  classical
  unfold StepOn.covK windowCov
  simp [windowInv, window, not_le_of_gt h, dist_symm X.T y x]

theorem covK_congr (s t : StepState n G G') (x y : G)
    (h : ∀ z, X.T.dist z x ≤ X.range ∨ X.T.dist z y ≤ X.range →
      (z ∈ X.free s.B s.m ↔ z ∈ X.free t.B t.m)) :
    X.covK s.B s.m x y = X.covK t.B t.m x y := by
  classical
  have he (p : G) (hp : ∀ z, X.T.dist z p ≤ X.range →
      (z ∈ X.free s.B s.m ↔ z ∈ X.free t.B t.m)) :
      window X.T.dist (X.free s.B s.m) X.range p =
        window X.T.dist (X.free t.B t.m) X.range p := by
    ext z
    simp only [window, Finset.mem_filter]
    by_cases hz : X.T.dist z p ≤ X.range
    · simp [hz, hp z hz]
    · simp [hz]
  have hi (a b : G) (hab : window X.T.dist (X.free s.B s.m) X.range b =
      window X.T.dist (X.free t.B t.m) X.range b) :
      windowInv X.prec X.T.dist (X.free s.B s.m) X.range 0 a b =
        windowInv X.prec X.T.dist (X.free t.B t.m) X.range 0 a b := by
    let entry (W : Finset G) : ℝ := if h : a ∈ W ∧ b ∈ W then
        (Matrix.of fun u v : W => X.prec u v + if u = v then (0 : ℝ) else 0)⁻¹
          ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
    exact congrArg entry hab
  unfold StepOn.covK windowCov
  rw [hi x y (he y fun z hz => h z (Or.inr hz)), hi y x (he x fun z hz => h z (Or.inl hz))]

/-- The finite adjoint applied to the affine rows. -/
noncomputable def centreSource (s : StepState n G G') (y : G) : Amb n :=
  ∑ row ∈ X.rows s.B s.m, X.rowK row y • X.affine s row

theorem centreSource_congr (s t : StepState n G G') (y : G)
    (hrows : ∀ row, X.rowK row y ≠ 0 →
      (row ∈ X.rows s.B s.m ↔ row ∈ X.rows t.B t.m) ∧ X.affine s row = X.affine t row) :
    centreSource X s y = centreSource X t y := by
  classical
  unfold centreSource
  let S := (X.rows s.B s.m).filter fun row => X.rowK row y ≠ 0
  let T := (X.rows t.B t.m).filter fun row => X.rowK row y ≠ 0
  have hS : S = T := by
    ext row
    simp only [S, T, Finset.mem_filter]
    exact and_congr_left fun hr => (hrows row hr).1
  have hsum (u : StepState n G G') :
      (∑ row ∈ X.rows u.B u.m, X.rowK row y • X.affine u row) =
        ∑ row ∈ (X.rows u.B u.m).filter (fun row => X.rowK row y ≠ 0),
          X.rowK row y • X.affine u row := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro row _
    by_cases hz : X.rowK row y = 0 <;> simp [hz]
  rw [hsum s, hsum t]
  exact Finset.sum_congr hS fun row hr => by rw [(hrows row (Finset.mem_filter.mp hr).2).2]

theorem mu_congr (s t : StepState n G G') (x : G)
    (hs : x ∈ X.free s.B s.m) (ht : x ∈ X.free t.B t.m)
    (hfree : ∀ y, X.T.dist x y ≤ 2 * X.range →
      (y ∈ X.free s.B s.m ↔ y ∈ X.free t.B t.m))
    (hparent : ∀ y, X.T.dist x y ≤ X.range → X.parent s.V y = X.parent t.V y)
    (hsource : ∀ y, X.T.dist x y ≤ X.range → centreSource X s y = centreSource X t y) :
    X.mu s x = X.mu t x := by
  classical
  have hxx : X.T.dist x x ≤ X.range := by
    have hh := ObsTorus.dist_sub_le X.T (X.T.lift x) (X.T.lift x)
    rw [X.T.proj_lift, sub_self, show euclNorm 0 = 0 by simp [euclNorm]] at hh
    exact hh.trans (Nat.cast_nonneg _)
  have hxp := hparent x hxx
  let W (u : StepState n G G') := (X.free u.B u.m).filter fun y => X.T.dist x y ≤ X.range
  have hW : W s = W t := by
    ext y
    simp only [W, Finset.mem_filter]
    exact and_congr_left fun hy => hfree y (by linarith [Nat.cast_nonneg (α := ℝ) X.range])
  let F (u : StepState n G G') (y : G) :=
    X.covK u.B u.m x y • tang (X.parent u.V y : Amb n) (centreSource X u y)
  have hsum (u : StepState n G G') :
      (∑ y ∈ X.free u.B u.m, F u y) = ∑ y ∈ W u, F u y := by
    dsimp only [W]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : X.T.dist x y ≤ X.range
    · simp [hy]
    · simp [hy, F, covK_far X u (lt_of_not_ge hy)]
  have hm (u : StepState n G G') (hu : x ∈ X.free u.B u.m) :
      X.mu u x = -tang (X.parent u.V x : Amb n) (∑ y ∈ W u, F u y) := by
    rw [StepOn.mu, dite_eq_left hu, tangentMean, ← hsum u]
    simp only [F, centreSource, StepOn.matC, StepOn.matD]
    congr 2
    have he (y : G) : (∑ r : X.rows u.B u.m, X.rowK r y • X.affine u r) =
        ∑ row ∈ X.rows u.B u.m, X.rowK row y • X.affine u row := by
      exact (Finset.sum_subtype (X.rows u.B u.m) (fun _ => Iff.rfl)
        (fun row => X.rowK row y • X.affine u row)).symm
    simp_rw [he]
    exact (Finset.sum_subtype (X.free u.B u.m) (fun _ => Iff.rfl)
      (fun y => X.covK u.B u.m x y • tang (X.parent u.V y : Amb n)
        (∑ row ∈ X.rows u.B u.m, X.rowK row y • X.affine u row))).symm
  rw [hm s hs, hm t ht, hxp]
  congr 2
  refine Finset.sum_congr hW fun y hy => ?_
  have hy' : X.T.dist x y ≤ X.range := (Finset.mem_filter.mp hy).2
  have hc := covK_congr X s t x y fun z hz => hfree z (by
    rcases hz with hz | hz
    · rw [dist_symm X.T z x] at hz
      linarith [Nat.cast_nonneg (α := ℝ) X.range]
    · rw [dist_symm X.T z y] at hz
      linarith [dist_triangle X.T x y z])
  simp only [F, hc, hparent y hy', hsource y hy']

end SigmaModel.CentreChords
