module

public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Step.FormalContraction.Square
public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Proofs.Obs.EdgeLift.Geometry
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! # Locality of the restoration mask (L2079, L2133).

The bond-base estimate is adapted from sigma-model,
`SigmaModel/Proofs/Exp/WeightSplit/Mask.lean`.
-/

public section

namespace SigmaModel.ChangeBoundsProof
open Classical LocSiteSums FormalContraction
open ObsTorus

private theorem base_le_mid (a b : Lattice) (i j : Fin 2) :
    euclNorm (b - a) ≤ bondDist (toPlane a, i) (toPlane b, j) + 1 := by
  have hn : euclNorm (b - a) ≤ |((b - a) 0 : ℝ)| + |((b - a) 1 : ℝ)| := by
    rw [euclNorm, Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_abs (((b - a) 0 : ℝ)), sq_abs (((b - a) 1 : ℝ)),
        mul_nonneg (abs_nonneg (((b - a) 0 : ℝ))) (abs_nonneg (((b - a) 1 : ℝ)))]
  refine hn.trans ?_
  have hcoord (k : Fin 2) :
      |(b k : ℝ) - a k| ≤
        |(a k : ℝ) - b k + ((if i = k then 1 else 0) -
          if j = k then 1 else 0) / 2| + 1 / 2 := by
    let d : ℝ := ((if i = k then 1 else 0) - if j = k then 1 else 0) / 2
    have hd : |d| ≤ 1 / 2 := by
      dsimp [d]
      split <;> split <;> norm_num
    rw [abs_sub_comm]
    calc
      _ = |((a k : ℝ) - b k + d) - d| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl hd)
  change |((b 0 - a 0 : ℤ) : ℝ)| + |((b 1 - a 1 : ℤ) : ℝ)| ≤
    |((a 0 - b 0 : ℤ) : ℝ) + ((if i = 0 then 1 else 0) -
      if j = 0 then 1 else 0) / 2| +
    |((a 1 - b 1 : ℤ) : ℝ) + ((if i = 1 then 1 else 0) -
      if j = 1 then 1 else 0) / 2| + 1
  push_cast
  linarith [hcoord 0, hcoord 1]

/-- Sites of a bond close to an incident bond are inside the restoration ball. -/
theorem mask_sites (Y : Lattice) (e f : EdgeOf Lattice) {ρ : ℝ}
    (he : e.1 = Y ∨ Periods.plane.tip e = Y)
    (hf : bondDist (toPlane e.1, e.2) (toPlane f.1, f.2) ≤ ρ) :
    euclNorm (f.1 - Y) ≤ ρ + 2 ∧ euclNorm (Periods.plane.tip f - Y) ≤ ρ + 3 := by
  have h₀ : euclNorm (e.1 - Y) ≤ 1 := by
    rcases he with h | h
    · simp [h, euclNorm]
    · change e.1 + unitStep e.2 = Y at h
      rw [← h, show e.1 - (e.1 + unitStep e.2) = -unitStep e.2 by abel,
        euclNorm_neg, norm_units]
  have h₁ : euclNorm (f.1 - e.1) ≤ ρ + 1 :=
    (base_le_mid _ _ _ _).trans (by linarith)
  have h₂ : euclNorm (f.1 - Y) ≤ ρ + 2 := by
    have h := ObsEdgeLift.euclNorm_triangle (f.1 - e.1) (e.1 - Y)
    rw [show f.1 - e.1 + (e.1 - Y) = f.1 - Y by abel] at h
    linarith
  refine ⟨h₂, ?_⟩
  change euclNorm (f.1 + unitStep f.2 - Y) ≤ ρ + 3
  have h := ObsEdgeLift.euclNorm_triangle (f.1 - Y) (unitStep f.2)
  rw [norm_units, show f.1 - Y + unitStep f.2 = f.1 + unitStep f.2 - Y by abel] at h
  linarith

private theorem turned_ball (Y x : Lattice) (M : ℕ) (γ : Bool × Bool × Bool)
    (hx : euclNorm (x - Y) ≤ M) :
    Y + symMap γ (x - Y) ∈ Periods.plane.ball M Y := by
  have h : euclNorm (Y + symMap γ (x - Y) - Y) ≤ M := by
    simpa [sym_norm] using hx
  simpa [Periods.ball, Periods.plane] using (Tools.mem_plane_ball Y _ M).mpr h

private theorem sym_add (γ : Bool × Bool × Bool) (x y : Lattice) :
    symMap γ (x + y) = symMap γ x + symMap γ y := by
  obtain ⟨a,b,c⟩ := γ
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [symMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private theorem sym_unit (γ : Bool × Bool × Bool) (i : Fin 2) :
    ∃ j : Fin 2, symMap γ (unitStep i) = unitStep j ∨
      symMap γ (unitStep i) = -unitStep j := by
  obtain ⟨a,b,c⟩ := γ
  fin_cases i <;> cases a <;> cases b <;> cases c <;> decide

private theorem turned_adj (Y x : Lattice) (i : Fin 2) (γ : Bool × Bool × Bool) :
    Periods.plane.Adj (Y + symMap γ (x - Y))
      (Y + symMap γ (x + unitStep i - Y)) := by
  obtain ⟨j, hj | hj⟩ := sym_unit γ i
  · refine ⟨j, Or.inl ?_⟩
    change _ = _ + unitStep j
    rw [show x + unitStep i - Y = x - Y + unitStep i by abel, sym_add, hj]
    abel
  · refine ⟨j, Or.inr ?_⟩
    change _ = _ + unitStep j
    rw [show x + unitStep i - Y = x - Y + unitStep i by abel, sym_add, hj]
    abel

/-- Every chord of adjacent sites in the test ball is short when the ball is short. -/
theorem short_of_adj {G : Type} [AddCommGroup G] (T : Periods G)
    {n : ℕ} {u : ℝ} {P : Finset G} {V : Config G n}
    (h : T.Short u (T.bondsIn P) V) {x y : G} (hx : x ∈ P) (hy : y ∈ P)
    (ha : T.Adj x y) : ‖(V y : Amb n) - V x‖ ≤ u := by
  classical
  obtain ⟨i, hi | hi⟩ := ha
  · have hmem : (x, i) ∈ T.bondsIn P := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, (show x + T.step i ∈ P by rwa [← hi])⟩
    simpa [Periods.diff, Periods.tip, ← hi] using h (x,i) hmem
  · have hmem : (y, i) ∈ T.bondsIn P := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, (show y + T.step i ∈ P by rwa [← hi])⟩
    rw [norm_sub_rev]
    simpa [Periods.diff, Periods.tip, ← hi] using h (y,i) hmem

theorem mask_turn_geometry {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (Y : Lattice) (e : EdgeOf Lattice) (γ : Bool × Bool × Bool)
    (hR : 0 < R.geom.rStar) (hu : 0 < R.u)
    (hM : R.geom.rStar * Real.log (2 / R.u) + 3 ≤ R.M)
    (he : e.1 = Y ∨ Periods.plane.tip e = Y) :
    let F := fun V : Config Lattice n =>
      Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) e
    DependsOn F (Periods.plane.ball R.M Y : Set Lattice) ∧
    ∀ V, Periods.plane.Short R.u (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V →
      F V = 1 := by
  let ρ := R.geom.rStar * Real.log (2 / R.u)
  have hd (f : Bond 0) :
      bondDist (Periods.plane.liftBond e) f =
        bondDist (toPlane e.1, e.2) (toPlane (toLattice f.1), f.2) := by
    have hf : toPlane (toLattice f.1) = f.1 := by rcases f.1 with ⟨x,y⟩; rfl
    simp [Periods.liftBond, Periods.plane, hf]
  have hfar (V : Config Lattice n) (f : Bond 0)
      (hf : ¬ bondDist (Periods.plane.liftBond e) f ≤ ρ) :
      ‖bondDiff (Periods.plane.extend (Restoration.turned γ Y V)) f‖ ≤
        R.u * Real.exp (bondDist (Periods.plane.liftBond e) f / R.geom.rStar) := by
    have hh : Real.log (2 / R.u) ≤ bondDist (Periods.plane.liftBond e) f / R.geom.rStar :=
      (le_div_iff₀ hR).mpr (by simpa [ρ, mul_comm] using (lt_of_not_ge hf).le)
    calc
      _ ≤ 2 := plane_chord_le_two _ _
      _ = R.u * Real.exp (Real.log (2 / R.u)) := by
        rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hu.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hu.le
  have hnear (f : Bond 0) (hf : bondDist (Periods.plane.liftBond e) f ≤ ρ) :
      Y + symMap γ (toLattice f.1 - Y) ∈ Periods.plane.ball R.M Y ∧
      Y + symMap γ (toLattice f.tip - Y) ∈ Periods.plane.ball R.M Y := by
    rw [hd] at hf
    have h := mask_sites Y e (toLattice f.1, f.2) he hf
    have ht : toLattice f.tip = Periods.plane.tip (toLattice f.1, f.2) := by
      rw [Bond.tip, toLattice_add, toLattice_step]
      rfl
    refine ⟨turned_ball _ _ _ _ (h.1.trans ?_), turned_ball _ _ _ _ ?_⟩
    · dsimp [ρ] at *; linarith
    · rw [ht]; exact h.2.trans hM
  refine ⟨?_, ?_⟩
  · intro V W hVW
    change Periods.plane.mask _ _ _ _ = Periods.plane.mask _ _ _ _
    unfold Periods.mask
    have heq : (∀ f : Bond 0, ‖bondDiff (Periods.plane.extend
        (Restoration.turned γ Y V)) f‖ ≤
          R.u * Real.exp (bondDist (Periods.plane.liftBond e) f / R.geom.rStar)) ↔
        (∀ f : Bond 0, ‖bondDiff (Periods.plane.extend
          (Restoration.turned γ Y W)) f‖ ≤
          R.u * Real.exp (bondDist (Periods.plane.liftBond e) f / R.geom.rStar)) := by
      apply forall_congr'
      intro f
      by_cases hf : bondDist (Periods.plane.liftBond e) f ≤ ρ
      · obtain ⟨hb, ht⟩ := hnear f hf
        simp only [bondDiff, Periods.extend, Periods.plane, AddMonoidHom.id_apply,
          Restoration.turned, hVW _ hb, hVW _ ht]
      · exact iff_of_true (hfar V f hf) (hfar W f hf)
    rw [heq]
  · intro V hV
    unfold Periods.mask
    apply ite_eq_left
    intro f
    by_cases hf : bondDist (Periods.plane.liftBond e) f ≤ ρ
    · obtain ⟨hb, ht⟩ := hnear f hf
      have ha := turned_adj Y (toLattice f.1) f.2 γ
      have htip : toLattice f.tip = toLattice f.1 + unitStep f.2 := by
        rw [Bond.tip, toLattice_add, toLattice_step]
      rw [← htip] at ha
      have hh := short_of_adj Periods.plane hV hb ht ha
      refine hh.trans ?_
      exact le_mul_of_one_le_right hu.le (Real.one_le_exp
        (div_nonneg (by unfold bondDist; positivity) hR.le))
    · exact hfar V f hf

end SigmaModel.ChangeBoundsProof
