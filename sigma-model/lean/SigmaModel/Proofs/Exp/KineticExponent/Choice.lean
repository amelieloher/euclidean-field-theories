module

public import SigmaModel.Proofs.Exp.KineticExponent.Mask
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.EdgeLift.Forms
import SigmaModel.Proofs.Loc.Score.GoodGeometry

/-!
# The selector in far blocks (L1450, L1495)

The path-sum argument follows sigma-model,
SigmaModel/Proofs/Exp/ProfileSupport/Proof.lean.
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset
open scoped Matrix

private theorem block_diameter {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {n : ℕ} (f : Lattice → Amb n) {u : ℝ} (hu : 0 ≤ u)
    (hshort : ∀ a ∈ g.block, ∀ i, a + unitStep i ∈ g.block →
      ‖f (a + unitStep i) - f a‖ ≤ u) {k j : Lattice} (hk : k ∈ g.block) (hj : j ∈ g.block) :
    ‖f j - f k‖ ≤ A 0 * g.side * u := by
  obtain ⟨m, v, hm, h₀, h₁, hv, hs⟩ := hg.path k hk j hj
  have hforward (a b : Lattice) (ha : a ∈ g.block) (hb : b ∈ g.block)
      (i : Fin 2) (h : b - a = unitStep i) : ‖f b - f a‖ ≤ u := by
    have e : a + unitStep i = b := by rw [← h]; abel
    simpa only [e] using hshort a ha i (e.symm ▸ hb)
  have hback (a b : Lattice) (ha : a ∈ g.block) (hb : b ∈ g.block)
      (i : Fin 2) (h : b - a = -unitStep i) : ‖f b - f a‖ ≤ u := by
    rw [norm_sub_rev]
    exact hforward b a hb ha i (by rw [← neg_sub, h, neg_neg])
  have hstep (r : ℕ) (hr : r < m) : dist (f (v r)) (f (v (r + 1))) ≤ u := by
    rw [dist_eq_norm_sub, norm_sub_rev]
    have ha := hv r hr.le
    have hb := hv (r + 1) hr
    rcases (ObsEdgeLift.stepNorm_eq_one _).mp (hs r hr) with h | h | h | h
    · exact hforward _ _ ha hb 0 h
    · exact hback _ _ ha hb 0 h
    · exact hforward _ _ ha hb 1 h
    · exact hback _ _ ha hb 1 h
  have ht := dist_le_range_sum_dist (f ∘ v) m
  simp only [Function.comp_apply, h₀, h₁, dist_eq_norm_sub] at ht
  rw [norm_sub_rev] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm hu))
  calc
    _ ≤ ∑ _r ∈ Finset.range m, u :=
      sum_le_sum fun r hr => hstep r (mem_range.mp hr)
    _ = _ := by simp

private theorem block_radius {g : StepGrid} (hg : g.IsLawful)
    {k : Lattice} (hk : k ∈ g.block) :
    euclNorm (2 • k - g.twiceCentre) ≤ 2 * (g.side : ℝ) := by
  have hi := (ObsGrid.mem_block_iff_index hg k).mp hk
  have hd := (IndexSpread.proof g hg k k).2.1
  rw [hi] at hd
  have hc (i : Fin 2) : (((2 • k - g.twiceCentre : Lattice) i : ℤ) : ℝ) =
      2 * ((k i : ℝ) - g.centre 0 i) := by
    simp [StepGrid.centre, Pi.sub_apply]
    ring
  have hlen : euclNorm (2 • k - g.twiceCentre) = 2 * g.centreDist k 0 := by
    unfold euclNorm StepGrid.centreDist
    rw [hc 0, hc 1, show ∀ a b : ℝ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2)
      from fun a b => by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem far_block_bond (hg : X.g.IsLawful) (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (Y : G') (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift Y)))
    (k : Lattice) (hk : k ∈ X.g.block) (i : Fin 2) :
    Sum.inl (X.T.siteOf X.g X.T' Y k, i) ∉ s.m := by
  let f : EdgeOf Lattice := (X.g.mat *ᵥ X.T'.lift Y + k, i)
  have hd : placeDist (X.g.blockPlace (X.T'.lift Y)) (edgePlace f) ≤ X.M := by
    have he : X.g.blockPlace (X.T'.lift Y) - edgePlace f =
        -(2 • k - X.g.twiceCentre) - unitStep i := by
      ext a
      simp [StepGrid.blockPlace, edgePlace, f]
      ring
    unfold placeDist
    rw [he, sub_eq_add_neg]
    have ht := ObsTorus.euclNorm_add_le (-(2 • k - X.g.twiceCentre)) (-unitStep i)
    rw [ObsTorus.euclNorm_neg, ObsTorus.euclNorm_neg, ObsEnergy.unit_length] at ht
    linarith [block_radius hg hk]
  have hf : ¬ X.Near s.m 0 (X.T.bondPlace (X.T.projEdge f)) :=
    not_near_transfer X s (a' := X.g.blockPlace (X.T'.lift Y))
      (b' := edgePlace f) ⟨0, map_zero _, by simp⟩ (fine_place_lift X.T f)
      hfar hd (by linarith [Nat.cast_nonneg (α := ℝ) X.M])
  exact fine_unmarked X s (t := 0) (by norm_num) hf

private theorem far_mean [Fintype G] {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hu : 0 < X.u)
    (hs : A₀ 0 * X.g.side * X.u ≤ 1 / 4) (he : X.edges s.B = Finset.univ)
    {act : Finset (EdgeOf G)} {A : G' → Option Lattice} (ht : X.allTests s act A ≠ 0)
    (Y : G') (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift Y))) :
    3 / 4 ≤ ‖X.g.mean (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n))‖ := by
  let f := fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)
  have hshort (k : Lattice) (hk : k ∈ X.g.block) (i : Fin 2)
      (_hi : k + unitStep i ∈ X.g.block) : ‖f (k + unitStep i) - f k‖ ≤ X.u := by
    let e : EdgeOf G := (X.T.siteOf X.g X.T' Y k, i)
    have h := fine_short X s hu ht (e := e) (by rw [he]; exact mem_univ _)
      (far_block_bond X s hg.lawful hM Y hfar k hk i)
    have ht : X.T.tip e = X.T.siteOf X.g X.T' Y (k + unitStep i) := by
      simp [e, Periods.tip, Periods.siteOf, Periods.step, map_add, add_assoc]
    change ‖(s.q (X.T.tip e) : Amb n) - s.q e.1‖ ≤ X.u / 2 at h
    rw [ht] at h
    exact h.trans (by linarith)
  have hk : (0 : Lattice) ∈ X.g.block :=
    (ObsGrid.mem_block_iff_index hg.lawful 0).mpr hg.lawful.origin
  have hmean := LocScore.blockMean_distance_bound X.g hg f (f 0) (fun j hj =>
    block_diameter hg f hu.le hshort hk hj)
  have hn : 3 / 4 ≤ ‖X.g.mean f‖ := by
    have ht := abs_norm_sub_norm_le (X.g.mean f) (f 0)
    have hunit : ‖f 0‖ = 1 := by simp [f]
    rw [hunit] at ht
    linarith [(abs_le.mp ht).1]
  exact hn

private theorem choice_nonzero {act : Finset (EdgeOf G)} {A : G' → Option Lattice}
    (ht : X.allTests s act A ≠ 0) (Y : G') (hY : Y ∈ s.B) :
    X.choiceWeight A s.q Y ≠ 0 := by
  unfold StepOn.allTests at ht
  have h := (prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) Y hY
  exact right_ne_zero_of_mul h

theorem far_choice [Fintype G] {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hu : 0 < X.u)
    (hs : A₀ 0 * X.g.side * X.u ≤ 1 / 4) (he : X.edges s.B = Finset.univ)
    {act : Finset (EdgeOf G)} {A : G' → Option Lattice} (ht : X.allTests s act A ≠ 0)
    (Y : G') (hY : Y ∈ s.B) (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift Y))) :
    A Y = none := by
  let f := fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)
  have hn : 3 / 4 ≤ ‖X.g.mean f‖ := far_mean X s hg hM hu hs he ht Y hfar
  have hsel : selector ‖X.g.mean f‖ = 1 := by
    unfold selector
    rw [ite_eq_right (by linarith : ¬ ‖X.g.mean f‖ ≤ 1 / 2), ite_eq_left hn]
  cases hA : A Y with
  | none => rfl
  | some k =>
    exfalso
    apply choice_nonzero X s ht Y hY
    unfold StepOn.choiceWeight
    change (match A Y with
      | none => selector ‖X.g.mean f‖
      | some k => (1 - selector ‖X.g.mean f‖) * X.g.weight k) = 0
    simp [hA, hsel]

end SigmaModel.KineticExponentIdentity

