module

public import SigmaModel.Statements.Loc.Filling
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Bg.Complex.Basic.McShane
public import Mathlib.Analysis.Normed.Group.AddCircle

/-! Periodic Euclidean extension for `LocFillFeasible`, L2830-L2839. -/

public section

namespace SigmaModel.LocFeasible

abbrev ContinuousTorus (v w : ℕ) := AddCircle (v : ℝ) × AddCircle (w : ℝ)

@[expose] noncomputable def torusDist {v w : ℕ} (a b : ContinuousTorus v w) : ℝ :=
  dist a.1 b.1 + dist a.2 b.2

theorem torusDist_self {v w : ℕ} (a : ContinuousTorus v w) : torusDist a a = 0 := by
  simp [torusDist]

theorem torusDist_symm {v w : ℕ} (a b : ContinuousTorus v w) :
    torusDist a b = torusDist b a := by
  simp only [torusDist, dist_comm b.1 a.1, dist_comm b.2 a.2]

theorem torusDist_triangle {v w : ℕ} (a b c : ContinuousTorus v w) :
    torusDist a c ≤ torusDist a b + torusDist b c := by
  unfold torusDist
  linarith [dist_triangle a.1 b.1 c.1, dist_triangle a.2 b.2 c.2]

@[expose] def torusPoint {v w : ℕ} (x y : ℝ) : ContinuousTorus v w := (x, y)

@[expose] def sitePoint {v w : ℕ} (x : Site v w) : ContinuousTorus v w :=
  torusPoint (x.1.val : ℝ) (x.2.val : ℝ)

private theorem circle_short_lift (v : ℕ) (x y : ℤ) :
    ∃ z : ℤ, (z : ZMod v) = (y : ZMod v) - (x : ZMod v) ∧
      (z.natAbs : ℝ) = dist ((x : ℝ) : AddCircle (v : ℝ)) ((y : ℝ) : AddCircle (v : ℝ)) := by
  let k := round ((v : ℝ)⁻¹ * ((y : ℝ) - (x : ℝ)))
  let z := y - x - k * (v : ℤ)
  refine ⟨z, by simp [z], ?_⟩
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  have hz : (z.natAbs : ℝ) = |(z : ℝ)| := calc
    _ = (((z.natAbs : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]
    _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]
  rw [hz]
  push_cast [z]
  rfl

theorem graphDist_le_torusDist {v w : ℕ} [NeZero v] [NeZero w] (x y : Site v w) :
    ((Periods.square v w).graphDist x y : ℝ) ≤ torusDist (sitePoint x) (sitePoint y) := by
  obtain ⟨a, ha, hda⟩ := circle_short_lift v x.1.val y.1.val
  obtain ⟨b, hb, hdb⟩ := circle_short_lift w x.2.val y.2.val
  let z : Lattice := ![a, b]
  have hz : (Periods.square v w).proj z = y - x := by
    apply Prod.ext
    · simpa [Periods.square, z] using ha
    · simpa [Periods.square, z] using hb
  have hd := ObsLoads.graphDist_le (Periods.square v w) hz
  calc
    _ ≤ ((stepNorm z : ℕ) : ℝ) := by exact_mod_cast hd
    _ = _ := by
      simpa [stepNorm, z, torusDist, sitePoint, torusPoint] using congrArg₂ (· + ·) hda hdb

private theorem circle_dist_le (p x y : ℝ) :
    dist (x : AddCircle p) (y : AddCircle p) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, QuotientAddGroup.norm_eq_infDist]
  calc
    _ ≤ dist (0 : ℝ) (x - y) := Metric.infDist_le_dist_of_mem (by rfl)
    _ = _ := by rw [dist_comm, Real.dist_eq, sub_zero]

theorem torusDist_points {v w : ℕ} (x y x' y' : ℝ) :
    torusDist (torusPoint (v := v) (w := w) x y) (torusPoint x' y') ≤
      |x - x'| + |y - y'| :=
  add_le_add (circle_dist_le _ _ _) (circle_dist_le _ _ _)

theorem torusDist_nonneg {v w : ℕ} (a b : ContinuousTorus v w) : 0 ≤ torusDist a b :=
  add_nonneg dist_nonneg dist_nonneg

theorem exists_torus_extension {v w n : ℕ} [NeZero v] [NeZero w]
    (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) (B : Set (Site v w)) (q : Config (Site v w) n)
    (hq : ∀ x ∈ B, ∀ y ∈ B,
      ‖(q x : Amb n) - q y‖ ≤ k * (Periods.square v w).graphDist x y) :
    ∃ F : ContinuousTorus v w → Amb n,
      (∀ x ∈ B, F (sitePoint x) = q x) ∧
      ∀ x y, ‖F x - F y‖ ≤ (n : ℝ) * k * torusDist x y := by
  classical
  let S := sitePoint '' B
  have hcoord (i : Fin n) : ∃ f : ContinuousTorus v w → ℝ,
      (∀ x ∈ B, f (sitePoint x) = (q x : Amb n) i) ∧
      ∀ x y, |f x - f y| ≤ k * torusDist x y := by
    let g (p : ContinuousTorus v w) := if h : p ∈ S then
      (q (Classical.choose h) : Amb n) i else 0
    have hg (x : Site v w) (hx : x ∈ B) : g (sitePoint x) = (q x : Amb n) i := by
      have hh : sitePoint x ∈ S := ⟨x, hx, rfl⟩
      have he := (Classical.choose_spec hh).2
      have hbound := hq _ (Classical.choose_spec hh).1 x hx
      have hd := graphDist_le_torusDist (Classical.choose hh) x
      rw [he, torusDist_self] at hd
      have hz : ‖(q (Classical.choose hh) : Amb n) - q x‖ = 0 := by
        refine le_antisymm (hbound.trans ?_) (norm_nonneg _)
        simpa using mul_le_mul_of_nonneg_left hd hk
      have hqx := sub_eq_zero.mp (norm_eq_zero.mp hz)
      simp only [g, dite_eq_left hh, hqx]
    obtain ⟨f, hf, hd⟩ := Bg.McShane.proof torusDist torusDist_self torusDist_symm
      torusDist_triangle S g k hk (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [hg x hx, hg y hy]
        calc
          _ ≤ ‖(q x : Amb n) - q y‖ := PiLp.norm_apply_le _ i
          _ ≤ k * _ := (hq x hx y hy).trans
            (mul_le_mul_of_nonneg_left (graphDist_le_torusDist x y) hk))
    exact ⟨f, fun x hx => (hf _ ⟨x, hx, rfl⟩).trans (hg x hx), hd⟩
  choose f hf hd using hcoord
  let F (x : ContinuousTorus v w) : Amb n := WithLp.toLp 2 (fun i => f i x)
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    ext i
    exact hf i x hx
  intro x y
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := mul_nonneg hk (torusDist_nonneg x y)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by simpa [mul_assoc] using mul_nonneg (Nat.cast_nonneg n) hD, ?_⟩
  calc
    _ ≤ ∑ _i : Fin n, (k * torusDist x y) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hd i x y
      rw [← Real.norm_eq_abs] at hi
      exact pow_le_pow_left₀ (norm_nonneg _) hi 2
    _ = (n : ℝ) * (k * torusDist x y) ^ 2 := by simp
    _ ≤ _ := by
      have hnD : k * torusDist x y ≤ (n : ℝ) * (k * torusDist x y) := by
        simpa using mul_le_mul_of_nonneg_right hn' hD
      calc
        _ = ((n : ℝ) * (k * torusDist x y)) * (k * torusDist x y) := by ring
        _ ≤ ((n : ℝ) * (k * torusDist x y)) * ((n : ℝ) * (k * torusDist x y)) :=
          mul_le_mul_of_nonneg_left hnD (by positivity)
        _ = _ := by ring

end SigmaModel.LocFeasible
