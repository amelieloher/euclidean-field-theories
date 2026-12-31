module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Statements.Compact.Geometry
public import SigmaModel.Proofs.Loc.Score.GoodGeometry
public import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-!
# Local centres on retracted squares (P2:L1080)

A retraction into a square preserves the short-bond chart, and agrees
with the original configuration on the inscribed graph ball.
-/

public section

open SigmaModel.Compact
open Set Filter
open scoped Topology

namespace SigmaModel.CompactLocalCentres

variable {n R : ℕ} [NeZero R]

omit [NeZero R] in
theorem mem_ball_of_dist_le (x y : Site R R) (r : ℕ) (h : siteDist x y ≤ r) :
    y ∈ ball x r := by
  rw [SquareTorus.siteDist_comm] at h
  let a := (y.1 - x.1).valMinAbs
  let b := (y.2 - x.2).valMinAbs
  have hab : a.natAbs + b.natAbs ≤ r := h
  have ha : -(r : ℤ) ≤ a ∧ a ≤ r := by omega
  have hb : -(r : ℤ) ≤ b ∧ b ≤ r := by omega
  let i := (a + r).toNat
  let j := (b + r).toNat
  have hi : i < 2 * r + 1 := by omega
  have hj : j < 2 * r + 1 := by omega
  have hi' : (i : ℤ) = a + r := Int.toNat_of_nonneg (by omega)
  have hj' : (j : ℤ) = b + r := Int.toNat_of_nonneg (by omega)
  unfold ball square
  refine Finset.mem_image.mpr ⟨(i, j), ?_, ?_⟩
  · simp [hi, hj]
  · apply Prod.ext
    · change x.1 - (r : ZMod R) + (i : ZMod R) = y.1
      have hh := congrArg (fun z : ℤ => (z : ZMod R)) hi'
      simp only [Int.cast_add, Int.cast_natCast, a, ZMod.coe_valMinAbs] at hh
      rw [hh]
      abel
    · change x.2 - (r : ZMod R) + (j : ZMod R) = y.2
      have hh := congrArg (fun z : ℤ => (z : ZMod R)) hj'
      simp only [Int.cast_add, Int.cast_natCast, b, ZMod.coe_valMinAbs] at hh
      rw [hh]
      abel

theorem chart_pullback_of_adjacent {R' : ℕ} [NeZero R']
    (f : Site R' R' → Site R R)
    (hf : ∀ y μ, siteDist (f y) (f (y + step R' R' μ)) ≤ 1)
    {τ : ℝ} (q : Config (Site R R) n) (hq : q ∈ chart τ) :
    q ∘ f ∈ chart τ := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_max_image Finset.univ
    (chord q) (Finset.univ_nonempty : (Finset.univ : Finset (Bond R)).Nonempty)
  let u := chord q e
  have hu : 0 ≤ u := norm_nonneg _
  have hut : u < τ := hq e
  intro b
  let T := Periods.square R R
  have hbd : ∀ e : EdgeOf (Site R R), ‖T.diff q e‖ ≤ u := by
    intro e
    rw [SquareTorus.diff_eq]
    simpa [bondDiff, chord, u, norm_sub_rev] using he e (Finset.mem_univ e)
  have hdist : T.graphDist (f b.1) (f b.tip) ≤ 1 := by
    rw [SquareTorus.graphDist_eq]
    exact hf b.1 b.2
  have hc := LocScore.chord_of_shortBonds T q
    (o := f b.1) (x := f b.1) (y := f b.tip) (r := 1)
    (fun e _ => hbd e) (by simpa [ObsLoads.graphDist_self] using hdist)
  have hdc : (T.graphDist (f b.1) (f b.tip) : ℝ) ≤ 1 := by exact_mod_cast hdist
  calc
    chord (q ∘ f) b = ‖(q (f b.tip) : Amb n) - q (f b.1)‖ := norm_sub_rev _ _
    _ ≤ (T.graphDist (f b.1) (f b.tip) : ℝ) * u := hc
    _ ≤ u := by nlinarith
    _ < τ := hut

end SigmaModel.CompactLocalCentres
