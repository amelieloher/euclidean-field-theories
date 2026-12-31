module

public import SigmaModel.Proofs.Exp.ReferenceWindows.Geometry
public import SigmaModel.Proofs.Obs.Energy.Geometry
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-!
# Support of the precision for FreeReferenceWindows
The midpoint truncation at L1206–L1208 gives finite support for the precision at L1241.
-/

public section

open scoped Matrix

namespace SigmaModel.ExpReferenceWindows

open ObsTorus

private theorem norm_unit (i : Fin 2) : euclNorm (unitStep i) = 1 := by
  fin_cases i <;> norm_num [euclNorm, unitStep, Pi.single_apply]

private theorem root_support {g : StepGrid} {O : StepOps Lattice Lattice} {s : ℝ}
    {e f : EdgeOf Lattice} (h : (O.cut g s).root e f ≠ 0) :
    euclNorm (e.1 - f.1) ≤ s + 1 := by
  classical
  have hmid : euclNorm (edgePlace e - edgePlace f) / 2 ≤ s := by
    simpa only [StepOps.cut, placeDist] using (by
      by_contra hn
      exact h (ite_eq_right hn) :
      euclNorm (edgePlace e - edgePlace f) / 2 ≤ s)
  have he : 2 • (e.1 - f.1) = edgePlace e - edgePlace f + (unitStep f.2 - unitStep e.2) := by
    ext i
    simp [edgePlace]
    ring
  have hbase := euclNorm_add_le (edgePlace e - edgePlace f) (unitStep f.2 - unitStep e.2)
  rw [← he, euclNorm_double] at hbase
  have htip := euclNorm_add_le (unitStep f.2) (-unitStep e.2)
  rw [euclNorm_neg, norm_unit, norm_unit, ← sub_eq_add_neg] at htip
  linarith

private theorem grad_support {e : EdgeOf Lattice} {x : Lattice}
    (h : gradKer unitStep e x ≠ 0) : euclNorm (e.1 - x) ≤ 1 := by
  rcases ObsEnergy.gradKer_ne_zero h with rfl | rfl
  · simp [euclNorm]
  · rw [show e.1 - (e.1 + unitStep e.2) = -unitStep e.2 by abel, euclNorm_neg, norm_unit]

private theorem row_support {g : StepGrid} {O : StepOps Lattice Lattice} {s c₀ : ℝ}
    (hs : 0 ≤ s) {r : RowOf Lattice} {x : Lattice}
    (h : rowKer unitStep c₀ (O.cut g s).root r x ≠ 0) :
    euclNorm (r.2.1 - x) ≤ s + 2 := by
  classical
  unfold rowKer at h
  split_ifs at h
  · exact (grad_support (right_ne_zero_of_mul h)).trans (by linarith)
  · have hex : ∃ f, (O.cut g s).root r.2 f * gradKer unitStep f x ≠ 0 := by
      by_contra! hz
      exact h ((tsum_congr hz).trans tsum_zero)
    obtain ⟨f, hf⟩ := hex
    have he := euclNorm_add_le (r.2.1 - f.1) (f.1 - x)
    rw [sub_add_sub_cancel] at he
    have h₁ := root_support (left_ne_zero_of_mul hf)
    have h₂ := grad_support (right_ne_zero_of_mul hf)
    exact he.trans (by linarith)

private theorem avg_support {g : StepGrid} (hg : g.IsLawful) {Y x : Lattice}
    (h : g.avg Y x ≠ 0) : euclNorm (x - g.mat *ᵥ Y) ≤ 2 * g.side := by
  have hi : g.index x = Y := by
    by_contra hn
    exact h (ObsFold.avg_eq_zero_of_index_ne hg hn)
  exact ObsEnergy.block_diameter hg (by rw [← hi]; exact
    (ObsGrid.mem_block_iff_index hg _).mp (offset_mem_block hg x))

/-- Two columns of the reference precision can interact only at bounded separation. -/
theorem cut_gram_support {g : StepGrid} (hg : g.IsLawful)
    {O : StepOps Lattice Lattice} {s c₀ : ℝ} (hs : 0 ≤ s) (ha : O.avg = g.avg)
    {x y : Lattice} (h : (O.cut g s).gram unitStep c₀ x y ≠ 0) :
    euclNorm (x - y) ≤ 2 * s + 4 * g.side + 4 := by
  classical
  let D := rowKer unitStep c₀ (O.cut g s).root
  have he : (O.cut g s).avg = g.avg := ha
  rw [StepOps.gram, he] at h
  change (∑' r, D r x * D r y) + (∑' Y, g.avg Y x * g.avg Y y) ≠ 0 at h
  by_contra! hxy
  apply h
  rw [show (∑' r, D r x * D r y) = 0 from ?_,
    show (∑' Y, g.avg Y x * g.avg Y y) = 0 from ?_, add_zero]
  · rw [← tsum_zero (L := SummationFilter.unconditional _)]
    refine tsum_congr fun Y => ?_
    by_contra hn
    have h₁ := avg_support hg (left_ne_zero_of_mul hn)
    have h₂ := avg_support hg (right_ne_zero_of_mul hn)
    have hp := euclNorm_add_le (x - g.mat *ᵥ Y) (-(y - g.mat *ᵥ Y))
    rw [euclNorm_neg, show x - g.mat *ᵥ Y + -(y - g.mat *ᵥ Y) = x - y by abel] at hp
    linarith
  · rw [← tsum_zero (L := SummationFilter.unconditional _)]
    refine tsum_congr fun r => ?_
    by_contra hn
    have h₁ := row_support hs (left_ne_zero_of_mul hn)
    have h₂ := row_support hs (right_ne_zero_of_mul hn)
    have hp := euclNorm_add_le (-(r.2.1 - x)) (r.2.1 - y)
    rw [euclNorm_neg, show -(r.2.1 - x) + (r.2.1 - y) = x - y by abel] at hp
    have hside : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
    linarith

end SigmaModel.ExpReferenceWindows
