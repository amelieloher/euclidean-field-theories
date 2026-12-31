module

public import SigmaModel.Proofs.Step.LowKernels.KernelEstimates
public import SigmaModel.Proofs.Exp.BondTerms.FineGeometry

/-! Midpoint cuts and weighted errors for LowKernelRows (L2044–L2048). -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical FormalContraction BondTerms ObsTorus
open scoped Matrix

private theorem plane_dist_sub (x y : Lattice) :
    Periods.plane.dist x y = euclNorm (x - y) := by
  rw [plane_dist_eq, ← euclNorm_neg, neg_sub]

private theorem base_eq (g : StepGrid) (Y : Lattice) :
    Periods.plane.blockBase g Periods.plane Y = g.mat *ᵥ Y := by
  simp [Periods.blockBase, Periods.siteOf, Periods.plane]

private theorem fineM_place_base {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (edgePlace e) (g.coarsePlace f) ≤
      euclNorm (e.1 - g.mat *ᵥ f.1) + 2 * g.side := by
  rw [edgePlace_eq, coarsePlace_form, placeDist]
  have h := double_offset_le e.1 (g.mat *ᵥ f.1) (unitStep e.2)
    (g.twiceCentre + g.mat *ᵥ unitStep f.2)
  rw [norm_unit] at h
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  linarith [coarse_offset_le hg f.2]

private theorem place_cut {I J : Type} {d p : I → J → ℝ} {A : I → J → ℝ}
    {a B l s : ℝ} (ha : 0 < a) (hl : 0 < l)
    (h : KernelLe d (2 * a) A B B) (hp : ∀ i j, p i j ≤ l * (d i j + 4)) :
    KernelLe d a (fun i j => (if p i j ≤ s then A i j else 0) - A i j)
      (B * Real.exp (-a * (s / l - 4))) (B * Real.exp (-a * (s / l - 4))) := by
  apply discard_weighted ha.le h
  intro i j hij
  have hlt : s < l * (d i j + 4) := (lt_of_not_ge hij).trans_le (hp i j)
  have := (div_lt_iff₀ hl).mpr (by simpa [mul_comm] using hlt)
  linarith

/-- The four cut kernels have a common weighted tail bound in the distances of SmallOn. -/
theorem cut_tail {g : StepGrid} (hg : g.IsLawful) {O : StepOps Lattice Lattice}
    {a B s : ℝ} (ha : 0 < a) (h : O.SmallOn g Periods.plane Periods.plane (2 * a) B) :
    ((O.cut g s).sub O).SmallOn g Periods.plane Periods.plane a
      (B * Real.exp (-a * (s / g.side - 4))) := by
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hl' : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hB : 0 ≤ B := (tsum_nonneg (fun _ => by positivity)).trans (h.cov.1 0).2
  have hzero {I J : Type} (d : I → J → ℝ) :
      KernelLe d a (fun _ _ => 0)
        (B * Real.exp (-a * (s / g.side - 4))) (B * Real.exp (-a * (s / g.side - 4))) := by
    constructor <;> intro i <;> exact ⟨by simp, by simp; positivity⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [StepOps.sub, StepOps.cut] using hzero Periods.plane.dist
  · simpa [StepOps.sub, StepOps.cut] using hzero
      (fun x Y => Periods.plane.dist x (Periods.plane.blockBase g Periods.plane Y))
  · simpa [StepOps.sub, StepOps.cut] using hzero
      (fun Y x => Periods.plane.dist (Periods.plane.blockBase g Periods.plane Y) x)
  · exact place_cut ha hl h.root (fun e f => by
      rw [plane_dist_sub]
      exact (fineRoot_place_le hg e f).trans (by gcongr; norm_num))
  · exact place_cut ha hl h.root' (fun e f => by
      rw [plane_dist_sub]
      exact (root_place_le hg e f).trans (by gcongr; norm_num))
  · apply place_cut ha hl h.isoM
    intro ρ r
    cases ρ with
    | inl ρ =>
      simp only [Sum.elim_inl, rowSite, base_eq, plane_dist_sub]
      have hb := fineM_place_base hg ρ.2 r.2
      have hn := euclNorm_nonneg (ρ.2.1 - g.mat *ᵥ r.2.1)
      nlinarith only [hb, hl', hl, mul_nonneg (sub_nonneg.mpr hl') hn]
    | inr Y =>
      simp only [Sum.elim_inr, rowSite, base_eq, plane_dist_sub, ← Matrix.mulVec_sub,
        norm_mat hg]
      have hb := coarseM_place_le hg Y r.2
      have hn := euclNorm_nonneg (Y - r.2.1)
      nlinarith only [hb, hl', hl, mul_nonneg (sub_nonneg.mpr hl') hn,
        mul_nonneg (sub_nonneg.mpr hl') (mul_nonneg hl.le hn)]
  · exact place_cut ha hl h.isoN (fun h r => by
      rw [plane_dist_sub]
      exact (defect_place_le hg h r).trans (by
        change (g.side : ℝ) * (euclNorm (defectBase h - rowSite r) + 2) ≤
          g.side * (euclNorm (defectBase h - rowSite r) + 4)
        gcongr; norm_num))

end SigmaModel.LowKernelEstimates
