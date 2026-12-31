module

public import SigmaModel.Proofs.Stiff.GridStrip.BlockWeight
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Proofs.Pred.FinitePrecision.GridGeometry

/-!
# Sums over the plane sites of a cut grid, block by block (P2:L3253–3256)
The plane sites with a given block index are the sites of one block of the torus. So a sum over
the plane, weighted by a function of the block index, is bounded by the finite block sums.
These are general lemmas on cut grids, used by `GradStripColumns`.
-/

public section

namespace SigmaModel.GradStripColumns

open Compact SigmaModel.Stiff

/-- The sites of one lifted block are the sites of the block of the torus. -/
theorem fibre_hasSum {g : Grid} (hg : g.Legal) (X : Lattice) (F : g.X → ℝ) :
    HasSum (fun x : {x : Lattice // g.liftIndex x = X} =>
        F ((Periods.square g.fine g.fine).proj x.1))
      (∑ u ∈ g.block ((Periods.square g.coarse g.coarse).proj X), F u) := by
  classical
  have hmem (x : {x : Lattice // g.liftIndex x = X}) :
      (Periods.square g.fine g.fine).proj x.1 ∈
        g.block ((Periods.square g.coarse g.coarse).proj X) := by
    simp only [Grid.block, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Pred.Distance.liftIndex_proj, x.2]
  let f (x : {x : Lattice // g.liftIndex x = X}) :
      g.block ((Periods.square g.coarse g.coarse).proj X) := ⟨_, hmem x⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      have h' : (Periods.square g.fine g.fine).proj x = (Periods.square g.fine g.fine).proj y :=
        congrArg Subtype.val h
      have hsmall (j : Fin 2) (hz : ((x j : ℤ) : ZMod g.fine) = ((y j : ℤ) : ZMod g.fine)) :
          x j = y j := by
        have h1 := (GridStrip.liftAxis_eq_iff hg (x j) (X j)).mp (congrFun hx j)
        have h2 := (GridStrip.liftAxis_eq_iff hg (y j) (X j)).mp (congrFun hy j)
        have hw : GridStrip.wd g (X j) < g.fine := by
          have h3 := hg.1
          have h4 := hg.2.1
          have h5 := hg.2.2.1
          have h6 := Nat.mul_le_mul_left g.L h3
          rcases GridStrip.wd_eq g (X j) with h | h <;> omega
        have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
        have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr (by omega))
        omega
      refine Subtype.ext (funext fun j => ?_)
      fin_cases j
      · exact hsmall 0 (congrArg Prod.fst h')
      · exact hsmall 1 (congrArg Prod.snd h')
    · rintro ⟨u, hu⟩
      let T := Periods.square g.fine g.fine
      have hidx : (Periods.square g.coarse g.coarse).proj (g.liftIndex (T.lift u)) =
          (Periods.square g.coarse g.coarse).proj X := by
        rw [Pred.Distance.liftIndex_proj, T.proj_lift]
        simpa only [Grid.block, Finset.mem_filter, Finset.mem_univ, true_and] using hu
      have hdvd (j : Fin 2) : (g.coarse : ℤ) ∣ g.liftIndex (T.lift u) j - X j := by
        have h0 : ((X j : ℤ) : ZMod g.coarse) =
            ((g.liftIndex (T.lift u) j : ℤ) : ZMod g.coarse) := by
          fin_cases j
          · exact (congrArg Prod.fst hidx).symm
          · exact (congrArg Prod.snd hidx).symm
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h0
      choose z hz using hdvd
      have hx : g.liftIndex (T.lift u - g.fine • z) = X := by
        have h := PredFinite.liftIndex_shift g (T.lift u - g.fine • z) z
        rw [sub_add_cancel] at h
        funext j
        have hj := congrFun h j
        simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at hj ⊢
        have := hz j
        linarith
      refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
      change T.proj (T.lift u - g.fine • z) = u
      rw [map_sub, T.proj_lift, PredFinite.square_proj_nsmul, sub_zero]
  have : Fintype {x : Lattice // g.liftIndex x = X} := Fintype.ofBijective
    (fun y => (Equiv.ofBijective f hf).symm y) (Equiv.ofBijective f hf).symm.bijective
  have h := hasSum_fintype (fun x : {x : Lattice // g.liftIndex x = X} =>
    F ((Periods.square g.fine g.fine).proj x.1))
  have he : (∑ x : {x : Lattice // g.liftIndex x = X},
      F ((Periods.square g.fine g.fine).proj x.1)) =
      ∑ u ∈ g.block ((Periods.square g.coarse g.coarse).proj X), F u := by
    rw [← Finset.sum_coe_sort (g.block ((Periods.square g.coarse g.coarse).proj X)) F]
    exact (Equiv.ofBijective f hf).sum_comp (fun u => F u.1)
  rwa [he] at h

/-- A sum over plane sites with a weight of the block index, bounded block by block. -/
theorem sum_by_blocks {g : Grid} (hg : g.Legal) (F : g.X → ℝ) (hF : ∀ u, 0 ≤ F u)
    (w M : Lattice → ℝ) (hw : ∀ X, 0 ≤ w X)
    (hM : ∀ X, (∑ u ∈ g.block ((Periods.square g.coarse g.coarse).proj X), F u) ≤ M X)
    (hs : Summable (fun X => w X * M X)) :
    Summable (fun x => w (g.liftIndex x) * F ((Periods.square g.fine g.fine).proj x)) ∧
      (∑' x, w (g.liftIndex x) * F ((Periods.square g.fine g.fine).proj x)) ≤
        ∑' X, w X * M X := by
  let e := Equiv.sigmaFiberEquiv g.liftIndex
  let h (p : Σ X, {x : Lattice // g.liftIndex x = X}) : ℝ :=
    w p.1 * F ((Periods.square g.fine g.fine).proj p.2.1)
  have hfib (X : Lattice) := (fibre_hasSum hg X F).mul_left (w X)
  have hle (X : Lattice) :
      (∑' x : {x : Lattice // g.liftIndex x = X}, h ⟨X, x⟩) ≤ w X * M X := by
    change (∑' x : {x : Lattice // g.liftIndex x = X},
      w X * F ((Periods.square g.fine g.fine).proj x.1)) ≤ _
    rw [(hfib X).tsum_eq]
    exact mul_le_mul_of_nonneg_left (hM X) (hw X)
  have hsum : Summable (fun X => ∑' x : {x : Lattice // g.liftIndex x = X}, h ⟨X, x⟩) :=
    hs.of_nonneg_of_le (fun X => tsum_nonneg fun x => mul_nonneg (hw X) (hF _)) hle
  have hh : Summable h :=
    (summable_sigma_of_nonneg fun p => mul_nonneg (hw _) (hF _)).mpr
      ⟨fun X => (hfib X).summable, hsum⟩
  have he : (fun x => w (g.liftIndex x) * F ((Periods.square g.fine g.fine).proj x)) ∘ e = h := by
    funext p
    change w (g.liftIndex p.2.1) * F ((Periods.square g.fine g.fine).proj p.2.1) =
      w p.1 * F ((Periods.square g.fine g.fine).proj p.2.1)
    rw [p.2.2]
  refine ⟨e.summable_iff.mp (he ▸ hh), ?_⟩
  rw [← e.tsum_eq]
  change (∑' p, ((fun x => w (g.liftIndex x) * F ((Periods.square g.fine g.fine).proj x)) ∘ e) p)
    ≤ _
  rw [he, hh.tsum_sigma]
  exact hsum.tsum_le_tsum hle hs

end SigmaModel.GradStripColumns

end
