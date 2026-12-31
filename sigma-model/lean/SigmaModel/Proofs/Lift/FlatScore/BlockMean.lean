module

public import SigmaModel.Statements.Lift.Chart
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-!
# Block means in the flat score

The regular-grid observation in L3892 uses the mean branch as long as the mean
length is at least three quarters. The folded averaging matrix gives that same
mean in parent coordinates.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

open LocDerivative

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]

omit [Fintype G] [Fintype H] in
theorem blockOf_siteOf {g : StepGrid} (hg : g.IsLawful) (T : Periods G) (U : Periods H)
    (hTU : T.IsCoarse g U) (j : H) {k : Lattice} (hk : k ∈ g.block) :
    T.blockOf g U (T.siteOf g U j k) = j := by
  let x := T.siteOf g U j k
  have he : T.proj (T.lift x - (g.mat *ᵥ U.lift j + k)) = 0 := by
    rw [map_sub, T.proj_lift]
    exact sub_self x
  obtain ⟨p, hp, hpeq⟩ := (hTU _).mp he
  have hx : T.lift x = k + g.mat *ᵥ (U.lift j + p) := by
    rw [Matrix.mulVec_add, ← hpeq]
    abel
  change U.proj (g.index (T.lift x)) = j
  rw [hx, hg.index_add, (ObsFold.mem_block hg k).mp hk, zero_add, map_add, U.proj_lift, hp,
    add_zero]

omit [Fintype G] [Fintype H] in
open Classical in
private theorem avg_fold_apply {g : StepGrid} (hg : g.IsLawful)
    (T : Periods G) (U : Periods H) (Y : H) (x : G) :
    foldKernel U.lift T.proj g.avg Y x =
      ∑ k ∈ g.block, if x = T.siteOf g U Y k then g.weight k else 0 := by
  let W : Set Lattice := {v | T.proj v = x}
  let e : Lattice ≃ Lattice := Equiv.addLeft (g.mat *ᵥ U.lift Y)
  change (∑' v : W, g.avg (U.lift Y) v) = _
  rw [tsum_subtype, ← e.tsum_eq]
  have he (k : Lattice) : W.indicator (g.avg (U.lift Y)) (e k) =
      if x = T.siteOf g U Y k then g.weight k else 0 := by
    have h : e k ∈ W ↔ x = T.siteOf g U Y k := by
      simp [W, e, Periods.siteOf, eq_comm]
    have hval : g.avg (U.lift Y) (e k) = g.weight k := by
      simp [e, StepGrid.avg]
    simp only [Set.indicator, h, hval]
  simp only [he]
  refine tsum_eq_sum fun k hk => ?_
  have hz : g.index k ≠ 0 := fun h => hk ((ObsFold.mem_block hg k).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hz]

omit [Fintype H] in
theorem weightedMean_eq {n : ℕ} {g : StepGrid} (hg : g.IsLawful)
    (T : Periods G) (U : Periods H) (j : H) (f : G → Amb n) :
    (∑ x, foldKernel U.lift T.proj g.avg j x • f x) =
      g.mean (fun k => f (T.siteOf g U j k)) := by
  classical
  simp only [avg_fold_apply hg, Finset.sum_smul, StepGrid.mean]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_smul]

theorem cost_mean {n : ℕ} (hn : 0 < n) {g : StepGrid} (X : TorusChain)
    (b : ℝ) (pole : Sph n) (q : Config (X.Grp 0) n) (V : Config (X.Grp 1) n)
    (hm : ∀ j, 3 / 4 ≤ ‖g.mean (fun k => (q ((X.per 0).siteOf g (X.per 1) j k) : Amb n))‖) :
    -Real.log (X.locTransition (fun _ => g) (fun _ => b) 0 q V) =
      (∑ _ : X.Grp 1, (-Real.log (noiseScale b pole) - b)) +
      ∑ j, b * (1 - inner ℝ (V j : Amb n) (LocDerivative.meanDir
        (g.mean (fun k => (q ((X.per 0).siteOf g (X.per 1) j k) : Amb n))))) := by
  classical
  let m := fun j => g.mean (fun k => (q ((X.per 0).siteOf g (X.per 1) j k) : Amb n))
  have hnoise := noiseScale_pos hn b pole
  have hblock (j : X.Grp 1) :
      g.blockKernel b (fun k => (q ((X.per 0).siteOf g (X.per 1) j k) : Amb n)) (V j) =
        noiseScale b pole * Real.exp (b * inner ℝ (V j : Amb n) (LocDerivative.meanDir (m j))) := by
    rw [blockKernel_eq_branches g b pole _ (fun _ _ => by simp) _ (by simp)
      (fun s hs => ite_eq_left hs)]
    have hsel : selector ‖m j‖ = 1 := by
      unfold selector
      rw [ite_eq_right (by linarith [hm j]), ite_eq_left (hm j)]
    change noiseScale b pole * (selector ‖m j‖ * _ + (1 - selector ‖m j‖) * _) = _
    rw [hsel, one_mul, sub_self, zero_mul, add_zero]
  simp only [TorusChain.locTransition, hblock]
  rw [Real.log_prod (fun j _ => mul_ne_zero hnoise.ne' (Real.exp_pos _).ne')]
  simp only [Real.log_mul hnoise.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [← Finset.sum_neg_distrib]
  calc
    _ = ∑ j : X.Grp 1, ((-Real.log (noiseScale b pole) - b) +
        b * (1 - inner ℝ (V j : Amb n) (LocDerivative.meanDir (m j)))) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_add_distrib

end SigmaModel.LiftFlatScore
