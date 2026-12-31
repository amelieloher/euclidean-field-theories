module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Running.Derivative
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S7.Scaled.TreeFlow
import Phi44Eps.Proofs.S7.Scaled.TreeSeries
import Phi44Eps.Proofs.S7.Scaled.Weights
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Linearity of the jump generator on the remainders

The cumulant weights are bounded by their mass on pinned configurations.
The tree weights are bounded using the profile of mass one. These bounds
justify taking the sums in the generator of the difference at line 1897.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Scaled

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

public theorem shape_bounded (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ x : Fin (2 * n) → Site, ‖shapeWeight ε g lam R x‖ ≤ C := by
  let V := signedCumulant (ι := Fin (2 * n)) (cutLaw ε g lam R 0)
  have hsum : Summable fun z : PinnedFamily Site (2 * n) => V z.1 :=
    (FlowRunning.summable_sums hp hR hχ hn).1
  refine ⟨‖prefactor ε g lam n R‖ * (∑' z : PinnedFamily Site (2 * n), ‖V z.1‖), fun x => ?_⟩
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  let z : PinnedFamily Site (2 * n) := ⟨fun i => x i - x i₀, fun i hi => sub_eq_zero.2 (congrArg x (Fin.ext hi))⟩
  have he : V x = V z.1 := by
    have ht := cumulant_translate hp hR z.1 (x i₀)
    rw [show (fun i => z.1 i + x i₀) = x from funext fun _ => sub_add_cancel _ _] at ht
    exact ht
  rw [weight_fin, norm_mul]
  change ‖prefactor ε g lam n R‖ * ‖V x‖ ≤ _
  rw [he]
  exact mul_le_mul_of_nonneg_left (hsum.norm.le_tsum z (fun _ _ => norm_nonneg _)) (norm_nonneg _)

private theorem prob_norm_le_one {P : Site → ℝ} (hP : HasSum P 1) (hP0 : ∀ z, 0 ≤ P z) (z : Site) :
    ‖P z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hP0 z), ← hP.tsum_eq]
  exact hP.summable.le_tsum _ (fun _ _ => hP0 _)

private theorem norm_star_term {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (z : ι → Site)
    {P : Site → ℝ} (hP : HasSum P 1) (hP0 : ∀ z, 0 ≤ P z) :
    ‖∏ j, P (z j)‖ ≤ P (z i) := by
  rw [norm_prod, ← prod_erase_mul _ _ (mem_univ i), Real.norm_of_nonneg (hP0 (z i))]
  exact mul_le_of_le_one_left (hP0 _) (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => prob_norm_le_one hP hP0 _))

public theorem quartic_tree_bound (hs : ShapeSeriesConverge ε g lam R) (x : Fin 4 → Site) :
    ‖quarticTree ε g lam R x‖ ≤ 1 := by
  let P := profileWeight ε g lam R
  have h : HasSum (fun w : Site => P (x 0 - w)) 1 :=
    (Equiv.subLeft (x 0)).hasSum_iff.2 hs.profile.2
  unfold quarticTree starShape
  exact tsum_of_norm_bounded h (fun w => norm_star_term 0 (fun j => x j - w) hs.profile.2 hs.profile.1)

private def pairCentres (x : Site) (left : Bool) : (Site × Site) ≃ (Site × Site) :=
  if left then
    { toFun := fun p => (p.2 - p.1, x - p.1)
      invFun := fun p => (x - p.2, x - p.2 + p.1)
      left_inv := fun _ => by ext <;> simp
      right_inv := fun _ => by ext <;> simp }
  else
    { toFun := fun p => (p.2 - p.1, x - p.2)
      invFun := fun p => (x - p.2 - p.1, x - p.2)
      left_inv := fun _ => by ext <;> simp
      right_inv := fun _ => by ext <;> simp }

private theorem pairCentres_apply (x : Site) (left : Bool) (p : Site × Site) :
    pairCentres x left p = (p.2 - p.1, x - if left then p.1 else p.2) := by
  cases left <;> rfl

private theorem pairCentres_hasSum {P : Site → ℝ} (hP : HasSum P 1) (x : Site) (left : Bool) :
    HasSum (fun p : Site × Site => P (p.2 - p.1) * P (x - if left then p.1 else p.2)) 1 := by
  have hF : HasSum (fun p : Site × Site => P p.1 * P p.2) 1 := by
    have hmul := hP.mul hP (summable_mul_pair hP.summable hP.summable)
    rwa [one_mul] at hmul
  let e := pairCentres x left
  have h : HasSum (fun p : Site × Site => P (e p).1 * P (e p).2) 1 := e.hasSum_iff.2 hF
  simpa only [e, pairCentres_apply] using h

public theorem sextic_tree_bound (hs : ShapeSeriesConverge ε g lam R) (B : Finset (Fin 6)) (x : Fin 6 → Site) :
    ‖sexticTree ε g lam R B x‖ ≤ 1 := by
  let P := profileWeight ε g lam R
  let F (p : Site × Site) := P (p.2 - p.1) *
    ∏ j, P (x j - if j ∈ B then p.1 else p.2)
  let M (p : Site × Site) := P (p.2 - p.1) * P (x 0 - if 0 ∈ B then p.1 else p.2)
  have hM : HasSum M 1 := by
    have h := pairCentres_hasSum hs.profile.2 (x 0) (decide (0 ∈ B))
    simpa only [M, decide_eq_true_eq] using h
  have hterm (p : Site × Site) : ‖F p‖ ≤ M p := by
    change ‖P (p.2 - p.1) * ∏ j, P (x j - if j ∈ B then p.1 else p.2)‖ ≤
      P (p.2 - p.1) * P (x 0 - if 0 ∈ B then p.1 else p.2)
    rw [norm_mul, Real.norm_of_nonneg (hs.profile.1 (p.2 - p.1))]
    exact mul_le_mul_of_nonneg_left
      (norm_star_term 0 (fun j => x j - if j ∈ B then p.1 else p.2) hs.profile.2 hs.profile.1) (hs.profile.1 _)
  exact tsum_of_norm_bounded hM hterm

section Linear

variable {ι J : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem summable_jump_on (hs : ShapeSeriesConverge ε g lam R) {w : (ι → Site) → ℝ}
    (hw : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C) (x : ι → Site) (i : ι) :
    Summable (fun b : Site => jumpWeight ε g lam R (x i - b) * w (Function.update x i b)) := by
  obtain ⟨C, hC⟩ := hw
  have h := (Equiv.subLeft (x i)).summable_iff.2 (summable_jump hs).norm
  refine Summable.of_norm_bounded (h.mul_right C) fun b => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

public theorem jump_sub_smul (hs : ShapeSeriesConverge ε g lam R) {v w : (ι → Site) → ℝ}
    (hv : ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C) (hw : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C)
    (A : ℝ) (x : ι → Site) :
    jumpGenerator ε g lam R (fun y => v y - A * w y) x =
      jumpGenerator ε g lam R v x - A * jumpGenerator ε g lam R w x := by
  have he (i : ι) : jumpShape (jumpWeight ε g lam R) i (fun y => v y - A * w y) x =
      jumpShape (jumpWeight ε g lam R) i v x - A * jumpShape (jumpWeight ε g lam R) i w x := by
    unfold jumpShape
    rw [← tsum_mul_left, ← (summable_jump_on hs hv x i).tsum_sub ((summable_jump_on hs hw x i).mul_left A)]
    exact tsum_congr fun _ => by ring
  simp only [jumpGenerator, he]
  have hsum : (∑ i, (jumpShape (jumpWeight ε g lam R) i v x -
      A * jumpShape (jumpWeight ε g lam R) i w x - (v x - A * w x))) =
      ∑ i, ((jumpShape (jumpWeight ε g lam R) i v x - v x) -
        A * (jumpShape (jumpWeight ε g lam R) i w x - w x)) :=
    sum_congr rfl fun i _ => by ring
  rw [hsum, sum_sub_distrib, ← mul_sum]
  ring

public theorem jump_sum (hs : ShapeSeriesConverge ε g lam R) {s : Finset J} {w : J → (ι → Site) → ℝ}
    (hw : ∀ B ∈ s, ∃ C : ℝ, ∀ x, ‖w B x‖ ≤ C) (x : ι → Site) :
    jumpGenerator ε g lam R (fun y => ∑ B ∈ s, w B y) x =
      ∑ B ∈ s, jumpGenerator ε g lam R (w B) x := by
  simp only [jumpGenerator]
  rw [← mul_sum, sum_comm]
  refine congrArg ((alphaExp ε * runningMass ε g lam R) * ·) (sum_congr rfl fun i _ => ?_)
  rw [sum_sub_distrib]
  congr 1
  simp only [jumpShape, mul_sum]
  exact Summable.tsum_finsetSum (fun B hB => summable_jump_on hs (hw B hB) x i)

end Linear

end Phi44Eps.Proofs.Scaled
