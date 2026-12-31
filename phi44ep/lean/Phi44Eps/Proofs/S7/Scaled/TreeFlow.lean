module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.LatticeTrees
import Phi44Eps.Proofs.S7.Scaled.ProfileBound
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S7.Scaled.TreeSeries
import Phi44Eps.Proofs.S7.Scaled.Weights

/-!
# Evolution of the two leading terms

The profile equation replaces one edge at a time by either the convolution
or the profile defect. The convolution gives the generator on a leaf, and
the join of the two quartic trees on the bridge (lines 1887–1891).
-/

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Scaled

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

public theorem summable_kernel (R : ℝ) : Summable (smoothingKernel R) :=
  (Kernels.hasSum_heatKernel (sq_nonneg R)).summable

public theorem summable_jump (hs : ShapeSeriesConverge ε g lam R) :
    Summable (jumpWeight ε g lam R) :=
  summable_conv hs.profile.2.summable (summable_kernel R)

section Slots

variable {ι J : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def edgeSum (z : J → ι → Site) (P : Site → ℝ) (i : ι) (D : Site → ℝ) :=
  ∑' j, ∏ k, Function.update (fun _ : ι => P) i D k (z j k)

private theorem edgeSum_split (z : J → ι → Site)
    (hs : ∀ q : ι → Site → ℝ, (∀ i, Summable (q i)) → Summable fun j => ∏ i, q i (z j i))
    {P H E : Site → ℝ} (hP : Summable P) (hH : Summable H) (hE : Summable E) (i : ι) (a : ℝ) :
    edgeSum z P i (fun w => a * (H w - P w) + E w) =
      a * (edgeSum z P i H - edgeSum z P i P) + edgeSum z P i E := by
  let base (j : J) := ∏ k ∈ univ.erase i, P (z j k)
  have he {f : Site → ℝ} (hf : Summable f) : Summable (fun j => base j * f (z j i)) := by
    refine (hs (Function.update (fun _ : ι => P) i f) (fun k => ?_)).congr fun j => update_product P f (z j) i
    by_cases h : k = i
    · subst k
      simpa only [Function.update_self] using hf
    · simpa only [Function.update_of_ne h] using hP
  simp only [edgeSum, update_product]
  change ∑' j, base j * (a * (H (z j i) - P (z j i)) + E (z j i)) = _
  rw [← (he hH).tsum_sub (he hP), ← tsum_mul_left,
    ← ((he hH).sub (he hP) |>.mul_left a).tsum_add (he hE)]
  exact tsum_congr fun j => by ring

private theorem tree_product_deriv (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) (hs : ShapeSeriesConverge ε g lam R) (z : J → ι → Site)
    (ht : ∀ q : ι → Site → ℝ, (∀ i, Summable (q i)) → Summable fun j => ∏ i, q i (z j i)) :
    let P := profileWeight ε g lam R
    let H := siteConv (jumpWeight ε g lam R) P
    let E := profileDefect ε g lam R
    let a := alphaExp ε * runningMass ε g lam R
    HasDerivAt (fun r => ∑' j, ∏ i, profileWeight ε g lam r (z j i))
      (R⁻¹ * (a * ∑ i, (edgeSum z P i H - edgeSum z P i P) + ∑ i, edgeSum z P i E)) R := by
  dsimp only
  let P := profileWeight ε g lam R
  let H := siteConv (jumpWeight ε g lam R) P
  let E := profileDefect ε g lam R
  let a := alphaExp ε * runningMass ε g lam R
  let D (w : Site) := a * (H w - P w) + E w
  have hd (w : Site) : HasDerivAt (fun r => profileWeight ε g lam r w) (R⁻¹ * D w) R :=
    profile_deriv hp hR hχ w
  have hP := hs.profile.2.summable
  have hH := summable_conv (summable_jump hs) hP
  obtain ⟨l, u, M, hmem, hM, hb⟩ := profile_local_bound hp hR hχ
  have hD : Summable D := ((Summable.of_norm_bounded hM (fun w => (hb R hmem w).2.1)).mul_left R).congr
    fun w => by rw [(hd w).deriv, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  have hE : Summable E := (hD.sub ((hH.sub hP).mul_left a)).congr fun w => by
    change D w - a * (H w - P w) = E w
    unfold D
    ring
  refine (profile_product_deriv hp hR hχ z ht D hd).congr_deriv ?_
  change R⁻¹ * ∑ i, edgeSum z P i D =
    R⁻¹ * (a * ∑ i, (edgeSum z P i H - edgeSum z P i P) + ∑ i, edgeSum z P i E)
  have hsplit (i : ι) : edgeSum z P i D =
      a * (edgeSum z P i H - edgeSum z P i P) + edgeSum z P i E :=
    edgeSum_split z ht (P := P) (H := H) (E := E) hP hH hE i a
  simp only [hsplit, sum_add_distrib, ← mul_sum]

end Slots

public theorem quartic_tree_deriv (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (hs : ShapeSeriesConverge ε g lam R) (x : Fin 4 → Site) :
    HasDerivAt (fun r => quarticTree ε g lam r x)
      (R⁻¹ * (jumpGenerator ε g lam R (quarticTree ε g lam R) x +
        quarticTreeDeriv ε g lam R (profileDefect ε g lam R) x)) R := by
  let P := profileWeight ε g lam R
  let Q := jumpWeight ε g lam R
  let z (w : Site) (i : Fin 4) := x i - w
  have ht := tree_product_deriv hp hR hχ hs z
    (fun q hq => summable_star_at 0 x q hq)
  refine ht.congr_deriv ?_
  have hJump i : edgeSum z P i (siteConv Q P) = jumpShape Q i (quarticTree ε g lam R) x :=
    (jump_star i x (summable_jump hs) hs.profile.2.summable
      (conv_nonneg hs.profile.1 (FlowRunning.smoothingKernel_nonneg R)) hs.profile.1).symm
  have hSame i : edgeSum z P i P = quarticTree ε g lam R x := by
    simp only [edgeSum, Function.update_eq_self, z, quarticTree, starShape, P]
  change R⁻¹ * (alphaExp ε * runningMass ε g lam R *
    (∑ i : Fin 4, (edgeSum z P i (siteConv Q P) - edgeSum z P i P)) +
    ∑ i : Fin 4, edgeSum z P i (profileDefect ε g lam R)) = _
  simp only [hJump, hSame]
  rfl

private def pairArgs {ι : Type} [DecidableEq ι] (B : Finset ι) (x : ι → Site)
    (w : Site × Site) : Option ι → Site
  | none => w.2 - w.1
  | some i => x i - if i ∈ B then w.1 else w.2

private theorem edgeSum_none {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (x : ι → Site) (P D : Site → ℝ) :
    edgeSum (pairArgs B x) P none D = pairShape B D (fun _ => P) x := by
  simp only [edgeSum, pairShape, Fintype.prod_option, Function.update_self,
    Function.update_of_ne (Option.some_ne_none _), pairArgs]

private theorem edgeSum_some {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (x : ι → Site) (P D : Site → ℝ) (i : ι) :
    edgeSum (pairArgs B x) P (some i) D = pairShape B P (Function.update (fun _ => P) i D) x := by
  simp only [edgeSum, pairShape, Fintype.prod_option,
    Function.update_of_ne (show (none : Option ι) ≠ some i by simp), pairArgs]
  refine tsum_congr fun w => congrArg (P (w.2 - w.1) * ·) ?_
  refine Fintype.prod_congr _ _ fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h, Function.update_of_ne (show some j ≠ some i from fun h' => h (Option.some.inj h'))]

public theorem sextic_tree_deriv (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    (hs : ShapeSeriesConverge ε g lam R) (B : Finset (Fin 6)) (x : Fin 6 → Site) :
    HasDerivAt (fun r => sexticTree ε g lam r B x)
      (R⁻¹ * (jumpGenerator ε g lam R (sexticTree ε g lam R B) x +
        alphaExp ε * runningMass ε g lam R *
          (joinShape R B (quarticTree ε g lam R) (quarticTree ε g lam R) x - sexticTree ε g lam R B x) +
        sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x)) R := by
  let P := profileWeight ε g lam R
  let Q := jumpWeight ε g lam R
  have hq0 : ∀ z, 0 ≤ Q z := conv_nonneg hs.profile.1 (FlowRunning.smoothingKernel_nonneg R)
  have ht := tree_product_deriv hp hR hχ hs (pairArgs B x) (fun q hq => by
    simp only [pairArgs, Fintype.prod_option]
    exact summable_pair_at 0 x B (q none) (fun i => q (some i)) (hq none) (fun i => hq (some i)))
  have he : (fun r => ∑' j, ∏ i, profileWeight ε g lam r (pairArgs B x j i)) =
      (fun r => sexticTree ε g lam r B x) := by
    funext r
    simp only [sexticTree, pairShape, Fintype.prod_option, pairArgs]
  rw [he] at ht
  refine ht.congr_deriv ?_
  have hleaf i : edgeSum (pairArgs B x) P (some i) (siteConv Q P) =
      jumpShape Q i (sexticTree ε g lam R B) x := by
    rw [edgeSum_some]
    exact (jump_pair i x B (summable_jump hs) hs.profile.2.summable hq0 hs.profile.1).symm
  have hbridge : edgeSum (pairArgs B x) P none (siteConv Q P) =
      joinShape R B (quarticTree ε g lam R) (quarticTree ε g lam R) x := by
    rw [edgeSum_none]
    exact (join_star (0 : Fin 6) hs.profile.2.summable hs.profile.1
      (fun y => by unfold profileWeight; rw [twoPoint_neg hp hR])
      (summable_kernel R) (FlowRunning.smoothingKernel_nonneg R) (FlowRunning.smoothingKernel_neg R) B x).symm
  have hSame i : edgeSum (pairArgs B x) P i P = sexticTree ε g lam R B x := by
    simp only [edgeSum, Function.update_eq_self, sexticTree, pairShape, Fintype.prod_option, pairArgs, P]
  change R⁻¹ * (alphaExp ε * runningMass ε g lam R *
    (∑ i : Option (Fin 6), (edgeSum (pairArgs B x) P i (siteConv Q P) - edgeSum (pairArgs B x) P i P)) +
    ∑ i : Option (Fin 6), edgeSum (pairArgs B x) P i (profileDefect ε g lam R)) = _
  simp only [Fintype.sum_option, hSame, hleaf, hbridge]
  simp only [edgeSum_none, edgeSum_some, sexticTreeDeriv, jumpGenerator, P, Q]
  ring

end Phi44Eps.Proofs.Scaled
