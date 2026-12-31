module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S7.Scaled.Generator
import Phi44Eps.Proofs.S7.Scaled.TreeFlow
import Phi44Eps.Proofs.S7.Scaled.Weights

/-!
# Lemma 7.4: Equations of the remainders

At order four there are no middle joins, and at order six the triples
are counted twice (lines 1854–1859). Subtracting the derivatives of the
leading terms from these equations gives lines 1878 and 1880–1882.
-/

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

open Scaled

namespace Scaled

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private noncomputable def joined (B C : Finset (Fin 6)) (x : Fin 6 → Site) : ℝ :=
  ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) *
    (shapeWeight ε g lam R (attachSite (fun i : B => x i) p.1) *
      shapeWeight ε g lam R (attachSite (fun i : C => x i) p.2))

private theorem join_compl (B : Finset (Fin 6)) (x : Fin 6 → Site) :
    joinShape R Bᶜ (shapeWeight ε g lam R) (shapeWeight ε g lam R) x =
      joinShape R B (shapeWeight ε g lam R) (shapeWeight ε g lam R) x := by
  change joined (ε := ε) (g := g) (lam := lam) (R := R) Bᶜ Bᶜᶜ x = joined B Bᶜ x
  rw [compl_compl, joined, joined, ← (Equiv.prodComm Site Site).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [← FlowRunning.smoothingKernel_neg R (p.2 - p.1), neg_sub]
  ring

private theorem sum_triples (f : Finset (Fin 6) → ℝ) (hf : ∀ B, f Bᶜ = f B) :
    ∑ B : Finset (Fin 6) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * 3 - 3, f B =
      2 * ∑ B ∈ tripleSplits, f B := by
  let s : Finset (Finset (Fin 6)) := univ.filter (fun B => #B = 3)
  have he : (univ.filter fun B : Finset (Fin 6) => Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * 3 - 3) = s := by decide
  have he' : s.filter (fun B => 0 ∈ B) = tripleSplits := by decide
  have h : ∑ B ∈ s.filter (fun B => 0 ∉ B), f B = ∑ B ∈ tripleSplits, f B := by
    symm
    apply sum_bij (fun B _ => Bᶜ)
    · intro B hB
      have hb : #B = 3 ∧ 0 ∈ B := by simpa only [tripleSplits, mem_filter, mem_univ, true_and] using hB
      simp only [s, mem_filter, mem_univ, true_and, card_compl, Fintype.card_fin, hb.1, mem_compl, not_not]
      exact hb.2
    · intro B _ D _ h
      simpa only [compl_compl] using congrArg (fun A : Finset (Fin 6) => Aᶜ) h
    · intro B hB
      have hb : #B = 3 ∧ 0 ∉ B := by simpa only [s, mem_filter, mem_univ, true_and] using hB
      refine ⟨Bᶜ, ?_, compl_compl B⟩
      simp only [tripleSplits, mem_filter, mem_univ, true_and, card_compl, Fintype.card_fin, hb.1, mem_compl]
      exact hb.2
    · intro B _
      exact (hf B).symm
  rw [he, ← sum_filter_add_sum_filter_not s (fun B => 0 ∈ B), he', h, two_mul]

private theorem quartic_eq (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) (x : Fin 4 → Site) :
    HasDerivAt (fun r => quarticRemainder ε g lam r x)
      (R⁻¹ * (jumpGenerator ε g lam R (quarticRemainder ε g lam R) x +
        (ε + 4 * massLoop ε g lam R) * quarticRemainder ε g lam R x +
        quarticForcing ε g lam R x)) R := by
  obtain ⟨hs, _, hμ⟩ := scaledFlow ε g lam R hp hR hχ
  have h := hμ 2 le_rfl x
  have he : (univ.filter fun B : Finset (Fin 4) => Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * 2 - 3) = ∅ := by decide
  rw [he, sum_empty] at h
  have hg := (runningEquations ε g lam R hp hR hχ).2.2.2.2.2.2
  have ht := quartic_tree_deriv hp hR hχ hs x
  have hc := (hg.const_mul (6 : ℝ)).mul ht
  refine (h.sub hc).congr_deriv ?_
  have hJ : jumpGenerator ε g lam R (quarticRemainder ε g lam R) x =
      jumpGenerator ε g lam R (shapeWeight ε g lam R) x -
        6 * runningCoupling ε g lam R * jumpGenerator ε g lam R (quarticTree ε g lam R) x :=
    jump_sub_smul hs (shape_bounded hp hR hχ (n := 2) (by decide)) ⟨1, quartic_tree_bound hs⟩ _ _
  rw [hJ, quarticRemainder, quarticForcing, alphaExp]
  ring

private theorem coeff_deriv (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) :
    HasDerivAt (fun r => 36 * scaledChi ε g lam r * runningCoupling ε g lam r ^ 2)
      (R⁻¹ * ((alphaExp ε * runningMass ε g lam R -
        (6 - 3 * alphaExp ε) + 7 * massLoop ε g lam R - 2 * couplingLoop ε g lam R) *
        (36 * scaledChi ε g lam R * runningCoupling ε g lam R ^ 2))) R := by
  obtain ⟨_, _, _, _, hC, _, hg⟩ := runningEquations ε g lam R hp hR hχ
  have hS : HasDerivAt (scaledChi ε g lam)
      (R⁻¹ * ((-alphaExp ε + alphaExp ε * runningMass ε g lam R - massLoop ε g lam R) *
        scaledChi ε g lam R)) R := by
    refine ((hasDerivAt_rpow (-alphaExp ε) hR).mul hC).congr_deriv ?_
    unfold scaledChi
    ring
  refine ((hS.const_mul (36 : ℝ)).mul (hg.pow 2)).congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [alphaExp]
  ring

private theorem sextic_eq (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) (x : Fin 6 → Site) :
    HasDerivAt (fun r => sexticRemainder ε g lam r x)
      (R⁻¹ * (jumpGenerator ε g lam R (sexticRemainder ε g lam R) x -
        (6 - 3 * alphaExp ε - 6 * massLoop ε g lam R) * sexticRemainder ε g lam R x +
        sexticForcing ε g lam R x)) R := by
  obtain ⟨hs, _, hμ⟩ := scaledFlow ε g lam R hp hR hχ
  have h := hμ 3 (by decide) x
  rw [sum_triples _ (fun B => join_compl B x)] at h
  let tree (r : ℝ) (v : Fin 6 → Site) := ∑ B ∈ tripleSplits, sexticTree ε g lam r B v
  have hb (B : Finset (Fin 6)) (_ : B ∈ tripleSplits) :
      ∃ C : ℝ, ∀ v, ‖sexticTree ε g lam R B v‖ ≤ C := ⟨1, sextic_tree_bound hs B⟩
  have ht := HasDerivAt.fun_sum (u := tripleSplits) (fun B _ => sextic_tree_deriv hp hR hχ hs B x)
  have ht' : HasDerivAt (fun r => tree r x)
      (R⁻¹ * (jumpGenerator ε g lam R (tree R) x +
        alphaExp ε * runningMass ε g lam R *
          ((∑ B ∈ tripleSplits, joinShape R B (quarticTree ε g lam R) (quarticTree ε g lam R) x) - tree R x) +
        ∑ B ∈ tripleSplits, sexticTreeDeriv ε g lam R (profileDefect ε g lam R) B x)) R := by
    refine ht.congr_deriv ?_
    simp only [tree, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← jump_sum hs hb]
  have hc := (coeff_deriv hp hR hχ).mul ht'
  refine (h.sub hc).congr_deriv ?_
  have hbound : ∃ C : ℝ, ∀ v, ‖tree R v‖ ≤ C := by
    refine ⟨tripleSplits.card, fun v => (norm_sum_le _ _).trans ?_⟩
    calc
      _ ≤ ∑ B ∈ tripleSplits, (1 : ℝ) := sum_le_sum fun B _ => sextic_tree_bound hs B v
      _ = _ := by simp
  have hJ : jumpGenerator ε g lam R (sexticRemainder ε g lam R) x =
      jumpGenerator ε g lam R (shapeWeight ε g lam R) x -
        36 * scaledChi ε g lam R * runningCoupling ε g lam R ^ 2 *
          jumpGenerator ε g lam R (tree R) x :=
    jump_sub_smul hs (shape_bounded hp hR hχ (n := 3) (by decide)) hbound _ _
  rw [hJ, sexticRemainder, sexticForcing]
  simp only [tree, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

end Scaled

/-- Lemma 7.4 (lines 1873–1882). -/
public theorem remainderEquations : Phi44Eps.RemainderEquations.Stmt := by
  intro ε g lam R hp hR hχ
  exact ⟨(scaledFlow ε g lam R hp hR hχ).1, quartic_eq hp hR hχ, sextic_eq hp hR hχ⟩

end Phi44Eps.Proofs
