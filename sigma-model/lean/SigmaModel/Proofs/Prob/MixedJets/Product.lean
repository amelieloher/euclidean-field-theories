module

public import SigmaModel.Proofs.Prob.MixedJets.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Mixed derivatives of finite products

ProbMixedProduct, P2:L2220–2227. Assign each new label to one factor.
-/

public section

open Finset Filter
open scoped Topology

namespace SigmaModel.ProbMixedJets

variable {J I : Type*} [Fintype J] [LinearOrder J] [Fintype I] [DecidableEq I]

private noncomputable def assigned {s : Finset J} (b : ↥s → I) (i : I) : Finset J :=
  s.filter fun j => ∃ h : j ∈ s, b ⟨j, h⟩ = i

omit [Fintype J] [Fintype I] in
private theorem assigned_subset {s : Finset J} (b : s → I) (i : I) :
    assigned b i ⊆ s := filter_subset _ _

private def extendAssignment {s : Finset J} {a : J} (p : (↥s → I) × I)
    (j : ↥(insert a s)) : I :=
  if h : j.val = a then p.2 else p.1 ⟨j.val, (mem_insert.mp j.property).resolve_left h⟩

private def assignmentEquiv {s : Finset J} {a : J} (ha : a ∉ s) :
    ((↥s → I) × I) ≃ (↥(insert a s) → I) where
  toFun := extendAssignment
  invFun b := (fun j => b ⟨j.val, mem_insert_of_mem j.property⟩, b ⟨a, mem_insert_self _ _⟩)
  left_inv p := by
    apply Prod.ext
    · funext j
      have hj : j.val ≠ a := fun h => ha (h ▸ j.property)
      simp [extendAssignment, hj]
    · simp [extendAssignment]
  right_inv b := by
    funext j
    unfold extendAssignment
    split
    · rename_i h
      have he : (⟨a, mem_insert_self a s⟩ : ↥(insert a s)) = j := Subtype.ext h.symm
      change b ⟨a, mem_insert_self a s⟩ = b j
      rw [he]
    · rfl

omit [Fintype J] [Fintype I] in
private theorem assigned_extend {s : Finset J} {a : J} (ha : a ∉ s)
    (p : (↥s → I) × I) (i : I) :
    assigned (extendAssignment (a := a) p) i =
      if i = p.2 then insert a (assigned p.1 i) else assigned p.1 i := by
  ext j
  by_cases hj : j = a
  · subst j
    by_cases hi : i = p.2 <;> simp [assigned, extendAssignment, ha, hi, eq_comm]
  · by_cases hm : j ∈ s
    · by_cases hi : i = p.2 <;> simp [assigned, extendAssignment, hj, hm, hi]
    · by_cases hi : i = p.2 <;> simp [assigned, extendAssignment, hj, hm, hi]

omit [Fintype J] in
private theorem assignment_sum_insert {s : Finset J} {a : J} (ha : a ∉ s)
    (z : I → Finset J → ℝ) :
    (∑ b : (↥(insert a s) → I), ∏ i, z i (assigned b i)) =
      ∑ b : (↥s → I), ∑ i, (∏ j ∈ univ.erase i, z j (assigned b j)) *
        z i (insert a (assigned b i)) := by
  let e : ((↥s → I) × I) ≃ (↥(insert a s) → I) := assignmentEquiv ha
  calc
    _ = ∑ p : (↥s → I) × I, ∏ i, z i (assigned (e p) i) := by
      exact Fintype.sum_equiv e.symm _ _ (fun b => by rw [e.apply_symm_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i _
      rw [← mul_prod_erase univ (fun j => z j (assigned (e (b, i)) j)) (mem_univ i)]
      simp only [e, assignmentEquiv, Equiv.coe_fn_mk, assigned_extend ha]
      rw [mul_comm]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [ite_eq_right (ne_of_mem_erase hj)]

private theorem assignment_axis {s : Finset J} {a : J} {f : I → (J → ℝ) → ℝ}
    {x : J → ℝ} (ha : ∀ j ∈ s, a < j)
    (hf : ∀ i, ContDiffAt ℝ (s.card + 1 : ℕ) (f i) x) :
    HasDerivAt (fun t : ℝ => ∑ b : (↥s → I), ∏ i,
      probMixedJet (assigned b i) (f i) (x + t • Pi.single a 1))
      (∑ b : (↥(insert a s) → I), ∏ i, probMixedJet (assigned b i) (f i) x) 0 := by
  rw [assignment_sum_insert (fun h => lt_irrefl a (ha a h))
    (fun i b => probMixedJet b (f i) x)]
  apply HasDerivAt.fun_sum
  intro b _
  have hd (i : I) :=
    mixedJet_axis (s := assigned b i) (a := a) (fun j hj => ha j (assigned_subset b i hj))
      ((hf i).of_le (by exact_mod_cast (Nat.add_le_add_right
        (card_le_card (assigned_subset b i)) 1)))
  simpa only [zero_smul, add_zero, smul_eq_mul] using
    HasDerivAt.fun_finsetProd (u := (univ : Finset I)) (fun i _ => hd i)

private theorem product_formula (s : Finset J) (f : I → (J → ℝ) → ℝ) (x : J → ℝ)
    (hf : ∀ i, ContDiffAt ℝ s.card (f i) x) :
    probMixedJet s (fun y => ∏ i, f i y) x =
      ∑ b : (↥s → I), ∏ i, probMixedJet (assigned b i) (f i) x := by
  induction s using Finset.induction_on_min generalizing x with
  | empty =>
    simp [assigned, mixedJet_empty]
  | insert a s ha ih =>
    have han : a ∉ s := fun h => lt_irrefl a (ha a h)
    simp only [card_insert_of_notMem han] at hf
    have hg : ContDiffAt ℝ (s.card + 1 : ℕ) (fun y => ∏ i, f i y) x :=
      contDiffAt_prod (fun i _ => hf i)
    have h := mixedJet_axis ha hg
    have hline : ContinuousAt (fun t : ℝ => x + t • Pi.single a (1 : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hn : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ s.card (f i) y :=
      Filter.eventually_all.mpr fun i =>
        ((hf i).of_le (by exact_mod_cast Nat.le_succ s.card)).eventually (by simp)
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ContDiffAt ℝ s.card (f i) (x + t • Pi.single a 1) :=
      hline.tendsto.eventually (by simpa only [zero_smul, add_zero] using hn)
    have he : (fun t : ℝ => probMixedJet s (fun y => ∏ i, f i y) (x + t • Pi.single a 1))
        =ᶠ[𝓝 0] (fun t => ∑ b : (↥s → I), ∏ i,
          probMixedJet (assigned b i) (f i) (x + t • Pi.single a 1)) := by
      filter_upwards [hnear] with t ht
      exact ih _ ht
    exact (he.hasDerivAt_iff.mp h).unique (assignment_axis ha hf)

end SigmaModel.ProbMixedJets

namespace SigmaModel

theorem ProbMixedProduct.proof : ProbMixedProduct.Stmt := by
  intro J I _ _ _ _ s f x hf
  exact ProbMixedJets.product_formula s f x hf

end SigmaModel

