module

public import SigmaModel.Statements.Cal.Auxiliary
public import SigmaModel.Proofs.Geom.HarmonicTrace.Proof

/-!
# CalHarmonicTrace, P2:L5139–5157

A monomial of degree d is a word of length d, so the tensor statement applies.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open MvPolynomial
open scoped InnerProductSpace
open scoped ENNReal NNReal

noncomputable section

private theorem harmonic_word (n d : ℕ) (a : Fin n →₀ ℕ) (h : a.degree = d) :
    ∃ w : Fin d → Fin n, ∀ z : Fin n → ℝ, ∏ k, z (w k) = a.prod fun i e => z i ^ e := by
  subst h
  let l := (Finsupp.toMultiset a).toList
  have hl : l.length = a.degree := by
    simp [l, Finsupp.card_toMultiset, Finsupp.degree_apply, Finsupp.sum]
  refine ⟨fun k => l.get (Fin.cast hl.symm k), fun z => ?_⟩
  have h1 : ∏ k : Fin a.degree, z (l.get (Fin.cast hl.symm k)) = ∏ k : Fin l.length, z (l.get k) :=
    Fintype.prod_equiv (finCongr hl.symm) _ _ fun _ => rfl
  rw [h1]
  have h2 : ∏ k : Fin l.length, z (l.get k) = (l.map z).prod := by
    rw [← List.prod_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map l z)
  rw [h2, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

/-- `CalHarmonicTrace` is the statement of Geom, in monomial coordinates. -/
theorem CalHarmonicTrace.proof : CalHarmonicTrace.Stmt := by
  intro n d hn P c hP
  have h : HarmonicTraceDecomposition.Stmt := HarmonicTraceDecomposition.proof
  obtain ⟨C, hC, h⟩ := h n d hn
  refine ⟨C, hC, fun f hf => ?_⟩
  have hdeg : ∀ a ∈ f.support, a.degree = d := fun a ha => by
    have := hf (mem_support_iff.mp ha)
    rwa [Finsupp.degree_eq_weight_one]
  have _i : Nonempty (Fin d → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  choose! w hw using fun a (ha : a ∈ f.support) => harmonic_word n d a (hdeg a ha)
  let T : Bg.SpinTensor n d := ∑ a ∈ f.support, f.coeff a • EuclideanSpace.single (w a) (1 : ℝ)
  have hT : ‖T‖ ≤ rotorCoeffNorm f := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul]; simp
  have hTz : ∀ z : Amb n, inner ℝ T (Bg.spinPower d z) = MvPolynomial.eval (fun i => z i) f := by
    intro z
    rw [MvPolynomial.eval_eq', sum_inner]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    have := hw a ha (fun i => z i)
    simp only [Bg.spinPower, map_one, one_mul]
    rw [this, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  obtain ⟨B, hB, hz⟩ := h P c (fun l _ => hP l) T
  refine ⟨fun s => innerSL ℝ (B s), fun s => ?_, fun z => ?_⟩
  · rw [innerSL_apply_norm]
    exact (hB s).trans (mul_le_mul_of_nonneg_left hT hC.le)
  · rw [← hTz, hz]; rfl

end
end SigmaModel
