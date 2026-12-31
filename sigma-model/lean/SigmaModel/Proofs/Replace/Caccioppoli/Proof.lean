module

public import SigmaModel.Proofs.Replace.Caccioppoli.Product
public import SigmaModel.Proofs.Replace.Caccioppoli.Tail
public import SigmaModel.Proofs.Replace.Growth.Growth

/-! CompactReplaceCaccioppoli, P2:L1320–1351. -/

public section

namespace SigmaModel

open Compact Replace ReplaceCaccioppoli
open scoped Matrix

noncomputable section

theorem CompactReplaceCaccioppoli.proof : CompactReplaceCaccioppoli.Stmt := by
  intro c C rate hc hC hr
  obtain ⟨a,G,ha,hG,hgrowth⟩ := CompactReplaceGrowth.proof c hc
  obtain ⟨D,hD,hmass⟩ := exp_moment_sum hr
  let C' := C+4*c*Real.exp (2*rate)
  let A₀ := 64*C'*D+1536*G^2/a
  let T₀ := 4*C'*D*(1+8/rate)^2
  let B := 64/a*(A₀+T₀)+256
  have hC' : 0 < C' := by unfold C'; positivity
  have hA₀ : 0 < A₀ := by unfold A₀; positivity
  have hT₀ : 0 < T₀ := by unfold T₀; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,rate/4,hB,by positivity,?_⟩
  intro ε hε R inst P hquad hlocal hu l hl hlu v hv heuler j
  let Q : Patch R := ⟨P,l,v,hlocal,hu,hl,hlu,hv⟩
  obtain ⟨hXi,_,hseg⟩ := hgrowth P.d hlocal.1
  have hloc (i : Fin 2) :
      a/4*(∑ x, ∑ k : Fin 2, Q.principal i k x) ≤
        A₀*Q.l⁻¹^2*Q.En + T₀*Q.P.u^2*Real.exp (-(rate/4)*Q.l) := by
    have h₁ := Q.local_lower c a G ha hG hXi hseg i
    have h₂ := Q.nonlocal_lower hc hC hr hD hquad.2.1 (hmass R) i
    have he := differenced_euler Q.P.d c Q.P.Kbar Q.v (Q.test i) i
      hquad.2.1.1 hquad.2.2.2 hXi
      (heuler _ (Q.test_support i)) (heuler _ (Q.shifted_test_support i))
    change -(64*C'*D*Q.l⁻¹^2*Q.En +
      T₀*Q.P.u^2*Real.exp (-(rate/4)*Q.l)) ≤ _ at h₂
    change form (Q.P.Kbar-c • lapMatrix R) (Q.ξ i) (Q.test i) + _ = 0 at he
    unfold A₀
    nlinarith only [h₁,h₂,he]
  have hsum : a/4*(∑ i : Fin 2, ∑ x, ∑ k : Fin 2, Q.principal i k x) ≤
      2*(A₀*Q.l⁻¹^2*Q.En + T₀*Q.P.u^2*Real.exp (-(rate/4)*Q.l)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => hloc i).trans_eq ?_
    simp
    ring
  have hP : (∑ i : Fin 2, ∑ x, ∑ k : Fin 2, Q.principal i k x) ≤
      (8/a)*(A₀*Q.l⁻¹^2*Q.En + T₀*Q.P.u^2*Real.exp (-(rate/4)*Q.l)) := by
    apply (le_of_mul_le_mul_left _ (by positivity : 0 < a/4))
    convert hsum using 1
    field_simp
    ring
  have hproduct := Q.product_sum j
  have hL2 := Q.cutoff_L2 j
  rw [Q.weighted_eq_localized j] at hproduct hL2
  refine ⟨hL2,?_⟩
  have hEn : 0 ≤ Q.En := Q.En_nonneg
  have hu' : 0 ≤ Q.P.u^2*Real.exp (-(rate/4)*Q.l) := by positivity
  have hl' : 0 ≤ Q.l⁻¹^2*Q.En := by positivity
  have hB₁ : 64/a*A₀+256 ≤ B := by
    unfold B
    nlinarith [mul_nonneg (show 0 ≤ 64/a by positivity) hT₀.le]
  have hB₂ : 64/a*T₀ ≤ B := by
    unfold B
    nlinarith [mul_nonneg (show 0 ≤ 64/a by positivity) hA₀.le]
  calc
    _ ≤ 8*(∑ i : Fin 2, ∑ x, ∑ k : Fin 2, Q.principal i k x) +
        256*Q.l⁻¹^2*Q.En := hproduct
    _ ≤ 8*((8/a)*(A₀*Q.l⁻¹^2*Q.En + T₀*Q.P.u^2*Real.exp (-(rate/4)*Q.l))) +
        256*Q.l⁻¹^2*Q.En := by gcongr
    _ = (64/a*A₀+256)*(Q.l⁻¹^2*Q.En) +
        (64/a*T₀)*(Q.P.u^2*Real.exp (-(rate/4)*Q.l)) := by ring
    _ ≤ B*(Q.l⁻¹^2*Q.En)+B*(Q.P.u^2*Real.exp (-(rate/4)*Q.l)) :=
      add_le_add (mul_le_mul_of_nonneg_right hB₁ hl') (mul_le_mul_of_nonneg_right hB₂ hu')
    _ = _ := by
      change _ = B*Q.l⁻¹^2*Q.En+B*Q.P.u^2*Real.exp (-(rate/4)*Q.l)
      ring

end
end SigmaModel
