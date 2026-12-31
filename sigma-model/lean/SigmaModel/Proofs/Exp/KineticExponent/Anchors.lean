module

public import SigmaModel.Statements.Exp.Product

/-!
# Summing contributions over anchors in KineticExponentIdentity (L1450–L1467, L1752)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem endWeight_sum [Fintype G'] (e : EdgeOf G) :
    ∑ o : G', endWeight X.g X.T X.T' e o = 1 := by
  unfold endWeight
  rw [← sum_div, sum_add_distrib]
  norm_num

theorem coarseEndWeight_sum [Fintype G'] (e : EdgeOf G') :
    ∑ o : G', coarseEndWeight X.T' e o = 1 := by
  unfold coarseEndWeight
  rw [← sum_div, sum_add_distrib]
  norm_num

theorem cornerWeight_sum [Fintype G'] (Y : G') :
    ∑ o : G', cornerWeight X.T' Y o = 1 := by
  unfold cornerWeight
  rw [← sum_div]
  simp only [sum_add_distrib]
  norm_num

omit [AddCommGroup G'] in
theorem sum_anchor [Fintype G'] {I : Type*} (B : Finset I) (weight : I → G' → ℝ)
    (h : ∀ i ∈ B, ∑ o, weight i o = 1) (v : I → ℝ) :
    (∑ o : G', ∑ i ∈ B, weight i o * v i) = ∑ i ∈ B, v i := by
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [← sum_mul, h i hi, one_mul]

theorem local_sum [Fintype G'] :
    (∑ o, X.locExp s o) =
      -X.b * (∑ e : X.edges s.B, ∑ i, X.rowFar s (Sum.inl (i, e)) +
        ∑ Y : s.B, X.rowFar s (Sum.inr Y) +
        ∑ f : X.T'.bondsIn s.B, X.bondFar s f +
        ∑ Y : X.T'.plaquettesIn s.B, X.plaquetteFar s Y) -
      ∑ x ∈ X.free s.B s.m, X.beyond s.m 14 (X.T.sitePlace x)
        (Real.log (inner ℝ (X.parent s.V x : Amb n) (s.q x))) := by
  unfold StepOn.locExp
  rw [sum_sub_distrib, ← mul_sum]
  simp only [sum_add_distrib]
  rw [sum_anchor (X.edges s.B) _ (fun e _ => endWeight_sum X e),
    sum_anchor Finset.univ _ (fun e _ => coarseEndWeight_sum X e.val),
    sum_anchor Finset.univ _ (fun Y _ => cornerWeight_sum X Y.val),
    sum_fiberwise s.B (fun x => x),
    sum_fiberwise (X.free s.B s.m) (X.T.blockOf X.g X.T')]
  rw [← Finset.sum_attach (s := X.edges s.B), ← Finset.sum_attach (s := s.B)]
  rfl

end SigmaModel.KineticExponentIdentity

