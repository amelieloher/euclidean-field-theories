module

public import SigmaModel.Proofs.Spin.SameAncestor.RowSum
public import SigmaModel.Proofs.Spin.Source.PointVariance

/-! L3723–L3725 and L3736: the leading variance itself is quadratic in
the common-centre defect. -/

public section

namespace SigmaModel.SpinSameAncestor

open ObsTrace SpinSource

theorem signed_aux_leading_bound {G : Type} [Fintype G] {g : ℕ → StepGrid}
    {C : ℕ → Lattice → Lattice → ℝ} {c B : ℝ} {i : ℕ} {o : Lattice}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (u : Lattice →₀ ℝ)
    (hu : u.sum (fun _ a => |a|) ≤ 1)
    (hp : ∀ x ∈ u.support, StarLe c o (predChain g C 0 i x) B)
    (hm : ∀ x ∈ u.support, HasSum (predChain g C 0 i x) 1)
    {S : Finset Lattice} (Y : S) (hY : Y.1 = o) (r : ℝ) (ι : S → G)
    (K : G → G → ℝ) (V : ℝ) (hV : 0 ≤ V) (hK : ∀ x y, |K x y| ≤ V) :
    let δ := spinCommonDelta g C c i o u
    let q := fun v => u.sum (fun x a => a*pushRow ι (spinSharp Y r (predChain g C 0 i x)) v)
    |∑ x, ∑ y, q x*K x y*q y| ≤ V*(3+2*B)^2*δ^2 := by
  intro δ q
  let p := fun z : S => u.sum (fun x a => a*spinSharp Y r (predChain g C 0 i x) z)
  have he : q = pushRow ι p := by
    exact (push_signed_row u.support u (fun x => spinSharp Y r (predChain g C 0 i x)) ι).symm
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (commonDelta_bounds hB hu hp).1
  have hbudget : ∑ z, |q z| ≤ (3+2*B)*δ := by
    rw [he]
    have h := pushRow_weight ι p (fun _ => 1) (fun _ => zero_le_one)
    simp only [one_mul] at h
    refine h.trans ((Finset.sum_le_sum (fun y _ => ?_)).trans
      (sharp_combination hc hB hu hp hm Y hY r))
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hc (Real.sqrt_nonneg _))
  exact (finite_variance_bound q K ((3+2*B)*δ) V (by positivity) hV hbudget hK
    ).trans_eq (by ring)

end SigmaModel.SpinSameAncestor
