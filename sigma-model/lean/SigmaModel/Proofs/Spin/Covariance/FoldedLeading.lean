module

public import SigmaModel.Proofs.Spin.Covariance.PeriodGeometry
public import SigmaModel.Proofs.Spin.Covariance.RowComparison
public import SigmaModel.Proofs.Spin.Source.CovarianceWeights

/-! L3688–L3691. The leading mixed covariance is stable under truncation
of both rows in the actual period. -/

public section

namespace SigmaModel.SpinCovarianceProof

open ObsTorus SpinSource

/-- Integrating a bounded function against a summable row equals integrating
against its fibre sums. -/
theorem scalar_fibre_sum {I J : Type} [Fintype J] (ι : I → J)
    (p : I → ℝ) (hp : Summable (fun i => |p i|)) (f : J → ℝ) :
    (∑' i, p i*f (ι i)) = ∑ j, (∑' i : {i // ι i = j}, p i.1)*f j := by
  classical
  let B := ∑ j, |f j|
  have hB (j) : |f j| ≤ B := Finset.single_le_sum (fun k _ => abs_nonneg (f k))
    (Finset.mem_univ j)
  have hs : Summable (fun i => |p i*f (ι i)|) := (hp.mul_right B).of_nonneg_of_le
    (fun i => abs_nonneg _) (fun i => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _))
  have h : Summable (fun i => p i*f (ι i)) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hs
  rw [← h.hasSum.tsum_fiberwise ι |>.tsum_eq,tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  have he (i : {i // ι i = j}) : f (ι i.1) = f j := congrArg f i.2
  change (∑' i : {i // ι i = j}, p i.1*f (ι i.1)) = _
  simp_rw [he,tsum_mul_right]

/-- Both fibre sums may be moved through the bilinear form. -/
theorem folded_bilinear_rows {I J : Type} [Fintype J] (ι : I → J)
    (p q : I → ℝ) (hp : Summable (fun i => |p i|)) (hq : Summable (fun i => |q i|))
    (C : J → J → ℝ) :
    (∑ u, ∑ v, (∑' i : {i // ι i = u}, p i.1)*C u v*
      (∑' i : {i // ι i = v}, q i.1)) =
      ∑' x, ∑' y, p x*C (ι x) (ι y)*q y := by
  have he (x : I) : (∑' y, p x*C (ι x) (ι y)*q y) =
      p x*(∑ v, (∑' i : {i // ι i = v}, q i.1)*C (ι x) v) := by
    rw [← scalar_fibre_sum ι q hq (C (ι x)),← tsum_mul_left]
    exact tsum_congr fun y => by ring
  simp_rw [he]
  rw [scalar_fibre_sum ι p hp (fun u => ∑ v, (∑' i : {i // ι i = v}, q i.1)*C u v)]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Truncation on the actual period costs two exponential tails, uniformly
even for the two distinct centres. -/
theorem period_sharp_mixed {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) {o o' : Lattice} {r : ℕ}
    (x : spinWindow o r) (y : spinWindow o' r) (hx : x.1 = o) (hy : y.1 = o')
    (p q : Lattice → ℝ) (a B K : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hp : StarLe a o p B) (hq : StarLe a o' q B) (hpm : HasSum p 1)
    (C : G → G → ℝ) (hC : ∀ u v, |C u v| ≤ K) :
    |(∑ u : spinWindow o r, ∑ v : spinWindow o' r,
      spinSharp x r p u*C (T.proj u.1) (T.proj v.1)*spinSharp y r q v) -
      ∑ u : G, ∑ v : G, (∑' i : {i // T.proj i = u}, p i.1)*C u v*
        (∑' i : {i // T.proj i = v}, q i.1)| ≤
        2*K*(1+3*B)*B*Real.exp (-a*((r:ℝ)/10)) := by
  rw [folded_bilinear_rows T.proj p q (star_abs_mass ha o p hp).1
    (star_abs_mass ha o' q hq).1 C]
  exact (sharp_bilinear_planar x y hx hy p q ha hB hp hq hpm
    (fun u v => C (T.proj u) (T.proj v)) K hK (fun u v => hC _ _)).trans_eq (by ring)

end SigmaModel.SpinCovarianceProof
