module

public import SigmaModel.Proofs.Spin.SameAncestor.RowSum
public import SigmaModel.Proofs.Spin.SameAncestor.PeriodLead
public import SigmaModel.Proofs.Spin.Source.AuxVarianceGeometry
public import SigmaModel.Proofs.Spin.Source.CovarianceWeights

/-! L3688–L3691: compare the auxiliary covariance with the actual
periodized leading covariance, retaining the restored signed row. -/

public section

namespace SigmaModel.SpinSameAncestor

open ObsTrace ObsTorus ObsFold PeriodQuotient SpinSource SpinContraction

/-- The actual folded covariance retains a supported pair up to its
periodic-image tail, at arbitrary representatives. -/
theorem actual_cov_short (D : TraceTower) (X : TorusChain) {j i : ℕ}
    (hX : X.IsCompatible D.grid j) (hi : 0+i < j) (r : ℝ)
    (hLong : (X.per (0+i)).Long (2*r)) (u v : Lattice)
    (hnear : euclNorm (u-v) ≤ r) :
    |D.foldedCov X (0+i) ((X.per (0+i)).proj u) ((X.per (0+i)).proj v) -
        D.C (0+i) u v| ≤ Real.exp (-D.a*r)*D.M := by
  let T := X.per (0+i)
  let P := coarseSites T
  have H : D.foldedCov X (0+i) (T.proj u) (T.proj v) =
      ∑' z : {z // T.proj z = T.proj v}, D.C (0+i) u z.val :=
    fold_at_lift P P (D.cov_invariant X hX hi) u (T.proj v)
  rw [H]
  obtain ⟨hs,hb⟩ := (D.cov (0+i)).1 u
  apply folded_fiber_error T.proj v D.rate_pos.le (fun z => euclNorm (u-z)) (D.C (0+i) u)
    (fun _ => euclNorm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hs)
    (by simpa only [Real.norm_eq_abs] using hb)
  intro z hz hne
  have hp : T.proj (z-v) = 0 := by rw [map_sub,hz,sub_self]
  have hd := hLong (z-v) (sub_ne_zero.mpr hne) hp
  have ht := euclNorm_add_le (z-u) (u-v)
  rw [show z-u+(u-v) = z-v by abel,show z-u = -(u-z) by abel,euclNorm_neg] at ht
  linarith

private theorem sharp_supported {o : Lattice} {r : ℕ} (x : spinWindow o r)
    (p : Lattice → ℝ) (y : spinWindow o r) (hy : spinSharp x r p y ≠ 0) :
    euclNorm (y.1-x.1) ≤ (r : ℝ)/10 := by
  classical
  by_contra! h
  have hne : y ≠ x := by
    intro he
    subst y
    simp [euclNorm] at h
    linarith [Nat.cast_nonneg (α := ℝ) r]
  unfold spinSharp at hy
  simp [hne,h.not_ge] at hy

/-- The leading auxiliary and periodized variances differ only by the
two restoration tails and the two periodic-image tails. -/
theorem signed_leading_comparison (D : TraceTower) (X : TorusChain) {j i : ℕ}
    [NeZero D.L] (hX : X.IsCompatible D.grid j) (hi : i < j)
    {r : ℕ} (hr : D.L ≤ r) (hLong : (X.per (0+i)).Long (2*(r : ℝ)))
    (o : Lattice) (x : spinWindow o r) (hx : x.1 = o)
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (s : Finset Lattice) (a : Lattice → ℝ)
    (hu : ∑ y ∈ s, |a y| ≤ 1)
    (hp : ∀ y ∈ s, StarLe c o (D.row 0 i y) B)
    (hMass : ∀ y ∈ s, HasSum (D.row 0 i y) 1) :
    let J := foldKernel ((spinAux D.L r).per 0).lift ((spinAux D.L r).per 0).proj (D.C i)
    let ι := fun y : spinWindow o r => inputLabel (D.grid i) o y.1
    let q := fun z => ∑ y ∈ s, a y * pushRow ι (spinSharp x r (D.row 0 i y)) z
    |(∑ u, ∑ v, q u*J u v*q v) -
      (∑ u ∈ s, ∑ v ∈ s, a u*a v*spinPeriodCov (X.per 0) D.grid D.C i u v)| ≤
      (2*Real.exp (-D.a*(r : ℝ))*D.M)*(1+2*B)^2+
        2*D.M*(1+3*B)*(B*Real.exp (-c*((r : ℝ)/10))) := by
  intro J ι q
  let p := fun z => ∑ y ∈ s, a y*D.row 0 i y z
  let T := X.per (0+i)
  let K := fun u v => D.foldedCov X (0+i) (T.proj u) (T.proj v)
  have hq : q = pushRow ι (spinSharp x r p) := by
    rw [sharp_signed_row s a (D.row 0 i) hMass,push_signed_row]
  have hMass' : |∑' z, p z| ≤ 1 := by
    rw [(signed_row_mass s a (D.row 0 i) hMass).tsum_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hu
  have hStar : StarLe c o p B := signed_row_star s a (D.row 0 i) hB hu hp
  have hK (u v : Lattice) : |K u v| ≤ D.M := by
    have H := folded_covariance_row T D.rate_pos.le (D.C (0+i)) (D.cov (0+i)) (T.proj u)
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun v => Real.exp (D.a*T.dist (T.proj u) v) * |D.foldedCov X (0+i) (T.proj u) v|)
      (fun _ _ => by positivity) (Finset.mem_univ (T.proj v))
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg D.rate_pos.le (DriftHighPrediction.dist_nonneg _ _ _)))).trans (hh.trans H)
  have hnear (u v : spinWindow o r) (hu : spinSharp x r p u ≠ 0)
      (hv : spinSharp x r p v ≠ 0) :
      |J (ι u) (ι v)-K u.1 v.1| ≤ 2*Real.exp (-D.a*(r : ℝ))*D.M := by
    have hU := sharp_supported x p u hu
    have hV := sharp_supported x p v hv
    rw [hx] at hU hV
    have h₁ := aux_covariance_short_error D.regular.lawful (by simp [ordinaryGrid])
      hr (D.C i) D.rate_pos.le (D.cov i)
      (fun x y Z => cov_translate D.regular (D.form i) (D.tower.cov i) Z x y)
      o u.1 v.1 hU hV
    have hd := euclNorm_add_le (u.1-o) (o-v.1)
    rw [show u.1-o+(o-v.1) = u.1-v.1 by abel,show o-v.1 = -(v.1-o) by abel,
      euclNorm_neg] at hd
    have h₂ := actual_cov_short D X hX (by simpa using hi) r hLong u.1 v.1 (by
      linarith [hd,hU,hV,Nat.cast_nonneg (α := ℝ) r])
    have h₂' : |K u.1 v.1-D.C i u.1 v.1| ≤ Real.exp (-D.a*(r : ℝ))*D.M := by
      simpa [K,T,Nat.zero_add] using h₂
    calc
      _ ≤ |J (ι u) (ι v)-D.C i u.1 v.1|+|K u.1 v.1-D.C i u.1 v.1| := by
        rw [abs_sub_comm (K u.1 v.1)]
        exact abs_sub_le _ _ _
      _ ≤ Real.exp (-D.a*(r : ℝ))*D.M+Real.exp (-D.a*(r : ℝ))*D.M :=
        add_le_add h₁ h₂'
      _ = _ := by ring
  rw [signed_period_lead D X hX hi s a]
  refine sharp_variance_match_signed x hx p hc hB hStar hMass' q ι ?_ K D.M D.cov_pos.le
    hK J (2*Real.exp (-D.a*(r : ℝ))*D.M) (by have := D.cov_pos; positivity) hnear
  intro f
  rw [hq]
  exact pushRow_read ι _ f

end SigmaModel.SpinSameAncestor
