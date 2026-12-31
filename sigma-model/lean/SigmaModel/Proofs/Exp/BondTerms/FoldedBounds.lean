module

public import SigmaModel.Proofs.Exp.BondTerms.OtherKernel
public import SigmaModel.Proofs.Exp.BondTerms.OtherInvariant
public import SigmaModel.Proofs.Exp.BondTerms.LocalFold

/-!
# Absolute regional sums and support of the folded coefficients (L1407, L1416)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsTorus.PeriodQuotient

theorem fold_row_budget {Γ I J I' J' : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J') {A : I → J → ℝ} {R : ℝ}
    (hrow : RowLe A R) (hcol : RowLe (kerT A) R) (hi : P.Invariant Q A) :
    RowLe (P.fold Q A) R ∧ RowLe (kerT (P.fold Q A)) R := by
  have h : KernelLe (fun _ _ => 0) 0 A R R := by
    simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul]
    exact ⟨hrow, hcol⟩
  have hf := P.fold_bound Q (d' := fun _ _ => 0) (by norm_num : (0 : ℝ) ≤ 0)
    hi (fun _ _ => le_rfl) h
  simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, RowLe, kerT] using hf

theorem fold_nonzero_at {Γ I J I' J' : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J') {A : I → J → ℝ}
    (hi : P.Invariant Q A) (i : I) (j : J')
    (h : P.fold Q A (P.proj i) j ≠ 0) :
    ∃ z, Q.proj z = j ∧ A i z ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  exact h (fold_eq_zero_at P Q hi i j hn)

theorem sum_abs_bound {I J K : Type} [Fintype K] {A : I → J → ℝ} {R : ℝ}
    (h : RowLe A R) (i : I) (f : K → J) (hf : Function.Injective f) :
    ∑ k, |A i (f k)| ≤ R := by
  classical
  rw [← Finset.sum_image (g := f) (f := fun j => |A i j|)
    (fun a _ b _ h => hf h)]
  have hh := (h i).1.sum_le_tsum (Finset.univ.image f) (fun _ _ => norm_nonneg _)
  simpa only [Real.norm_eq_abs] using hh.trans (h i).2

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G')

theorem root'_fold_rows {b : ℝ} {ε : EdgeCoef} (hR : X.O.root' = edgeKer ε)
    (hsym : ∀ e f, X.O.root' e f = X.O.root' f e) (hroot : RowLe X.cutO.root' b) :
    RowLe X.ker.root' b := by
  let Q := (coarseSites X.T').edges
  have hi : Q.Invariant Q X.cutO.root' := root_cut_inv X.T' hR (s := cutRange X.M)
  have hsym' : kerT X.cutO.root' = X.cutO.root' := by
    funext e f
    have he : placeDist (X.g.coarsePlace e) (X.g.coarsePlace f) =
      placeDist (X.g.coarsePlace f) (X.g.coarsePlace e) := by
      unfold placeDist
      rw [← neg_sub (X.g.coarsePlace f) (X.g.coarsePlace e), euclNorm_neg]
    change (if placeDist (X.g.coarsePlace f) (X.g.coarsePlace e) ≤ (cutRange X.M : ℝ)
        then X.O.root' f e else 0) =
      (if placeDist (X.g.coarsePlace e) (X.g.coarsePlace f) ≤ (cutRange X.M : ℝ)
        then X.O.root' e f else 0)
    rw [he, hsym e f]
  have ht : RowLe (kerT X.cutO.root') b := hsym' ▸ hroot
  exact (fold_row_budget Q Q hroot ht hi).1

theorem m_fold_cols {b : ℝ} {ε : EdgeCoef} (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hR : X.O.root' = edgeKer ε) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (hO : X.O.IsCovariant X.g) (hm : RowLe X.cutO.isoM b) (hmt : RowLe (kerT X.cutO.isoM) b) :
    RowLe (kerT X.ker.isoM) b :=
  (fold_row_budget ((fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T'))
    (coarseSites X.T').rows hm hmt (m_cut_inv X.T X.T' hg hc hR hex hO)).2

theorem root'_lift_nonzero {ε : EdgeCoef} (hR : X.O.root' = edgeKer ε) (e : EdgeOf Lattice)
    (f : EdgeOf G') (hf : X.ker.root' (projEdge X e) f ≠ 0) :
    ∃ z : EdgeOf Lattice, projEdge X z = f ∧ X.cutO.root' e z ≠ 0 :=
  fold_nonzero_at (coarseSites X.T').edges (coarseSites X.T').edges
    (root_cut_inv X.T' hR) e f hf

theorem m_coarse_lift_nonzero {ε : EdgeCoef} (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hR : X.O.root' = edgeKer ε)
    (hex : X.O.IsExact unitStep unitStep X.S.c₀) (hO : X.O.IsCovariant X.g)
    (r : RowOf Lattice) (Y : G')
    (hY : X.ker.isoM (Sum.inr Y) (r.1, projEdge X r.2) ≠ 0) :
    ∃ Z : Lattice, X.T'.proj Z = Y ∧ X.cutO.isoM (Sum.inr Z) r ≠ 0 := by
  let P := (fineSites X.T X.T' hg hc).rows.sum (coarseSites X.T')
  let Q := (coarseSites X.T').rows
  have hi : P.Invariant Q X.cutO.isoM := m_cut_inv X.T X.T' hg hc hR hex hO
  have hY' : Q.fold P (kerT X.cutO.isoM) (Q.proj r) (Sum.inr Y) ≠ 0 := by
    rw [fold_transpose P Q hi]
    exact hY
  obtain ⟨z, hz, h⟩ := fold_nonzero_at Q P hi.transpose r (Sum.inr Y) hY'
  cases z with
  | inl z => contradiction
  | inr Z => exact ⟨Z, Sum.inr.inj hz, h⟩

end SigmaModel.BondTerms
