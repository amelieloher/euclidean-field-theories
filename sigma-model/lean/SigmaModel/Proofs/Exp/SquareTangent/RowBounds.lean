module

public import SigmaModel.Proofs.Exp.SquareTangent.Rows
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# Absolute finite row sums for SquareErrorTangent (L1361–L1374)
-/

public section

namespace SigmaModel.ExpSquareTangent

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem fold_abs_row {I J K : Type} (p : J → K) (l : I → J)
    (A : J → J → ℝ) (x : I) (h : Summable fun j => ‖A (l x) j‖) :
    Summable (fun y => ‖foldKernel l p A x y‖) ∧
      (∑' y, ‖foldKernel l p A x y‖) ≤ ∑' j, ‖A (l x) j‖ := by
  let e := Equiv.sigmaFiberEquiv p
  have hσ := e.summable_iff.mpr h
  have hle (y : K) : ‖foldKernel l p A x y‖ ≤ ∑' j : {j // p j = y}, ‖A (l x) j‖ :=
    norm_tsum_le_tsum_norm (h.subtype _)
  have hs := hσ.sigma.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact ⟨hs, (hs.tsum_le_tsum hle hσ.sigma).trans
    (hσ.tsum_sigma.symm.trans (e.tsum_eq (fun j => ‖A (l x) j‖))).le⟩

theorem root_sum {c C : ℝ} (hc : 0 ≤ c) (hb : X.O.IsBounded X.g c C)
    (e : EdgeOf G) (S : Finset (EdgeOf G)) :
    ∑ f ∈ S, ‖X.ker.root e f‖ ≤ C := by
  let l := fun f : EdgeOf G => (X.T.lift f.1, f.2)
  let p := fun f : EdgeOf Lattice => (X.T.proj f.1, f.2)
  let A := X.cutO.root
  have h := hb.root.1 (l e)
  have hle (f : EdgeOf Lattice) :
      ‖A (l e) f‖ ≤ Real.exp (c * euclNorm ((l e).1 - f.1)) * ‖X.O.root (l e) f‖ := by
    have hx : ‖A (l e) f‖ ≤ ‖X.O.root (l e) f‖ := by
      change ‖if placeDist (edgePlace (l e)) (edgePlace f) ≤ cutRange X.M then
        X.O.root (l e) f else 0‖ ≤ _
      split_ifs <;> simp
    exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg hc (Real.sqrt_nonneg _))))
  have hs := h.1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  obtain ⟨hfold, hsum⟩ := fold_abs_row p l A e hs
  change ∑ f ∈ S, ‖foldKernel l p A e f‖ ≤ C
  exact (hfold.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans
    (hsum.trans ((hs.tsum_le_tsum hle h.1).trans h.2))

theorem regionRow_norm {A : ℕ → ℝ} {c C : ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (hc0 : X.S.c₀ ≤ 1) (hc' : 0 ≤ c) (hb : X.O.IsBounded X.g c C) (_hC : 0 ≤ C)
    (B : Finset G') (h : RowOf G ⊕ G') (hh : h ∈ (Finset.univ ×ˢ X.edges B).disjSum B)
    (hroot : ∀ i e, h = .inl (i, e) → ∀ f, X.ker.root e f ≠ 0 → f ∈ X.edges B)
    (v : G → Amb n) (hv : ∀ x, ‖v x‖ ≤ 1) :
    ‖regionRow X B h v‖ ≤ 2 * max 1 C := by
  classical
  cases h with
  | inl r =>
    obtain ⟨i, e⟩ := r
    have he : e ∈ X.edges B := (Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hh)).2
    rw [fine_regionRow X B i e he (hroot i e rfl)]
    have hdiff (f : EdgeOf G) : ‖v (X.T.tip f) - v f.1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hv (X.T.tip f), hv f.1])
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hs : √X.S.c₀ ≤ 1 := (Real.sqrt_le_sqrt hc0).trans_eq Real.sqrt_one
      exact (mul_le_mul hs (hdiff e) (norm_nonneg _) zero_le_one).trans (by
        linarith [le_max_left 1 C])
    · calc
        _ ≤ ∑ f ∈ X.edges B, ‖X.ker.root e f • (v (X.T.tip f) - v f.1)‖ := norm_sum_le _ _
        _ ≤ ∑ f ∈ X.edges B, ‖X.ker.root e f‖ * 2 := Finset.sum_le_sum fun f _ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hdiff f) (norm_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          linarith [root_sum X hc' hb e (X.edges B), le_max_right 1 C]
  | inr Y =>
    rw [obs_regionRow X B Y (Finset.inr_mem_disjSum.mp hh) hg.lawful hc havg, norm_neg]
    unfold StepGrid.mean
    calc
      _ ≤ ∑ k ∈ X.g.block, ‖X.g.weight k • v (X.T.siteOf X.g X.T' Y k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ X.g.block, X.g.weight k := Finset.sum_le_sum fun k hk => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg k)]
        exact mul_le_of_le_one_right (ObsEnergy.grid_weight_nonneg hg k) (hv _)
      _ ≤ _ := by
        have hs := ObsEnergy.grid_weight_sum hg
        rw [Finset.sum_coe_sort] at hs
        linarith [le_max_left 1 C]

theorem row_abs_sum {A : ℕ → ℝ} {c C : ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (hc0 : X.S.c₀ ≤ 1) (hc' : 0 ≤ c) (hb : X.O.IsBounded X.g c C) (hC : 0 ≤ C)
    (B : Finset G') (h : RowOf G ⊕ G') (hh : h ∈ (Finset.univ ×ˢ X.edges B).disjSum B)
    (hroot : ∀ i e, h = .inl (i, e) → ∀ f, X.ker.root e f ≠ 0 → f ∈ X.edges B)
    (e : Sph n) :
    ∑ x ∈ X.sites B, |X.rowK h x| ≤ 2 * max 1 C := by
  classical
  let v : G → Amb n := fun x => (if X.rowK h x < 0 then (-1 : ℝ) else 1) • (e : Amb n)
  have hv (x : G) : ‖v x‖ ≤ 1 := by simp [v]; split_ifs <;> norm_num
  have hlin := regionRow_norm X hg hc havg hc0 hc' hb hC B h hh hroot v hv
  have heq : regionRow X B h v = (∑ x ∈ X.sites B, |X.rowK h x|) • (e : Amb n) := by
    rw [regionRow, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [v, smul_smul]
    split_ifs with hn
    · rw [abs_of_neg hn, mul_neg_one]
    · rw [abs_of_nonneg (le_of_not_gt hn), mul_one]
  rw [heq, norm_smul, show ‖(e : Amb n)‖ = 1 by simp, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hlin
  exact hlin

end SigmaModel.ExpSquareTangent
