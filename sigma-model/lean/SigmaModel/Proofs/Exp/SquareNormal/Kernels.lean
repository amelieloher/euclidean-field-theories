module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport

/-!
# Absolute row bounds for SquareErrorNormal (L1361–L1374)

Cutting and folding never increase the absolute row sum. These bounds apply to the
finite regional row matrices before taking rotation derivatives.
-/

public section

namespace SigmaModel.SquareNormal

private theorem fold_row_bound {I J J' : Type} (p : J → J') (A : I → J → ℝ)
    (x : I) (h : Summable (fun j => ‖A x j‖)) :
    Summable (fun y => ‖foldKernel id p A x y‖) ∧
      (∑' y, ‖foldKernel id p A x y‖) ≤ ∑' j, ‖A x j‖ := by
  let e := Equiv.sigmaFiberEquiv p
  have he := e.summable_iff.mpr h
  have hb (y : J') : ‖foldKernel id p A x y‖ ≤
      ∑' j : {j // p j = y}, ‖A x j‖ :=
    norm_tsum_le_tsum_norm (h.subtype _)
  have hs := he.sigma.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact ⟨hs, (hs.tsum_le_tsum hb he.sigma).trans
    (he.tsum_sigma.symm.trans (e.tsum_eq (fun j => ‖A x j‖))).le⟩

private theorem unweight_cut_row {I J : Type} (A : I → J → ℝ) (P : I → J → Prop)
    [DecidableRel P] (d : I → J → ℝ) (x : I) {c B : ℝ}
    (hc : 0 ≤ c) (hd : ∀ y, 0 ≤ d x y)
    (h : Summable (fun y => Real.exp (c * d x y) * ‖A x y‖) ∧
      (∑' y, Real.exp (c * d x y) * ‖A x y‖) ≤ B) :
    Summable (fun y => ‖if P x y then A x y else 0‖) ∧
      (∑' y, ‖if P x y then A x y else 0‖) ≤ B := by
  have hle (y : J) : ‖if P x y then A x y else 0‖ ≤
      Real.exp (c * d x y) * ‖A x y‖ := by
    split_ifs
    · exact le_mul_of_one_le_left (norm_nonneg _) (by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonneg hc (hd y)))
    · simpa only [norm_zero] using mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hs := h.1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact ⟨hs, (hs.tsum_le_tsum hle h.1).trans h.2⟩

private theorem cut_fold_row {I J I' J' : Type} (l : I' → I) (p : J → J')
    (A : I → J → ℝ) (P : I → J → Prop) [DecidableRel P] (d : I → J → ℝ)
    (x : I') {c B : ℝ} (hc : 0 ≤ c) (hd : ∀ y, 0 ≤ d (l x) y)
    (h : Summable (fun y => Real.exp (c * d (l x) y) * ‖A (l x) y‖) ∧
      (∑' y, Real.exp (c * d (l x) y) * ‖A (l x) y‖) ≤ B) :
    Summable (fun y => ‖foldKernel l p (fun i j => if P i j then A i j else 0) x y‖) ∧
      (∑' y, ‖foldKernel l p (fun i j => if P i j then A i j else 0) x y‖) ≤ B := by
  obtain ⟨hs, hb⟩ := unweight_cut_row A P d (l x) hc hd h
  obtain ⟨hf, hf'⟩ := fold_row_bound p (fun i j => if P i j then A i j else 0) (l x) hs
  exact ⟨hf, hf'.trans hb⟩

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

theorem fine_root_sum {c B : ℝ} (hc : 0 ≤ c) (hB : X.O.IsBounded X.g c B)
    (e : EdgeOf G) :
    Summable (fun f => ‖X.ker.root e f‖) ∧ (∑' f, ‖X.ker.root e f‖) ≤ B := by
  classical
  exact cut_fold_row (fun f : EdgeOf G => (X.T.lift f.1, f.2))
    (fun f : EdgeOf Lattice => (X.T.proj f.1, f.2)) X.O.root
    (fun e f => placeDist (edgePlace e) (edgePlace f) ≤ cutRange X.M)
    (fun e f => euclNorm (e.1 - f.1)) e hc (fun _ => Real.sqrt_nonneg _)
    (hB.root.1 _)

theorem coarse_root_sum {c B : ℝ} (hc : 0 ≤ c) (hB : X.O.IsBounded X.g c B)
    (e : EdgeOf G') :
    Summable (fun f => ‖X.ker.root' e f‖) ∧ (∑' f, ‖X.ker.root' e f‖) ≤ B := by
  classical
  exact cut_fold_row (fun f : EdgeOf G' => (X.T'.lift f.1, f.2))
    (fun f : EdgeOf Lattice => (X.T'.proj f.1, f.2)) X.O.root'
    (fun e f => placeDist (X.g.coarsePlace e) (X.g.coarsePlace f) ≤ cutRange X.M)
    (fun e f => euclNorm (e.1 - f.1)) e hc (fun _ => Real.sqrt_nonneg _)
    (hB.root'.1 _)

theorem isoM_sum {c B : ℝ} (hc : 0 ≤ c) (hB₀ : 0 ≤ B)
    (hB : X.O.IsBounded X.g c B) (hg : X.g.IsLawful) (h : RowOf G ⊕ G') :
    Summable (fun f => ‖X.ker.isoM h f‖) ∧ (∑' f, ‖X.ker.isoM h f‖) ≤ B := by
  classical
  cases h with
  | inl ρ =>
    have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
    have h := cut_fold_row (fun ρ : RowOf G => (ρ.1, X.T.lift ρ.2.1, ρ.2.2))
      (fun f : RowOf Lattice => (f.1, X.T'.proj f.2.1, f.2.2))
      (fun ρ f => X.O.isoM (Sum.inl ρ) f)
      (fun ρ f => placeDist (edgePlace ρ.2) (X.g.coarsePlace f.2) ≤ cutRange X.M)
      (fun ρ f => X.g.centreDist (rowSite ρ) (rowSite f) / X.g.side)
      ρ hc (fun _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      (hB.isoM_fine.1 _)
    exact ⟨h.1, h.2.trans (div_le_self hB₀ hs)⟩
  | inr Y =>
    exact cut_fold_row X.T'.lift
      (fun f : RowOf Lattice => (f.1, X.T'.proj f.2.1, f.2.2))
      (fun Y f => X.O.isoM (Sum.inr Y) f)
      (fun Y f => placeDist (X.g.blockPlace Y) (X.g.coarsePlace f.2) ≤ cutRange X.M)
      (fun Y f => euclNorm (Y - rowSite f)) Y hc (fun _ => Real.sqrt_nonneg _)
      (hB.isoM_coarse.1 _)

theorem finite_abs_sum {I J : Type} [Fintype I] (f : J → ℝ)
    (e : I → J) (he : Function.Injective e) {C : ℝ}
    (h : Summable (fun j => ‖f j‖) ∧ (∑' j, ‖f j‖) ≤ C) :
    ∑ i, ‖f (e i)‖ ≤ C := by
  calc
    _ = ∑' i : I, ‖f (e i)‖ := (tsum_fintype _).symm
    _ ≤ ∑' j, ‖f j‖ := (h.1.comp_injective he).tsum_le_tsum_of_inj e he
      (fun _ _ => norm_nonneg _) (fun _ => le_rfl) h.1
    _ ≤ C := h.2

private theorem grad_row_sum (T : Periods G) (e : EdgeOf G) :
    Summable (fun x => ‖gradKer T.step e x‖) ∧ (∑' x, ‖gradKer T.step e x‖) ≤ 2 := by
  simpa using (ObsEnergy.grad_bound T (a := 0) (by norm_num)).1 e

private theorem grad_entry_le (T : Periods G) (e : EdgeOf G) (x : G) :
    ‖gradKer T.step e x‖ ≤ 1 := by
  unfold gradKer
  split_ifs <;> norm_num

private theorem row_product_sum (T : Periods G) (a : EdgeOf G → ℝ) {B : ℝ}
    (ha : Summable (fun f => ‖a f‖)) (hB : (∑' f, ‖a f‖) ≤ B) (S : Finset G) :
    ∑ x ∈ S, ‖∑' f, a f * gradKer T.step f x‖ ≤ 2 * B := by
  classical
  have hterm (x : G) : Summable (fun f => ‖a f‖ * ‖gradKer T.step f x‖) :=
    ha.of_nonneg_of_le (fun _ => by positivity)
      (fun f => mul_le_of_le_one_right (norm_nonneg _) (grad_entry_le T f x))
  calc
    _ ≤ ∑ x ∈ S, ∑' f, ‖a f‖ * ‖gradKer T.step f x‖ := by
      apply Finset.sum_le_sum
      intro x hx
      simpa only [norm_mul] using
        (norm_tsum_le_tsum_norm (f := fun f => a f * gradKer T.step f x)
          (by simpa only [norm_mul] using hterm x))
    _ = ∑' f, ∑ x ∈ S, ‖a f‖ * ‖gradKer T.step f x‖ :=
      (Summable.tsum_finsetSum (fun x _ => hterm x)).symm
    _ ≤ ∑' f, ‖a f‖ * 2 := by
      have hs : Summable (fun f => ∑ x ∈ S, ‖a f‖ * ‖gradKer T.step f x‖) := by
        simpa only [Finset.sum_apply] using (summable_sum (s := S) (fun x _ => hterm x))
      apply hs.tsum_le_tsum _ (ha.mul_right 2)
      intro f
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (((grad_row_sum T f).1.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans
          (grad_row_sum T f).2) (norm_nonneg _)
    _ ≤ 2 * B := by rw [tsum_mul_right]; linarith

private theorem avg_row_sum {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (ha : X.O.avg = X.g.avg) (Y : G') :
    Summable (fun x => ‖X.ker.avg Y x‖) ∧ (∑' x, ‖X.ker.avg Y x‖) ≤ 1 := by
  classical
  let e := ObsEnergy.blockSiteEquiv hg.lawful hc
  let Q := foldKernel X.T'.lift X.T.proj X.g.avg
  have hQ : X.ker.avg = Q := by
    change foldKernel X.T'.lift X.T.proj X.O.avg = _
    rw [ha]
  rw [hQ]
  let S := Finset.univ.image (fun k : X.g.block => e (Y, k))
  have hzero (x : G) (hx : x ∉ S) : ‖Q Y x‖ = 0 := by
    obtain ⟨⟨Z, k⟩, rfl⟩ := e.surjective x
    have hn : Z ≠ Y := by
      intro h; subst Z
      exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simp [Q, e, ObsEnergy.avg_at_site hg.lawful hc, hn]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, Finset.sum_image]
  · simp only [Q, e, ObsEnergy.avg_at_site hg.lawful hc, ite_true,
      Real.norm_of_nonneg (ObsEnergy.grid_weight_nonneg hg _)]
    rw [ObsEnergy.grid_weight_sum hg]
  · intro a ha b hb he
    exact congrArg Prod.snd (e.injective he)

theorem rowK_sum {A : ℕ → ℝ} {c B : ℝ} (hc₀ : X.S.c₀ ≤ 1)
    (hB₀ : 0 ≤ B) (hc : 0 ≤ c) (hB : X.O.IsBounded X.g c B)
    (hg : X.g.IsRegular A) (hco : X.T.IsCoarse X.g X.T') (ha : X.O.avg = X.g.avg)
    (h : RowOf G ⊕ G') (S : Finset G) :
    ∑ x ∈ S, |X.rowK h x| ≤ 2 * (1 + B) := by
  classical
  cases h with
  | inl ρ =>
    change ∑ x ∈ S, |rowKer X.T.step X.S.c₀ X.ker.root ρ x| ≤ _
    by_cases hρ : ρ.1 = 0
    · simp only [rowKer, hρ, ite_true, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        ← Finset.mul_sum]
      have hs : √X.S.c₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hc₀
      have ht := ((grad_row_sum X.T ρ.2).1.sum_le_tsum S
        (fun _ _ => norm_nonneg _)).trans (grad_row_sum X.T ρ.2).2
      have hh := mul_le_mul hs ht (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
      simp only [Real.norm_eq_abs, one_mul] at hh
      linarith
    · simp only [rowKer, hρ, ite_false, kerMul, ← Real.norm_eq_abs]
      exact (row_product_sum X.T (X.ker.root ρ.2)
        (fine_root_sum X hc hB ρ.2).1 (fine_root_sum X hc hB ρ.2).2 S).trans (by linarith)
  | inr Y =>
    change ∑ x ∈ S, |-(X.ker.avg Y x)| ≤ _
    simp only [abs_neg, ← Real.norm_eq_abs]
    have hh := avg_row_sum X hg hco ha Y
    exact ((hh.1.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans hh.2).trans (by linarith)

end SigmaModel.SquareNormal
