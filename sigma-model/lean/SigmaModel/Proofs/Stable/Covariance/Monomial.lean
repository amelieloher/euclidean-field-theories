module

public import SigmaModel.Statements.Stable.Comparison
import SigmaModel.Proofs.Stable.Covariance.Coordinates
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Pair
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Covariance of labelled spin monomials

`RotorMonomialCovariance`, L6512 and L6549–L6555.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SigmaModel

noncomputable section

private theorem cumulant_reindex {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : Measure Ω) (e : ι ≃ κ) (X : κ → Ω → ℂ) :
    Bg.jointCumulant μ X = Bg.jointCumulant μ (fun i => X (e i)) := by
  have h := Bg.Cumulants.subsetCumulant_map e.toEmbedding
    (fun b => ∫ x, ∏ i ∈ b, X i x ∂μ) (univ : Finset ι)
  rw [map_univ_equiv] at h
  simpa only [Bg.jointCumulant, Bg.Cumulants.subsetCumulant, prod_map,
    Equiv.toEmbedding_apply] using h

/-- Bounds the number of partitions and the cumulants of unit-bounded factors. -/
private def partitionEnvelope (N : ℕ) : ℝ :=
  1 + ∑ r ∈ range (N + 1),
    (Fintype.card (Finpartition (univ : Finset (Fin r))) : ℝ) * N.factorial

private theorem partitionEnvelope_ge_one (N : ℕ) : 1 ≤ partitionEnvelope N := by
  unfold partitionEnvelope
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

private theorem partition_count_mul_factorial_le {N r : ℕ} (hr : r ≤ N) :
    (Fintype.card (Finpartition (univ : Finset (Fin r))) : ℝ) * N.factorial ≤
      partitionEnvelope N := by
  unfold partitionEnvelope
  exact (single_le_sum
    (f := fun j => (Fintype.card (Finpartition (univ : Finset (Fin j))) : ℝ) * N.factorial)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hr))).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem norm_cumulant_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℂ) {N : ℕ} (hcard : Fintype.card ι ≤ N)
    (hX : ∀ i x, ‖X i x‖ ≤ 1) :
    ‖Bg.jointCumulant μ X‖ ≤ partitionEnvelope N := by
  let e := (Fintype.equivFin ι).symm
  have hmoment (b : Finset (Fin (Fintype.card ι))) :
      ‖∫ x, ∏ i ∈ b, X (e i) x ∂μ‖ ≤ 1 := by
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (Filter.Eventually.of_forall fun x => (Finset.norm_prod_le b _).trans
        (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hX (e i) x))))
  rw [cumulant_reindex μ e, Bg.jointCumulant]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (N.factorial : ℝ))
    fun π _ => ?_).trans ?_)
  · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_natCast]
    have hprod := (Finset.norm_prod_le π.parts _).trans
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun b _ => hmoment b))
    have hsize : π.parts.card - 1 ≤ N :=
      (Nat.sub_le _ _).trans (π.card_parts_le_card.trans (by simpa using hcard))
    exact mul_le_of_le_one_right (by positivity) hprod |>.trans
      (by exact_mod_cast Nat.factorial_le hsize)
  · simpa only [sum_const, card_univ, nsmul_eq_mul] using
      partition_count_mul_factorial_le hcard

private def labelGroup {k l : ℕ} (i : Fin (k + l)) : Fin 2 :=
  Fin.addCases (fun _ => 0) (fun _ => 1) i

private theorem labelGroup_filter_left (k l : ℕ) :
    (univ : Finset (Fin (k + l))).filter (fun i => labelGroup i = 0) =
      univ.map (Fin.castAddEmb l) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castAddEmb_apply]
  refine Fin.addCases
    (motive := fun i => labelGroup i = 0 ↔ ∃ j : Fin k, Fin.castAdd l j = i) ?_ ?_ i
  · intro j
    simp only [labelGroup, Fin.addCases_left, true_iff]
    exact ⟨j, rfl⟩
  · intro j
    simp only [labelGroup, Fin.addCases_right, one_ne_zero, false_iff, not_exists]
    intro t h
    have eq := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at eq
    omega

private theorem labelGroup_filter_right (k l : ℕ) :
    (univ : Finset (Fin (k + l))).filter (fun i => labelGroup i = 1) =
      univ.map (Fin.natAddEmb k) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_map, Fin.natAddEmb_apply]
  refine Fin.addCases
    (motive := fun i => labelGroup i = 1 ↔ ∃ j : Fin l, Fin.natAdd k j = i) ?_ ?_ i
  · intro j
    simp only [labelGroup, Fin.addCases_left, zero_ne_one, false_iff, not_exists]
    intro t h
    have eq := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at eq
    omega
  · intro j
    simp only [labelGroup, Fin.addCases_right, true_iff]
    exact ⟨j, rfl⟩

private def splitBlock {k l : ℕ} (b : Finset (Fin (k + l))) :
    ({i : Fin k // Fin.castAdd l i ∈ b} ⊕ {j : Fin l // Fin.natAdd k j ∈ b}) ≃ b :=
  (Equiv.subtypeSum (p := fun i => finSumFinEquiv i ∈ b)).symm.trans
    (finSumFinEquiv.subtypeEquiv fun _ => Iff.rfl)

private theorem mixed_block_nonempty {k l : ℕ} (b : Finset (Fin (k + l)))
    (h : ∃ i ∈ b, ∃ j ∈ b, labelGroup i ≠ labelGroup j) :
    Nonempty {i : Fin k // Fin.castAdd l i ∈ b} ∧
      Nonempty {j : Fin l // Fin.natAdd k j ∈ b} := by
  obtain ⟨i, hi, j, hj, hij⟩ := h
  have hleft : ∃ t ∈ b, labelGroup t = 0 := by
    by_contra! hno
    exact hij ((Fin.eq_one_of_ne_zero _ (hno i hi)).trans
      (Fin.eq_one_of_ne_zero _ (hno j hj)).symm)
  have hright : ∃ t ∈ b, labelGroup t = 1 := by
    by_contra! hno
    have hzero (t) (ht : t ∈ b) : labelGroup t = 0 := by
      by_contra hn
      exact hno t ht (Fin.eq_one_of_ne_zero _ hn)
    exact hij ((hzero i hi).trans (hzero j hj).symm)
  obtain ⟨x, hx, hx0⟩ := hleft
  obtain ⟨y, hy, hy1⟩ := hright
  have hx' : x ∈ univ.map (Fin.castAddEmb l) := by
    rw [← labelGroup_filter_left]
    simp [hx0]
  have hy' : y ∈ univ.map (Fin.natAddEmb k) := by
    rw [← labelGroup_filter_right]
    simp [hy1]
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx'
  obtain ⟨j, _, rfl⟩ := mem_map.mp hy'
  exact ⟨⟨⟨i, hx⟩⟩, ⟨⟨j, hy⟩⟩⟩

private def complexLabels {Ω : Type*} {k l : ℕ} (F : Fin k → Ω → ℝ) (G : Fin l → Ω → ℝ) :
    Fin (k + l) → Ω → ℂ :=
  Fin.addCases (fun i x => (F i x : ℂ)) (fun j x => (G j x : ℂ))

private theorem mixed_block_bound {m n k l : ℕ} {C : ℝ} (hcoord : RotorCoordinateBound m C)
    (hn : 3 ≤ n) {V : Type} [Fintype V] [DecidableEq V] (g : SpinGraph V)
    (hg : g.Ferromagnetic) {A B : Finset V} (hAB : Disjoint A B)
    (hA : A.card ≤ m) (hB : B.card ≤ m) (hk : k ≤ m) (hl : l ≤ m)
    (a : Fin k → A × Fin n) (c : Fin l → B × Fin n) (b : Finset (Fin (k + l)))
    (hmixed : ∃ i ∈ b, ∃ j ∈ b, labelGroup i ≠ labelGroup j) :
    let X := complexLabels (fun i (q : Config V n) => (q (a i).1 : Amb n) (a i).2)
      (fun j q => (q (c j).1 : Amb n) (c j).2)
    ‖Bg.jointCumulant (g.law n) (fun i : b => X i)‖ ≤
      C / (n : ℝ) * ∑ x ∈ A, ∑ y ∈ B, g.correlation n x y := by
  dsimp only
  let L := {i : Fin k // Fin.castAdd l i ∈ b}
  let R := {j : Fin l // Fin.natAdd k j ∈ b}
  have ⟨hL, hR⟩ : Nonempty L ∧ Nonempty R := mixed_block_nonempty b hmixed
  have hLc : Fintype.card L ≤ k := by
    simpa using Fintype.card_le_of_injective (fun i : L => i.val) Subtype.val_injective
  have hRc : Fintype.card R ≤ l := by
    simpa using Fintype.card_le_of_injective (fun j : R => j.val) Subtype.val_injective
  let eL := (Fintype.equivFin L).symm
  let eR := (Fintype.equivFin R).symm
  let e := finSumFinEquiv.symm.trans ((eL.sumCongr eR).trans (splitBlock b))
  have heL (i : Fin (Fintype.card L)) :
      (e (Fin.castAdd (Fintype.card R) i)).val = Fin.castAdd l (eL i).val := by
    rw [← finSumFinEquiv_apply_left]
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have heR (j : Fin (Fintype.card R)) :
      (e (Fin.natAdd (Fintype.card L) j)).val = Fin.natAdd k (eR j).val := by
    rw [← finSumFinEquiv_apply_right]
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [cumulant_reindex _ e]
  refine le_trans (le_of_eq ?_) (hcoord n hn V g hg A B hAB hA hB _ _
    (Fintype.card_pos_iff.mpr hL) (hLc.trans hk) (Fintype.card_pos_iff.mpr hR) (hRc.trans hl)
    (fun i => a (eL i).val) (fun j => c (eR j).val))
  congr 2
  funext i
  induction i using Fin.addCases with
  | left j =>
    rw [heL, complexLabels, Fin.addCases_left]
    exact (Fin.addCases_left (motive := fun _ => Config V n → ℂ)
      (left := fun i q => (q (a (eL i).val).1 : Amb n) (a (eL i).val).2)
      (right := fun i q => (q (c (eR i).val).1 : Amb n) (c (eR i).val).2) j).symm
  | right j =>
    rw [heR, complexLabels, Fin.addCases_right]
    exact (Fin.addCases_right (motive := fun _ => Config V n → ℂ)
      (left := fun i q => (q (a (eL i).val).1 : Amb n) (a (eL i).val).2)
      (right := fun i q => (q (c (eR i).val).1 : Amb n) (c (eR i).val).2) j).symm

private theorem norm_partition_sum_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N r : ℕ} (hr : r ≤ N)
    (X : Fin r → Ω → ℂ) (hX : ∀ i x, ‖X i x‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    (s : Finset (Finpartition (univ : Finset (Fin r))))
    (hmixed : ∀ π ∈ s, ∃ b ∈ π.parts, ‖Bg.jointCumulant μ (fun i : b => X i)‖ ≤ T) :
    ‖∑ π ∈ s, ∏ b ∈ π.parts, Bg.jointCumulant μ (fun i : b => X i)‖ ≤
      partitionEnvelope N ^ (N + 1) * T := by
  classical
  let D := partitionEnvelope N
  have hD : 1 ≤ D := partitionEnvelope_ge_one N
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hbnd (π : Finpartition (univ : Finset (Fin r))) (hπ : π ∈ s) :
      ‖∏ b ∈ π.parts, Bg.jointCumulant μ (fun i : b => X i)‖ ≤ D ^ N * T := by
    obtain ⟨b, hb, hbT⟩ := hmixed π hπ
    rw [← prod_erase_mul _ _ hb, norm_mul]
    refine mul_le_mul ?_ hbT (norm_nonneg _) (pow_nonneg hD0 _)
    refine (Finset.norm_prod_le _ _).trans
      ((prod_le_prod₀ (g := fun _ => D) (fun _ _ => norm_nonneg _) fun c _ => ?_).trans ?_)
    · refine norm_cumulant_le μ _ ?_ (fun i x => hX i x)
      rw [Fintype.card_coe]
      exact (card_le_card (subset_univ c)).trans (by simpa using hr)
    · rw [prod_const]
      exact pow_le_pow_right₀ hD
        (card_erase_le.trans (π.card_parts_le_card.trans (by simpa using hr)))
  have hcount : (s.card : ℝ) ≤ D := calc
    _ ≤ (Fintype.card (Finpartition (univ : Finset (Fin r))) : ℝ) := by
      exact_mod_cast card_le_univ s
    _ ≤ (Fintype.card (Finpartition (univ : Finset (Fin r))) : ℝ) * N.factorial :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos N)
    _ ≤ D := partition_count_mul_factorial_le hr
  calc
    _ ≤ ∑ π ∈ s, ‖∏ b ∈ π.parts, Bg.jointCumulant μ (fun i : b => X i)‖ := norm_sum_le _ _
    _ ≤ ∑ _π ∈ s, D ^ N * T := sum_le_sum hbnd
    _ = (s.card : ℝ) * (D ^ N * T) := by simp [nsmul_eq_mul]
    _ ≤ D * (D ^ N * T) := mul_le_mul_of_nonneg_right hcount (mul_nonneg (pow_nonneg hD0 _) hT)
    _ = _ := by change _ = D ^ (N + 1) * T; rw [pow_succ]; ring

private theorem grouped_cumulant_eq_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k l : ℕ}
    (F : Fin k → Ω → ℝ) (G : Fin l → Ω → ℝ)
    (hF : MemLp (fun x => ∏ i, F i x) 2 μ) (hG : MemLp (fun x => ∏ j, G j x) 2 μ) :
    let X := complexLabels F G
    Bg.jointCumulant μ (fun j x => ∏ i ∈ univ.filter (fun i => labelGroup i = j), X i x) =
      (covariance (fun x => ∏ i, F i x) (fun x => ∏ j, G j x) μ : ℂ) := by
  dsimp only
  rw [Bg.JointCumulantTwo.proof, covariance_eq_sub hF hG]
  have hleft (x : Ω) :
      (∏ i ∈ univ.filter (fun i => labelGroup i = 0), complexLabels F G i x) =
        ((∏ i, F i x : ℝ) : ℂ) := by
    rw [labelGroup_filter_left, prod_map, Complex.ofReal_prod]
    simp only [Fin.castAddEmb_apply, complexLabels, Fin.addCases_left]
  have hright (x : Ω) :
      (∏ i ∈ univ.filter (fun i => labelGroup i = 1), complexLabels F G i x) =
        ((∏ i, G i x : ℝ) : ℂ) := by
    rw [labelGroup_filter_right, prod_map, Complex.ofReal_prod]
    simp only [Fin.natAddEmb_apply, complexLabels, Fin.addCases_right]
  simp only [hleft, hright, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_sub]
  rfl

private theorem monomial_covariance_small_support
    (hLS : Bg.LeonovShiryaev.Stmt.{0,0}) (hnonneg : RotorCorrelationNonnegative.Stmt)
    {m : ℕ} {C : ℝ} (hC : 0 < C) (hcoord : RotorCoordinateBound m C)
    {n : ℕ} (hn : 3 ≤ n) {V : Type} [Fintype V] [DecidableEq V]
    (g : SpinGraph V) (hg : g.Ferromagnetic) (A B : Finset V) (hAB : Disjoint A B)
    (hA : A.card ≤ m) (hB : B.card ≤ m) {k l : ℕ} (hk : k ≤ m) (hl : l ≤ m)
    (a : Fin k → A × Fin n) (b : Fin l → B × Fin n) :
    |covariance (fun q => ∏ i, (q (a i).1 : Amb n) (a i).2)
      (fun q => ∏ j, (q (b j).1 : Amb n) (b j).2) (g.law n)| ≤
      partitionEnvelope (2 * m) ^ (2 * m + 1) * C / (n : ℝ) *
        ∑ x ∈ A, ∑ y ∈ B, g.correlation n x y := by
  classical
  have hn' : 0 < n := by omega
  let := g.isProbabilityMeasure_law hn'
  let μ := g.law n
  let F (i : Fin k) (q : Config V n) := (q (a i).1 : Amb n) (a i).2
  let G (j : Fin l) (q : Config V n) := (q (b j).1 : Amb n) (b j).2
  let X := complexLabels F G
  have hF : MemLp (fun q => ∏ i, F i q) 2 μ :=
    (continuous_finsetProd _ fun i _ =>
      RotorCovariance.continuous_coordinate (V := V) (a i).1 (a i).2)
      |>.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG : MemLp (fun q => ∏ j, G j q) 2 μ :=
    (continuous_finsetProd _ fun j _ =>
      RotorCovariance.continuous_coordinate (V := V) (b j).1 (b j).2)
      |>.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoordC (x : V) (i : Fin n) :
      let f := fun q : Config V n => ((q x : Amb n) i : ℂ)
      Continuous f ∧ ∀ q, ‖f q‖ ≤ 1 := by
    exact ⟨Complex.continuous_ofReal.comp (RotorCovariance.continuous_coordinate x i),
      fun q => by rw [Complex.norm_real]; exact RotorCovariance.norm_coordinate_le_one q x i⟩
  have hX (i) : Continuous (X i) ∧ ∀ q, ‖X i q‖ ≤ 1 := by
    induction i using Fin.addCases with
    | left j =>
      simpa only [X, complexLabels, Fin.addCases_left] using hcoordC (a j).1 (a j).2
    | right j =>
      simpa only [X, complexLabels, Fin.addCases_right] using hcoordC (b j).1 (b j).2
  have hLp (i : Fin (k + l)) (p : ℝ≥0) : MemLp (X i) p μ :=
    MemLp.of_bound (hX i).1.aestronglyMeasurable 1 (Filter.Eventually.of_forall (hX i).2)
  have hLS' := (hLS μ (k + l) 2 X labelGroup (by decide) hLp).2.2
  change |covariance (fun q => ∏ i, F i q) (fun q => ∏ j, G j q) μ| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← grouped_cumulant_eq_covariance μ F G hF hG, hLS']
  let T := C / (n : ℝ) * ∑ x ∈ A, ∑ y ∈ B, g.correlation n x y
  have hT : 0 ≤ T := mul_nonneg (by positivity)
    (sum_nonneg fun x _ => sum_nonneg fun y _ => hnonneg n hn' V g hg x y)
  refine (norm_partition_sum_le μ (N := 2 * m) (by omega) X (fun i => (hX i).2) hT _
    (fun π hπ => ?_)).trans_eq ?_
  · obtain ⟨c, hc, hmixed⟩ := (Bg.ConnectsTwoGroups.proof labelGroup π).mp (mem_filter.mp hπ).2
    exact ⟨c, hc, mixed_block_bound hcoord hn g hg hAB hA hB hk hl a b c hmixed⟩
  · dsimp only [T]
    ring

theorem RotorMonomialCovariance.proof : RotorMonomialCovariance.Stmt := by
  classical
  intro hLS hnonneg m C _ hC hcoord
  let D := partitionEnvelope (2 * m)
  have hD : 0 < D := zero_lt_one.trans_le (partitionEnvelope_ge_one _)
  refine ⟨D ^ (2 * m + 1) * C, mul_pos (pow_pos hD _) hC, ?_⟩
  intro n hn V _ _ g hg A B hAB k l hk hl a b
  -- The coordinate bound applies to supports of size at most the degree.
  let A₀ := univ.image (fun i => (a i).1.val)
  let B₀ := univ.image (fun j => (b j).1.val)
  have hAs : A₀ ⊆ A := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (a i).1.property
  have hBs : B₀ ⊆ B := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact (b j).1.property
  have hA₀ : A₀.card ≤ m := (card_image_le.trans (by simpa using hk))
  have hB₀ : B₀.card ≤ m := (card_image_le.trans (by simpa using hl))
  let a₀ (i : Fin k) : A₀ × Fin n := ⟨⟨(a i).1.val, mem_image_of_mem _ (mem_univ i)⟩, (a i).2⟩
  let b₀ (j : Fin l) : B₀ × Fin n := ⟨⟨(b j).1.val, mem_image_of_mem _ (mem_univ j)⟩, (b j).2⟩
  have h := monomial_covariance_small_support hLS hnonneg hC hcoord hn g hg A₀ B₀
    (hAB.mono hAs hBs) hA₀ hB₀ hk hl a₀ b₀
  have hcorr := hnonneg n (by omega) V g hg
  have hsums : (∑ x ∈ A₀, ∑ y ∈ B₀, g.correlation n x y) ≤
      ∑ x ∈ A, ∑ y ∈ B, g.correlation n x y := calc
    _ ≤ ∑ x ∈ A₀, ∑ y ∈ B, g.correlation n x y :=
      sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hBs fun y _ _ => hcorr x y
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hAs fun x _ _ => sum_nonneg fun y _ => hcorr x y
  exact h.trans (mul_le_mul_of_nonneg_left hsums (by positivity))

end

end SigmaModel
