module

public import Phi44.Proofs.S7b.Cumul.Rates
public import Phi44.Proofs.S7b.Cumul.Geometry
public import Phi44.Proofs.S7b.Cumul.Expansion
public import Phi44.Proofs.S7b.Cumul.Tensor
import Phi44.Proofs.S7b.Cumul.Weights
import Phi44.Proofs.S7b.Cumul.Moments
import Phi44.Proofs.S7.Coercive.Geometry

/-!
# Step 3 of Proposition 7.11 and Corollary 7.12

Apply the split estimate to the pieces in the finite expansion, sum the
relative positions, and transfer the remaining weight by its block mean.
-/

open Filter Finset MeasureTheory
open scoped Matrix NNReal

namespace Phi44.Proofs

variable {b M l k : ℕ} [NeZero b] [NeZero M]

private theorem weighted_position_sum {I : Type} [Fintype I] [DecidableEq I]
    (hI : Fintype.card I ≤ k + l) (hk : 1 ≤ k)
    (hb : Odd b) {r₀ a R r c₀ : ℝ} (ha : 0 < a) (ha₀ : a ≤ r₀) (hr : a ≤ r / 2)
    (hc : r₀ ≤ c₀ / b) (hR : R = b * a / (4 * (k + 1)))
    (y : Fin k → TorusSite M) (φ : TorusField M) (L : ℝ)
    (ι : Fin k → I) (o : Fin l → I) (D : (I → TorusSite (b * M)) → ℝ)
    (hD : ∀ X i j, torusDist (X i) (X j) ≤ D X)
    (w : TorusField (b * M)) (hw : ∀ u, 0 ≤ w u) :
    (∑ X : I → TorusSite (b * M),
      (Real.exp (-a * D X - ∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i))) *
      ∑ v, coarseGrowth b r₀ L (X (o v)) φ) * ∑ p, cumulantWeightAt r w (X (o p))) ≤
      ((l : ℝ) ^ 2 * cumulantPositionCost (k + l) k a R) *
        ∑ u, w u * cumulantOutputAt R L y φ (cumulantBlock hb u) := by
  let G (X : I → TorusSite (b * M)) :=
    Real.exp (-a * D X - ∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i)))
  let B := cumulantPositionCost (k + l) k a R *
    ∑ u, w u * cumulantOutputAt R L y φ (cumulantBlock hb u)
  change (∑ X : I → TorusSite (b * M),
    (G X * ∑ v, coarseGrowth b r₀ L (X (o v)) φ) * ∑ p, cumulantWeightAt r w (X (o p))) ≤ _
  calc
    _ = ∑ p, ∑ v, ∑ X : I → TorusSite (b * M),
        (G X * coarseGrowth b r₀ L (X (o v)) φ) * cumulantWeightAt r w (X (o p)) := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_comm
    _ = ∑ v, ∑ p, ∑ X : I → TorusSite (b * M),
        (G X * coarseGrowth b r₀ L (X (o v)) φ) * cumulantWeightAt r w (X (o p)) := sum_comm
    _ ≤ ∑ _v : Fin l, ∑ _p : Fin l, B := by
      refine sum_le_sum fun v _ => sum_le_sum fun p _ => ?_
      exact cumulant_relative_sum hI (by omega) hb ha ha₀ hr hc hR
        y φ L ι (o p) (o v) D hD w hw
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, B]
      ring

/-- All factors in the Step 3 constant, other than the product of the given sizes. -/
@[expose] public noncomputable def cumulantStepCost
    (c₀ r Csplit Cbar : ℝ) (b l k : ℕ) : ℝ :=
  Csplit * (((1 + convexExpMass (cumulantFineRate r k)) * (1 + convexExpMass (r / 2))) ^ l *
    max 1 (convexExpMass (r / 2)) ^ (l - 1)) *
    ((l : ℝ) ^ 2 * cumulantPositionCost (k + l) k (cumulantSplitRate c₀ r b k / l)
      (cumulantRateAt c₀ l k b r)) * ((b : ℝ) ^ 4 * Cbar)

public theorem cumulant_step_cost_pos {c₀ r Csplit Cbar : ℝ}
    (hr : 0 < r) (hCsplit : 0 < Csplit) (hCbar : 1 ≤ Cbar)
    {b l k : ℕ} (hb : 0 < b) (hl : 1 ≤ l) : 0 < cumulantStepCost c₀ r Csplit Cbar b l k := by
  have hq : 0 < cumulantFineRate r k := by unfold cumulantFineRate; positivity
  have hM := (convexExpMass_pos hq).le
  have hM' := (convexExpMass_pos (show 0 < r / 2 by positivity)).le
  have hW : 0 < max 1 (convexExpMass (r / 2)) := zero_lt_one.trans_le (le_max_left _ _)
  have hL : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hB : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hC : 0 < Cbar := zero_lt_one.trans_le hCbar
  have hP := cumulant_position_cost_pos (k + l) k (cumulantSplitRate c₀ r b k / l)
    (cumulantRateAt c₀ l k b r)
  unfold cumulantStepCost
  positivity

/-- The common Step 3 estimate, with the fine weight and growth left general. -/
public theorem cumulant_step_three
    (h₂ : JointCumulant.multilinear.Stmt) (h₃ : PartitionCumulant.eq_zero_of_split.Stmt)
    {μ : Measure (TorusField (b * M))} [IsProbabilityMeasure μ]
    (hμ : ∀ t (u : TorusSite (b * M)), Integrable (fun φ => Real.exp (t * |φ u|)) μ)
    (hb : Odd b) (hl : 1 ≤ l) (hk : 1 ≤ k) {c₀ r N L Csplit Cbar : ℝ}
    (hc₀ : 0 < c₀) (hr : 0 < r) (hN : 1 ≤ N) (hL : 0 ≤ L)
    (hCsplit : 0 < Csplit) (hCbar : 1 ≤ Cbar)
    (φ : TorusField M) (y : Fin k → TorusSite M)
    (hsplit : ∀ (f : Fin l → TorusField (b * M) → ℝ) (x : Fin l → TorusSite (b * M)) (S : Fin l → ℝ),
      (∀ j, IsLocalFunction (cumulantFineRate r k) N (x j) (S j) (f j)) →
      ∀ i j, |jointCumulant μ f| ≤ Csplit * (∏ j, S j) *
        Real.exp (-cumulantSplitRate c₀ r b k * torusDist (x i) (x j) / l) *
        ∑ j, coarseGrowth b (cumulantSplitRate c₀ r b k) L (x j) φ)
    (w : TorusField (b * M)) (wbar : TorusField M) (hw : IsWeight w) (hwbar : IsWeight wbar)
    (hmean : ∀ z, ((b : ℝ) ^ 4)⁻¹ * ∑ u ∈ univ.filter (inBlock b z), w u ≤ Cbar * wbar z)
    (σ : Fin l → ℝ) (hσ : ∀ j, 0 ≤ σ j) (hσsum : ∑ j, σ j ≤ 1)
    {n : Fin l → ℕ} (e : (Σ j, Fin (n j)) ≃ Fin k) (s : Fin l → ℝ)
    (F : (j : Fin l) → TorusField (b * M) → (Fin (n j) → TorusSite (b * M)) → ℝ)
    (A : Fin k → Matrix (TorusSite (b * M)) (TorusSite M) ℝ)
    (hF : ∀ j, IsLocalFactor r N (s j) (fun u => w u ^ σ j) (F j))
    (hA : ∀ i x y, |A i x y| ≤ Real.exp (-c₀ * torusDist x (scaleSite b y) / b)) :
    HasJointMoments μ (contractedFactor e A y F) ∧
      |jointCumulant μ (contractedFactor e A y F)| ≤ cumulantStepCost c₀ r Csplit Cbar b l k *
        (∏ j, s j) * envGrowth (cumulantRateAt c₀ l k b r) (fun u => wbar u ^ ∑ j, σ j) y (L • φ) := by
  classical
  let q := cumulantFineRate r k
  let r₀ := cumulantSplitRate c₀ r b k
  let a := r₀ / (l : ℝ)
  let R := cumulantRateAt c₀ l k b r
  let W (u : TorusSite (b * M)) := w u ^ (∑ j, σ j)
  let K := (1 + convexExpMass q) * (1 + convexExpMass (r / 2))
  let Cw := max 1 (convexExpMass (r / 2)) ^ (l - 1)
  have hq : 0 < q := by unfold q cumulantFineRate; positivity
  have hb₀ : 0 < b := NeZero.pos _
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb₀
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hr₀ : 0 < r₀ := lt_min (div_pos hc₀ hb') (by positivity)
  have ha : 0 < a := div_pos hr₀ hl'
  have ha₀ : a ≤ r₀ := div_le_self hr₀.le hl1
  have hRq : r₀ ≤ q / 4 := min_le_right _ _
  have hc : r₀ ≤ c₀ / b := min_le_left _ _
  have hqr : q ≤ r := by
    have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    apply div_le_self hr.le
    linarith
  have hrA : a ≤ r / 2 := by linarith only [ha₀, hRq, hqr, hr]
  have hR : R = (b : ℝ) * a / (4 * (k + 1)) := cumulant_rate_at_eq _ _ hb₀ hl
  have hK : 0 ≤ K := by
    have := (convexExpMass_pos hq).le
    have := (convexExpMass_pos (show 0 < r / 2 by positivity)).le
    dsimp only [K]
    positivity
  have hCw : 0 ≤ Cw := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hs : ∀ j, 0 ≤ s j := fun j => (hF j).nonneg
  have hn : ∀ j, n j ≤ k := by
    intro j
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : Fin (n j) => e ⟨j, i⟩)
        (fun i i' h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2)
  let I := Σ j, cumulantSlots (n j)
  let U := I → TorusSite (b * M)
  let o (j : Fin l) : I := ⟨j, cumulantFirst (n j)⟩
  let ι (i : Fin k) : I := ⟨(e.symm i).1, cumulantIndex (e.symm i).2⟩
  let d (X : U) (j : Fin l) := cumulantPieceRadius (fun i => X ⟨j, i⟩)
  let S (X : U) (j : Fin l) := K * s j * Real.exp (-q * d X j) *
    cumulantWeightAt r (fun u => w u ^ σ j) (X (o j))
  let f (X : U) (j : Fin l) := cumulantPiece (F j) (fun i => X ⟨j, i⟩)
  have hloc (X : U) (j : Fin l) : IsLocalFunction q N (X (o j)) (S X j) (f X j) :=
    cumulant_piece_local hk (hn j) hr hN (fun u => Real.rpow_nonneg (hw u).1 _) (hF j) _
  let Q : Finset (Fin l × Fin l) := univ
  let j₀ : Fin l := ⟨0, hl⟩
  have hQ : Q.Nonempty := ⟨(j₀, j₀), mem_univ _⟩
  let D₀ (X : U) := Q.sup' hQ (fun ij => torusDist (X (o ij.1)) (X (o ij.2)))
  let D (X : U) := D₀ X + 2 * ∑ j, d X j
  have hd (X : U) (j : Fin l) : 0 ≤ d X j := sum_nonneg fun _ _ => coercive_dist_nonneg _ _
  have hD₀ (X : U) (i j : Fin l) : torusDist (X (o i)) (X (o j)) ≤ D₀ X :=
    le_sup' (s := Q) (f := fun ij => torusDist (X (o ij.1)) (X (o ij.2))) (mem_univ (i, j))
  have hD (X : U) (i j : I) : torusDist (X i) (X j) ≤ D X := by
    have hx (i : I) : torusDist (X (o i.1)) (X i) ≤ ∑ j, d X j :=
      (single_le_sum (f := fun x => torusDist (X (o i.1)) (X ⟨i.1, x⟩))
        (fun _ _ => coercive_dist_nonneg _ _) (mem_univ i.2)).trans
        (single_le_sum (fun j _ => hd X j) (mem_univ i.1))
    have h₁ := coercive_dist_triangle (X i) (X (o i.1)) (X j)
    rw [coercive_dist_comm (X i) (X (o i.1))] at h₁
    have h₂ := coercive_dist_triangle (X (o i.1)) (X (o j.1)) (X j)
    dsimp only [D]
    linarith only [h₁, h₂, hx i, hx j, hD₀ X i.1 j.1]
  let P (X : U) := Real.exp (-a * D X - ∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i)))
  let G (X : U) := ∑ j, coarseGrowth b r₀ L (X (o j)) φ
  have hG (X : U) : 0 ≤ G X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.exp_nonneg _
  let c (X : U) := ∏ j, cumulantPieceCoeff e A y j (fun i => X ⟨j, i⟩)
  let C := Csplit * (K ^ l * Cw) * (∏ j, s j)
  have hC : 0 ≤ C := by
    have := prod_nonneg (fun j (_ : j ∈ (univ : Finset (Fin l))) => hs j)
    dsimp only [C]
    positivity
  have hcoeff (X : U) : |c X| ≤
      Real.exp (-(∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i)))) := by
    unfold c cumulantPieceCoeff
    simp only [Finset.abs_prod]
    rw [← Fintype.prod_sigma']
    have he : (∏ i : (Σ j, Fin (n j)), |A (e i) (X ⟨i.1, cumulantIndex i.2⟩) (y (e i))|) =
        ∏ i : Fin k, |A i (X (ι i)) (y i)| := by
      apply Fintype.prod_equiv e
      intro i
      have hi : ι (e i) = ⟨i.1, cumulantIndex i.2⟩ :=
        congrArg (fun p : Σ j, Fin (n j) => (⟨p.1, cumulantIndex p.2⟩ : I)) (e.symm_apply_apply i)
      rw [hi]
    rw [he, ← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hA i _ _).trans_eq (by
      congr 1
      ring)
  have hprod (X : U) :
      (∏ j, S X j) = K ^ l * (∏ j, s j) * Real.exp (-q * ∑ j, d X j) *
        ∏ j, cumulantWeightAt r (fun u => w u ^ σ j) (X (o j)) := by
    simp only [S, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← mul_sum]
  have hterm (X : U) : |c X * jointCumulant μ (f X)| ≤
      C * ((P X * G X) * ∑ j, cumulantWeightAt r W (X (o j))) := by
    obtain ⟨ij, _, hij⟩ := exists_mem_eq_sup' hQ
      (fun ij => torusDist (X (o ij.1)) (X (o ij.2)))
    have hsplitX := hsplit (f X) (fun j => X (o j)) (S X) (hloc X) ij.1 ij.2
    have hE : Real.exp
        (-(∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i)))) *
        Real.exp (-q * ∑ j, d X j) *
        Real.exp (-r₀ * torusDist (X (o ij.1)) (X (o ij.2)) / l) ≤ P X := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh : 2 * a ≤ q := by linarith only [ha₀, hRq, hq]
      have h := mul_le_mul_of_nonneg_right hh
        (show 0 ≤ ∑ j, d X j from sum_nonneg fun j _ => hd X j)
      change D₀ X = _ at hij
      unfold D
      rw [hij]
      have ea : a = r₀ / (l : ℝ) := rfl
      rw [show -r₀ * torusDist (X (o ij.1)) (X (o ij.2)) / (l : ℝ) =
        -a * torusDist (X (o ij.1)) (X (o ij.2)) by rw [ea]; ring]
      linarith only [h]
    let B₀ := K ^ l * (∏ j, s j)
    have hB₀ : 0 ≤ B₀ := mul_nonneg (pow_nonneg hK _) (prod_nonneg fun j _ => hs j)
    have hWj : ∀ j, 0 ≤ cumulantWeightAt r (fun u => w u ^ σ j) (X (o j)) := fun j =>
      cumulant_weight_nonneg _ (fun u => Real.rpow_nonneg (hw u).1 _) _
    rw [abs_mul]
    calc
      _ ≤ Real.exp (-(∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i)))) *
          (Csplit * (∏ j, S X j) *
            Real.exp (-r₀ * torusDist (X (o ij.1)) (X (o ij.2)) / l) * G X) :=
        mul_le_mul (hcoeff X) hsplitX (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ Csplit * B₀ * ((P X * G X) *
          ∏ j, cumulantWeightAt r (fun u => w u ^ σ j) (X (o j))) := by
        rw [hprod]
        have hW := prod_nonneg (fun j (_ : j ∈ (univ : Finset (Fin l))) => hWj j)
        dsimp only [B₀] at hB₀
        calc
          _ = Csplit * B₀ * ((Real.exp
              (-(∑ i, (c₀ / b) * torusDist (X (ι i)) (scaleSite b (y i)))) *
              Real.exp (-q * ∑ j, d X j) *
              Real.exp (-r₀ * torusDist (X (o ij.1)) (X (o ij.2)) / l) * G X) *
                ∏ j, cumulantWeightAt r (fun u => w u ^ σ j) (X (o j))) := by dsimp only [B₀]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (hG X)) hW)
              (mul_nonneg hCsplit.le hB₀)
      _ ≤ Csplit * B₀ * ((P X * G X) * (Cw * ∑ j, cumulantWeightAt r W (X (o j)))) := by
        have hP : 0 ≤ P X := Real.exp_nonneg _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (cumulant_weight_product hl hr w (fun u => (hw u).1) σ hσ (fun j => X (o j)))
          (mul_nonneg hP (hG X))) (mul_nonneg hCsplit.le hB₀)
      _ = _ := by dsimp only [B₀, C]; ring
  have hlocLp (j : Fin l) (X : cumulantSlots (n j) → TorusSite (b * M)) (p : ℝ≥0) :
      MemLp (cumulantPiece (F j) X) p μ :=
    cumulant_local_memLp hμ (cumulant_piece_local hk (hn j) hr hN
      (fun u => Real.rpow_nonneg (hw u).1 _) (hF j) X) p
  obtain ⟨hmom, hexpand⟩ := cumulant_expand h₂ h₃ (fun j => cumulantPiece (F j))
    (cumulantPieceCoeff e A y) (fun j => cumulantConstant (F j)) hlocLp
    (cumulant_constants_zero_or e hk F) (contractedFactor e A y F)
    (cumulant_contracted_expand e A y F)
  refine ⟨hmom, ?_⟩
  have hsum : jointCumulant μ (contractedFactor e A y F) =
      ∑ X : U, c X * jointCumulant μ (f X) := by
    rw [hexpand]
    apply Fintype.sum_equiv (Equiv.piCurry (fun (j : Fin l) (_ : cumulantSlots (n j)) =>
      TorusSite (b * M))).symm
    intro X
    rfl
  rw [hsum]
  calc
    _ ≤ ∑ X : U, |c X * jointCumulant μ (f X)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ X : U, C * ((P X * G X) * ∑ j, cumulantWeightAt r W (X (o j))) :=
      sum_le_sum fun X _ => hterm X
    _ ≤ C * (((l : ℝ) ^ 2 * cumulantPositionCost (k + l) k a R) *
        ∑ u, W u * cumulantOutputAt R L y φ (cumulantBlock hb u)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_position_sum (cumulant_slots_card n e) hk hb
        ha ha₀ hrA hc hR y φ L ι o D hD W (fun u => Real.rpow_nonneg (hw u).1 _)) hC
    _ ≤ C * (((l : ℝ) ^ 2 * cumulantPositionCost (k + l) k a R) *
        (((b : ℝ) ^ 4 * Cbar) * envGrowth R (fun u => wbar u ^ ∑ j, σ j) y (L • φ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (cumulant_block_weight hb hL ⟨sum_nonneg fun j _ => hσ j, hσsum⟩ hCbar w wbar hw hwbar hmean y φ)
        (mul_nonneg (sq_nonneg _) (cumulant_position_cost_pos ..).le)) hC
    _ = _ := by unfold cumulantStepCost; dsimp only [C, K, Cw, R, a, r₀, q]; ring

end Phi44.Proofs
