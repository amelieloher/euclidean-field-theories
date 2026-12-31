module
public import SigmaModel.Proofs.Pred.Supremum.Weighted
public import SigmaModel.Proofs.Pred.Supremum.Difference
public import SigmaModel.Proofs.Pred.Supremum.EdgeSums

/-! Weighted Green rows and differences, P2:L2423–2428. -/

public section
namespace SigmaModel.PredSup
noncomputable section
open SigmaModel.Pred
open ObsLoads

structure GreenNorms (L : ℕ) (a C : ℝ) (G : Lattice → ℝ) : Prop where
  absSum : ∀ ds : List (Fin 2), ds.length ≤ 2 →
    Summable (fun x => Real.exp (a * stepNorm x / L) * |latticeDiff ds G x|)
  sqSum : ∀ ds : List (Fin 2), ds.length ≤ 1 →
    Summable (fun x => (Real.exp (a * stepNorm x / L) * latticeDiff ds G x)^2)
  green₂ : Real.sqrt (∑' x, (Real.exp (a * stepNorm x / L) * G x)^2) ≤ C*L
  first₁ : ∀ j, (∑' x, Real.exp (a * stepNorm x / L) * |latticeDiff [j] G x|) ≤ C*L
  first₂ : ∀ j, (∑' x, (Real.exp (a * stepNorm x / L) * latticeDiff [j] G x)^2) ≤
    C * Real.log (2*L)
  second₁ : ∀ j k,
    (∑' x, Real.exp (a * stepNorm x / L) * |latticeDiff [j,k] G x|) ≤ C*Real.log (2*L)

theorem weighted_shift_sum {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (z : Lattice) (H : ℝ) (x s : Lattice) (hs : stepNorm s ≤ 1)
    (h : Lattice → ℝ) (n : ℕ) {S : ℝ}
    (hS : Summable (fun t => (Real.exp (b*stepNorm t/L) * |h t|)^n))
    (hSum : (∑' t, (Real.exp (b*stepNorm t/L) * |h t|)^n) ≤ S) :
    let χ := weight L a z H
    Summable (fun y => (χ x / χ y * |h (y-x-s)|)^n) ∧
      (∑' y, (χ x / χ y * |h (y-x-s)|)^n) ≤ Real.exp b ^ n * S := by
  dsimp only
  have hb : 0 ≤ b := ha.trans hab
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  let F (t : Lattice) := (Real.exp (b*stepNorm t/L) * |h t|)^n
  have ht : Summable (fun y => F (y-(x+s))) ∧
      (∑' y, F (y-(x+s))) = ∑' y, F y := translate_sum hS (x+s)
  have hmajor (y : Lattice) :
      (weight L a z H x / weight L a z H y * |h (y-x-s)|)^n ≤
        Real.exp b ^ n * F (y-(x+s)) := by
    have hd : (stepNorm (x-y) : ℝ) ≤ stepNorm (y-x-s) + 1 := by
      exact_mod_cast (show stepNorm (x-y) ≤ stepNorm (y-x-s) + 1 by
        rw [← stepNorm_neg (x-y), neg_sub]
        exact (show stepNorm (y-x) ≤ stepNorm (y-x-s) + stepNorm s by
          simpa only [sub_add_cancel] using stepNorm_add_le (y-x-s) s).trans
          (Nat.add_le_add_left hs _))
    have he : a * stepNorm (x-y) / L ≤ b + b * stepNorm (y-x-s) / L := by
      apply (div_le_iff₀ hLp).2
      have ht := mul_le_mul_of_nonneg_left hd hb
      have hax := mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (stepNorm (x-y)))
      have hbl := mul_le_mul_of_nonneg_left hLr hb
      have hlb : b * stepNorm (y-x-s) / L * L = b * stepNorm (y-x-s) :=
        div_mul_cancel₀ _ hLp.ne'
      rw [add_mul, hlb]
      linarith
    have hratio := (weight_ratio ha z H x y).trans (Real.exp_le_exp.mpr he)
    rw [Real.exp_add] at hratio
    have hv := mul_le_mul_of_nonneg_right hratio (abs_nonneg (h (y-x-s)))
    have hn : 0 ≤ weight L a z H x / weight L a z H y * |h (y-x-s)| :=
      mul_nonneg (div_nonneg (weight_pos _ _ _ _ _).le (weight_pos _ _ _ _ _).le)
        (abs_nonneg _)
    have hpow := pow_le_pow_left₀ hn hv n
    simpa only [F, mul_assoc, mul_pow, show y-x-s = y-(x+s) by abel] using hpow
  have hM := ht.1.mul_left (Real.exp b ^ n)
  have hsum := hM.of_nonneg_of_le (fun y => pow_nonneg
    (mul_nonneg (div_nonneg (weight_pos _ _ _ _ _).le (weight_pos _ _ _ _ _).le)
      (abs_nonneg _)) _) hmajor
  refine ⟨hsum, (hsum.tsum_le_tsum hmajor hM).trans ?_⟩
  rw [tsum_mul_left, ht.2]
  exact mul_le_mul_of_nonneg_left hSum (by positivity)

theorem green_right_eq (G : Lattice → ℝ) (x : Lattice) (e : Edge) :
    kerMul (convKer G) (kerT difference) x e = latticeDiff [e.2] G (e.1-x) := by
  rw [difference_right]
  simp only [convKer, latticeDiff]
  congr 1
  abel

theorem green_left_eq (G : Lattice → ℝ) (e : Edge) (y : Lattice) :
    kerMul difference (convKer G) e y = -latticeDiff [e.2] G (y-e.1-unitStep e.2) := by
  rw [difference_left]
  simp only [convKer, latticeDiff]
  rw [sub_add_cancel, neg_sub, sub_sub]

theorem green_both_eq (G : Lattice → ℝ) (e f : Edge) :
    kerMul difference (kerMul (convKer G) (kerT difference)) e f =
      -latticeDiff [f.2,e.2] G (f.1-e.1-unitStep e.2) := by
  rw [difference_left, green_right_eq, green_right_eq]
  simp only [latticeDiff, sub_sub, neg_sub]
  rw [show f.1 - (e.1 + unitStep e.2) + unitStep e.2 = f.1-e.1 by abel]
  ring

structure GreenRows (L : ℕ) (A : ℝ) (χ : Lattice → ℝ) (G : Lattice → ℝ) : Prop where
  base₂ : ∀ x, Summable (fun y => conjugate χ id id (convKer G) x y ^ 2) ∧
    Real.sqrt (∑' y, conjugate χ id id (convKer G) x y ^ 2) ≤ A*L
  right₁ : RowMass (conjugate χ id Prod.fst (kerMul (convKer G) (kerT difference))) (A*L)
  right₂ : ∀ x, Summable (fun e => conjugate χ id Prod.fst
    (kerMul (convKer G) (kerT difference)) x e ^ 2) ∧
    Real.sqrt (∑' e, conjugate χ id Prod.fst
      (kerMul (convKer G) (kerT difference)) x e ^ 2) ≤ A*Real.sqrt (Real.log (2*L))
  left₁ : RowMass (conjugate χ Prod.fst id (kerMul difference (convKer G))) (A*L)
  both₁ : RowMass (conjugate χ Prod.fst Prod.fst
    (kerMul difference (kerMul (convKer G) (kerT difference)))) (A*Real.log (2*L))

theorem green_rows {L : ℕ} (hL : 2 ≤ L) {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hC : 0 < C) (z : Lattice) (H : ℝ) {G : Lattice → ℝ}
    (hG : GreenNorms L b C G) :
    GreenRows L (2 * Real.exp b * (C+1)) (weight L a z H) G := by
  let χ := weight L a z H
  let A := 2 * Real.exp b * (C+1)
  have hb := ha.trans hab
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlog : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  have hA : 0 < A := by dsimp [A]; positivity
  have h1 (ds : List (Fin 2)) (hds : ds.length ≤ 2) {S : ℝ}
      (hS : (∑' t, Real.exp (b*stepNorm t/L) * |latticeDiff ds G t|) ≤ S)
      (x s : Lattice) (hs : stepNorm s ≤ 1) :
      Summable (fun y => χ x / χ y * |latticeDiff ds G (y-x-s)|) ∧
      (∑' y, χ x / χ y * |latticeDiff ds G (y-x-s)|) ≤ Real.exp b * S := by
    simpa only [pow_one, χ] using weighted_shift_sum (by omega : 1 ≤ L) ha hab z H x s hs
      (latticeDiff ds G) 1 (by simpa only [pow_one] using hG.absSum ds hds)
      (by simpa only [pow_one] using hS)
  have h2 (ds : List (Fin 2)) (hds : ds.length ≤ 1) {S : ℝ}
      (hS : (∑' t, (Real.exp (b*stepNorm t/L) * latticeDiff ds G t)^2) ≤ S)
      (x : Lattice) :
      Summable (fun y => (χ x / χ y * latticeDiff ds G (y-x))^2) ∧
      (∑' y, (χ x / χ y * latticeDiff ds G (y-x))^2) ≤ Real.exp b ^ 2 * S := by
    simpa only [mul_pow, sq_abs, sub_zero, χ] using
      weighted_shift_sum (by omega : 1 ≤ L) ha hab z H x 0
        (by simp [stepNorm]) (latticeDiff ds G) 2
        (by simpa only [mul_pow, sq_abs] using hG.sqSum ds hds)
        (by simpa only [mul_pow, sq_abs] using hS)
  have hcoef₂ : 2*Real.exp b*C ≤ A := by dsimp [A]; nlinarith [Real.exp_pos b]
  have hcoef : Real.exp b * C ≤ A := by
    linarith [show 0 ≤ Real.exp b*C by positivity]
  have hm {x y : Lattice} {w : ℝ} :
      |χ x / χ y * w| = χ x / χ y * |w| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (weight_pos _ _ _ _ _).le
      (weight_pos _ _ _ _ _).le)]
  change GreenRows L A χ G
  constructor
  · intro x
    have hs := h2 [] (by simp)
      ((Real.sqrt_le_iff.mp hG.green₂).2) x
    simp only [latticeDiff] at hs
    refine ⟨hs.1, ?_⟩
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, hs.2.trans ?_⟩
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg L)
  · intro x
    have hs := edge_sum_le
      (fun e => |conjugate χ id Prod.fst (kerMul (convKer G) (kerT difference)) x e|)
      (fun _ => abs_nonneg _) (R := Real.exp b * (C*L)) (fun j => by
        simpa only [conjugate, id_eq, green_right_eq, hm, sub_zero] using
          h1 [j] (by simp) (hG.first₁ j) x 0 (by simp [stepNorm]))
    refine ⟨hs.1, hs.2.trans ?_⟩
    calc
      _ = (2*Real.exp b*C)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef₂ (Nat.cast_nonneg L)
  · intro x
    have hs := edge_sum_le
      (fun e => conjugate χ id Prod.fst (kerMul (convKer G) (kerT difference)) x e ^ 2)
      (fun _ => sq_nonneg _) (R := Real.exp b ^ 2 * (C*Real.log (2*L))) (fun j => by
        simpa only [conjugate, id_eq, green_right_eq] using h2 [j] (by simp) (hG.first₂ j) x)
    refine ⟨hs.1, (Real.sqrt_le_iff).2 ⟨by positivity, hs.2.trans ?_⟩⟩
    rw [mul_pow, Real.sq_sqrt hlog]
    have hh : 2 * Real.exp b ^ 2 * C ≤ A^2 := by
      dsimp [A]
      nlinarith [sq_nonneg C, sq_nonneg (Real.exp b),
        mul_nonneg (sq_nonneg (Real.exp b)) (sq_nonneg C),
        mul_nonneg (sq_nonneg (Real.exp b)) hC.le]
    calc
      _ = (2 * Real.exp b ^ 2 * C) * Real.log (2*L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh hlog
  · intro e
    have hs := h1 [e.2] (by simp) (hG.first₁ e.2) e.1 (unitStep e.2)
      (by rw [stepNorm_unit])
    simp only [conjugate, id_eq, green_left_eq, hm, abs_neg]
    exact ⟨hs.1, hs.2.trans (by rw [← mul_assoc]; exact
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg L))⟩
  · intro e
    have hs := edge_sum_le
      (fun f => |conjugate χ Prod.fst Prod.fst
        (kerMul difference (kerMul (convKer G) (kerT difference))) e f|)
      (fun _ => abs_nonneg _) (R := Real.exp b * (C*Real.log (2*L))) (fun j => by
        simpa only [conjugate, green_both_eq, hm, abs_neg] using
          h1 [j,e.2] (by simp) (hG.second₁ j e.2) e.1 (unitStep e.2)
            (by rw [stepNorm_unit]))
    refine ⟨hs.1, hs.2.trans ?_⟩
    calc
      _ = (2*Real.exp b*C)*Real.log (2*L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef₂ hlog

end
end SigmaModel.PredSup

