module

public import SigmaModel.Defs.Pred.Matrix
import SigmaModel.Proofs.Pred.Matrices.Schur
import SigmaModel.Proofs.Pred.Poincare.StripSums
import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
import SigmaModel.Proofs.Pred.Divergence.Strip
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Change of the fixed-`Q` Schur correction under a strip discrepancy (towards `GridStrip`)

P2:L2897–2904. Along `K₀ + t (K₁ - K₀)` the derivative of the Schur kernel is `Pᵗ D P`. The zero
sums of `D` turn both predictions into differences, each worth `1/L`, and the strip weight of `D`
averages over a block.
-/

public section

namespace SigmaModel.GridStrip

open Compact SigmaModel.Pred Bg
open scoped Matrix

theorem sum_exp_dist {R : ℕ} [NeZero R] {a : ℝ} (ha : 0 < a) (x : Site R R) :
    ∑ y, Real.exp (-a * siteDist x y) ≤ (2 * (1 + 1 / a)) ^ 2 := by
  have h : ∑ y, Real.exp (-a * siteDist x y) =
      (∑ u : ZMod R, Real.exp (-a * u.valMinAbs.natAbs)) *
        ∑ v : ZMod R, Real.exp (-a * v.valMinAbs.natAbs) := by
    rw [← (Equiv.subLeft x).sum_comp (fun y => Real.exp (-a * siteDist x y)),
      Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.subLeft_apply, siteDist, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel,
      Nat.cast_add, mul_add, Real.exp_add]
  have h1 := Pred.Poincare.axis_exp_sum (R := R) ha
  have h0 : 0 ≤ ∑ u : ZMod R, Real.exp (-a * u.valMinAbs.natAbs) :=
    Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  rw [h, sq]
  exact mul_le_mul h1 h1 h0 (h0.trans h1)

/-- A constant for the second moment of the exponential on a torus. -/
noncomputable def moment (a : ℝ) : ℝ := 8 / a ^ 2 * (2 * (1 + 1 / (a / 2))) ^ 2

theorem sum_sq_exp_dist {R : ℕ} [NeZero R] {a : ℝ} (ha : 0 < a) (x : Site R R) :
    ∑ y, (siteDist x y : ℝ) ^ 2 * Real.exp (-a * siteDist x y) ≤ moment a := by
  have h (d : ℝ) (hd : 0 ≤ d) :
      d ^ 2 * Real.exp (-a * d) ≤ 8 / a ^ 2 * Real.exp (-(a / 2) * d) := by
    have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a / 2 * d by positivity)
    have h2 : d ^ 2 ≤ 8 / a ^ 2 * Real.exp (a / 2 * d) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg ha.le hd]
    calc d ^ 2 * Real.exp (-a * d)
        ≤ 8 / a ^ 2 * Real.exp (a / 2 * d) * Real.exp (-a * d) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  refine (Finset.sum_le_sum fun y _ => h _ (Nat.cast_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_exp_dist (by positivity) x) (by positivity)

/-- Telescoping a prediction column along a shortest path. -/
private theorem column_path {g : Grid} (hg : g.Legal) {P : g.X → ℝ} {Y : g.Y} {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hstep : ∀ x μ, |P (x + step g.fine g.fine μ) - P x| ≤
      c * Real.exp (-r * siteDist (g.index x) Y)) (x x' : g.X) :
    |P x' - P x| ≤ siteDist x x' *
      (c * Real.exp (r * (siteDist x x' / g.L + 2)) *
        Real.exp (-r * siteDist (g.index x) Y)) := by
  set N := siteDist x x' with hN
  set B := c * Real.exp (r * (N / g.L + 2)) * Real.exp (-r * siteDist (g.index x) Y) with hB
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (show 0 < g.L by omega)
  let proj (v : Lattice) : g.X := reduceSite g.fine g.fine v
  have hbase (v : Lattice) (hv : stepNorm v ≤ N) (μ : Fin 2) :
      |P (x + proj v + step g.fine g.fine μ) - P (x + proj v)| ≤ B := by
    refine (hstep _ μ).trans ?_
    have hd : siteDist x (x + proj v) ≤ N := by
      refine (PathGeometry.dist_le_of_reduce x (x + proj v) v ?_).trans hv
      rw [add_sub_cancel_left]
    have hi := Pred.Distance.finite_index_dist g hg x (x + proj v)
    have hi' : (siteDist (g.index x) (g.index (x + proj v)) : ℝ) ≤ N / g.L + 2 := by
      have h : (siteDist x (x + proj v) : ℝ) ≤ N := by exact_mod_cast hd
      have := (le_div_iff₀' hL).mpr (hi.trans h)
      linarith
    have ht : (siteDist (g.index x) Y : ℝ) ≤
        siteDist (g.index x) (g.index (x + proj v)) +
          siteDist (g.index (x + proj v)) Y := by
      exact_mod_cast PathGeometry.dist_triangle _ _ _
    rw [hB, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
    nlinarith [mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left hi' _)) hr]
  have hpath (n : ℕ) : ∀ v : Lattice, stepNorm v = n → n ≤ N →
      |P (x + proj v) - P x| ≤ n * B := by
    induction n with
    | zero =>
      intro v hv _
      have h0 : v = 0 := by
        unfold stepNorm at hv
        funext j
        fin_cases j <;> simp <;> omega
      have : proj v = 0 := by
        rw [h0]
        simp [proj, reduceSite]
      simp [this]
    | succ n ih =>
      intro v hv hn
      have hj : ∃ j : Fin 2, v j ≠ 0 := by
        by_contra h
        push Not at h
        simp [stepNorm, h 0, h 1] at hv
      obtain ⟨j, hj⟩ := hj
      let s : ℤ := if 0 < v j then 1 else -1
      let w : Lattice := v - Pi.single j s
      have hw : stepNorm w = n := by
        have h0 : (Pi.single j s : Lattice) 0 = if j = 0 then s else 0 := by
          fin_cases j <;> simp
        have h1 : (Pi.single j s : Lattice) 1 = if j = 1 then s else 0 := by
          fin_cases j <;> simp
        unfold stepNorm at hv ⊢
        simp only [w, Pi.sub_apply, h0, h1, s]
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj ⊢ <;>
          split_ifs <;> omega
      have hunit : proj (Pi.single j 1) = step g.fine g.fine j := by
        fin_cases j <;> simp [proj, reduceSite, step]
      have hadd (a b : Lattice) : proj (a + b) = proj a + proj b := by
        simp [proj, reduceSite]
      have hb : |P (x + proj v) - P (x + proj w)| ≤ B := by
        by_cases hs : 0 < v j
        · have he : x + proj v = x + proj w + step g.fine g.fine j := by
            have : v = w + Pi.single j 1 := by simp [w, s, hs]
            rw [this, hadd, hunit, add_assoc]
          rw [he]
          exact hbase w (by omega) j
        · have he : x + proj w = x + proj v + step g.fine g.fine j := by
            have : w = v + Pi.single j 1 := by
              simp only [w, s, ite_eq_right hs, Pi.single_neg]
              abel
            rw [this, hadd, hunit, add_assoc]
          rw [he, abs_sub_comm]
          exact hbase v (by omega) j
      have h := ih w hw (by omega)
      refine (abs_sub_le _ (P (x + proj w)) _).trans ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (n * B)]
      exact add_le_add hb h
  have hv : stepNorm (centeredSite (x' - x)) = N := by
    rw [hN, PathGeometry.dist_centered]
    rfl
  have h := hpath N _ hv le_rfl
  have he : x + proj (centeredSite (x' - x)) = x' := by
    change x + reduceSite g.fine g.fine (centeredSite (x' - x)) = x'
    rw [PathGeometry.reduce_centered]
    abel
  rwa [he] at h

/-- The symmetrised difference form of `Pᵗ D P` for a symmetric `D` with zero sums. -/
private theorem difference_form {X : Type*} [Fintype X] (D : Matrix X X ℝ)
    (hD : D.transpose = D) (hs : ∀ x, ∑ y, D x y = 0) (p q : X → ℝ) :
    ∑ x, ∑ y, D x y * ((p x - p y) * (q x - q y)) =
      -2 * ∑ x, ∑ y, p x * D x y * q y := by
  have hsym (x y : X) : D y x = D x y := by
    have := congrFun (congrFun hD x) y
    simpa using this
  have h1 : ∑ x, ∑ y, D x y * (p x * q x) = 0 := by
    simp [← Finset.sum_mul, hs]
  have h2 : ∑ x, ∑ y, D x y * (p y * q y) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [fun x => hsym y x, hs, zero_mul]
  have h3 : ∑ x, ∑ y, D x y * (p x * q y) = ∑ x, ∑ y, p x * D x y * q y :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h4 : ∑ x, ∑ y, D x y * (p y * q x) = ∑ x, ∑ y, p x * D x y * q y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      rw [hsym y x]
      ring
  have h (x y : X) : D x y * ((p x - p y) * (q x - q y)) =
      D x y * (p x * q x) + D x y * (p y * q y) - D x y * (p x * q y) -
        D x y * (p y * q x) := by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- The constant of the fixed-`Q` comparison. -/
noncomputable def schurConst (Dp r cK Cd : ℝ) : ℝ :=
  1 / 2 * Dp ^ 2 * Real.exp (4 * r) * moment (3 * cK / 4) * Cd * (2 * (1 + 1 / (r / 2))) ^ 2

theorem schurConst_nonneg {Dp r cK Cd : ℝ} (hCd : 0 ≤ Cd) : 0 ≤ schurConst Dp r cK Cd := by
  unfold schurConst moment
  positivity

/-- The bound for `Pᵗ D P` with predictions decaying in blocks. -/
private theorem bilinear_bound {g : Grid} (hg : g.Legal) {P : Matrix g.X g.Y ℝ}
    {D : Matrix g.X g.X ℝ} {α A E cK r Dp Cd : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hcK : 0 < cK) (hr : 0 < r) (hDp : 0 ≤ Dp) (hCd : 0 ≤ Cd)
    (hα : 0 < α) (hαr : α ≤ r / 2) (hcr : 2 * cK ≤ r) (hrL : r / g.L ≤ cK / 8)
    (hD : D.transpose = D) (hs : ∀ x, ∑ y, D x y = 0)
    (hstrip : ∀ x y, |D x y| ≤ A / g.L * stripWeight g.L α E x *
      Real.exp (-cK * siteDist x y))
    (hP : ∀ x Y μ, |P (x + step g.fine g.fine μ) Y - P x Y| ≤
      Dp / g.L * Real.exp (-r * siteDist (g.index x) Y))
    (hnarrow : ∀ X : g.Y, ∑ x ∈ g.block X, Real.exp (-α * cutDistance x) ≤
      Cd * g.L * Real.exp (-α * cutDistance X))
    (hbroad : ∀ X : g.Y, ∑ x ∈ g.block X, Real.exp (-α * cutDistance x / g.L) ≤
      Cd * (g.L : ℝ) ^ 2 * Real.exp (-α * cutDistance X))
    (Y Z : g.Y) :
    |(P.transpose * D * P : Matrix g.Y g.Y ℝ) Y Z| ≤
      A / g.L * (schurConst Dp r cK Cd * (1 + E / g.L)) *
        Real.exp (-α * cutDistance Y) * Real.exp (-cK * siteDist Y Z) := by
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (show 0 < g.L by omega)
  set M := moment (3 * cK / 4) with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    unfold moment
    positivity
  let w (x : g.X) := stripWeight g.L α E x
  have hw (x : g.X) : 0 ≤ w x := by
    dsimp only [w, stripWeight]
    positivity
  let e (x : g.X) := Real.exp (-r * siteDist (g.index x) Y) *
    Real.exp (-r * siteDist (g.index x) Z)
  have he (x : g.X) : 0 ≤ e x := by positivity
  let K := A / g.L * (Dp / g.L) ^ 2 * Real.exp (4 * r)
  have hK : 0 ≤ K := by positivity
  have hterm (x y : g.X) : |D x y * ((P x Y - P y Y) * (P x Z - P y Z))| ≤
      K * (w x * e x) * ((siteDist x y : ℝ) ^ 2 *
        Real.exp (-(3 * cK / 4) * siteDist x y)) := by
    set d : ℝ := (siteDist x y : ℝ) with hd
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hcol (V : g.Y) : |P x V - P y V| ≤ d *
        (Dp / g.L * Real.exp (r * (d / g.L + 2)) *
          Real.exp (-r * siteDist (g.index x) V)) := by
      rw [abs_sub_comm]
      exact column_path hg (P := fun z => P z V) (by positivity) hr.le
        (fun z μ => hP z V μ) x y
    have h := mul_le_mul (hstrip x y) (mul_le_mul (hcol Y) (hcol Z) (abs_nonneg _)
      (by positivity)) (by positivity) (by
        have := hw x
        dsimp only [w] at this
        positivity)
    rw [abs_mul, abs_mul]
    refine h.trans ?_
    have hex : Real.exp (-cK * d) * (Real.exp (r * (d / g.L + 2))) ^ 2 ≤
        Real.exp (4 * r) * Real.exp (-(3 * cK / 4) * d) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h1 : r * (d / g.L) ≤ cK / 8 * d := by
        rw [show r * (d / g.L) = r / g.L * d by ring]
        exact mul_le_mul_of_nonneg_right hrL hd0
      linarith
    have hrest : 0 ≤ A / g.L * w x * e x * d ^ 2 * (Dp / g.L) ^ 2 := by
      have := hw x
      have := he x
      positivity
    have h' := mul_le_mul_of_nonneg_left hex hrest
    dsimp only [w, e, K] at h' ⊢
    linear_combination h'
  have hinner (x : g.X) : ∑ y, |D x y * ((P x Y - P y Y) * (P x Z - P y Z))| ≤
      K * M * (w x * e x) := by
    refine (Finset.sum_le_sum fun y _ => hterm x y).trans ?_
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left
      (sum_sq_exp_dist (show 0 < 3 * cK / 4 by positivity) x)
      (mul_nonneg hK (mul_nonneg (hw x) (he x)))
    rw [← hM] at h
    exact h.trans_eq (by ring)
  have hblock (X : g.Y) : ∑ x ∈ g.block X, w x ≤
      Cd * ((g.L : ℝ) ^ 2 + E * g.L) * Real.exp (-α * cutDistance X) := by
    dsimp only [w, stripWeight]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine (add_le_add (hbroad X) (mul_le_mul_of_nonneg_left (hnarrow X) hE)).trans_eq ?_
    ring
  set S := (2 * (1 + 1 / (r / 2))) ^ 2 with hS
  have hsumX : ∑ x, w x * e x ≤ Cd * ((g.L : ℝ) ^ 2 + E * g.L) *
      Real.exp (-α * cutDistance Y) * Real.exp (-cK * siteDist Y Z) * S := by
    set C' := Cd * ((g.L : ℝ) ^ 2 + E * g.L) * Real.exp (-α * cutDistance Y) *
      Real.exp (-cK * siteDist Y Z) with hC'
    have hC'0 : 0 ≤ C' := by
      rw [hC']
      positivity
    have hX (X : g.Y) : ∑ x ∈ g.block X, w x * e x ≤
        C' * Real.exp (-(r / 2) * siteDist Z X) := by
      have hcongr : ∑ x ∈ g.block X, w x * e x = (∑ x ∈ g.block X, w x) *
          (Real.exp (-r * siteDist X Y) * Real.exp (-r * siteDist X Z)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have : g.index x = X := (Finset.mem_filter.mp hx).2
        simp only [e, this]
      rw [hcongr]
      refine (mul_le_mul_of_nonneg_right (hblock X) (by positivity)).trans ?_
      have hu : (cutDistance Y : ℝ) ≤ cutDistance X + siteDist X Y := by
        have := CutDiv.cutDistance_le Y X
        rw [PathGeometry.dist_comm] at this
        exact_mod_cast this
      have ht : (siteDist Y Z : ℝ) ≤ siteDist X Y + siteDist X Z := by
        have := PathGeometry.dist_triangle Y X Z
        rw [PathGeometry.dist_comm Y X] at this
        exact_mod_cast this
      have hexp : Real.exp (-α * cutDistance X) *
          (Real.exp (-r * siteDist X Y) * Real.exp (-r * siteDist X Z)) ≤
          Real.exp (-α * cutDistance Y) * Real.exp (-cK * siteDist Y Z) *
            Real.exp (-(r / 2) * siteDist Z X) := by
        rw [PathGeometry.dist_comm Z X]
        simp only [← Real.exp_add, Real.exp_le_exp]
        have h1 : (0 : ℝ) ≤ siteDist X Y := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ siteDist Y Z := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hu hα.le,
          mul_le_mul_of_nonneg_right hαr h1,
          mul_le_mul_of_nonneg_left ht (show 0 ≤ r / 2 by positivity),
          mul_le_mul_of_nonneg_right hcr h2]
      have h := mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ Cd * ((g.L : ℝ) ^ 2 + E * g.L) by positivity)
      rw [hC']
      linear_combination h
    have hf : ∑ x, w x * e x = ∑ X : g.Y, ∑ x ∈ g.block X, w x * e x :=
      (Finset.sum_fiberwise Finset.univ g.index _).symm
    rw [hf]
    refine (Finset.sum_le_sum fun X _ => hX X).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_dist (by positivity) Z) hC'0
  have hid : (P.transpose * D * P : Matrix g.Y g.Y ℝ) Y Z =
      ∑ x, ∑ y, P x Y * D x y * P y Z := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdf := difference_form D hD hs (fun x => P x Y) (fun x => P x Z)
  have hbound : |∑ x, ∑ y, D x y * ((P x Y - P y Y) * (P x Z - P y Z))| ≤
      K * M * ∑ x, w x * e x := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hinner x)
  rw [hdf, abs_mul, abs_neg, abs_two, ← hid] at hbound
  have h := hbound.trans (mul_le_mul_of_nonneg_left hsumX (mul_nonneg hK hM0))
  have hfinal : K * M * (Cd * ((g.L : ℝ) ^ 2 + E * g.L) *
      Real.exp (-α * cutDistance Y) * Real.exp (-cK * siteDist Y Z) * S) =
      2 * (A / g.L * (schurConst Dp r cK Cd * (1 + E / g.L)) *
        Real.exp (-α * cutDistance Y) * Real.exp (-cK * siteDist Y Z)) := by
    unfold schurConst
    rw [← hM, ← hS]
    dsimp only [K]
    field_simp
  rw [hfinal] at h
  linarith

/-- The Schur kernels of two precisions joined by a strip discrepancy. -/
theorem schur_difference {g : Grid} (hg : g.Legal) (φ : ℝ → ℝ)
    {K₀ K₁ : Matrix g.X g.X ℝ} {α A E cK r Dp Cd : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hcK : 0 < cK) (hr : 0 < r) (hDp : 0 ≤ Dp) (hCd : 0 ≤ Cd)
    (hα : 0 < α) (hαr : α ≤ r / 2) (hcr : 2 * cK ≤ r) (hrL : r / g.L ≤ cK / 8)
    (h0 : K₀.transpose = K₀) (h1 : K₁.transpose = K₁)
    (h0s : ∀ x, ∑ y, K₀ x y = 0) (h1s : ∀ x, ∑ y, K₁ x y = 0)
    (hstrip : StripBound g.L α A E cK K₁ K₀)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (K₀ + t • (K₁ - K₀) + (g.Q φ).transpose * g.Q φ))
    (hpred : ∀ t ∈ Set.Icc (0 : ℝ) 1, g.PredictionBound φ (K₀ + t • (K₁ - K₀)) r Dp)
    (hnarrow : ∀ X : g.Y, ∑ x ∈ g.block X, Real.exp (-α * cutDistance x) ≤
      Cd * g.L * Real.exp (-α * cutDistance X))
    (hbroad : ∀ X : g.Y, ∑ x ∈ g.block X, Real.exp (-α * cutDistance x / g.L) ≤
      Cd * (g.L : ℝ) ^ 2 * Real.exp (-α * cutDistance X))
    (Y Z : g.Y) :
    |GridSchur g φ K₁ Y Z - GridSchur g φ K₀ Y Z| ≤
      A / g.L * (schurConst Dp r cK Cd * (1 + E / g.L)) *
        Real.exp (-α * cutDistance Y) * Real.exp (-cK * siteDist Y Z) := by
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (show 0 < g.L by omega)
  set D := K₁ - K₀ with hDdef
  have hD : D.transpose = D := by rw [hDdef, Matrix.transpose_sub, h0, h1]
  have hDs (x : g.X) : ∑ y, D x y = 0 := by
    simp [hDdef, Matrix.sub_apply, Finset.sum_sub_distrib, h0s, h1s]
  let f (t : ℝ) := GridSchur g φ (K₀ + t • D) Y Z
  have hfe (t : ℝ) : f t = (1 - g.Q φ *
      (K₀ + t • D + (g.Q φ).transpose * g.Q φ)⁻¹ * (g.Q φ).transpose :
        Matrix g.Y g.Y ℝ) Y Z := by
    rw [Matrix.mul_assoc]
    rfl
  let M := A / g.L * (schurConst Dp r cK Cd * (1 + E / g.L)) *
    Real.exp (-α * cutDistance Y) * Real.exp (-cK * siteDist Y Z)
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ f' : ℝ, HasDerivAt f f' t ∧ ‖f'‖ ≤ M := by
    have h := CutSchurDerivative.proof g.X g.Y K₀ D (g.Q φ) t h0 hD (hunit t ht) Y Z
    refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfe), ?_⟩
    rw [Real.norm_eq_abs]
    refine bilinear_bound hg hA hE hcK hr hDp hCd hα hαr hcr hrL hD hDs
      (fun x y => ?_) (fun x V μ => ?_) hnarrow hbroad Y Z
    · exact hstrip x y
    · have hp := hpred t ht x V μ
      have h0' := abs_nonneg (g.P φ (K₀ + t • D) x V)
      change |g.P φ (K₀ + t • D) (x + step g.fine g.fine μ) V -
        g.P φ (K₀ + t • D) x V| ≤ _
      rw [div_mul_eq_mul_div, le_div_iff₀' hL]
      linarith
  choose! f' hf' hb using hder
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := M) (fun t ht => (hf' t ht).hasDerivWithinAt) hb
    (x := 0) (y := 1) (by simp) (by simp)
  have e1 : f 1 = GridSchur g φ K₁ Y Z := by
    simp only [f, one_smul, hDdef, add_sub_cancel]
  have e0 : f 0 = GridSchur g φ K₀ Y Z := by simp only [f, zero_smul, add_zero]
  rw [e1, e0, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

end SigmaModel.GridStrip
