module

public import SigmaModel.Statements.Grad.WeightParts
public import SigmaModel.Proofs.Grad.IrregularWeights.Plane
public import SigmaModel.Proofs.Pred.Distance.PeriodFibres

/-!
# Folding the plane push of a periodic weight
General facts behind `GradStripFold` and `GradStripMass` (P2:L3230–3232): for a kernel `P`
between two tori that commutes with the periods, and a weight `W` periodic on the fine torus,
the fold of `L⁻² Pᵀ W P` is the finite push of the folds.
-/

public section

namespace SigmaModel.GradStripFold

open Compact SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

/-- A row of a periodic two-period kernel may be read at any representative. -/
theorem row_fibre {R M : ℕ} [NeZero R] [NeZero M] (P : Lattice → Lattice → ℝ)
    (hP : ∀ x Y z, P (x + R • z) (Y + M • z) = P x Y) (x : Lattice) (j : Site M M) :
    ∑' v : {v : Lattice // (Periods.square M M).proj v = j}, P x v.val =
      foldKernel (Periods.square R R).lift (Periods.square M M).proj P
        ((Periods.square R R).proj x) j := by
  let T := Periods.square R R
  let U := Periods.square M M
  obtain ⟨w, hw⟩ := (Pred.Distance.square_proj_eq_iff x (T.lift (T.proj x))).mp (T.proj_lift _)
  have hz : U.proj (M • w) = 0 := PredFinite.square_proj_nsmul M w
  let e : {v : Lattice // U.proj v = j} ≃ {v : Lattice // U.proj v = j} :=
    { toFun := fun v => ⟨v.val + M • w, by rw [map_add, v.property, hz, add_zero]⟩
      invFun := fun v => ⟨v.val - M • w, by rw [map_sub, v.property, hz, sub_zero]⟩
      left_inv := fun v => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun v => Subtype.ext (sub_add_cancel _ _) }
  change _ = ∑' v : {v : Lattice // U.proj v = j}, P (T.lift (T.proj x)) v.val
  rw [← e.tsum_eq (fun v => P (T.lift (T.proj x)) v.val)]
  refine tsum_congr fun v => ?_
  change P x v.val = P (T.lift (T.proj x)) (v.val + M • w)
  rw [hw, hP]

/-- A sum over a period fibre of a square torus is the sum over all translates of a point. -/
theorem tsum_fibre {R : ℕ} [NeZero R] (y : Lattice) (i : Site R R)
    (hy : (Periods.square R R).proj y = i) (f : Lattice → ℝ) :
    ∑' v : {v : Lattice // (Periods.square R R).proj v = i}, f v.val =
      ∑' m : Lattice, f (y + R • m) := by
  subst hy
  have hmem (m : Lattice) : (Periods.square R R).proj (y + R • m) =
      (Periods.square R R).proj y := by
    rw [map_add, PredFinite.square_proj_nsmul, add_zero]
  have hinj : Function.Injective (fun m : Lattice => y + R • m) := by
    intro a b h
    have hR : (R : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne R
    funext j
    have hj := congrFun h j
    change y j + (R : ℤ) * a j = y j + (R : ℤ) * b j at hj
    exact mul_left_cancel₀ hR (add_left_cancel hj)
  let e := Equiv.ofBijective (fun m : Lattice =>
      (⟨y + R • m, hmem m⟩ : {v : Lattice // (Periods.square R R).proj v =
        (Periods.square R R).proj y}))
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun v => by
      obtain ⟨m, hm⟩ := (Pred.Distance.square_proj_eq_iff y v.val).1 v.property
      exact ⟨m, Subtype.ext hm.symm⟩⟩
  exact (e.tsum_eq (fun v => f v.val)).symm

/-- The sum of a column over a fine period fibre is a row of the fold. -/
theorem column_fibre {R M : ℕ} [NeZero R] [NeZero M] (P : Lattice → Lattice → ℝ)
    (hP : ∀ x Y z, P (x + R • z) (Y + M • z) = P x Y) (i : Site R R) (Y : Lattice) :
    ∑' x : {x : Lattice // (Periods.square R R).proj x = i}, P x.val Y =
      foldKernel (Periods.square R R).lift (Periods.square M M).proj P
        i ((Periods.square M M).proj Y) := by
  let T := Periods.square R R
  let U := Periods.square M M
  have h1 : (∑' x : {x : Lattice // T.proj x = i}, P x.val Y) =
      ∑' m : Lattice, P (T.lift i + R • m) Y :=
    tsum_fibre (T.lift i) i (T.proj_lift i) (fun x => P x Y)
  have h2 : (∑' v : {v : Lattice // U.proj v = U.proj Y}, P (T.lift i) v.val) =
      ∑' m : Lattice, P (T.lift i) (Y + M • m) :=
    tsum_fibre Y (U.proj Y) rfl (fun v => P (T.lift i) v)
  change (∑' x : {x : Lattice // T.proj x = i}, P x.val Y) =
    ∑' v : {v : Lattice // U.proj v = U.proj Y}, P (T.lift i) v.val
  rw [h1, h2, ← (Equiv.neg Lattice).tsum_eq (fun m => P (T.lift i) (Y + M • m))]
  refine tsum_congr fun m => ?_
  have h := hP (T.lift i) (Y + M • (-m)) m
  rw [smul_neg, neg_add_cancel_right] at h
  rw [Equiv.neg_apply, smul_neg]
  exact h

/-- A lattice sum of a summable function, grouped by the period fibres of a square torus. -/
theorem tsum_fibres {R : ℕ} [NeZero R] {f : Lattice → ℝ} (hf : Summable f) :
    ∑' x, f x = ∑ i : Site R R,
      ∑' x : {x : Lattice // (Periods.square R R).proj x = i}, f x.val := by
  rw [← (hf.hasSum.tsum_fiberwise (Periods.square R R).proj).tsum_eq, tsum_fintype]
  rfl

/-- A sum against a function of the fine torus is a finite sum of column fibres. -/
theorem tsum_column_mul {R M : ℕ} [NeZero R] [NeZero M] (P : Lattice → Lattice → ℝ)
    (hP : ∀ x Y z, P (x + R • z) (Y + M • z) = P x Y) (Y : Lattice)
    (hs : Summable (fun x => P x Y)) (V : Site R R → ℝ) :
    ∑' x, P x Y * V ((Periods.square R R).proj x) =
      ∑ i, foldKernel (Periods.square R R).lift (Periods.square M M).proj P
        i ((Periods.square M M).proj Y) * V i := by
  have hbound : Summable (fun x => P x Y * V ((Periods.square R R).proj x)) := by
    refine Summable.of_norm_bounded (hs.norm.mul_right (∑ i, ‖V i‖)) fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => ‖V i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ _)) (norm_nonneg _)
  rw [tsum_fibres (R := R) hbound]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← column_fibre P hP i Y, ← tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [x.property]

/-- The data of a fold: a kernel between the two tori that commutes with the periods and is
localised about the parent block, and a weight that is periodic on the fine torus and
exponentially localised. -/
structure PushData (g : Grid) (P W : Lattice → Lattice → ℝ) : Prop where
  legal : g.Legal
  shift : ∀ x Y z, P (x + g.fine • z) (Y + g.coarse • z) = P x Y
  periodic : ∀ x y z, W (x + g.fine • z) (y + g.fine • z) = W x y
  decayP : ∃ a B : ℝ, 0 < a ∧ ∀ x Y, |P x Y| ≤ B * Real.exp (-a * stepNorm (g.liftIndex x - Y))
  decayW : ∃ s M : ℝ, 0 < s ∧ ∀ x y, |W x y| ≤ M * Real.exp (-s * stepNorm (x - y))

/-- A summable family times rows of uniformly bounded absolute mass is summable over pairs. -/
theorem summable_weighted {α β : Type*} {f : α → ℝ} {G : α → β → ℝ} (hf : Summable f) (C : ℝ)
    (hG : ∀ a, Summable (fun b => ‖G a b‖)) (hC : ∀ a, ∑' b, ‖G a b‖ ≤ C) :
    Summable (fun q : α × β => f q.1 * G q.1 q.2) := by
  have h : Summable (fun q : α × β => ‖f q.1‖ * ‖G q.1 q.2‖) := by
    refine (summable_prod_of_nonneg
      (fun q => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      ⟨fun a => (hG a).mul_left ‖f a‖, ?_⟩
    refine (hf.norm.mul_right C).of_nonneg_of_le
      (fun a => tsum_nonneg fun b => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun a => ?_
    change (∑' b, ‖f a‖ * ‖G a b‖) ≤ ‖f a‖ * C
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hC a) (norm_nonneg _)
  exact Summable.of_norm (h.congr fun q => (norm_mul _ _).symm)

private theorem exp_summable_sub {a : ℝ} (ha : 0 < a) (x : Lattice) :
    Summable (fun y : Lattice => Real.exp (-a * stepNorm (x - y))) :=
  (Pred.Distance.exp_steps_translate ha x).1

namespace PushData

variable {g : Grid} {P W : Lattice → Lattice → ℝ}

theorem summable_column (h : PushData g P W) (Y : Lattice) : Summable (fun x => P x Y) := by
  obtain ⟨a, B, ha, hP⟩ := h.decayP
  exact Summable.of_norm_bounded
    ((GradIrregularWeights.summable_exp_liftIndex g h.legal ha Y).mul_left B) fun x => hP x Y

theorem summable_row (h : PushData g P W) (x : Lattice) : Summable (fun Y => P x Y) := by
  obtain ⟨a, B, ha, hP⟩ := h.decayP
  exact Summable.of_norm_bounded ((exp_summable_sub ha (g.liftIndex x)).mul_left B)
    fun Y => hP x Y

theorem summable_weight (h : PushData g P W) (x : Lattice) : Summable (fun y => W x y) := by
  obtain ⟨s, M, hs, hW⟩ := h.decayW
  exact Summable.of_norm_bounded ((exp_summable_sub hs x).mul_left M) fun y => hW x y

/-- The triple sum behind the fold of the push converges absolutely. -/
theorem summable_triple (h : PushData g P W) (Y : Lattice) :
    Summable (fun q : (Lattice × Lattice) × Lattice =>
      P q.1.1 Y * W q.1.1 q.1.2 * P q.1.2 q.2) := by
  obtain ⟨a, B, ha, hP⟩ := h.decayP
  obtain ⟨s, M, hs, hW⟩ := h.decayW
  have hpair : Summable (fun p : Lattice × Lattice => P p.1 Y * W p.1 p.2) := by
    have hE : Summable (fun q : Lattice × Lattice =>
        Real.exp (-a * stepNorm (g.liftIndex q.1 - Y)) * Real.exp (-s * stepNorm q.2)) :=
      (GradIrregularWeights.summable_exp_liftIndex g h.legal ha Y).mul_of_nonneg
        (Pred.ShortestLift.summable_stepNorm_exp hs) (fun _ => (Real.exp_pos _).le)
        (fun _ => (Real.exp_pos _).le)
    let e : Lattice × Lattice ≃ Lattice × Lattice :=
      { toFun := fun p => (p.1, p.1 - p.2)
        invFun := fun q => (q.1, q.1 - q.2)
        left_inv := fun p => by simp
        right_inv := fun q => by simp }
    refine Summable.of_norm_bounded ((e.summable_iff.mpr hE).mul_left (B * M)) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hP p.1 Y) (hW p.1 p.2) (abs_nonneg _)
      ((abs_nonneg _).trans (hP p.1 Y))).trans_eq ?_
    change _ = B * M * (Real.exp (-a * stepNorm (g.liftIndex p.1 - Y)) *
      Real.exp (-s * stepNorm (p.1 - p.2)))
    ring
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hP 0 0)) (Real.exp_pos _)
  let C := ∑' t : Lattice, Real.exp (-a * stepNorm t)
  have hfib (p : Lattice × Lattice) : Summable (fun Z => ‖P p.2 Z‖) ∧
      ∑' Z, ‖P p.2 Z‖ ≤ B * C := by
    have he := Pred.Distance.exp_steps_translate ha (g.liftIndex p.2)
    have hs' := (h.summable_row p.2).norm
    exact ⟨hs', (hs'.tsum_le_tsum (fun Z => hP p.2 Z) (he.1.mul_left B)).trans_eq
      (by rw [tsum_mul_left, he.2])⟩
  exact summable_weighted (f := fun p : Lattice × Lattice => P p.1 Y * W p.1 p.2)
    (G := fun p Z => P p.2 Z) hpair (B * C) (fun p => (hfib p).1) (fun p => (hfib p).2)

theorem summable_pair (h : PushData g P W) (Y Z : Lattice) :
    Summable (fun p : Lattice × Lattice => P p.1 Y * W p.1 p.2 * P p.2 Z) := by
  obtain ⟨a, B, ha, hP⟩ := h.decayP
  obtain ⟨s, M, hs, hW⟩ := h.decayW
  exact GradIrregularWeights.summable_push_terms g h.legal ha hs P W hP hW Y Z

theorem summable_push (h : PushData g P W) (L : ℕ) (Y : Lattice) :
    Summable (fun Z => planeWeightPush L P W Y Z) := by
  have h3 : Summable (fun q : Lattice × (Lattice × Lattice) =>
      P q.2.1 Y * W q.2.1 q.2.2 * P q.2.2 q.1) :=
    (Equiv.prodComm Lattice (Lattice × Lattice)).summable_iff.mpr (h.summable_triple Y)
  refine (h3.prod.mul_left ((L : ℝ)⁻¹ ^ 2)).congr fun Z => ?_
  unfold planeWeightPush
  rw [GradIrregularWeights.kerMul_two_sided P W Y Z (h.summable_pair Y Z)]

/-- The fold of the plane push is the finite push of the folds. -/
theorem fold_push (h : PushData g P W) (L : ℕ) :
    planeFold g.coarse (planeWeightPush L P W) =
      pushWeight L (foldKernel (Periods.square g.fine g.fine).lift
        (Periods.square g.coarse g.coarse).proj P) (planeFold g.fine W) := by
  ext y z
  let T := Periods.square g.fine g.fine
  let U := Periods.square g.coarse g.coarse
  let Pf : Matrix g.X g.Y ℝ := foldKernel T.lift U.proj P
  let Wf := planeFold g.fine W
  set Y0 := U.lift y with hY0
  have hy : U.proj Y0 = y := U.proj_lift y
  have h3 := h.summable_triple Y0
  have hZ : (∑' Z : {Z : Lattice // U.proj Z = z},
      ∑' p : Lattice × Lattice, P p.1 Y0 * W p.1 p.2 * P p.2 Z.val) =
      ∑' p : Lattice × Lattice, P p.1 Y0 * W p.1 p.2 * Pf (T.proj p.2) z := by
    have hs : Summable (fun q : (Lattice × Lattice) × {Z : Lattice // U.proj Z = z} =>
        P q.1.1 Y0 * W q.1.1 q.1.2 * P q.1.2 q.2.val) :=
      h3.comp_injective (i := Prod.map id Subtype.val)
        (Function.injective_id.prodMap Subtype.val_injective)
    have hs' : Summable (Function.uncurry fun (p : Lattice × Lattice)
        (Z : {Z : Lattice // U.proj Z = z}) => P p.1 Y0 * W p.1 p.2 * P p.2 Z.val) := hs
    rw [hs'.tsum_comm]
    refine tsum_congr fun p => ?_
    rw [tsum_mul_left, row_fibre P h.shift p.2 z]
  have hpair : Summable (fun p : Lattice × Lattice =>
      P p.1 Y0 * W p.1 p.2 * Pf (T.proj p.2) z) := by
    have hs : Summable (fun q : (Lattice × Lattice) × {Z : Lattice // U.proj Z = z} =>
        P q.1.1 Y0 * W q.1.1 q.1.2 * P q.1.2 q.2.val) :=
      h3.comp_injective (i := Prod.map id Subtype.val)
        (Function.injective_id.prodMap Subtype.val_injective)
    refine hs.prod.congr fun p => ?_
    change (∑' Z : {Z : Lattice // U.proj Z = z}, P p.1 Y0 * W p.1 p.2 * P p.2 Z.val) = _
    rw [tsum_mul_left, row_fibre P h.shift p.2 z]
  have hinner (x : Lattice) : (∑' x2, W x x2 * Pf (T.proj x2) z) =
      ∑ j, Wf (T.proj x) j * Pf j z := by
    have hs : Summable (fun x2 => W x x2 * Pf (T.proj x2) z) := by
      refine Summable.of_norm_bounded
        ((h.summable_weight x).norm.mul_right (∑ j, ‖Pf j z‖)) fun x2 => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => ‖Pf j z‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ _)) (norm_nonneg _)
    rw [tsum_fibres (R := g.fine) hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : Wf (T.proj x) j = ∑' v : {v : Lattice // T.proj v = j}, W x v.val :=
      Pred.Distance.planeFold_at W h.periodic x j
    rw [hw, ← tsum_mul_right]
    refine tsum_congr fun v => ?_
    rw [show (Periods.square g.fine g.fine).proj v.val = j from v.property]
  have houter : (∑' p : Lattice × Lattice, P p.1 Y0 * W p.1 p.2 * Pf (T.proj p.2) z) =
      ∑ i, Pf i y * ∑ j, Wf i j * Pf j z := by
    rw [hpair.tsum_prod]
    have he (x : Lattice) : (∑' x2, P x Y0 * W x x2 * Pf (T.proj x2) z) =
        P x Y0 * ∑ j, Wf (T.proj x) j * Pf j z := by
      rw [← hinner x, ← tsum_mul_left]
      exact tsum_congr fun x2 => mul_assoc _ _ _
    rw [tsum_congr he]
    have h' := tsum_column_mul P h.shift Y0 (h.summable_column Y0)
      (fun i => ∑ j, Wf i j * Pf j z)
    rw [show (Periods.square g.coarse g.coarse).proj Y0 = y from hy] at h'
    exact h'
  have hleft : planeFold g.coarse (planeWeightPush L P W) y z =
      (L : ℝ)⁻¹ ^ 2 * ∑ i, Pf i y * ∑ j, Wf i j * Pf j z := by
    rw [← houter, ← hZ, ← tsum_mul_left]
    change (∑' Z : {Z : Lattice // U.proj Z = z}, planeWeightPush L P W Y0 Z.val) = _
    refine tsum_congr fun Z => ?_
    unfold planeWeightPush
    rw [GradIrregularWeights.kerMul_two_sided P W Y0 Z.val (h.summable_pair Y0 Z.val)]
  rw [hleft]
  change _ = (L : ℝ)⁻¹ ^ 2 * (Pfᵀ * Wf * Pf) y z
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, Matrix.mul_apply]

end PushData

/-- Folding a diagonal that depends only on the coarse site. -/
theorem fold_add_diagonal {M : ℕ} [NeZero M] (K : Lattice → Lattice → ℝ)
    (hK : ∀ Y, Summable (fun Z => K Y Z)) (δ : Site M M → ℝ) :
    planeFold M (fun Y Z => K Y Z + if Y = Z then δ ((Periods.square M M).proj Y) else 0) =
      planeFold M K + Matrix.diagonal δ := by
  ext y z
  let U := Periods.square M M
  have hy : U.proj (U.lift y) = y := U.proj_lift y
  have hsingle : HasSum (fun Z : {Z : Lattice // U.proj Z = z} =>
      if U.lift y = Z.val then δ (U.proj (U.lift y)) else 0) (Matrix.diagonal δ y z) := by
    by_cases h : y = z
    · subst h
      rw [Matrix.diagonal_apply_eq]
      have h1 := hasSum_single (f := fun Z : {Z : Lattice // U.proj Z = y} =>
        if U.lift y = Z.val then δ (U.proj (U.lift y)) else 0) ⟨U.lift y, hy⟩ (fun Z hZ =>
          ite_eq_right fun he => hZ (Subtype.ext he.symm))
      have h2 : (if U.lift y = U.lift y then δ (U.proj (U.lift y)) else 0) = δ y := by
        rw [ite_eq_left rfl, hy]
      rwa [h2] at h1
    · rw [Matrix.diagonal_apply_ne _ h]
      refine hasSum_zero.congr_fun fun Z => ite_eq_right fun he => h ?_
      rw [← hy, he]
      exact Z.property
  have hK' : Summable (fun Z : {Z : Lattice // U.proj Z = z} => K (U.lift y) Z.val) :=
    (hK (U.lift y)).subtype {Z | U.proj Z = z}
  rw [Matrix.add_apply, ← hsingle.tsum_eq]
  exact hK'.tsum_add hsingle.summable

end SigmaModel.GradStripFold

end
