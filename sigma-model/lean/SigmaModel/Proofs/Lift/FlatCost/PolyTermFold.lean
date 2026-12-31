module

public import SigmaModel.Proofs.Lift.FlatCost.PolyPolynomial
public import SigmaModel.Proofs.Lift.FlatCost.SliceReadout
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-! Relative-chord monomials and affine compensation for LiftFlatPoly (L1067–L1072, L3892). -/

@[expose] public section

open scoped RealInnerProductSpace
open MvPolynomial

namespace SigmaModel.LiftFlat

noncomputable section

abbrev PolyComponent := (Bool × Bool × Bool) ⊕ (Fin 2 × Bool)

def componentCoeff {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    PolyComponent → ℝ
  | Sum.inl _ => 1 / 8
  | Sum.inr _ => if h = 1 then -(∑ i, dispInner (r i).1 (r i).2) / 4 else 0

def componentOffset {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    (c : PolyComponent) : PairLabels h → Site 0 0
  | none => 0
  | some (i, f) => match c with
    | Sum.inl g => sqMap g (if f then (r i).2 else (r i).1)
    | Sum.inr (μ, sg) => if sg then step 0 0 μ else -step 0 0 μ

private theorem polyTerm_components {h n : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    (o : Site 0 0) (q : Config (Site 0 0) n) :
    polyTermOn Finset.univ r o q = ∑ c : PolyComponent, componentCoeff r c *
      ∏ i : Fin h, inner ℝ (tangAt q o (o + componentOffset r c (some (i, false))))
        (tangAt q o (o + componentOffset r c (some (i, true)))) := by
  classical
  rw [Fintype.sum_sum_type]
  unfold polyTermOn
  have hc : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  rw [hc]
  simp only [componentCoeff, componentOffset, Bool.false_eq_true, ite_false, ite_true,
    Nat.cast_ofNat, div_eq_inv_mul, Finset.mul_sum]
  rw [sub_eq_add_neg]
  congr 1
  · simp only [mul_one]
  · split_ifs with h
    · subst h
      simp only [Fin.prod_univ_one, Fintype.sum_prod_type, Fintype.sum_bool, unitSquare,
        real_inner_self_eq_norm_sq, ite_true, Bool.false_eq_true, ite_false, sub_eq_add_neg]
      simp_rw [← mul_add, ← Finset.mul_sum]
      ring
    · simp

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def polySites {h : ℕ} (x : Fine D) (r : Fin h → Site 0 0 × Site 0 0) (c : PolyComponent)
    (i : PairLabels h) : Fine D :=
  x + ((liftAux L D.strength).per 0).proj (toLattice (componentOffset r c i))

def polySlice {h : ℕ} (R : ℝ) (e : Sph n) (x : Fine D)
    (r : Fin h → Site 0 0 × Site 0 0) (c : PolyComponent) (p : D.CommonCoords) :
    Slice (PairLabels h) n :=
  sliceAt D R e (polySites D x r c) (D.chart.parent ∘ polySites D x r c) p

def polyLeading {h : ℕ} (x : Fine D) (r : Fin h → Site 0 0 × Site 0 0) (c : PolyComponent) :
    MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ :=
  rename (fun i => Sum.inl (polySites D x r c i.1, i.2)) (leadingPairPoly h n)

theorem polyLeading_degree {h : ℕ} (x : Fine D) (r : Fin h → Site 0 0 × Site 0 0)
    (c : PolyComponent) : (polyLeading D x r c).totalDegree ≤ 2 * h :=
  (totalDegree_rename_le _ _).trans (leadingPairPoly_degree h n)

theorem polyTerm_read {h : ℕ} (R : ℝ) (e : Sph n) (x : Fine D)
    (r : Fin h → Site 0 0 × Site 0 0) (p : D.CommonCoords)
    (hR : 0 < R) (hR' : R ≤ Real.log D.strength ^ 60) (hs : 0 < Real.log D.strength)
    (hb : 0 < D.strength) (hgR : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖p.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖p.2‖ ≤ R) :
    let T := (liftAux L D.strength).per 0
    let q := (D.commonRead e p).1
    polyTermOn Finset.univ r (toPlane (T.lift x)) (fun z => q (T.proj (toLattice z))) =
      ((spinNoise D.strength * R) ^ 2) ^ h *
        ∑ c, componentCoeff r c * scaledPairProduct (polySlice D R e x r c p) := by
  classical
  intro T q
  rw [polyTerm_components, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  let S := polySlice D R e x r c p
  let X := polySites D x r c
  let a := fun i => sliceInput S i
  let g := spinNoise D.strength * R
  have hS : S ∈ sliceBox (PairLabels h) n :=
    sliceAt_mem D R e X (D.chart.parent ∘ X) p hR hgR hw hz
  have ht : S.1 = g ^ 2 := by simp [S, polySlice, sliceAt, sliceMap_apply, g]
  have he : S.2.1 = (e : Amb n) := by simp [S, polySlice, sliceAt, sliceMap_apply]
  have ha (i : PairLabels h) : inner ℝ (e : Amb n) (a i) = 0 := by
    change Bg.ZonalWeighted.height e (sliceInput S i) = _
    unfold sliceInput sliceOutput tangentRead
    rw [he, Bg.ZonalWeighted.height_add, Bg.ZonalWeighted.height_smul,
      Bg.ZonalWeighted.height_proj, Bg.ZonalWeighted.height_proj, mul_zero, zero_add]
  have hpos (i : PairLabels h) : 0 ≤ 1 - g ^ 2 * ‖a i‖ ^ 2 := by
    rw [← ht]
    exact (radicand_pos (t_abs hS) (sliceInput_norm hS i)).le
  have hread i := (slice_input_read D R e X p i hR hR' hs hb hgR hw hz).1
  have hx (i : PairLabels h) :
      T.proj (toLattice (toPlane (T.lift x) + componentOffset r c i)) = X i := by
    rw [LocSiteSums.toLattice_add, LocSiteSums.toLattice_toPlane, map_add, T.proj_lift]
    rfl
  have hnone : T.proj (toLattice (toPlane (T.lift x))) = X none := by
    simpa [componentOffset, zero_add] using hx none
  unfold tangAt
  simp_rw [hx, hnone]
  have hpairs (i : Fin h) :
      inner ℝ (Bg.spinProj (q (X none) : Amb n) (q (X (some (i, false))) : Amb n))
        (Bg.spinProj (q (X none) : Amb n) (q (X (some (i, true))) : Amb n)) =
        g ^ 2 * pairScaled S.1 (a none) (a (some (i, false))) (a (some (i, true))) := by
    rw [ht]
    exact read_projected_pair e _ _ _ g _ _ _ (ha _) (ha _) (ha _) (hpos _) (hpos _) (hpos _)
      (by rw [← ht]; exact hread _) (by rw [← ht]; exact hread _) (by rw [← ht]; exact hread _)
  change componentCoeff r c * (∏ i : Fin h,
    inner ℝ (Bg.spinProj (q (X none) : Amb n) (q (X (some (i, false))) : Amb n))
      (Bg.spinProj (q (X none) : Amb n) (q (X (some (i, true))) : Amb n))) =
    (g ^ 2) ^ h * (componentCoeff r c * scaledPairProduct S)
  simp_rw [hpairs, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, scaledPairProduct, a]
  ring

theorem polyLeading_read {h : ℕ} (R : ℝ) (e : Sph n) (x : Fine D)
    (r : Fin h → Site 0 0 × Site 0 0) (c : PolyComponent) (p : D.CommonCoords)
    (hR : 0 < R) (hR' : R ≤ Real.log D.strength ^ 60) (hs : 0 < Real.log D.strength)
    (hb : 0 < D.strength) (hgR : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖p.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖p.2‖ ≤ R) :
    D.evalCommon (polyLeading D x r c) (p.1, D.chart.flatCoords e p.1 p.2) =
      R ^ (2 * h) * pairLeading (sliceInput (polySlice D R e x r c p)) := by
  let ξ := D.chart.flatCoords e p.1 p.2
  let f : PairLabels h × Fin n → D.InputCoord ⊕ D.OutputCoord :=
    fun i => Sum.inl (polySites D x r c i.1, i.2)
  change eval (Sum.elim ξ p.1) (rename f (leadingPairPoly h n)) = _
  rw [eval_rename]
  change eval (fun i => coordinatesAt ξ (polySites D x r c i.1) i.2) (leadingPairPoly h n) = _
  rw [leadingPairPoly_eval (fun i : PairLabels h => coordinatesAt ξ (polySites D x r c i)),
    ← pairLeading_scale]
  congr 1
  funext i
  exact (slice_input_read D R e (polySites D x r c) p i hR hR' hs hb hgR hw hz).2

end

end SigmaModel.LiftFlat
