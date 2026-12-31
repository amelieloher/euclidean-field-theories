module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# The quartic coefficient for `LiftFlatKinetic`

L3892–L3896 give one product of squared tangent norms per retained displacement.
The coefficient is measured with the exponential weights at the anchor's parent.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatProof

open MvPolynomial

noncomputable section

private theorem polyNorm_sum {I J : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset J) (P : J → MvPolynomial I ℝ) :
    liftPolyNorm w (∑ j ∈ s, P j) ≤ ∑ j ∈ s, liftPolyNorm w (P j) := by
  classical
  let W := fun a : I →₀ ℕ => a.prod (fun i e => w i ^ e)
  have hW a : 0 ≤ W a := Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _
  let Q := ∑ j ∈ s, P j
  calc
    liftPolyNorm w Q ≤ ∑ a ∈ Q.support, ∑ j ∈ s, |(P j).coeff a| * W a := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hW a)
      simpa only [Q, coeff_sum] using Finset.abs_sum_le_sum_abs (fun j => (P j).coeff a) s
    _ = ∑ j ∈ s, ∑ a ∈ Q.support, |(P j).coeff a| * W a := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hzero (a) (ha : a ∉ (P j).support) : |(P j).coeff a| * W a = 0 := by
        rw [notMem_support_iff.mp ha, abs_zero, zero_mul]
      calc
        _ ≤ ∑ a ∈ Q.support ∪ (P j).support, |(P j).coeff a| * W a :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun a _ _ => mul_nonneg (abs_nonneg _) (hW a))
        _ = _ := (Finset.sum_subset Finset.subset_union_right (fun a _ => hzero a)).symm

private theorem polyNorm_monomial {I : Type*} (w : I → ℝ) (a : I →₀ ℕ) (b : ℝ) :
    liftPolyNorm w (monomial a b) = |b| * a.prod (fun i e => w i ^ e) := by
  classical
  by_cases hb : b = 0
  · simp [hb, liftPolyNorm]
  · simp [hb, liftPolyNorm, support_monomial]

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private def coordinatePower (x : (liftAux L D.strength).Grp 0) (i : Fin n) :
    (D.InputCoord ⊕ D.OutputCoord) →₀ ℕ :=
  Finsupp.single (Sum.inl (x, i)) 2

def kineticQuartic (x : (liftAux L D.strength).Grp 0) :
    MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ :=
  let T := (liftAux L D.strength).per 0
  let σ := 1 + Real.log D.strength
  ∑ z ∈ spinActionSites σ, ∑ i : Fin n, ∑ j : Fin n,
    monomial (coordinatePower D x i + coordinatePower D (x + T.proj z) j)
      (spinActionKernel σ D.form z / 8)

theorem quartic_degree (x : (liftAux L D.strength).Grp 0) :
    (kineticQuartic D x).totalDegree ≤ 4 := by
  classical
  unfold kineticQuartic
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun z _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_monomial_le _ _).trans_eq ?_
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp [coordinatePower]

private theorem dist_translate {g : StepGrid} (x Y Z : Lattice) :
    g.centreDist (x + g.mat *ᵥ Z) (Y + Z) = g.centreDist x Y := by
  have h (i : Fin 2) : ((x + g.mat *ᵥ Z) i : ℝ) - g.centre (Y + Z) i =
      (x i : ℝ) - g.centre Y i := by
    simp only [Pi.add_apply, Int.cast_add, StepGrid.centre, Matrix.mulVec_add]
    ring
  simp only [StepGrid.centreDist, h]

private theorem dist_triangle (g : StepGrid) (u v Y : Lattice) :
    g.centreDist (u + v) Y ≤ g.centreDist u Y + euclNorm v := by
  let a : Amb 2 := WithLp.toLp 2 (fun i => (u i : ℝ) - g.centre Y i)
  let b : Amb 2 := WithLp.toLp 2 (fun i => (v i : ℝ))
  have ha : ‖a‖ = g.centreDist u Y := by
    rw [EuclideanSpace.norm_eq]
    simp [a, StepGrid.centreDist, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hb : ‖b‖ = euclNorm v := by
    rw [EuclideanSpace.norm_eq]
    simp [b, euclNorm, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hab : ‖a + b‖ = g.centreDist (u + v) Y := by
    have h (i : Fin 2) : (a + b) i = ((u + v) i : ℝ) - g.centre Y i := by
      change (u i : ℝ) - g.centre Y i + v i = _
      simp only [Pi.add_apply, Int.cast_add]
      ring
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, StepGrid.centreDist]
    change √(‖(a + b) 0‖ ^ 2 + ‖(a + b) 1‖ ^ 2) = _
    rw [h 0, h 1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simpa only [ha, hb, hab] using norm_add_le a b

private theorem square_coarse_of_side (φ : ℝ → ℝ) (L t w : ℕ) [NeZero L]
    (ht : t = L * w) : (Periods.square t t).IsCoarse (ordinaryGrid φ L) (Periods.square w w) := by
  subst t
  exact ObsFold.square_coarse φ L w

private theorem parentDist_le {φ : ℝ → ℝ} {A : ℕ → ℝ} (hg : D.grid = ordinaryGrid φ L)
    (hreg : D.grid.IsRegular A) (x : (liftAux L D.strength).Grp 0) (z : Lattice) :
    let X := liftAux L D.strength
    X.liftParentDist D.grid 0 (x + (X.per 0).proj z) (D.chart.parent x) ≤
      L + euclNorm z := by
  dsimp only
  let T := (liftAux L D.strength).per 0
  let U := (liftAux L D.strength).per 1
  let g := D.grid
  have hcoarse : T.IsCoarse g U := by
    change T.IsCoarse D.grid U
    rw [hg]
    exact square_coarse_of_side φ L (towerSide L (liftAuxSide D.strength) 1 0)
      (towerSide L (liftAuxSide D.strength) 1 1) (by simp [towerSide])
  let y := x + T.proj z
  have hp : T.proj (T.lift y - (T.lift x + z)) = 0 := by
    simp [y, T.proj_lift]
  obtain ⟨V, hV, he⟩ := (hcoarse _).mp hp
  have hy : T.lift y = (T.lift x + z) + g.mat *ᵥ V := by rw [← he]; abel
  let Y := g.index (T.lift x)
  have hproj : U.proj (Y + V) = D.chart.parent x := by
    change U.proj (Y + V) = U.proj Y
    rw [map_add, hV, add_zero]
  have hside : g.side = L := by simp [g, hg, ordinaryGrid]
  have hanchor : g.centreDist (T.lift x) Y ≤ g.side :=
    (IndexSpread.proof g hreg.lawful (T.lift x) (T.lift y)).2.1
  have hx : (liftAux L D.strength).liftParentDist g 0 y (D.chart.parent x) ≤
      g.centreDist (T.lift y) (Y + V) := by
    exact ciInf_le (f := fun j : {j : Lattice // U.proj j = D.chart.parent x} =>
      g.centreDist (T.lift y) j) ⟨0, by
        rintro _ ⟨i, rfl⟩
        exact Real.sqrt_nonneg _⟩ ⟨Y + V, hproj⟩
  rw [hy, dist_translate] at hx
  exact hx.trans ((dist_triangle g _ _ _).trans (add_le_add_left (hanchor.trans_eq
    (congrArg Nat.cast hside)) _))

theorem quartic_eval (x : (liftAux L D.strength).Grp 0) (p : D.CommonCoords) :
    D.evalCommon (kineticQuartic D x) p =
      ∑ z ∈ spinActionSites (1 + Real.log D.strength), spinActionKernel
      (1 + Real.log D.strength) D.form z / 8 *
      (∑ i : Fin n, p.2 (x, i) ^ 2) *
      (∑ j : Fin n, p.2 (x + ((liftAux L D.strength).per 0).proj z, j) ^ 2) := by
  classical
  simp only [LiftStepData.evalCommon, kineticQuartic, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  nth_rewrite 1 [Finset.sum_comm]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)]
  rw [coordinatePower, coordinatePower, Finsupp.prod_single_index (by exact pow_zero _),
    Finsupp.prod_single_index (by exact pow_zero _)]
  simp only [Sum.elim_inl, ← mul_assoc]

theorem quartic_bound {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (hker : ∑ z ∈ spinActionSites (1 + Real.log D.strength),
      Real.exp (F.rate * euclNorm z) *
        |spinActionKernel (1 + Real.log D.strength) D.form z| ≤ 2 * max 1 F.upper)
    (x : (liftAux L D.strength).Grp 0) :
    liftPolyNorm (D.polyWeight (F.rate / 2) (D.chart.parent x)) (kineticQuartic D x) ≤
      (n : ℝ) ^ 2 * Real.exp (2 * F.rate * L) * (2 * max 1 F.upper) := by
  classical
  let T := (liftAux L D.strength).per 0
  let σ := 1 + Real.log D.strength
  let w := D.polyWeight (F.rate / 2) (D.chart.parent x)
  have hw (i) : 0 ≤ w i := by cases i <;> exact Real.exp_nonneg _
  let P := fun z (i j : Fin n) =>
    monomial (coordinatePower D x i + coordinatePower D (x + T.proj z) j)
      (spinActionKernel σ D.form z / 8)
  let b := fun z => Real.exp (2 * F.rate * L) *
    (Real.exp (F.rate * euclNorm z) * |spinActionKernel σ D.form z|)
  have hmono (z : Lattice) (i j : Fin n) : liftPolyNorm w (P z i j) ≤ b z := by
    have h₁ : (liftAux L D.strength).liftParentDist D.grid 0 x (D.chart.parent x) ≤ L := by
      simpa [euclNorm] using parentDist_le D hg hr x 0
    have h₂ := parentDist_le D hg hr x z
    dsimp only at h₂
    simp only [P, polyNorm_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add ..), coordinatePower]
    rw [Finsupp.prod_single_index (by exact pow_zero _),
      Finsupp.prod_single_index (by exact pow_zero _)]
    change |spinActionKernel σ D.form z / 8| * (Real.exp (F.rate / 2 *
      (liftAux L D.strength).liftParentDist D.grid 0 x (D.chart.parent x)) ^ 2 *
      Real.exp (F.rate / 2 * (liftAux L D.strength).liftParentDist D.grid 0
        (x + T.proj z) (D.chart.parent x)) ^ 2) ≤ _
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    have hdist : 2 * (F.rate / 2 *
        (liftAux L D.strength).liftParentDist D.grid 0 x (D.chart.parent x)) +
      2 * (F.rate / 2 *
        (liftAux L D.strength).liftParentDist D.grid 0 (x + T.proj z) (D.chart.parent x)) ≤
        2 * F.rate * L + F.rate * euclNorm z := by
      nlinarith [mul_le_mul_of_nonneg_left h₁ F.rate_pos.le,
        mul_le_mul_of_nonneg_left h₂ F.rate_pos.le]
    calc
      |spinActionKernel σ D.form z / 8| * _ ≤
          |spinActionKernel σ D.form z| * Real.exp (2 * F.rate * L + F.rate * euclNorm z) := by
        exact mul_le_mul (by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          exact div_le_self (abs_nonneg _) (by norm_num))
          (Real.exp_le_exp.mpr hdist) (by positivity) (abs_nonneg _)
      _ = _ := by rw [Real.exp_add]; ring
  change liftPolyNorm w (∑ z ∈ spinActionSites σ, ∑ i, ∑ j, P z i j) ≤ _
  refine (polyNorm_sum w hw _ _).trans (le_trans (b := ∑ z ∈ spinActionSites σ,
    ∑ _i : Fin n, ∑ _j : Fin n, b z) (Finset.sum_le_sum fun z _ => ?_) ?_)
  · exact (polyNorm_sum w hw _ _).trans (Finset.sum_le_sum fun i _ =>
      (polyNorm_sum w hw _ _).trans (Finset.sum_le_sum fun j _ => hmono z i j))
  · calc
      _ = ((n : ℝ) ^ 2 * Real.exp (2 * F.rate * L)) *
          ∑ z ∈ spinActionSites σ, Real.exp (F.rate * euclNorm z) *
            |spinActionKernel σ D.form z| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, b]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hker (by positivity)

end
end SigmaModel.LiftFlatProof
