module

public import SigmaModel.Proofs.Tools.Jet.Products
public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
Polynomial coefficient and evaluation bounds used for LiftVelocityExpansion
(L4026 and L4042).
-/

public section

open scoped Matrix
open MvPolynomial ContinuousLinearMap
namespace SigmaModel.LiftVelocity

open LiftFlatScore LiftFlat

private theorem power_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {A : ℝ} (hf : JetAt 2 f x A) (k : ℕ) :
    JetAt 2 (fun y => f y ^ k) x ((4 * A) ^ k) := by
  induction k with
  | zero => simpa using JetAt.const 2 (1 : ℝ) x
  | succ k ih =>
    have h := ih.mul hf
    convert h using 1
    · funext y; rw [pow_succ]
    · rw [pow_succ]; ring

/-- Uniform two-jet bounds of a polynomial of degree at most d evaluated at
linear coordinate functionals of norm at most one. -/
theorem eval_jet {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial I ℝ) (T : I → E →L[ℝ] ℝ) (hT : ∀ i, ‖T i‖ ≤ 1)
    (d : ℕ) (hd : P.totalDegree ≤ d) (p : E) {R : ℝ} (hR : 1 ≤ R) (hp : ‖p‖ ≤ R) :
    JetAt 2 (fun y => P.eval (fun i => T i y)) p
      ((max 1 (d : ℝ)) ^ 2 * (4 * R) ^ d * liftPolyNorm (fun _ => 1) P) := by
  classical
  let M := (max 1 (d : ℝ)) ^ 2 * (4 * R) ^ d
  have hlin (i : I) : JetAt 2 (T i) p R :=
    (JetAt.linear (T i) p).mono ((mul_le_mul_of_nonneg_left (max_le hR hp)
      (norm_nonneg _)).trans (mul_le_of_le_one_left (by positivity) (hT i)))
  have hm (a : I →₀ ℕ) (ha : a ∈ P.support) :
      JetAt 2 (fun y => (monomial a (P.coeff a)).eval (fun i => T i y)) p
        (M * |P.coeff a|) := by
    have hdeg := (le_totalDegree ha).trans hd
    have hcard : a.support.card ≤ d := by
      calc
        _ = ∑ i ∈ a.support, (1 : ℕ) := by simp
        _ ≤ ∑ i ∈ a.support, a i := Finset.sum_le_sum fun i hi =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        _ ≤ d := hdeg
    have hprod := Tools.jetAt_finset_prod a.support (fun i _ => power_jet (hlin i) (a i))
    have hb := hprod.smul (P.coeff a)
    simp only [eval_monomial, Finsupp.prod]
    refine hb.mono ?_
    rw [Real.norm_eq_abs, Finset.prod_pow_eq_pow_sum, mul_comm (M : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold M
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by positivity)
        (max_le_max_left 1 (by exact_mod_cast hcard)) _
    · exact pow_le_pow_right₀ (by linarith) hdeg
    · positivity
    · positivity
  have hh := JetAt.sum P.support hm
  have he : (fun y => P.eval (fun i => T i y)) =
      fun y => ∑ a ∈ P.support, (monomial a (P.coeff a)).eval (fun i => T i y) := by
    funext y
    rw [← map_sum, P.support_sum_monomial_coeff]
  rw [he]
  convert hh using 1
  simp [liftPolyNorm, Finsupp.prod, M, Finset.mul_sum]

section Weights

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem weight_one_le (a : ℝ) (ha : 0 ≤ a) (Y : (liftAux L D.strength).Grp 1)
    (i : D.InputCoord ⊕ D.OutputCoord) : 1 ≤ D.polyWeight a Y i := by
  cases i with
  | inl i =>
    exact Real.one_le_exp (mul_nonneg ha (Tools.parentDist_nonneg _ _ _ _ _))
  | inr i =>
    exact Real.one_le_exp (mul_nonneg (mul_nonneg ha (Nat.cast_nonneg _))
      (Tools.dist_nonneg _ _ _))

theorem weight_mono {a b : ℝ} (hab : a ≤ b) (Y : (liftAux L D.strength).Grp 1)
    (i : D.InputCoord ⊕ D.OutputCoord) : D.polyWeight a Y i ≤ D.polyWeight b Y i := by
  cases i with
  | inl i =>
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab
      (Tools.parentDist_nonneg _ _ _ _ _))
  | inr i =>
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)) (Tools.dist_nonneg _ _ _))

/-- The output label at the parent is at most one block side farther than the fine anchor. -/
theorem parent_weight_dist {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (x : (liftAux L D.strength).Grp 0) (Y : (liftAux L D.strength).Grp 1) :
    (L : ℝ) * ((liftAux L D.strength).per 1).dist (D.chart.parent x) Y ≤
      (liftAux L D.strength).liftParentDist D.grid 0 x Y + L := by
  let X := liftAux L D.strength
  let T := X.per 0
  let U := X.per 1
  let g := D.grid
  have hc : T.IsCoarse g U := by
    change T.IsCoarse D.grid U
    rw [hg]
    change (Periods.square (towerSide L (liftAuxSide D.strength) 1 0)
      (towerSide L (liftAuxSide D.strength) 1 0)).IsCoarse (ordinaryGrid φ L)
        (Periods.square (towerSide L (liftAuxSide D.strength) 1 1)
          (towerSide L (liftAuxSide D.strength) 1 1))
    have h₀ : towerSide L (liftAuxSide D.strength) 1 0 = L * liftAuxSide D.strength := by
      simp [towerSide]
    have h₁ : towerSide L (liftAuxSide D.strength) 1 1 = liftAuxSide D.strength := by
      simp [towerSide]
    rw [h₀, h₁]
    exact ObsFold.square_coarse φ L (liftAuxSide D.strength)
  have hside : g.side = L := by simp [g, hg, ordinaryGrid]
  have hdist : T.placeDist (T.sitePlace x) (g.blockPlace (U.lift Y)) ≤
      X.liftParentDist g 0 x Y := by
    let _ : Nonempty {z : Lattice // U.proj z = Y} := ⟨⟨U.lift Y, U.proj_lift Y⟩⟩
    apply le_ciInf
    intro z
    have hh := Tools.block_place_project hc (z : Lattice) (T.sitePlace x)
    have hproj : U.proj (z : Lattice) = Y := z.property
    change T.placeDist (g.blockPlace (U.lift (U.proj z))) (T.sitePlace x) =
      T.placeDist (g.blockPlace z) (T.sitePlace x) at hh
    rw [hproj] at hh
    rw [Tools.placeDist_symm T (T.sitePlace x), hh, Tools.placeDist_symm]
    refine (Tools.place_le_zero T _ _).trans_eq ?_
    rw [Periods.sitePlace, Tools.centre_distance]
    ring
  have hp := Tools.place_near_parent hr.lawful T U hc x
  have ht := Tools.placeDist_triangle T (g.blockPlace (U.lift (D.chart.parent x)))
    (T.sitePlace x) (g.blockPlace (U.lift Y))
  rw [Tools.block_place_dist hr.lawful T U hc, Tools.placeDist_symm T _ (T.sitePlace x)] at ht
  change T.placeDist (T.sitePlace x) (g.blockPlace (U.lift (D.chart.parent x))) ≤ g.side at hp
  rw [hside] at hp ht
  change (L : ℝ) * U.dist (D.chart.parent x) Y ≤ X.liftParentDist g 0 x Y + L
  linarith

end Weights
end SigmaModel.LiftVelocity
