module
public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Obs.Valid.PositiveFold
public import SigmaModel.Proofs.Obs.Fold.TorusLaplacian
public import SigmaModel.Proofs.Drift.Schur.LaplaceEnergy
public import SigmaModel.Proofs.Lift.PredMatrices.FoldRows
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! Coercivity and row moments of a periodic precision pass to its fold
(CutFinitePrecision, P2:L2406–2408, L2536). -/

public section
namespace SigmaModel.PredFinite
open Compact SigmaModel.Pred ObsFold ObsTorus ObsTorus.PeriodQuotient
open scoped Matrix

private def periodMap (R : ℕ) : (ℤ × ℤ) →+ Lattice where
  toFun z := ![(R : ℤ) * z.1, (R : ℤ) * z.2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]

private theorem periodMap_range (R : ℕ) (x : Lattice) :
    (Periods.square R R).proj x = 0 ↔ x ∈ Set.range (periodMap R) := by
  constructor
  · intro h
    have h₀ : (x 0 : ZMod R) = 0 := congrArg Prod.fst h
    have h₁ : (x 1 : ZMod R) = 0 := congrArg Prod.snd h
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    exact ⟨(a,b), by ext i; fin_cases i <;> simp [periodMap, ha, hb]⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    change ((((R : ℤ) * a : ℤ) : ZMod R), (((R : ℤ) * b : ℤ) : ZMod R)) = 0
    push_cast
    simp

private theorem periodMap_injective (R : ℕ) [NeZero R] :
    Function.Injective (periodMap R) := by
  intro a b h
  have hR : (R : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne R
  exact Prod.ext (mul_left_cancel₀ hR (congrFun h 0)) (mul_left_cancel₀ hR (congrFun h 1))

/-- The period quotient in the positivity theorem for square tori. -/
def squareQuotient (R : ℕ) [NeZero R] : PeriodQuotient (ℤ × ℤ) Lattice (Site R R) :=
  PeriodQuotient.sites (Periods.square R R) (periodMap R) (periodMap_range R)
    (periodMap_injective R)

private theorem periodMap_smul (R : ℕ) (a : ℤ × ℤ) :
    periodMap R a = R • (![a.1,a.2] : Lattice) := by
  funext j
  fin_cases j <;> simp [periodMap, Pi.smul_apply]

private theorem periodic_invariant {R : ℕ} [NeZero R] {A : Lattice → Lattice → ℝ}
    (h : ∀ x y z, A (x + R • z) (y + R • z) = A x y) :
    (squareQuotient R).Invariant (squareQuotient R) A := by
  intro z x y
  change A (periodMap R z + x) (periodMap R z + y) = _
  rw [periodMap_smul, add_comm _ x, add_comm _ y, h]

private theorem planeQuadratic_eq_sum (K : Lattice → Lattice → ℝ) (f : Lattice → ℝ)
    (s : Finset Lattice) (hf : ∀ x ∉ s, f x = 0) :
    planeQuadratic K f = ∑ x ∈ s, ∑ y ∈ s, f x * K x y * f y := by
  rw [planeQuadratic, tsum_eq_sum (s := s) (fun x hx => by rw [hf x hx, zero_mul])]
  apply Finset.sum_congr rfl
  intro x _
  rw [tsum_eq_sum (s := s) (fun y hy => by rw [hf y hy, mul_zero]), Finset.mul_sum]
  simp_rw [mul_assoc]

private theorem planeLaplace_energy (s : Finset Lattice) (f : Lattice → ℝ)
    (hf : ∀ x ∉ s, f x = 0) :
    planeQuadratic (convKer laplaceForm) f = planeDirichlet f := by
  classical
  let v : s → ℂ := fun x => f x
  have h := DriftSchur.laplaceEnergy s v
  have hu (x : Lattice) : (if hx : x ∈ s then v ⟨x,hx⟩ else 0) = (f x : ℂ) := by
    split_ifs with hx
    · rfl
    · simp [hf x hx]
  simp only [hu, v, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h
  rw [planeQuadratic_eq_sum _ _ s hf, planeDirichlet, Summable.tsum_prod]
  · rw [Finset.sum_coe_sort s (fun x => ∑ y : s, f x * laplaceForm (y.val-x) * f y)] at h
    have he : (∑ x ∈ s, ∑ y : s, f x * laplaceForm (y.val-x) * f y) =
        ∑ x ∈ s, ∑ y ∈ s, f x * laplaceForm (y-x) * f y :=
      Finset.sum_congr rfl fun x _ =>
        Finset.sum_coe_sort s (fun y => f x * laplaceForm (y-x) * f y)
    rw [he] at h
    simpa only [tsum_fintype, convKer, grad] using h
  · apply summable_of_ne_finset_zero (s := (s ∪
      (s.map (Equiv.subRight (unitStep 0)).toEmbedding) ∪
      (s.map (Equiv.subRight (unitStep 1)).toEmbedding)).product Finset.univ)
    rintro ⟨x, i⟩ hx
    have hxs : x ∉ s := fun h => hx (by simp [h])
    have hxi : x + unitStep i ∉ s := by
      intro h
      apply hx
      have hm : x ∈ s.map (Equiv.subRight (unitStep i)).toEmbedding :=
        Finset.mem_map.mpr ⟨x + unitStep i, h, add_sub_cancel_right _ _⟩
      fin_cases i <;> simp_all
    simp [grad, hf x hxs, hf _ hxi]

private theorem torusLaplace_energy {R : ℕ} [NeZero R] (f : Site R R → ℝ) :
    quadratic (planeFold R (convKer laplaceForm)) f = dirichlet f := by
  classical
  have h (e : Bond R) : (diffMatrix R *ᵥ f) e = f e.tip - f e.1 := by
    simp [Matrix.mulVec, dotProduct, diffMatrix, sub_mul, ite_mul, Finset.sum_sub_distrib]
  rw [planeFold, fold_laplace]
  have he : quadratic ((diffMatrix R)ᵀ * diffMatrix R) f =
      f ⬝ᵥ (((diffMatrix R)ᵀ * diffMatrix R) *ᵥ f) := by
    simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [he, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two, h, dirichlet]


private theorem laplace_row_abs (x : Lattice) :
    Summable (fun y => |convKer laplaceForm x y|) := by
  have h := DriftSchur.laplace_scaled_summable 1 (fun _ => 1)
  have hs : Summable (fun z => |laplaceForm z|) := by simpa using h
  exact (Equiv.subRight x).summable_iff.mpr hs

private theorem one_row_abs (x : Lattice) : Summable (fun y => |kerOne x y|) := by
  simpa only [Real.norm_eq_abs] using (absBound_one (X := Lattice)).row x

private theorem one_energy (s : Finset Lattice) (f : Lattice → ℝ)
    (hf : ∀ x ∉ s, f x = 0) :
    (∑ x ∈ s, ∑ y ∈ s, f x * kerOne x y * f y) = ∑' x, f x ^ 2 := by
  classical
  rw [tsum_eq_sum (s := s) (fun x hx => by simp [hf x hx])]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single x]
  · simp [kerOne, pow_two]
  · intro y _ hy
    simp [kerOne, Ne.symm hy]
  · exact fun h => (h hx).elim

/-- The exact coercivity constants of a periodic kernel on the plane
are inherited by its square quotient. -/
theorem fold_precision_coercivity {R L : ℕ} [NeZero R] {c B a : ℝ}
    {A : Lattice → Lattice → ℝ}
    (hper : ∀ x y z, A (x + R • z) (y + R • z) = A x y)
    (hA : PlanePrecision L c B a A) (f : Site R R → ℝ) :
    c * (dirichlet f + (∑ x, f x ^ 2) / (L : ℝ)^2) ≤
      quadratic (planeFold R A) f := by
  classical
  let P := squareQuotient R
  let m := c / (L : ℝ)^2
  let D (x y : Lattice) := A x y - c * convKer laplaceForm x y - m * kerOne x y
  have hi : P.Invariant P D := periodic_invariant (fun x y z => by
    simp only [D, convKer, hper x y z, kerOne, add_sub_add_right_eq_sub, add_left_inj]
    by_cases h : x = y <;> simp [h])
  have ha (x : Lattice) : Summable (fun y => |D x y|) := by
    have h := ((hA.2.1 x).1.add ((laplace_row_abs x).mul_left |c|)).add
      ((one_row_abs x).mul_left |m|)
    refine h.of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
    dsimp [D]
    exact (abs_sub _ _).trans (add_le_add (by
      simpa [abs_mul] using abs_sub (A x y) (c * convKer laplaceForm x y))
      (by rw [abs_mul]))
  have hp (s : Finset Lattice) (u : Lattice → ℝ) :
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, u x * D x y * u y := by
    let v (x : Lattice) := if x ∈ s then u x else 0
    have hv (x : Lattice) (hx : x ∉ s) : v x = 0 := ite_eq_right hx
    have hfin : (Function.support v).Finite :=
      s.finite_toSet.subset fun x hx => by
        by_contra hn
        exact hx (hv x hn)
    have H := hA.2.2.2 v hfin
    rw [← planeLaplace_energy s v hv, planeQuadratic_eq_sum _ _ s hv,
      planeQuadratic_eq_sum _ _ s hv, ← one_energy s v hv] at H
    have hEq : (∑ x ∈ s, ∑ y ∈ s, v x * D x y * v y) =
        (∑ x ∈ s, ∑ y ∈ s, v x * A x y * v y) -
        c * (∑ x ∈ s, ∑ y ∈ s, v x * convKer laplaceForm x y * v y) -
        m * (∑ x ∈ s, ∑ y ∈ s, v x * kerOne x y * v y) := by
      have hm (t k : ℝ) (x y : Lattice) :
          v x * (t * k) * v y = t * (v x * k * v y) := by ring
      simp only [D, mul_sub, sub_mul, Finset.sum_sub_distrib, hm, ← Finset.mul_sum]
    have hh : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, v x * D x y * v y := by
      rw [hEq]
      dsimp [m]
      ring_nf at H ⊢
      linarith only [H]
    have he : (∑ x ∈ s, ∑ y ∈ s, v x * D x y * v y) =
        ∑ x ∈ s, ∑ y ∈ s, u x * D x y * u y := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      simp [v,hx,hy]
    rwa [he] at hh
  have H := ObsValid.fold_quad_nonneg P D hi
    (fun x => by simpa only [Real.norm_eq_abs] using ha x) hp f
  have hf (x y : Site R R) :
      planeFold R D x y = planeFold R A x y - c * planeFold R (convKer laplaceForm) x y -
        m * planeFold R kerOne x y := by
    let T := Periods.square R R
    have hs := (hA.2.1 (T.lift x)).1.of_abs.subtype (fun z => T.proj z = y)
    have ht := (laplace_row_abs (T.lift x)).of_abs.subtype (fun z => T.proj z = y)
    have hu := (one_row_abs (T.lift x)).of_abs.subtype (fun z => T.proj z = y)
    have h₁ := (hs.sub (ht.mul_left c)).tsum_sub (hu.mul_left m)
    have h₂ := hs.tsum_sub (ht.mul_left c)
    simp only [Function.comp_def, tsum_mul_left] at h₁ h₂
    change (∑' z : {z // T.proj z = y}, D (T.lift x) z.val) =
      (∑' z : {z // T.proj z = y}, A (T.lift x) z.val) -
        c * (∑' z : {z // T.proj z = y}, convKer laplaceForm (T.lift x) z.val) -
        m * (∑' z : {z // T.proj z = y}, kerOne (T.lift x) z.val)
    simp only [D]
    rw [h₁, h₂]
  change 0 ≤ quadratic (planeFold R D) f at H
  have hOne : planeFold R kerOne = (1 : Matrix (Site R R) (Site R R) ℝ) := by
    have he := fold_one P
    funext x y
    have hh := congrFun (congrFun he x) y
    by_cases h : x = y <;>
      simpa [planeFold, P, squareQuotient, fold, PeriodQuotient.sites, kerOne,
        Matrix.one_apply, h] using hh
  have hmass : quadratic (planeFold R kerOne) f = ∑ x, f x^2 := by
    rw [hOne]
    simp [quadratic, Matrix.one_apply, pow_two, mul_ite]
  have hquad : quadratic (planeFold R D) f =
      quadratic (planeFold R A) f - c * quadratic (planeFold R (convKer laplaceForm)) f -
      m * quadratic (planeFold R kerOne) f := by
    have hm (t k : ℝ) (x y : Site R R) :
        f x * (t * k) * f y = t * (f x * k * f y) := by ring
    simp only [quadratic, hf, mul_sub, sub_mul, Finset.sum_sub_distrib, hm, ← Finset.mul_sum]
  rw [hquad, torusLaplace_energy, hmass] at H
  dsimp [m] at H
  ring_nf at H ⊢
  linarith only [H]


theorem folded_symmetric {R : ℕ} [NeZero R] {A : Lattice → Lattice → ℝ}
    (hper : ∀ x y z, A (x + R • z) (y + R • z) = A x y)
    (hsym : ∀ x y, A x y = A y x) :
    (planeFold R A).transpose = planeFold R A := by
  let P := squareQuotient R
  have h := fold_transpose P P (periodic_invariant hper)
  have hh : kerT A = A := funext fun x => funext fun y => hsym y x
  rw [hh] at h
  exact h.symm

theorem folded_row_bounds {R L : ℕ} [NeZero R] {c B a : ℝ} (ha : 0 < a)
    {A : Lattice → Lattice → ℝ} (hA : PlanePrecision L c B a A) (x : Site R R) :
    (∑ y, |planeFold R A x y|) ≤ B ∧
    (∑ y, |planeFold R A x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / L)) ≤ B := by
  let T := Periods.square R R
  have hrow := hA.2.1 (T.lift x)
  have hm := hA.2.2.1 (T.lift x)
  have hbase := LiftPredMatricesAux.fold_moment_le T.proj (A (T.lift x))
    (fun _ => 1) (fun _ => zero_le_one) hrow.1 (by simpa using hrow.1)
  refine ⟨(by simpa [planeFold, foldKernel, T] using hbase : _ ≤
    ∑' y, |A (T.lift x) y|).trans hrow.2, ?_⟩
  let w (y : Site R R) : ℝ := (siteDist x y : ℝ)^2 * Real.exp (a * siteDist x y / L)
  have hw (y : Site R R) : 0 ≤ w y := by dsimp [w]; positivity
  have hle (y : Lattice) : w (T.proj y) * |A (T.lift x) y| ≤
      |A (T.lift x) y| * (stepNorm (T.lift x - y) : ℝ)^2 *
        Real.exp ((a / L) * stepNorm (T.lift x - y)) := by
    have hd : siteDist x (T.proj y) ≤ stepNorm (T.lift x - y) := by
      rw [Bg.PathGeometry.dist_comm]
      apply Bg.PathGeometry.dist_le_of_reduce
      change T.proj (T.lift x - y) = _
      rw [map_sub, T.proj_lift]
    have hd' : (siteDist x (T.proj y) : ℝ) ≤ stepNorm (T.lift x - y) := by
      exact_mod_cast hd
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2
    have hexp : Real.exp (a * siteDist x (T.proj y) / L) ≤
        Real.exp (a / L * stepNorm (T.lift x - y)) := by
      apply Real.exp_le_exp.mpr
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hd' (by positivity)
    dsimp only [w]
    calc
      _ ≤ ((stepNorm (T.lift x - y) : ℝ)^2 *
          Real.exp (a / L * stepNorm (T.lift x - y))) * |A (T.lift x) y| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hsq hexp (Real.exp_nonneg _) (sq_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  have hs := hm.1.of_nonneg_of_le (fun y => mul_nonneg (hw _) (abs_nonneg _)) hle
  have h := LiftPredMatricesAux.fold_moment_le T.proj (A (T.lift x)) w hw hrow.1 hs
  have h' := (hs.tsum_le_tsum hle hm.1).trans hm.2
  have he := h.trans h'
  simpa only [w, planeFold, foldKernel, T, mul_left_comm, mul_comm, mul_assoc] using he

end SigmaModel.PredFinite


