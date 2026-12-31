module

public import SigmaModel.Proofs.Step.FormalContraction.Spatial

/-!
# The affine test after prediction
L1981, L6840. The two columns of the first moment of the prediction reproduce
the fine affine field. Taking the affine coefficient commutes with the
absolutely summable displacement and origin sums.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical
open scoped Matrix

theorem family_poly_norm {σ N : ℝ} {h : ℕ} {F : Gram Lattice Lattice}
    (hσ : 0 ≤ σ) (hF : F.NormLe (polyLegWeight σ) N) :
    FamilyLe σ ((1 + 2*polyWeight σ (1,0)^2) * N) (coefFamily h F) := by
  apply family_of_norm (by linarith [sq_nonneg (polyWeight σ (1,0))]) hF
  intro r
  rw [monomialWeight_pairs]
  simp only [polyLegWeight, latticeWeight_site]
  exact pairWeight_le_product hσ r

theorem affine_abs_bound {σ N : ℝ} {F : Gram Lattice Lattice} (hσ : 0 ≤ σ)
    (hF : FamilyLe σ N (coefFamily 1 F)) :
    ∑' r : Fin 1 → Site 0 0 × Site 0 0, |coefFamily 1 F r * dispInner (r 0).1 (r 0).2| ≤ N := by
  apply (affine_abs_summable hσ hF).tsum_le_of_sum_le
  intro S
  refine (Finset.sum_le_sum fun r _ => ?_).trans (hF S)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (affineWeight_le hσ r) (abs_nonneg _)

theorem affine_gramSum {ι : Type} {F : ι → Gram Lattice Lattice} {M : ι → ℝ}
    {σ : ℝ} (hσ : 0 ≤ σ) (hF : ∀ i, FamilyLe σ (M i) (coefFamily 1 (F i)))
    (hM : Summable M) : affineCoef (gramSum F) = ∑' i, affineCoef (F i) := by
  let R := Fin 1 → Site 0 0 × Site 0 0
  let f (i : ι) (r : R) := coefFamily 1 (F i) r * dispInner (r 0).1 (r 0).2
  have hs (i : ι) : Summable fun r => |f i r| := affine_abs_summable hσ (hF i)
  have ht : Summable fun i => ∑' r, |f i r| := by
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun r => abs_nonneg (f i r)) ?_ hM
    exact fun i => affine_abs_bound hσ (hF i)
  have hn : (0 : ι × R → ℝ) ≤ fun p => |f p.1 p.2| := fun _ => abs_nonneg _
  have hsum : Summable (fun p : ι × R => |f p.1 p.2|) :=
    (summable_prod_of_nonneg hn).mpr ⟨hs,ht⟩
  unfold affineCoef
  calc
    _ = ∑' r : R, ∑' i, f i r := by
      apply tsum_congr
      intro r
      unfold f coefFamily
      rw [coeff_gramSum, tsum_mul_right, tsum_div_const]
    _ = ∑' i, ∑' r : R, f i r := hsum.of_abs.tsum_comm
    _ = _ := rfl

theorem affine_smul (b : ℝ) (F : Gram Lattice Lattice) :
    affineCoef (b • F) = b * affineCoef F := by
  simp only [affineCoef, coefFamily_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem affine_add {σ N M : ℝ} {F G : Gram Lattice Lattice} (hσ : 0 ≤ σ)
    (hF : FamilyLe σ N (coefFamily 1 F)) (hG : FamilyLe σ M (coefFamily 1 G)) :
    affineCoef (F+G) = affineCoef F + affineCoef G := by
  have hf := (affine_abs_summable hσ hF).of_abs
  have hg := (affine_abs_summable hσ hG).of_abs
  simp only [affineCoef, coefFamily_add, Pi.add_apply, add_mul, hf.tsum_add hg]

theorem affine_norm_add {σ N M : ℝ} {F G : Gram Lattice Lattice} (hσ : 0 ≤ σ)
    (hF : F.NormLe (polyLegWeight σ) N) (hG : G.NormLe (polyLegWeight σ) M) :
    affineCoef (F+G) = affineCoef F + affineCoef G :=
  affine_add hσ (family_poly_norm hσ hF) (family_poly_norm hσ hG)

theorem affine_norm_sub {σ N M : ℝ} {F G : Gram Lattice Lattice} (hσ : 0 ≤ σ)
    (hF : F.NormLe (polyLegWeight σ) N) (hG : G.NormLe (polyLegWeight σ) M) :
    affineCoef (F-G) = affineCoef F - affineCoef G :=
  affine_sub hσ (family_poly_norm hσ hF) (family_poly_norm hσ hG)

theorem affine_norm_sum {ι : Type*} {σ : ℝ} {F : ι → Gram Lattice Lattice}
    {B : ι → ℝ} (hσ : 0 ≤ σ) (S : Finset ι)
    (hF : ∀ i ∈ S, (F i).NormLe (polyLegWeight σ) (B i)) :
    affineCoef (∑ i ∈ S, F i) = ∑ i ∈ S, affineCoef (F i) := by
  induction S using Finset.induction_on with
  | empty => simp [affineCoef, coefFamily]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      affine_norm_add hσ (hF i (Finset.mem_insert_self _ _))
        (norm_sum (fun a => (polyLegWeight_pos σ a).le) S
          (fun j hj => hF j (Finset.mem_insert_of_mem hj))),
      ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]

private def flipPair (r : Fin 1 → Site 0 0 × Site 0 0) : Fin 1 → Site 0 0 × Site 0 0 :=
  fun _ => ((r 0).2,(r 0).1)

private theorem single_pair_fiber (r : Fin 1 → Site 0 0 × Site 0 0) :
    {r' | pairMonomial r' = pairMonomial r} = {r,flipPair r} := by
  ext s
  simp only [Set.mem_ofPred_eq, pairMonomial, Fin.sum_univ_one, Finsupp.single_eq_single_iff,
    one_ne_zero, and_true, and_false, or_false, Sym2.eq_iff, Leg.out.injEq,
    toLattice_injective.eq_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left
      funext i
      fin_cases i
      exact Prod.ext h.1 h.2
    · right
      funext i
      fin_cases i
      exact Prod.ext h.1 h.2
  · rintro (rfl | rfl) <;> simp [flipPair]

private theorem dotSeries_coeff (f g : Lattice → ℝ) (y z : Lattice) :
    MvPowerSeries.coeff (Finsupp.single s(Leg.out (X := Lattice) y, Leg.out z) 1)
      (dotSeries f g) = f y * g z + if y = z then 0 else f z * g y := by
  unfold dotSeries
  rw [coeff_gramSum]
  rw [tsum_eq_sum (s := {(y,z),(z,y)})]
  · by_cases h : y = z
    · subst z
      simp [letter, letterPoly]
    · rw [Finset.sum_pair (show (y,z) ≠ (z,y) from fun he => h (congrArg Prod.fst he))]
      simp [letter, letterPoly, Sym2.eq_swap, h]
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at h
    have hn : s(Leg.out (X := Lattice) y, Leg.out z) ≠ s(Leg.out a, Leg.out b) := by
      intro he
      rw [Sym2.eq_iff, Leg.out.injEq, Leg.out.injEq, Leg.out.injEq, Leg.out.injEq] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
    simp only [MvPowerSeries.coeff_smul, letter, letterPoly, MvPolynomial.coe_X,
      MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff, hn, false_and,
      one_ne_zero, or_false, ite_false, mul_zero]

theorem coef_dotSeries (f g : Lattice → ℝ) (r : Fin 1 → Site 0 0 × Site 0 0) :
    coefFamily 1 (dotSeries f g) r =
      (f (toLattice (r 0).1) * g (toLattice (r 0).2) +
        f (toLattice (r 0).2) * g (toLattice (r 0).1))/2 := by
  unfold coefFamily
  rw [single_pair_fiber]
  simp only [pairMonomial, Fin.sum_univ_one, dotSeries_coeff]
  by_cases h : (r 0).1 = (r 0).2
  · have hr : r = flipPair r := by
      funext i
      fin_cases i
      exact Prod.ext h h.symm
    rw [← hr]
    simp [h]
  · have hr : r ≠ flipPair r := fun he => h (congrArg Prod.fst (congrFun he 0))
    rw [Set.ncard_pair hr]
    simp [toLattice_injective.eq_iff, h]

private noncomputable def pairEquiv : (Lattice × Lattice) ≃ (Fin 1 → Site 0 0 × Site 0 0) where
  toFun p _ := (toPlane p.1,toPlane p.2)
  invFun r := (toLattice (r 0).1,toLattice (r 0).2)
  left_inv p := by
    have hh (x : Lattice) : toLattice (toPlane x) = x := by
      funext i
      fin_cases i <;> exact Int.cast_id
    exact Prod.ext (hh p.1) (hh p.2)
  right_inv r := by
    funext i
    fin_cases i
    exact Prod.ext (Prod.ext Int.cast_id Int.cast_id) (Prod.ext Int.cast_id Int.cast_id)

theorem moment_abs_summable {σ : ℝ} {f : Lattice → ℝ} (hσ : 0 ≤ σ)
    (hf : RowSummable (latticeWeight σ) f) (μ : Fin 2) :
    Summable fun y => |f y * (y μ : ℝ)| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hf
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h : |(y μ : ℝ)| ≤ euclNorm y := by
    unfold euclNorm
    fin_cases μ
    · exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact h.trans (by simpa using latticeWeight_pow_le hσ y 1 (by norm_num))

noncomputable def moment (f : Lattice → ℝ) (μ : Fin 2) : ℝ :=
  ∑' y, f y * (y μ : ℝ)

private theorem moment_prod {σ : ℝ} {f g : Lattice → ℝ} (hσ : 0 ≤ σ)
    (hf : RowSummable (latticeWeight σ) f) (hg : RowSummable (latticeWeight σ) g)
    (μ : Fin 2) :
    let F := fun p : Lattice × Lattice => (f p.1 * (p.1 μ : ℝ)) * (g p.2 * (p.2 μ : ℝ))
    Summable F ∧ ∑' p, F p = moment f μ * moment g μ := by
  dsimp only
  have h1 := moment_abs_summable hσ hf μ
  have h2 := moment_abs_summable hσ hg μ
  have hs : Summable (fun p : Lattice × Lattice => (f p.1 * (p.1 μ : ℝ)) *
        (g p.2 * (p.2 μ : ℝ))) := by
    apply Summable.of_abs
    simp only [abs_mul]
    simpa only [abs_mul] using h1.mul_of_nonneg h2 (fun _ => abs_nonneg _)
      (fun _ => abs_nonneg _)
  refine ⟨hs,?_⟩
  rw [hs.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right, moment]

theorem affine_dotSeries {σ : ℝ} {f g : Lattice → ℝ} (hσ : 0 ≤ σ)
    (hf : RowSummable (latticeWeight σ) f) (hg : RowSummable (latticeWeight σ) g) :
    affineCoef (dotSeries f g) = moment f 0 * moment g 0 + moment f 1 * moment g 1 := by
  unfold affineCoef
  rw [← pairEquiv.tsum_eq]
  have hh (y : Lattice) : toLattice (toPlane y) = y := by
    funext i
    fin_cases i <;> exact Int.cast_id
  simp only [coef_dotSeries, pairEquiv, Equiv.coe_fn_mk, hh]
  change ∑' p : Lattice × Lattice,
      (f p.1 * g p.2 + f p.2 * g p.1)/2 *
        ((p.1 0 : ℝ)*p.2 0 + (p.1 1 : ℝ)*p.2 1) = _
  let F (μ : Fin 2) (p : Lattice × Lattice) :=
    (f p.1 * (p.1 μ : ℝ)) * (g p.2 * (p.2 μ : ℝ))
  let G (μ : Fin 2) (p : Lattice × Lattice) :=
    (g p.1 * (p.1 μ : ℝ)) * (f p.2 * (p.2 μ : ℝ))
  have hF μ := moment_prod hσ hf hg μ
  have hG μ := moment_prod hσ hg hf μ
  have he (p : Lattice × Lattice) :
      (f p.1 * g p.2 + f p.2 * g p.1)/2 *
        ((p.1 0 : ℝ)*p.2 0 + (p.1 1 : ℝ)*p.2 1) =
      (1/2 : ℝ) * ((F 0 p + G 0 p) + (F 1 p + G 1 p)) := by
    dsimp [F,G]
    ring
  rw [tsum_congr he, tsum_mul_left, (hF 0).1.add (hG 0).1 |>.tsum_add
      ((hF 1).1.add (hG 1).1),
    (hF 0).1.tsum_add (hG 0).1, (hF 1).1.tsum_add (hG 1).1,
    (hF 0).2, (hG 0).2, (hF 1).2, (hG 1).2]
  ring

theorem row_abs_summable {σ : ℝ} {f : Lattice → ℝ} (hσ : 0 ≤ σ)
    (hf : RowSummable (latticeWeight σ) f) : Summable fun y => |f y| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hf
  exact le_mul_of_one_le_right (abs_nonneg _)
    (by simpa using latticeWeight_pow_le hσ y 0 (by norm_num))

theorem prediction_moments {g : StepGrid} {P : Lattice → Lattice → ℝ}
    (hMass : ∀ x, HasSum (P x) 1)
    (hAffine : ∀ x μ, HasSum (fun Y => P x Y * g.centre Y μ) (x μ))
    {σ : ℝ} (hσ : 0 ≤ σ) (o r : Lattice) (ho : g.index o = 0)
    (hrow : RowSummable (latticeWeight σ) (predArray g P o r)) :
    let f := predArray g P o r
    (g.re : ℝ)*moment f 0 - (g.im : ℝ)*moment f 1 = r 0 ∧
      (g.im : ℝ)*moment f 0 + (g.re : ℝ)*moment f 1 = r 1 := by
  let f := predArray g P o r
  have hf (y : Lattice) : f y = P (o+r) y - P o y := by simp [f,predArray,ho]
  have h0 : (∑' y, f y) = 0 := by
    have hh := (hMass (o+r)).sub (hMass o)
    simpa only [hf, sub_self] using hh.tsum_eq
  have hF μ : (∑' y, f y * g.centre y μ) = r μ := by
    have hh := (hAffine (o+r) μ).sub (hAffine o μ)
    simpa [hf, sub_mul, Pi.add_apply, Int.cast_add] using hh.tsum_eq
  have hS := (row_abs_summable hσ hrow).of_abs
  have hM μ := (moment_abs_summable hσ hrow μ).of_abs
  have hcentre₀ (Y : Lattice) : g.centre Y 0 = (g.twiceCentre 0 : ℝ)/2 +
      ((g.re : ℝ) * Y 0 - (g.im : ℝ) * Y 1) := by
    simp [StepGrid.centre, StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hcentre₁ (Y : Lattice) : g.centre Y 1 = (g.twiceCentre 1 : ℝ)/2 +
      ((g.im : ℝ) * Y 0 + (g.re : ℝ) * Y 1) := by
    simp [StepGrid.centre, StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  -- Separate the constant and the two coordinate sums.
  change _ = _ ∧ _ = _
  constructor
  · calc
      _ = ∑' y, f y * g.centre y 0 := by
        calc
          _ = (g.twiceCentre 0 : ℝ)/2 * (∑' y, f y) +
              ((g.re : ℝ)*moment f 0 - (g.im : ℝ)*moment f 1) := by rw [h0]; ring
          _ = _ := by
            unfold moment
            rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
              ← ((hM 0).mul_left _).tsum_sub ((hM 1).mul_left _),
              ← (hS.mul_left _).tsum_add (((hM 0).mul_left _).sub ((hM 1).mul_left _))]
            apply tsum_congr
            intro y
            rw [hcentre₀]
            ring
      _ = _ := hF 0
  · calc
      _ = ∑' y, f y * g.centre y 1 := by
        calc
          _ = (g.twiceCentre 1 : ℝ)/2 * (∑' y, f y) +
              ((g.im : ℝ)*moment f 0 + (g.re : ℝ)*moment f 1) := by rw [h0]; ring
          _ = _ := by
            unfold moment
            rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
              ← ((hM 0).mul_left _).tsum_add ((hM 1).mul_left _),
              ← (hS.mul_left _).tsum_add (((hM 0).mul_left _).add ((hM 1).mul_left _))]
            apply tsum_congr
            intro y
            rw [hcentre₁]
            ring
      _ = _ := hF 1

theorem affine_predDot {g : StepGrid} {P : Lattice → Lattice → ℝ} {σ K : ℝ}
    (hσ : 0 ≤ σ) (h : PredictionRows g P σ K) (hg : g.IsLawful)
    (hMass : ∀ x, HasSum (P x) 1)
    (hAffine : ∀ x μ, HasSum (fun Y => P x Y * g.centre Y μ) (x μ))
    (o r s : Lattice) (ho : g.index o = 0) :
    affineCoef (dotSeries (predArray g P o r) (predArray g P o s)) =
      ((r 0 : ℝ)*s 0 + (r 1 : ℝ)*s 1) / (g.side : ℝ)^2 := by
  rw [affine_dotSeries hσ (h.array_sum o r) (h.array_sum o s)]
  have hr := prediction_moments hMass hAffine hσ o r ho (h.array_sum o r)
  have hs := prediction_moments hMass hAffine hσ o s ho (h.array_sum o s)
  have hnorm : (g.re : ℝ)^2 + (g.im : ℝ)^2 = (g.side : ℝ)^2 := by
    exact_mod_cast hg.norm_sq
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  apply (eq_div_iff (pow_ne_zero _ hside.ne')).mpr
  rw [← hr.1, ← hr.2, ← hs.1, ← hs.2, ← hnorm]
  ring

private theorem sym_inner (γ : Bool × Bool × Bool) (r s : Lattice) :
    ((symMap γ r 0 : ℝ) * symMap γ s 0 + (symMap γ r 1 : ℝ) * symMap γ s 1) =
      (r 0 : ℝ)*s 0 + (r 1 : ℝ)*s 1 := by
  rcases γ with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [symMap_apply] <;> ring

private theorem signedUnit_inner (i : Fin 2 × Bool) :
    ((signedUnit i 0 : ℝ) * signedUnit i 0 + (signedUnit i 1 : ℝ) * signedUnit i 1) = 1 := by
  rcases i with ⟨μ,b⟩
  fin_cases μ <;> cases b <;> norm_num [signedUnit, unitStep, Pi.single_apply]

theorem affine_quadraticDot {g : StepGrid} {P : Lattice → Lattice → ℝ} {σ K : ℝ}
    (hσ : 0 ≤ σ) (h : PredictionRows g P σ K) (hg : g.IsLawful)
    {sym : Finset (Bool × Bool × Bool)} (hsym : sym = turnCodes ∨ sym = Finset.univ)
    (hMass : ∀ x, HasSum (P x) 1)
    (hAffine : ∀ x μ, HasSum (fun Y => P x Y * g.centre Y μ) (x μ))
    (o r s : Lattice) (ho : g.index o = 0) :
    affineCoef (quadraticDot g P sym o r s) = 0 := by
  let ω := polyLegWeight σ
  let D := predArray g P o
  let B := fun r s => rowNorm (latticeWeight σ) (D r) * rowNorm (latticeWeight σ) (D s)
  have hD (r s : Lattice) : (dotSeries (D r) (D s)).NormLe ω (B r s) :=
    norm_dot ω (polyLegWeight_pos σ) (h.array_sum o r) (h.array_sum o s)
  have h1 := norm_sum (fun a => (polyLegWeight_pos σ a).le) sym
    (fun γ _ => hD (symMap γ r) (symMap γ s))
  have h2 := norm_sum (fun a => (polyLegWeight_pos σ a).le)
    (Finset.univ : Finset (Fin 2 × Bool)) (fun i _ => hD (signedUnit i) (signedUnit i))
  unfold quadraticDot
  rw [affine_norm_sub hσ (norm_smul h1 _) (norm_smul h2 _), affine_smul,
    affine_smul, affine_norm_sum hσ sym (fun γ _ => hD (symMap γ r) (symMap γ s)),
    affine_norm_sum hσ Finset.univ (fun i _ => hD (signedUnit i) (signedUnit i))]
  simp only [D, affine_predDot hσ h hg hMass hAffine o _ _ ho, sym_inner, signedUnit_inner,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  have hcard := (sym_card_pos hsym).ne'
  push_cast
  field_simp
  ring

theorem affine_predictionSlot_one (I : FormalInput Lattice Lattice)
    (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hs : I.sym = turnCodes ∨ I.sym = Finset.univ) (hg : I.grid.IsLawful)
    {σ K t : ℝ} (hσ : 0 ≤ σ) (h : PredictionRows I.grid I.ops.pred σ K) (hK : 0 ≤ K)
    (hMass : ∀ x, HasSum (I.ops.pred x) 1)
    (hAffine : ∀ x μ, HasSum (fun Y => I.ops.pred x Y * I.grid.centre Y μ) (x μ))
    (j : ℕ) (a : (Fin 1 → Site 0 0 × Site 0 0) → ℝ) (ha : FamilyLe σ t a) :
    affineCoef (predictionSlot I 0 (j,1) a) = 0 := by
  let G := diagonalGain I.grid K 1
  have hsum : Summable fun r => |a r| * pairWeight σ r :=
    summable_of_sum_le (fun _ => mul_nonneg (abs_nonneg _) (weight_nonneg _ _)) ha
  have hslot : ∀ o ∈ I.grid.block,
      ∀ r, (a r • predictionPoly I o r).NormLe (polyLegWeight σ)
        (G * (|a r| * pairWeight σ r)) := by
    intro o ho r
    have ho' := (ObsGrid.mem_block_iff_index hg o).mp ho
    have hn := norm_smul (norm_predictionPoly I hf hs h hg.side_pos hK o ho' r) (a r)
    exact norm_mono hn (le_of_eq (by dsimp [G]; ring))
  have hinner : ∀ o ∈ I.grid.block,
      affineCoef (gramSum fun r => a r • predictionPoly I o r) = 0 := by
    intro o ho
    have hM : Summable fun r => (1 + 2*polyWeight σ (1,0)^2) *
        (G * (|a r| * pairWeight σ r)) := (hsum.mul_left _).mul_left _
    rw [affine_gramSum hσ (fun r => family_poly_norm hσ (hslot o ho r)) hM]
    have hh r : affineCoef (a r • predictionPoly I o r) = 0 := by
      have ho' := (ObsGrid.mem_block_iff_index hg o).mp ho
      rw [affine_smul, predictionPoly_one_eq I hf o ho',
        affine_quadraticDot hσ h hg hs hMass hAffine o _ _ ho', mul_zero]
    simp only [hh, tsum_zero]
  have hbound : ∀ o ∈ I.grid.block,
      (I.siteWeight 0 o • gramSum (fun r => a r • predictionPoly I o r)).NormLe
        (polyLegWeight σ) (G * t) := by
    intro o ho
    rw [siteWeight_block I hf hc hg, ite_eq_left ho, one_smul]
    apply norm_gramSum (polyLegWeight_pos σ) (hslot o ho) (hsum.mul_left G)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hsum.tsum_le_of_sum_le ha) (by
      dsimp [G, diagonalGain]; positivity)
  unfold predictionSlot
  rw [gramSum_finset _ I.grid.block (fun o ho => by
    rw [siteWeight_block I hf hc hg, ite_eq_right ho, zero_smul])]
  rw [affine_norm_sum hσ I.grid.block hbound]
  exact Finset.sum_eq_zero fun o ho => by rw [affine_smul, hinner o ho, mul_zero]

end SigmaModel.FormalContraction
