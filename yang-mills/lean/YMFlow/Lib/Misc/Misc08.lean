module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Volume
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc07

/-!
# YMFlow.Lib.Misc.Misc08

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Fluctuation.Op`
- `YMFlow.M1.Proofs.Hessian.Geom`
- `YMFlow.M1.Proofs.Ibp.Local`
- `YMFlow.M1.Proofs.Joint.Indep`
- `YMFlow.M1.Proofs.KForm.Scalar`
- `YMFlow.M1.Proofs.Km.MNorm`
- `YMFlow.M1.Proofs.Legendre.Entry`
- `YMFlow.M1.Proofs.Lift.Decay`
- `YMFlow.M1.Proofs.Lowest.LogPath`
- `YMFlow.M1.Proofs.Marginal.Replace`
- `YMFlow.M1.Proofs.Mean.Level`
- `YMFlow.M1.Proofs.Quadratic.Real`
- `YMFlow.M1.Proofs.Stability.ClassBasic`
- `YMFlow.M1.Proofs.Tail.Fill`
- `YMFlow.M1.Proofs.Uniform`
- `YMFlow.M2.Proofs.FlowSeries.MaxLim`
- `YMFlow.M2.Proofs.LaplaceRadius.Basic`
- `YMFlow.M1.Proofs.Byparts.Cont`
- `YMFlow.M1.Proofs.Byparts.MatBound`
- `YMFlow.M1.Proofs.Byparts.Tree`
- `YMFlow.M1.Proofs.Chessboard.Support`
- `YMFlow.M1.Proofs.CondLaw.Marg`
- `YMFlow.M1.Proofs.CondLaw.Path`
- `YMFlow.M1.Proofs.Covariance.Real`
- `YMFlow.M1.Proofs.Data.Slice`
- `YMFlow.M1.Proofs.F2_2.Smooth`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι κ : Type}

theorem pair_swap {X : ι → κ → ℝ} {S S' : ℝ} (hX : RowB X S) (hX' : RowB (ktr X) S')
    {x : κ → ℝ} {y : ι → ℝ} (hx : Summable fun j => x j ^ 2) (hy : Summable fun i => y i ^ 2) :
    Summable (fun i => y i * kact X x i) ∧ Summable (fun j => kact (ktr X) y j * x j) ∧
      ∑' i, y i * kact X x i = ∑' j, kact (ktr X) y j * x j := by
  set Qx := ∑' j, x j ^ 2
  set Qy := ∑' i, y i ^ 2
  have hxb : ∀ j, x j ^ 2 ≤ Qx := abs_le_of_sq_summable hx
  have hyb : ∀ i, y i ^ 2 ≤ Qy := abs_le_of_sq_summable hy
  have hpt : ∀ i j, |y i * X i j * x j| ≤ (|X i j| * y i ^ 2 + |X i j| * x j ^ 2) / 2 := by
    intro i j
    rw [abs_mul, abs_mul]
    have := mul_nonneg (abs_nonneg (X i j)) (sq_nonneg (|y i| - |x j|))
    have e : |X i j| * (|y i| - |x j|) ^ 2 =
        |X i j| * y i ^ 2 + |X i j| * x j ^ 2 - 2 * (|y i| * |X i j| * |x j|) := by
      rw [sub_sq, sq_abs, sq_abs]; ring
    linarith
  have hr1 : ∀ i, Summable fun j => |X i j| * x j ^ 2 := fun i =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (hxb j) (abs_nonneg _)) ((hX i).1.mul_right Qx)
  have hrow : ∀ i, Summable fun j => (|X i j| * y i ^ 2 + |X i j| * x j ^ 2) / 2 := fun i =>
    (((hX i).1.mul_right _).add (hr1 i)).div_const 2
  have h1 : ∀ i, Summable fun j => |y i * X i j * x j| := fun i =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hpt i) (hrow i)
  -- the column sums of `|X| x²`
  obtain ⟨-, hs2, hc2⟩ := tsum_comm_nonneg (f := fun i j => |X i j| * x j ^ 2)
    (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun j => (hX' j).1.mul_right _)
    (Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun j => by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hX' j).2 (sq_nonneg _))
      (hx.mul_left S'))
  have hs1 : Summable fun i => ∑' j, |X i j| * y i ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun i => by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hX i).2 (sq_nonneg _))
      (hy.mul_left S)
  have h2 : Summable fun i => ∑' j, |y i * X i j * x j| := by
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
      (fun i => Summable.tsum_le_tsum (hpt i) (h1 i) (hrow i)) ?_
    have : (fun i => ∑' j, (|X i j| * y i ^ 2 + |X i j| * x j ^ 2) / 2) =
        fun i => ((∑' j, |X i j| * y i ^ 2) + ∑' j, |X i j| * x j ^ 2) / 2 := by
      funext i
      rw [tsum_div_const, Summable.tsum_add ((hX i).1.mul_right _) (hr1 i)]
    rw [this]
    exact (hs1.add hs2).div_const 2
  obtain ⟨hcol, hsi, hsj, heq⟩ := tsum_comm_abs (f := fun i j => y i * X i j * x j) h1 h2
  have ei : ∀ i, ∑' j, y i * X i j * x j = y i * kact X x i := fun i => by
    rw [kact, ← tsum_mul_left]; exact tsum_congr fun j => by ring
  have ej : ∀ j, ∑' i, y i * X i j * x j = kact (ktr X) y j * x j := fun j => by
    rw [kact, ← tsum_mul_right]; exact tsum_congr fun i => by simp only [ktr]; ring
  refine ⟨hsi.congr ei, hsj.congr ej, ?_⟩
  rw [← tsum_congr ei, ← tsum_congr ej, heq]

theorem kact_smul (X : ι → κ → ℝ) (c : ℝ) (x : κ → ℝ) (i : ι) :
    kact X (c • x) i = c * kact X x i := by
  unfold kact
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by simp only [Pi.smul_apply, smul_eq_mul]; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {b : ℕ} {Lc Lf : ℕ+}

theorem coarse_cast (h : (Lf : ℕ) = b * Lc) (n : ℤ) :
    ((b * ((n : Torus Lc)).val : ℕ) : Torus Lf) = ((b * n : ℤ) : Torus Lf) := by
  have h1 : (((n : Torus Lc)).val : ℤ) = n % (Lc : ℤ) := ZMod.val_intCast n
  have h2 : ((b * ((n : Torus Lc)).val : ℕ) : ℤ) = b * n - (Lf : ℤ) * (n / Lc) := by
    push_cast
    rw [h1, h]
    push_cast
    have := Int.emod_add_mul_ediv n (Lc : ℤ)
    nlinarith [this]
  have h3 : ((b * ((n : Torus Lc)).val : ℕ) : Torus Lf) = (((b * ((n : Torus Lc)).val : ℕ) : ℤ) : Torus Lf) := by
    simp
  rw [h3, h2]
  push_cast
  have : ((Lf : ℕ) : Torus Lf) = 0 := ZMod.natCast_self _
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)]

/-- The chart variables on all links. -/
abbrev Eb (R : Type) [Fintype (Link R)] (N : ℕ) := ↥(Finset.univ : Finset (Link R)) → Lie N

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- The law of the variables `(ζ, ω)` of one level. -/
abbrev lawR (j : ℕ) : Measure (Field (Torus (F.side (j + 1))) (SU N) × Ω (F.side (j + 1))) :=
  (noiseField N (F.side (j + 1)) (F.βs j)).prod (omegaLaw (F.side (j + 1)))

/-- The σ-algebras of the coordinates of `(ζ, ω)`. -/
abbrev mR (j : ℕ) : Link (Torus (F.side (j + 1))) ⊕ Site (F.side (j + 1)) →
    MeasurableSpace (Field (Torus (F.side (j + 1))) (SU N) × Ω (F.side (j + 1))) :=
  Sum.elim (fun e => (inferInstance : MeasurableSpace (SU N)).comap fun p => p.1 e)
    (fun z => (inferInstance : MeasurableSpace unitInterval).comap fun p => p.2 z)

theorem comap_congr {α β : Type*} [mβ : MeasurableSpace β] {f g : α → β} (h : f = g) :
    MeasurableSpace.comap f mβ = MeasurableSpace.comap g mβ := by subst h; rfl

theorem iIndep_lawR (j : ℕ) : iIndep (mR F j) (lawR F j) := by
  have h1 : iIndep (fun e : Link (Torus (F.side (j + 1))) =>
      (inferInstance : MeasurableSpace (SU N)).comap fun p : Field (Torus (F.side (j + 1))) (SU N) =>
        p e) (noiseField N (F.side (j + 1)) (F.βs j)) :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_pi (μ := fun _ : Link (Torus (F.side (j + 1))) => noiseLaw N (F.βs j))
        (X := fun _ => id) (fun _ => aemeasurable_id))
  have h2 : iIndep (fun z : Site (F.side (j + 1)) =>
      (inferInstance : MeasurableSpace unitInterval).comap fun p : Ω (F.side (j + 1)) => p z)
      (omegaLaw (F.side (j + 1))) :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_pi (μ := fun _ : Site (F.side (j + 1)) => (volume : Measure unitInterval))
        (X := fun _ => id) (fun _ => aemeasurable_id))
  have := iIndep_glue h1 h2
  convert this using 1
  funext c
  rcases c with e | z
  · simp [mR, MeasurableSpace.comap_comp, Function.comp_def]
  · simp [mR, MeasurableSpace.comap_comp, Function.comp_def]

theorem iIndepFun_step (j : ℕ) {P : Measure (F.chainSpace j)} [IsProbabilityMeasure P]
    (h : iIndepFun (F.chainCoord j) P) :
    iIndepFun (F.chainCoord (j + 1)) (P.prod (lawR F j)) := by
  have h' := (iIndepFun_iff_iIndep (fun k => F.chainValMeas k) (F.chainCoord j) P).1 h
  have hg := iIndep_glue h' (iIndep_lawR F j)
  refine (iIndepFun_iff_iIndep (fun k => F.chainValMeas k) (F.chainCoord (j + 1)) _).2 ?_
  refine iIndep.of_precomp (glueIdx_surjective F j) ?_
  have e : (fun a => MeasurableSpace.comap (F.chainCoord (j + 1) (glueIdx F j a))
      (F.chainValMeas (glueIdx F j a))) =
      Sum.elim (fun i => MeasurableSpace.comap (Prod.fst : F.chainSpace j ×
        (Field (Torus (F.side (j + 1))) (SU N) × Ω (F.side (j + 1))) → F.chainSpace j)
        (MeasurableSpace.comap (F.chainCoord j i) (F.chainValMeas i)))
        (fun k => MeasurableSpace.comap Prod.snd (mR F j k)) := by
    funext a
    rcases a with k | c
    · rcases k with _ | ⟨i, c | c⟩
      · exact (comap_congr (chainCoord_succ_none F j)).trans
          MeasurableSpace.comap_comp.symm
      · exact (comap_congr (chainCoord_succ_cast_inl F j i c)).trans
          MeasurableSpace.comap_comp.symm
      · exact (comap_congr (chainCoord_succ_cast_inr F j i c)).trans
          MeasurableSpace.comap_comp.symm
    · rcases c with e | z
      · exact (comap_congr (chainCoord_succ_last_inl F j e)).trans
          (MeasurableSpace.comap_comp (f := fun p : Field (Torus (F.side (j + 1))) (SU N) ×
            Ω (F.side (j + 1)) => p.1 e) (g := Prod.snd)).symm
      · exact (comap_congr (chainCoord_succ_last_inr F j z)).trans
          (MeasurableSpace.comap_comp (f := fun p : Field (Torus (F.side (j + 1))) (SU N) ×
            Ω (F.side (j + 1)) => p.2 z) (g := Prod.snd)).symm
  exact (congrArg (fun m => iIndep m (P.prod (lawR F j))) e).mpr hg

theorem map_coord_lawR_inl (j : ℕ) (e : Link (Torus (F.side (j + 1)))) :
    (lawR F j).map (fun p => p.1 e) = noiseLaw N (F.βs j) := by
  have h1 : (lawR F j).map (fun p => p.1 e) =
      (noiseField N (F.side (j + 1)) (F.βs j)).map (fun V => V e) := by
    have := Measure.map_map (μ := lawR F j) (measurable_pi_apply e) measurable_fst
    rw [show ((fun V : Field (Torus (F.side (j + 1))) (SU N) => V e) ∘ Prod.fst) =
      fun p => p.1 e from rfl] at this
    rw [← this, Measure.map_fst_prod, measure_univ, one_smul]
  rw [h1]
  exact (measurePreserving_eval (fun _ : Link (Torus (F.side (j + 1))) => noiseLaw N (F.βs j))
    e).map_eq

theorem map_coord_lawR_inr (j : ℕ) (z : Site (F.side (j + 1))) :
    (lawR F j).map (fun p => p.2 z) = (volume : Measure unitInterval) := by
  have h1 : (lawR F j).map (fun p => p.2 z) = (omegaLaw (F.side (j + 1))).map (fun V => V z) := by
    have := Measure.map_map (μ := lawR F j) (measurable_pi_apply z) measurable_snd
    rw [show ((fun V : Ω (F.side (j + 1)) => V z) ∘ Prod.snd) =
      fun p => p.2 z from rfl] at this
    rw [← this, Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1]
  exact (measurePreserving_eval (fun _ : Site (F.side (j + 1)) => (volume : Measure unitInterval))
    z).map_eq

theorem map_prod_comp_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (P : Measure α) [IsProbabilityMeasure P] (Q : Measure β)
    [IsProbabilityMeasure Q] {f : α → γ} (hf : Measurable f) :
    (P.prod Q).map (f ∘ Prod.fst) = P.map f := by
  rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem map_prod_comp_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (P : Measure α) [IsProbabilityMeasure P] (Q : Measure β)
    [IsProbabilityMeasure Q] {g : β → γ} (hg : Measurable g) :
    (P.prod Q).map (g ∘ Prod.snd) = Q.map g := by
  rw [← Measure.map_map hg measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

theorem indep_step (j : ℕ) {P : Measure (F.chainSpace j)} [IsProbabilityMeasure P]
    {μ₀ : Measure (Field (Torus (F.side 0)) (SU N))}
    (h : _root_.YMFlow.Joint.Indep F j P μ₀) :
    _root_.YMFlow.Joint.Indep F (j + 1) (P.prod (lawR F j)) μ₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨iIndepFun_step F j h1, ?_, ?_, ?_⟩
  · exact (congrArg (fun f => Measure.map f (P.prod (lawR F j))) (chainCoord_succ_none F j)).trans
      ((map_prod_comp_fst P (lawR F j) (measurable_chainCoord F j none)).trans h2)
  · intro i e
    induction i using Fin.lastCases with
    | last =>
      exact (congrArg (fun f => Measure.map f (P.prod (lawR F j)))
        (chainCoord_succ_last_inl F j e)).trans
        ((map_prod_comp_snd P (lawR F j) (g := fun p => p.1 e)
          (by fun_prop)).trans (map_coord_lawR_inl F j e))
    | cast i' =>
      exact (congrArg (fun f => Measure.map f (P.prod (lawR F j)))
        (chainCoord_succ_cast_inl F j i' e)).trans
        ((map_prod_comp_fst P (lawR F j) (measurable_chainCoord F j _)).trans (h3 i' e))
  · intro i z
    induction i using Fin.lastCases with
    | last =>
      exact (congrArg (fun f => Measure.map f (P.prod (lawR F j)))
        (chainCoord_succ_last_inr F j z)).trans
        ((map_prod_comp_snd P (lawR F j) (g := fun p => p.2 z)
          (by fun_prop)).trans (map_coord_lawR_inr F j z))
    | cast i' =>
      exact (congrArg (fun f => Measure.map f (P.prod (lawR F j)))
        (chainCoord_succ_cast_inr F j i' z)).trans
        ((map_prod_comp_fst P (lawR F j) (measurable_chainCoord F j _)).trans (h4 i' z))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {N : ℕ}

theorem update_zero_vec (Y z : Lie N) : Function.update (![0, Y] : Fin 2 → Lie N) 0 z = ![z, Y] := by
  funext i; fin_cases i <;> simp

theorem update_one_vec (X z : Lie N) : Function.update (![X, 0] : Fin 2 → Lie N) 1 z = ![X, z] := by
  funext i; fin_cases i <;> simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem mnorm_smul (c : ℂ) (M : Matrix Dir Dir ℂ) : mnorm (c • M) = ‖c‖ * mnorm M := by
  unfold mnorm
  have : (fun i j => (c • M) i j : Dir → Dir → ℂ) = c • (fun i j => M i j : Dir → Dir → ℂ) := rfl
  rw [this, norm_smul]

theorem diag_le_diag {A B : Matrix Dir Dir ℂ} (hA : A.IsDiag) (hB : B.IsDiag)
    (h : ∀ i, A i i ≤ B i i) : A ≤ B := by
  rw [Matrix.le_iff]
  have : B - A = diagonal (fun i => B i i - A i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hA hij, hB hij]
  rw [this, Matrix.posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.2 (h i)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
open YMFlow

theorem form_expand (M : Matrix Dir Dir ℂ) (x y : Dir → ℂ) (s : ℂ) :
    star (x - s • y) ⬝ᵥ (M *ᵥ (x - s • y)) =
      star x ⬝ᵥ (M *ᵥ x) - s * (star x ⬝ᵥ (M *ᵥ y)) - star s * (star y ⬝ᵥ (M *ᵥ x)) +
        star s * s * (star y ⬝ᵥ (M *ᵥ y)) := by
  simp only [star_sub, star_smul, sub_dotProduct, smul_dotProduct, Matrix.mulVec_sub,
    Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

theorem herm_swap {M : Matrix Dir Dir ℂ} (hM : M.IsHermitian) (x y : Dir → ℂ) :
    star y ⬝ᵥ (M *ᵥ x) = star (star x ⬝ᵥ (M *ᵥ y)) := by
  have h1 : star (star x ⬝ᵥ (M *ᵥ y)) = star (M *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_comm, ← star_dotProduct_star]
    simp [dotProduct_comm]
  rw [h1, star_mulVec, hM.eq, ← dotProduct_mulVec]

theorem form_real {M : Matrix Dir Dir ℂ} (hM : M.IsHermitian) (x : Dir → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = (((star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simpa using hM.im_star_dotProduct_mulVec_self x)

/-- Cauchy–Schwarz for positive semidefinite forms. -/
theorem psd_cs {M : Matrix Dir Dir ℂ} (hM : M.PosSemidef) (x y : Dir → ℂ) :
    ‖star x ⬝ᵥ (M *ᵥ y)‖ ^ 2 ≤ (star x ⬝ᵥ (M *ᵥ x)).re * (star y ⬝ᵥ (M *ᵥ y)).re := by
  set z := star x ⬝ᵥ (M *ᵥ y) with hz
  set a := (star x ⬝ᵥ (M *ᵥ x)).re with ha
  set b := (star y ⬝ᵥ (M *ᵥ y)).re with hb
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg x)).1
  have hb0 : 0 ≤ b := (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg y)).1
  have hxx := form_real hM.1 x
  have hyy := form_real hM.1 y
  have hyx := herm_swap hM.1 x y
  set n : ℝ := ‖z‖ ^ 2 with hn
  have hq : ∀ t : ℝ, 0 ≤ (n * b) * (t * t) + (-2 * n) * t + a := by
    intro t
    have h0 := (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg (x - ((t : ℂ) * star z) • y))).1
    rw [form_expand, hxx, hyy, hyx] at h0
    have hzz : z * star z = (n : ℂ) := by
      rw [hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp [mul_comm]
    have : (a : ℂ) - ((t : ℂ) * star z) * z - star ((t : ℂ) * star z) * star z +
        star ((t : ℂ) * star z) * ((t : ℂ) * star z) * (b : ℂ) =
        (((n * b) * (t * t) + (-2 * n) * t + a : ℝ) : ℂ) := by
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      push_cast
      have h2 : z * (starRingEnd ℂ) z = (n : ℂ) := hzz
      have h3 : (starRingEnd ℂ) z * z = (n : ℂ) := by rw [mul_comm]; exact h2
      linear_combination (-(t : ℂ)) * h3 - (t : ℂ) * h2 + (t : ℂ) ^ 2 * (b : ℂ) * h2
    rw [this] at h0
    simpa using h0
  have hd := discrim_le_zero hq
  unfold discrim at hd
  by_cases hn0 : n = 0
  · rw [hn0]; exact mul_nonneg ha0 hb0
  · have hnpos : 0 < n := lt_of_le_of_ne (by positivity) (Ne.symm hn0)
    nlinarith

theorem projOf_psd (h : Dir → ℂ) : (projOf h).PosSemidef := by
  have h1 := Matrix.posSemidef_vecMulVec_self_star h
  have hr : 0 ≤ (star h ⬝ᵥ h).re := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg h)).1
  have h2 : (0 : ℂ) ≤ (star h ⬝ᵥ h)⁻¹ := by
    rw [dot_self_real h, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 hr)
  exact h1.smul h2

theorem single_form (M : Matrix Dir Dir ℂ) (i j : Dir) :
    star (Pi.single i (1 : ℂ) : Dir → ℂ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℂ)) = M i j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem coarseZ_one (x : Pt ℤ) : coarseZ (1 : ℕ) x = x := by
  funext i
  simp [coarseZ]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The inclusion `𝔰𝔲(N) → Mat` as a continuous linear map. -/
noncomputable def matL (N : ℕ) : Lie N →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Lie.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem exists_proj_Lowest (N : ℕ) : ∃ π : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Lie N,
    ∀ Y : Lie N, π Y.mat = Y := by
  have hinj : Function.Injective (matL N).toLinearMap := by
    intro X Y h
    exact Subtype.ext h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (matL N).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨LinearMap.toContinuousLinearMap g, fun Y => ?_⟩
  exact congrArg (fun L => L Y) hg

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Filter Topology
open YMFlow YMFlow.Marginal YMFlow.InfVol
variable {N : ℕ}

theorem hol_congr {R : Type} [CommRing R] (U V : Field R (SU N)) (p : Plaq R)
    (h : ∀ k, U (p.links k) = V (p.links k)) : YMFlow.hol U p = YMFlow.hol V p := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  unfold YMFlow.hol
  rw [h0, h1, h2, h3]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable (F : Flow K) {m : ℕ} (hm : F.Def m)

theorem isEnergy_law (h1 : 1 ≤ m) : IsEnergy (F.law m hm) (F.energyAt m hm) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  exact F.energy j hm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem abs_le_kEuc (k : Dir → ℝ) (a : Dir) : |k a| ≤ kEuc k := by
  unfold kEuc
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun a => k a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem kEuc_nonneg (k : Dir → ℝ) : 0 ≤ kEuc k := Real.sqrt_nonneg _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ENNReal

theorem enorm_eq (x : ℝ) : (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal |x| := by
  rw [← Real.norm_eq_abs, ofReal_norm]
  rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem meas_pi_of {α δ : Type*} {X : δ → Type*} [∀ a, MeasurableSpace (X a)]
    (M : MeasurableSpace α) (g : α → ∀ a, X a) (h : ∀ a, Measurable[M] fun x => g x a) :
    Measurable[M] g := by
  letI := M
  exact measurable_pi_lambda g h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem transpose_act_apply (J : Kern) (g : Field ℤ ℝ) (f : Link ℤ) :
    J.transpose.act g f = ∑' e, J e f * g e := by
  simp only [Kern.act, Kern.transpose, smul_eq_mul]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology Complex
variable (K : Kern) (i i' : Dir)

theorem kEuc_smul (t : ℝ) (k : Dir → ℝ) : kEuc (t • k) = |t| * kEuc k := by
  unfold kEuc
  have : ∑ a, (t • k) a ^ 2 = t ^ 2 * ∑ a, k a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

theorem fin2_const {E : Type*} (D : E) : (fun _ : Fin 2 => D) = ![D, D] := by
  funext i; fin_cases i <;> rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abs_eval_two_le (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (D : E) :
    |T ![D, D]| ≤ ‖T‖ * ‖D‖ ^ 2 := by
  have h := T.le_opNorm ![D, D]
  rw [Fin.prod_univ_two] at h
  simpa [Real.norm_eq_abs, sq] using h

/-- The second derivative is Lipschitz where the third is bounded. -/
theorem d2_lip {F : E → ℝ} {r M : ℝ} (hF : ∀ a ∈ Metric.ball (0 : E) r, ContDiffAt ℝ 3 F a)
    (hM : ∀ a ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ 3 F a‖ ≤ M) {a : E}
    (ha : a ∈ Metric.ball (0 : E) r) (D : E) :
    |iteratedFDeriv ℝ 2 F a ![D, D] - iteratedFDeriv ℝ 2 F 0 ![D, D]| ≤ M * ‖a‖ * ‖D‖ ^ 2 := by
  have hr : 0 < r := by
    have := Metric.mem_ball.1 ha
    exact lt_of_le_of_lt dist_nonneg this
  have h0 : (0 : E) ∈ Metric.ball (0 : E) r := Metric.mem_ball_self hr
  have hdiff : ∀ x ∈ Metric.ball (0 : E) r, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) x :=
    fun x hx => ((hF x hx).iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt
      one_ne_zero
  have hb : ∀ x ∈ Metric.ball (0 : E) r, ‖fderiv ℝ (iteratedFDeriv ℝ 2 F) x‖ ≤ M := fun x hx => by
    rw [norm_fderiv_iteratedFDeriv]; exact hM x hx
  have key := (convex_ball (0 : E) r).norm_image_sub_le_of_norm_fderiv_le hdiff hb h0 ha
  rw [sub_zero] at key
  have h2 := abs_eval_two_le (iteratedFDeriv ℝ 2 F a - iteratedFDeriv ℝ 2 F 0) D
  rw [show (iteratedFDeriv ℝ 2 F a - iteratedFDeriv ℝ 2 F 0) ![D, D] =
    iteratedFDeriv ℝ 2 F a ![D, D] - iteratedFDeriv ℝ 2 F 0 ![D, D] from rfl] at h2
  refine h2.trans ?_
  exact mul_le_mul_of_nonneg_right key (by positivity)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R] [Fintype R] [CoordAbs R]

omit [CommRing R] [CoordAbs R] in
theorem measurable_coordGrad {g : Field R (Lie N) → ℝ} (hg : Continuous g) (e : Link R) :
    Measurable fun A => coordGrad g A e := by
  have hf : Continuous (Function.uncurry fun (A : Field R (Lie N)) (X : Lie N) =>
      g (A + atLink e X)) := by
    refine hg.comp (continuous_fst.add ?_)
    simp only [atLink]
    exact (continuous_single e).comp continuous_snd
  have h := (measurable_fderiv_with_param ℝ hf).comp
    (measurable_id.prodMk measurable_const : Measurable fun A : Field R (Lie N) => (A, (0 : Lie N)))
  exact (InnerProductSpace.toDual ℝ (Lie N)).symm.continuous.measurable.comp h

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
variable {N : ℕ}

theorem mulVec_sq_le {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : IsUnit M.det)
    {c : ℝ} (hc : 0 < c) (h : ∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M⁻¹ *ᵥ y)) (x : n → ℝ) :
    c ^ 2 * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) ≤ x ⬝ᵥ x := by
  set y := M *ᵥ x with hy
  have hx : M⁻¹ *ᵥ y = x := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have h1 := h y
  rw [hx] at h1
  have hcs : (y ⬝ᵥ x) ^ 2 ≤ (y ⬝ᵥ y) * (x ⬝ᵥ x) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y x
    simpa [dotProduct, sq] using this
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases hyy.lt_or_eq with hpos | hzero
  · have h2 : (c * (y ⬝ᵥ y)) ^ 2 ≤ (y ⬝ᵥ y) * (x ⬝ᵥ x) :=
      (pow_le_pow_left₀ (mul_nonneg hc.le hyy) h1 2).trans hcs
    have h3 : (y ⬝ᵥ y) * (c ^ 2 * (y ⬝ᵥ y)) ≤ (y ⬝ᵥ y) * (x ⬝ᵥ x) := by nlinarith
    exact le_of_mul_le_mul_left h3 hpos
  · rw [← hzero]; simpa using hxx

theorem abs_le_sqrt_dot {n : Type*} [Fintype n] (y : n → ℝ) (i : n) : |y i| ≤ √(y ⬝ᵥ y) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j))
    (Finset.mem_univ i)
  simpa [dotProduct, sq] using this

theorem sqrt_dot_sub_le {n : Type*} [Fintype n] (a b : n → ℝ) :
    √((a - b) ⬝ᵥ (a - b)) ≤ √(a ⬝ᵥ a) + √(b ⬝ᵥ b) := by
  have e : ∀ v : n → ℝ, √(v ⬝ᵥ v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := fun v => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  rw [e, e, e, WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem sqrt_dot_le_of_abs {n : Type*} [Fintype n] {a b : n → ℝ} (h : ∀ i, |a i| ≤ b i) :
    √(a ⬝ᵥ a) ≤ √(∑ i, b i ^ 2) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- Schur: `Σ_i (Σ_f |J(i,f)| b_f)² ≤ R · Col · Σ_f b_f²` for row sums `≤ R`, column sums `≤ Col`. -/
theorem schur_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (J : ι → κ → ℝ) (b : κ → ℝ) {R Col : ℝ}
    (hR' : 0 ≤ R) (hR : ∀ i, ∑ f, |J i f| ≤ R) (hC : ∀ f, ∑ i, |J i f| ≤ Col) :
    ∑ i, (∑ f, |J i f| * b f) ^ 2 ≤ R * Col * ∑ f, b f ^ 2 := by
  have h1 : ∀ i, (∑ f, |J i f| * b f) ^ 2 ≤ R * ∑ f, |J i f| * b f ^ 2 := by
    intro i
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun f => |J i f| * b f)
      (f := fun f => |J i f|) (g := fun f => |J i f| * b f ^ 2) (fun f _ => abs_nonneg _)
      (fun f _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun f _ => by
        exact le_of_eq (by rw [mul_pow, sq_abs, ← mul_assoc, ← sq, sq_abs]))
    exact this.trans (mul_le_mul_of_nonneg_right (hR i)
      (Finset.sum_nonneg fun f _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc ∑ i, (∑ f, |J i f| * b f) ^ 2 ≤ ∑ i, R * ∑ f, |J i f| * b f ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = R * ∑ f, (∑ i, |J i f|) * b f ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ R * ∑ f, Col * b f ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_right (hC f) (sq_nonneg _)) hR'
    _ = R * Col * ∑ f, b f ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_Xi' (V : F.Coarse m) : Measurable fun U : F.Fine m => F.Xi m hm1 U V := by
  have hQ : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) => K.Q (F.side_succ hm1) p.1 p.2 :=
    K.Q_meas (F.side_succ hm1)
  have hφ : Measurable fun p : F.Fine m × Ω (F.side (m + 1)) =>
      Real.exp (-(F.βs m * ∑ e, rho (V e * (K.Q (F.side_succ hm1) p.1 p.2 e)⁻¹))) := by
    refine Real.measurable_exp.comp (Measurable.neg (Measurable.const_mul
      (Finset.measurable_sum _ fun e _ => (continuous_rho N).measurable.comp ?_) _))
    exact (measurable_const).mul (((measurable_pi_apply e).comp hQ).inv)
  exact (hφ.stronglyMeasurable.integral_prod_right').measurable

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ} {L : ℕ+}

theorem measurable_pull (Θ : Sym (Torus L)) :
    Measurable (fun U : Field (Torus L) (SU N) => Θ.pull U) := by
  refine measurable_pi_iff.2 fun e => ?_
  unfold Sym.pull
  by_cases h : (Θ.applyLink e).2 = true
  · simp only [h, if_true]
    exact measurable_pi_apply _
  · simp only [h]
    exact (measurable_pi_apply _).inv

theorem dependsOn_prod {ι G β : Type} [CommMonoid β] {R : Type} [CommRing R] {X : Set (Link R)}
    (s : Finset ι) (f : ι → (Link R → G) → β) (hf : ∀ x ∈ s, DependsOn (f x) X) :
    DependsOn (fun U => ∏ x ∈ s, f x U) X := fun U U' h =>
  Finset.prod_congr rfl fun x hx => hf x hx U U' h

theorem dependsOn_mono {α β : Type} {R : Type} [CommRing R] {X Y : Set (Link R)} (hXY : X ⊆ Y)
    {f : (Link R → α) → β} (hf : DependsOn f X) : DependsOn f Y :=
  fun U U' h => hf U U' fun e he => h e (hXY he)

theorem linksWithin_mono {P Q : Pt (Torus L) → Prop} (h : ∀ z, P z → Q z) :
    linksWithin P ⊆ linksWithin Q := fun _ he => ⟨h _ he.1, h _ he.2⟩

/-- The block `x` of the axis `i`: `z_i ∈ {xℓ, …, (x+1)ℓ}` (note:1119). -/
def blk (L : ℕ+) (ℓ : ℕ) (i : Dir) (x : ℤ) (z : Pt (Torus L)) : Prop :=
  (z i - ((x * ℓ : ℤ) : Torus L)).val ≤ ℓ

theorem lt_side {ℓ m : ℕ} (hL : (L : ℕ) = 2 * m * ℓ) (hℓ : 0 < ℓ) (hm : 0 < m) : ℓ < L := by
  rw [hL]; nlinarith

theorem blk_inHalf {ℓ m : ℕ} (hL : (L : ℕ) = 2 * m * ℓ) (hℓ : 0 < ℓ) (hm : 0 < m) (i : Dir)
    (p : ℤ) (d : ℕ) (hd : d < m) (z : Pt (Torus L)) (hz : blk L ℓ i (p + d) z) :
    InHalf L i (p * ℓ) z := by
  unfold InHalf
  unfold blk at hz
  set r := (z i - (((p + d : ℤ) * ℓ : ℤ) : Torus L)).val with hr
  have hr' : ((r : ℕ) : Torus L) = z i - (((p + d : ℤ) * ℓ : ℤ) : Torus L) :=
    ZMod.natCast_zmod_val _
  have e : z i - ((p * ℓ : ℤ) : Torus L) = ((d * ℓ + r : ℕ) : Torus L) := by
    push_cast
    rw [hr']
    push_cast
    ring
  have h1 : (d + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hd
  have h2 : 0 < m * ℓ := Nat.mul_pos hm hℓ
  have h3 : (L : ℕ) / 2 = m * ℓ := by
    rw [hL, mul_assoc]; exact Nat.mul_div_cancel_left _ (by norm_num)
  have h4 : (L : ℕ) = 2 * (m * ℓ) := by rw [hL]; ring
  have h5 : d * ℓ + r < L := by nlinarith
  rw [e, ZMod.val_natCast_of_lt h5, h3]
  nlinarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The exponent of `condDensity`. -/
def expo (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m)
    (p : F.Fine m × Ω (F.side (m + 1))) : ℝ :=
  -(F.energyAt m hm1.prev p.1) -
    F.βs m * ∑ e, rho (V e * (K.Q (F.side_succ hm1) p.1 p.2 e)⁻¹)

theorem cd_expo (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m)
    (p : F.Fine m × Ω (F.side (m + 1))) :
    F.condDensity m hm1 V p = ENNReal.ofReal (Real.exp (expo F m hm1 V p)) := rfl

theorem exists_expo_bound (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    ∃ B : ℝ, ∀ V p, |expo F m hm1 V p| ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isEnergy_energyAt F m hm1.prev).1.continuousOn
  refine ⟨C + |F.βs m| * (2 * Fintype.card (Link (Torus (F.side (m + 1))))), fun V p => ?_⟩
  have h1 := hC p.1 (Set.mem_univ _)
  rw [Real.norm_eq_abs] at h1
  have h2 : 0 ≤ ∑ e, rho (V e * (K.Q (F.side_succ hm1) p.1 p.2 e)⁻¹) :=
    Finset.sum_nonneg fun e _ => (rho_mem_Icc _).1
  have h3 : ∑ e, rho (V e * (K.Q (F.side_succ hm1) p.1 p.2 e)⁻¹) ≤
      2 * Fintype.card (Link (Torus (F.side (m + 1)))) := by
    calc _ ≤ ∑ _e : Link (Torus (F.side (m + 1))), (2 : ℝ) :=
          Finset.sum_le_sum fun e _ => (rho_mem_Icc _).2
      _ = _ := by simp [mul_comm]
  unfold expo
  calc |-(F.energyAt m hm1.prev p.1) - F.βs m * ∑ e, rho (V e * (K.Q (F.side_succ hm1) p.1 p.2 e)⁻¹)|
      ≤ |-(F.energyAt m hm1.prev p.1)| +
        |F.βs m * ∑ e, rho (V e * (K.Q (F.side_succ hm1) p.1 p.2 e)⁻¹)| := abs_sub _ _
    _ ≤ C + |F.βs m| * (2 * Fintype.card (Link (Torus (F.side (m + 1))))) := by
        rw [abs_neg, abs_mul, abs_of_nonneg h2]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

theorem cd_bounds (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    ∃ B : ℝ, ∀ V p, ENNReal.ofReal (Real.exp (-B)) ≤ F.condDensity m hm1 V p ∧
      F.condDensity m hm1 V p ≤ ENNReal.ofReal (Real.exp B) := by
  obtain ⟨B, hB⟩ := exists_expo_bound F m hm1
  refine ⟨B, fun V p => ?_⟩
  have := _root_.abs_le.1 (hB V p)
  rw [cd_expo]
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 this.1),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 this.2)⟩

theorem lintegral_cd_ne (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    ∫⁻ p, F.condDensity m hm1 V p ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))) ≠ 0 ∧
    ∫⁻ p, F.condDensity m hm1 V p ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))) ≠ ⊤ := by
  obtain ⟨B, hB⟩ := cd_bounds F m hm1
  constructor
  · refine (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos (-B))) ?_).ne'
    calc ENNReal.ofReal (Real.exp (-B)) = ∫⁻ _p, ENNReal.ofReal (Real.exp (-B))
          ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))) := by simp
      _ ≤ _ := lintegral_mono fun p => (hB V p).1
  · refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp B)) ENNReal.ofReal_ne_top ?_
    calc _ ≤ ∫⁻ _p, ENNReal.ofReal (Real.exp B)
          ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))) := lintegral_mono fun p => (hB V p).2
      _ = _ := by simp

theorem isProbabilityMeasure_condLaw (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    IsProbabilityMeasure (F.condLaw m hm1 V) := by
  refine ⟨?_⟩
  unfold Flow.condLaw
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact (lintegral_cd_ne F m hm1 V).1)
    (by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact (lintegral_cd_ne F m hm1 V).2)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem pathProd_zero {R : Type} [CommRing R] {G : Type} [Group G] (U : Link R → G) (o : Pt R) :
    pathProd U o (0 : Pt ℤ) = 1 := by
  simp [pathProd, segProd_zero]

theorem pred_mod (v b : ℕ) (hb : 0 < b) (h : v % b ≠ 0) : (v - 1) % b + 1 = v % b := by
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < b ∧ v = s + b * q :=
    ⟨v / b, v % b, Nat.mod_lt _ hb, (Nat.mod_add_div v b).symm⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs] at h ⊢
  have h1 : s + b * q - 1 = (s - 1) + b * q := by omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pred_point (h : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (i : Dir)
    (hne : (x i).val % b ≠ 0) :
    ((x - (YMFlow.unit i : Pt (Torus Lf))) + (YMFlow.unit i : Pt (Torus Lf)) = x) ∧
    ((x - (YMFlow.unit i : Pt (Torus Lf))) i).val % b + 1 = (x i).val % b ∧
    ∀ α, α ≠ i → (x - (YMFlow.unit i : Pt (Torus Lf))) α = x α := by
  have hb := b_pos h
  refine ⟨sub_add_cancel _ _, ?_, fun α hα => by simp [YMFlow.unit, Pi.single_eq_of_ne hα]⟩
  have hv1 : 1 ≤ (x i).val := by
    rcases Nat.eq_zero_or_pos (x i).val with h0 | h0
    · simp [h0] at hne
    · exact h0
  have e : (x - (YMFlow.unit i : Pt (Torus Lf))) i = (((x i).val - 1 : ℕ) : Torus Lf) := by
    simp only [Pi.sub_apply, YMFlow.unit, Pi.single_eq_same]
    rw [Nat.cast_sub hv1, ZMod.natCast_zmod_val, Nat.cast_one]
  have hlt : (x i).val - 1 < (Lf : ℕ) := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
  rw [e, ZMod.val_natCast_of_lt hlt]
  exact pred_mod _ b hb hne

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix
variable {N : ℕ}

theorem measurable_coordVecC {Ω : Type} [MeasurableSpace Ω] {Y : Ω → Field ℤ (Lie N)}
    (hY : Measurable Y) {l : ℕ} (es : Fin l → Link ℤ) :
    Measurable fun ω => coordVec (Y ω) es := by
  refine (MeasurableEquiv.toLp 2 (Fin l × LieIdx N → ℝ)).measurable.comp ?_
  refine measurable_pi_lambda _ fun p => ?_
  exact (continuous_const.inner continuous_id).measurable.comp ((measurable_pi_apply (es p.1)).comp hY)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

/-- The slice `t ↦ f((exp(s(A + Σ t_i X_i δ_{e_i}))) ∘ τ)`. -/
def sliceFn {R S : Type} [CommRing R] [DecidableEq R] (f : Field S (SU N) → ℝ) (τ : Link S → Link R) (s : ℝ) (A : Field R (Lie N)) {k : ℕ}
    (es : Fin k → Link R) (Xs : Fin k → Lie N) (t : Fin k → ℝ) : ℝ :=
  f (fun y => expField (s • (A + ∑ i, t i • atLink (es i) (Xs i))) (τ y))

/-- The linear map `t ↦ (Σ_i t_i X_i δ_{e_i}) (τ y)`. -/
def ellMap {R S : Type} [CommRing R] [DecidableEq R] (τ : Link S → Link R) {k : ℕ} (es : Fin k → Link R) (Xs : Fin k → Lie N) (y : Link S) :
    (Fin k → ℝ) →L[ℝ] Lie N :=
  ∑ i, if es i = τ y then (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Xs i) else 0

theorem ellMap_apply {R S : Type} [CommRing R] [DecidableEq R] (τ : Link S → Link R) {k : ℕ} (es : Fin k → Link R) (Xs : Fin k → Lie N)
    (y : Link S) (t : Fin k → ℝ) :
    ellMap τ es Xs y t = (∑ i, t i • atLink (es i) (Xs i)) (τ y) := by
  simp only [ellMap, sum_apply, Finset.sum_apply, Pi.smul_apply, atLink,
    Pi.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : es i = τ y
  · simp [h]
  · simp [h, Ne.symm h]

theorem norm_ellMap_le {R S : Type} [CommRing R] [DecidableEq R] (τ : Link S → Link R) {k : ℕ} (es : Fin k → Link R) (Xs : Fin k → Lie N)
    {r : ℝ} (hXs : ∀ i, ‖Xs i‖ ≤ r) (y : Link S) : ‖ellMap τ es Xs y‖ ≤ k * r := by
  let u : Fin k → ((Fin k → ℝ) →L[ℝ] Lie N) := fun i =>
    if es i = τ y then (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Xs i) else 0
  have hu : ∀ i, ‖u i‖ ≤ r := by
    intro i
    by_cases h : es i = τ y
    · simp only [u, if_pos h]
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have h1 : ‖(ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
          simpa using norm_le_pi_norm t i
      calc _ ≤ 1 * ‖Xs i‖ := by gcongr
        _ ≤ r := by simpa using hXs i
    · have h0 : u i = 0 := by simp [u, h]
      rw [h0]
      exact ContinuousLinearMap.opNorm_zero.le.trans ((norm_nonneg (Xs i)).trans (hXs i))
  have e : ellMap τ es Xs y = ∑ i, u i := rfl
  rw [e]
  refine (norm_sum_le Finset.univ u).trans ?_
  calc _ ≤ ∑ _i : Fin k, r := Finset.sum_le_sum fun i _ => hu i
    _ = k * r := by simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Metric Function

/-- The vector `h` with the coordinates outside `S` replaced by `0`. -/
def cut {d : ℕ} (S : Finset (Fin d)) (h : Fin d → ℂ) : Fin d → ℂ :=
  fun k => if k ∈ S then h k else 0

theorem norm_cut_le {d : ℕ} (S : Finset (Fin d)) (h : Fin d → ℂ) (k : Fin d) :
    ‖cut S h k‖ ≤ ‖h‖ := by
  unfold cut
  split_ifs
  · exact norm_le_pi_norm h k
  · simp

theorem cut_insert {d : ℕ} {S : Finset (Fin d)} {a : Fin d} (ha : a ∉ S) (h : Fin d → ℂ) :
    cut (insert a S) h = cut S h + Pi.single a (h a) := by
  ext k
  by_cases hk : k = a
  · subst hk; simp [cut, ha]
  · simp [cut, hk]

end YMFlow.Lib.Misc
