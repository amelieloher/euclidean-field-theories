module

public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Graphs.XR1
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: basic facts

The projection `pr = skewPart` (linear, `pr(1) = 0`, `pr(X⋆) = -pr(X)`, bounded), the product of unitary
matrices near the identity (telescoping), the continuity of `U ↦ U^♮`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

theorem skewPart_one : skewPart (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  apply Subtype.ext
  show (2⁻¹ : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) - star 1) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * ((1 : Matrix (Fin N) (Fin N) ℂ) - star 1).trace)) • 1 = 0
  simp

theorem skewPart_star (X : Matrix (Fin N) (Fin N) ℂ) : skewPart (star X) = -skewPart X := by
  apply Subtype.ext
  show (2⁻¹ : ℂ) • (star X - star (star X)) -
      ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (star X - star (star X)).trace)) • 1 =
    -((2⁻¹ : ℂ) • (X - star X) - ((N : ℂ)⁻¹ * ((2⁻¹ : ℂ) * (X - star X).trace)) • 1)
  rw [star_star]
  have : star X - X = -(X - star X) := by abel
  rw [this, Matrix.trace_neg]
  simp only [mul_neg, neg_smul, neg_sub]
  module

theorem skewPart_sub (X Y : Matrix (Fin N) (Fin N) ℂ) : skewPart (X - Y) = skewPart X - skewPart Y :=
  map_sub YMFlow.Lib.Taylor.skewCLM X Y

theorem skewPart_sum {ι : Type} (l : List ι) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    skewPart (l.map f).sum = (l.map fun i => skewPart (f i)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact map_zero YMFlow.Lib.Taylor.skewCLM
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    exact map_add YMFlow.Lib.Taylor.skewCLM _ _

/-- The bound of the projection. -/
def Cpr (N : ℕ) : ℝ := (YMFlow.Lib.Taylor.skewCLM (N := N)).opNorm

theorem Cpr_nonneg : 0 ≤ Cpr N := ContinuousLinearMap.opNorm_nonneg _

theorem norm_skewPart_le (X : Matrix (Fin N) (Fin N) ℂ) : ‖skewPart X‖ ≤ Cpr N * ‖X‖ :=
  YMFlow.Lib.Taylor.skewCLM.le_opNorm X

theorem norm_mul_left (V : SU N) (A : Matrix (Fin N) (Fin N) ℂ) : ‖Lib.SUChart.mat V * A‖ = ‖A‖ :=
  YMFlow.Lib.Misc.frob_mul_unitary_left (YMFlow.Lib.SUChart.star_mul_self V) A

theorem norm_mul_right (V : SU N) (A : Matrix (Fin N) (Fin N) ℂ) : ‖A * Lib.SUChart.mat V‖ = ‖A‖ :=
  YMFlow.Lib.Misc.frob_mul_unitary_right (YMFlow.Lib.SUChart.self_mul_star V) A

/-- `‖Π W - 1‖ ≤ Σ ‖W_s - 1‖` for a product of elements of `SU(N)`. -/
theorem norm_prod_sub_one_le (l : List (SU N)) :
    ‖Lib.SUChart.mat l.prod - 1‖ ≤ (l.map fun W => ‖Lib.SUChart.mat W - 1‖).sum := by
  induction l with
  | nil => simp
  | cons W l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have h : Lib.SUChart.mat (W * l.prod) - 1 = Lib.SUChart.mat W * (Lib.SUChart.mat l.prod - 1) + (Lib.SUChart.mat W - 1) := by
      simp only [Lib.SUChart.mat, Submonoid.coe_mul, Matrix.mul_sub, Matrix.mul_one]
      abel
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul_left]
    linarith

/-- The second order telescoping bound: `‖ΠW - 1 - Σ(W_s - 1)‖ ≤ (Σ‖W_s - 1‖)²`. -/
theorem norm_prod_sub_sum_le (l : List (SU N)) :
    ‖Lib.SUChart.mat l.prod - 1 - (l.map fun W => Lib.SUChart.mat W - 1).sum‖ ≤ (l.map fun W => ‖Lib.SUChart.mat W - 1‖).sum ^ 2 := by
  induction l with
  | nil => simp
  | cons W l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have h : Lib.SUChart.mat (W * l.prod) - 1 - (Lib.SUChart.mat W - 1 + (l.map fun W => Lib.SUChart.mat W - 1).sum) =
        (Lib.SUChart.mat l.prod - 1 - (l.map fun W => Lib.SUChart.mat W - 1).sum) + (Lib.SUChart.mat W - 1) * (Lib.SUChart.mat l.prod - 1) := by
      simp only [Lib.SUChart.mat, Submonoid.coe_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [h]
    have h1 := norm_prod_sub_one_le l
    have h2 : ‖(Lib.SUChart.mat W - 1) * (Lib.SUChart.mat l.prod - 1)‖ ≤ ‖Lib.SUChart.mat W - 1‖ * ‖Lib.SUChart.mat l.prod - 1‖ :=
      Matrix.frobenius_norm_mul _ _
    have h3 : 0 ≤ (l.map fun W => ‖Lib.SUChart.mat W - 1‖).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨W', _, rfl⟩ := List.mem_map.1 hx
        exact norm_nonneg _
    have h4 := norm_nonneg (Lib.SUChart.mat W - 1)
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 h4]

/-- The projection of a product: `‖pr(ΠW) - Σ pr(W_s)‖ ≤ C_pr (Σ‖W_s - 1‖)²`. -/
theorem norm_pr_prod_sub_le (l : List (SU N)) :
    ‖skewPart (Lib.SUChart.mat l.prod) - (l.map fun W => skewPart (Lib.SUChart.mat W)).sum‖ ≤
      Cpr N * (l.map fun W => ‖Lib.SUChart.mat W - 1‖).sum ^ 2 := by
  have h : skewPart (Lib.SUChart.mat l.prod) - (l.map fun W => skewPart (Lib.SUChart.mat W)).sum =
      skewPart (Lib.SUChart.mat l.prod - 1 - (l.map fun W => Lib.SUChart.mat W - 1).sum) := by
    rw [skewPart_sub, skewPart_sub, skewPart_one, sub_zero, skewPart_sum]
    simp only [skewPart_sub, skewPart_one, sub_zero]
  rw [h]
  refine (norm_skewPart_le _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_prod_sub_sum_le l) Cpr_nonneg

/-! ## Continuity of the rooted field -/

variable {L : ℕ+}

theorem continuous_rootedField_apply (z : Pt (Torus L)) (r : ℕ) (e : Link (Torus L)) :
    Continuous fun U : Field (Torus L) (SU N) => rootedField z r U e :=
  (continuous_apply e).comp (YMFlow.Lib.Graphs.continuous_rootedField z r)

end YMFlow.M456.Proofs.RootComparisons
