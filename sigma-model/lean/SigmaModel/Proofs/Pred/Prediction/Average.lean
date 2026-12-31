module

public import SigmaModel.Statements.Pred.Prediction
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Spin.Covariance.PeriodGeometry
import Mathlib.Tactic.FinCases
import SigmaModel.Proofs.Tools.Kernels.Folding

/-! Plane averaging and its periodization, P2:L2355–2369, L2433. -/

public section

namespace SigmaModel.Pred.Prediction

open Compact CompactGridFacts ObsFold ObsTorus SpinCovarianceProof

theorem liftIndex_period (g : Grid) (x a : Lattice) :
    g.liftIndex (x + g.fine • a) = g.liftIndex x + g.coarse • a := by
  funext j
  change g.liftAxis (x j + (g.fine : ℤ) * a j) =
    g.liftAxis (x j) + (g.coarse : ℤ) * a j
  have hf : (g.fine : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne g.fine
  rw [Grid.liftAxis, Int.add_mul_ediv_left _ _ hf, Int.add_mul_emod_self_left,
    Grid.liftAxis]
  ring

theorem liftIndex_proj (g : Grid) (x : Lattice) :
    (Periods.square g.coarse g.coarse).proj (g.liftIndex x) =
      g.index ((Periods.square g.fine g.fine).proj x) := by
  have H (y : ℤ) : (y % (g.fine : ℤ)).toNat = (y : ZMod g.fine).val := by
    have h := ZMod.val_intCast (n := g.fine) y
    omega
  apply Prod.ext <;> simp [Grid.liftIndex, Grid.liftAxis, Grid.index, Periods.square,H]

theorem liftQ_eq_zero (g : Grid) (φ : ℝ → ℝ) {Y x : Lattice}
    (h : g.liftIndex x ≠ Y) : g.liftQ φ Y x = 0 := by
  simp [Grid.liftQ,h]

theorem liftQ_covariant (g : Grid) (φ : ℝ → ℝ) (Y x a : Lattice) :
    g.liftQ φ (Y + g.coarse • a) (x + g.fine • a) = g.liftQ φ Y x := by
  have hx : (Periods.square g.fine g.fine).proj (x + g.fine • a) =
      (Periods.square g.fine g.fine).proj x := by
    simp [Periods.square, Pi.add_apply, nsmul_eq_mul]
  have hY : (Periods.square g.coarse g.coarse).proj (Y + g.coarse • a) =
      (Periods.square g.coarse g.coarse).proj Y := by
    simp [Periods.square, Pi.add_apply, nsmul_eq_mul]
  unfold Grid.liftQ
  change (if g.liftIndex (x + g.fine • a) = Y + g.coarse • a then
    g.Q φ ((Periods.square g.coarse g.coarse).proj (Y + g.coarse • a))
      ((Periods.square g.fine g.fine).proj (x + g.fine • a)) else 0) = _
  simp only [liftIndex_period,add_left_inj,hx,hY]
  rfl

theorem fold_liftQ_transpose (g : Grid) (φ : ℝ → ℝ) :
    foldKernel (Periods.square g.fine g.fine).lift (Periods.square g.coarse g.coarse).proj
      (kerT (g.liftQ φ)) = kerT (g.Q φ) := by
  funext x Y
  let T := Periods.square g.fine g.fine
  let U := Periods.square g.coarse g.coarse
  have hp : U.proj (g.liftIndex (T.lift x)) = g.index x := by
    rw [liftIndex_proj,T.proj_lift]
  have he : ∀ z : {z // U.proj z = Y},
      g.liftQ φ z.val (T.lift x) =
        if z.val = g.liftIndex (T.lift x) then g.Q φ Y x else 0 := by
    intro z
    unfold Grid.liftQ
    change (if g.liftIndex (T.lift x) = z.val then
      g.Q φ (U.proj z.val) (T.proj (T.lift x)) else 0) = _
    rw [z.property,T.proj_lift]
    by_cases h : z.val = g.liftIndex (T.lift x) <;> simp [h,eq_comm]
  change (∑' z : {z // U.proj z = Y}, g.liftQ φ z.val (T.lift x)) = g.Q φ Y x
  rw [tsum_congr he, PeriodQuotient.sum_point, hp]
  by_cases h : g.index x = Y
  · simp [h]
  · simp [Grid.Q, Grid.raw, h, Ne.symm h]

/-- Averaging columns are bounded by one even for small legal blocks. -/
theorem Q_le_one (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : g.Y) (x : g.X) :
    g.Q φ Y x ≤ 1 := by
  unfold Grid.Q
  by_cases h : (∑ z, g.raw φ Y z) = 0
  · simp [h]
  · have hp : 0 < ∑ z, g.raw φ Y z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun z _ => raw_nonneg hφ g Y z) (Ne.symm h)
    rw [div_le_one hp]
    exact Finset.single_le_sum (fun z _ => raw_nonneg hφ g Y z) (Finset.mem_univ x)

theorem liftQ_nonnegative (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) (Y x : Lattice) :
    0 ≤ g.liftQ φ Y x := by
  unfold Grid.liftQ
  split
  · exact Q_nonneg hφ g _ _
  · exact le_rfl

theorem liftQ_le_one (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) (Y x : Lattice) :
    g.liftQ φ Y x ≤ 1 := by
  unfold Grid.liftQ
  split
  · exact Q_le_one g hφ _ _
  · norm_num

theorem liftQ_column_sum (g : Grid) (φ : ℝ → ℝ) (x : Lattice) :
    HasSum (fun Y => g.liftQ φ Y x) (g.liftQ φ (g.liftIndex x) x) := by
  have h : (fun Y => g.liftQ φ Y x) =
      fun Y => if Y = g.liftIndex x then g.liftQ φ (g.liftIndex x) x else 0 := by
    funext Y
    by_cases he : Y = g.liftIndex x
    · simp [he]
    · simp [he, liftQ_eq_zero g φ (Ne.symm he)]
  rw [h]
  exact hasSum_ite_eq _ _

theorem liftQ_support_finite (g : Grid) (φ : ℝ → ℝ) (Y : Lattice) :
    (Function.support (g.liftQ φ Y)).Finite := by
  let T := Periods.square g.fine g.fine
  let f (x : Function.support (g.liftQ φ Y)) := T.proj x.val
  have hi : Function.Injective f := by
    intro x y h
    have hx : g.liftIndex x.val = Y := by
      by_contra hn
      exact x.property (liftQ_eq_zero g φ hn)
    have hy : g.liftIndex y.val = Y := by
      by_contra hn
      exact y.property (liftQ_eq_zero g φ hn)
    change T.proj x.val = T.proj y.val at h
    have hz : T.proj (y.val - x.val) = 0 := by rw [map_sub,h,sub_self]
    obtain ⟨a,ha⟩ := (rectangleShift_range g.fine g.fine _).mp hz
    have hshift : rectangleShift g.fine g.fine a = g.fine • a := by
      funext j
      fin_cases j <;> rfl
    have he : y.val = x.val + g.fine • a := by rw [← hshift,ha]; abel
    have hc := liftIndex_period g x.val a
    rw [← he,hx,hy] at hc
    have hzero : g.coarse • a = 0 := by
      have h := congrArg (fun z : Lattice => z - Y) hc
      simpa [add_comm Y] using h.symm
    have ha0 : a = 0 := by
      apply (rectangleShift_injective g.coarse g.coarse)
      funext j
      have hh := congrFun hzero j
      fin_cases j <;> simpa [rectangleShift] using hh
    apply Subtype.ext
    simp [he,ha0]
  exact @Set.toFinite _ _ (Finite.of_injective f hi)

/-- The lifted probability kernel has bounded absolute rows and columns. -/
theorem liftQ_abs (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ) :
    AbsBound (g.liftQ φ) := by
  let T := rectangleQuotient g.fine g.fine
  let U := rectangleQuotient g.coarse g.coarse
  have hi : U.Invariant T (g.liftQ φ) := by
    intro a Y x
    change g.liftQ φ (rectangleShift g.coarse g.coarse a + Y)
      (rectangleShift g.fine g.fine a + x) = _
    have hs (w : ℕ) : rectangleShift w w a = w • a := by
      funext j
      fin_cases j <;> rfl
    rw [hs,hs,add_comm _ Y,add_comm _ x,liftQ_covariant]
  have hfold : U.fold T (g.liftQ φ) = g.Q φ := by
    have h := U.fold_transpose T hi
    change foldKernel (Periods.square g.fine g.fine).lift
      (Periods.square g.coarse g.coarse).proj (kerT (g.liftQ φ)) =
        kerT (U.fold T (g.liftQ φ)) at h
    rw [fold_liftQ_transpose] at h
    funext Y x
    exact congrFun (congrFun h x) Y |>.symm
  refine ⟨1,1,zero_le_one,zero_le_one,?_⟩
  simp only [KernelLe,Bg.KernelBound,zero_mul,Real.exp_zero,one_mul,Real.norm_eq_abs,
    abs_of_nonneg (liftQ_nonnegative g hφ _ _)]
  constructor
  · intro Y
    have hs : Summable (g.liftQ φ Y) :=
      summable_of_ne_finset_zero (s := (liftQ_support_finite g φ Y).toFinset) (by
        intro x hx
        simpa [Function.support] using hx)
    refine ⟨hs,?_⟩
    have hsum : ∀ Z : g.Y, (∑' x, g.liftQ φ (U.lift Z) x) ≤ 1 := by
      intro Z
      have hh := Tools.fold_row_hasSum U.lift T.proj (g.liftQ φ) Z (by
        simp only [Real.norm_eq_abs,abs_of_nonneg (liftQ_nonnegative g hφ _ _)]
        exact summable_of_ne_finset_zero
          (s := (liftQ_support_finite g φ (U.lift Z)).toFinset) (by
            intro x hx
            simpa [Function.support] using hx))
      change HasSum (U.fold T (g.liftQ φ) Z) _ at hh
      rw [hfold] at hh
      rw [← hh.tsum_eq,tsum_fintype]
      simp only [Grid.Q,← Finset.sum_div]
      by_cases h : (∑ z, g.raw φ Z z) = 0 <;> simp [h]
    obtain ⟨a,ha⟩ := (U.orbit (U.lift (U.proj Y)) Y).mp (U.proj_lift _)
    rw [← ha]
    let e : Lattice ≃ Lattice := Equiv.addLeft (rectangleShift g.fine g.fine a)
    rw [← e.tsum_eq]
    exact (tsum_congr (fun x => hi a (U.lift (U.proj Y)) x)).le.trans (hsum _)
  · intro x
    exact ⟨(liftQ_column_sum g φ x).summable,
      (liftQ_column_sum g φ x).tsum_eq.le.trans (liftQ_le_one g hφ _ _)⟩

theorem liftA_eq (g : Grid) (φ : ℝ → ℝ) (K : Lattice → Lattice → ℝ) :
    g.liftA φ K = fun x y => K x y + kerMul (kerT (g.liftQ φ)) (g.liftQ φ) x y := by
  funext x y
  unfold Grid.liftA kerMul
  rw [tsum_eq_single (g.liftIndex x)]
  · by_cases h : g.liftIndex x = g.liftIndex y
    · simp [kerT,h]
    · simp [kerT,h,liftQ_eq_zero g φ (Ne.symm h)]
  · intro Y hY
    simp [kerT,liftQ_eq_zero g φ (Ne.symm hY)]

end SigmaModel.Pred.Prediction


