module
public import SigmaModel.Proofs.Pred.FinitePrecision.GridGeometry
public import SigmaModel.Proofs.Pred.FinitePrecision.FoldCoercivity

/-! The folded block Gram term and finite precision (CutFinitePrecision),
P2:L2355–2360, L2406–2408, L2536. -/

public section
namespace SigmaModel.PredFinite
open Compact SigmaModel.Pred
open scoped Matrix

private theorem Q_offBlock (g : Grid) (φ : ℝ → ℝ) {x : g.X} {Y : g.Y}
    (h : g.index x ≠ Y) : g.Q φ Y x = 0 := by simp [Grid.Q, Grid.raw, h]

private theorem gram_entry (g : Grid) (φ : ℝ → ℝ) (x y : g.X) :
    ((g.Q φ).transpose * g.Q φ) x y =
      if g.index x = g.index y then g.Q φ (g.index x) x * g.Q φ (g.index y) y else 0 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (g.index x)]
  · rw [Matrix.transpose_apply]
    split_ifs with h
    · rw [h]
    · rw [Q_offBlock g φ (Ne.symm h), mul_zero]
  · intro z _ hz
    rw [Matrix.transpose_apply, Q_offBlock g φ hz.symm, zero_mul]
  · simp

private noncomputable def gram (g : Grid) (φ : ℝ → ℝ) (x y : Lattice) : ℝ :=
  if g.liftIndex x = g.liftIndex y then
    g.liftQ φ (g.liftIndex x) x * g.liftQ φ (g.liftIndex y) y
  else 0

private theorem gram_value (g : Grid) (hg : g.Legal) (φ : ℝ → ℝ) (x y : Lattice) :
    gram g φ x y =
      if g.liftIndex y = g.liftIndex x then
        g.Q φ (g.index ((Periods.square g.fine g.fine).proj x))
          ((Periods.square g.fine g.fine).proj x) *
        g.Q φ (g.index ((Periods.square g.fine g.fine).proj y))
          ((Periods.square g.fine g.fine).proj y)
      else 0 := by
  have hq (z : Lattice) : g.liftQ φ (g.liftIndex z) z =
      g.Q φ (g.index ((Periods.square g.fine g.fine).proj z))
        ((Periods.square g.fine g.fine).proj z) := by
    change (if g.liftIndex z = g.liftIndex z then
      g.Q φ ((Periods.square g.coarse g.coarse).proj (g.liftIndex z))
        ((Periods.square g.fine g.fine).proj z) else 0) = _
    rw [ite_eq_left rfl, liftIndex_proj g hg]
  unfold gram
  rw [hq, hq]
  by_cases h : g.liftIndex x = g.liftIndex y
  · simp [h]
  · simp [h, Ne.symm h]

private theorem gram_fibre {g : Grid} (hg : g.Legal) (φ : ℝ → ℝ) (x y : g.X) :
    let T := Periods.square g.fine g.fine
    Summable (fun z : {z // T.proj z = y} => |gram g φ (T.lift x) z.val|) ∧
      planeFold g.fine (gram g φ) x y = ((g.Q φ).transpose * g.Q φ) x y := by
  classical
  let T := Periods.square g.fine g.fine
  have hval (z : {z // T.proj z = y}) :
      gram g φ (T.lift x) z.val =
        if g.liftIndex z.val = g.liftIndex (T.lift x) then
          g.Q φ (g.index x) x * g.Q φ (g.index y) y else 0 := by
    rw [gram_value g hg, T.proj_lift, z.property]
  rw [planeFold, foldKernel, gram_entry]
  by_cases h : g.index x = g.index y
  · obtain ⟨z, hz, hu⟩ := same_block_fibre hg (T.lift x) y (by rw [T.proj_lift, h])
    let z₀ : {z // T.proj z = y} := ⟨z,hz.1⟩
    have hne (w : {z // T.proj z = y}) (hw : w ≠ z₀) :
        gram g φ (T.lift x) w.val = 0 := by
      rw [hval, ite_eq_right]
      intro he
      exact hw (Subtype.ext (hu _ ⟨w.property,he⟩))
    refine ⟨summable_of_ne_finset_zero (s := {z₀}) (by
      intro w hw
      rw [hne w (by simpa using hw), abs_zero]), ?_⟩
    rw [tsum_eq_single z₀ hne, hval, ite_eq_left hz.2, ite_eq_left h]
  · have hzero (z : {z // T.proj z = y}) : gram g φ (T.lift x) z.val = 0 := by
      rw [hval, ite_eq_right]
      intro he
      apply h
      rw [← T.proj_lift x, ← z.property, ← liftIndex_proj g hg, ← liftIndex_proj g hg, he]
    change (Summable (fun z : {z // T.proj z = y} => |gram g φ (T.lift x) z.val|)) ∧
      (∑' z : {z // T.proj z = y}, gram g φ (T.lift x) z.val) = _
    simp [hzero, h]

theorem fold_liftA {g : Grid} (hg : g.Legal) (φ : ℝ → ℝ)
    (K : Lattice → Lattice → ℝ) {L : ℕ} {c B rate : ℝ}
    (hA : PlanePrecision L c B rate (g.liftA φ K)) :
    planeFold g.fine (g.liftA φ K) = g.A φ (planeFold g.fine K) := by
  classical
  let T := Periods.square g.fine g.fine
  funext x y
  have hg' := gram_fibre hg φ x y
  have ha := ((hA.2.1 (T.lift x)).1.subtype (fun z => T.proj z = y)).of_abs
  have hb := hg'.1.of_abs
  have hk : Summable (fun z : {z // T.proj z = y} => K (T.lift x) z.val) := by
    have he (z : {z // T.proj z = y}) :
        K (T.lift x) z.val = g.liftA φ K (T.lift x) z.val - gram g φ (T.lift x) z.val := by
      simp [Grid.liftA, gram]
    simp_rw [he]
    exact ha.sub hb
  have he (z : {z // T.proj z = y}) :
      g.liftA φ K (T.lift x) z.val = K (T.lift x) z.val + gram g φ (T.lift x) z.val := rfl
  change (∑' z : {z // T.proj z = y}, g.liftA φ K (T.lift x) z.val) = _
  simp_rw [he]
  rw [hk.tsum_add hb]
  change planeFold g.fine K x y + planeFold g.fine (gram g φ) x y = _
  rw [hg'.2]
  rfl

end SigmaModel.PredFinite

namespace SigmaModel
open Compact SigmaModel.Pred PredFinite
open scoped Matrix

theorem CutFinitePrecision.proof : CutFinitePrecision.Stmt := by
  intro φ hφ g hg c B rate hc hB hr K hK hA
  have hper := liftA_periodic hK (φ := φ)
  have he := fold_liftA hg φ K hA
  have hsym := folded_symmetric hper hA.1
  have hcoer := fold_precision_coercivity hper hA
  have hrows := folded_row_bounds hr hA (R := g.fine)
  rw [he] at hsym hcoer hrows
  refine ⟨?_,hcoer,fun x => (hrows x).1,fun x => (hrows x).2⟩
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun f hf => ?_⟩
  · simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsym
  · simp only [star_trivial]
    have hq : quadratic (g.A φ (planeFold g.fine K)) f =
        f ⬝ᵥ (g.A φ (planeFold g.fine K) *ᵥ f) := by
      simp [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [← hq]
    apply lt_of_lt_of_le _ (hcoer f)
    apply mul_pos hc
    have hd : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm : 0 < ∑ x, f x ^ 2 := by
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x,Finset.mem_univ _,sq_pos_of_ne_zero hx⟩
    have hL : 0 < (g.L : ℝ) := by exact_mod_cast (by have := hg.2.1; omega : 0 < g.L)
    positivity

end SigmaModel

