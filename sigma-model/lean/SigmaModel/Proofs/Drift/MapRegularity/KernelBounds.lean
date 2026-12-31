module

public import SigmaModel.Proofs.Drift.MapRegularity.InverseBound
public import SigmaModel.Proofs.Drift.MapRegularity.Localization
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Localized kernel estimates for `DriftMapRegularity`

L2310–2327 and L2343–2348. A folded exponential kernel retains half its
rate. The remaining exponential sums dominate all rows and columns on
every compatible finite quotient.
-/

public section

open Filter Finset
open scoped ENNReal Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapRegularity

noncomputable section

def latticeExpSum (a : ℝ) : ℝ :=
  ∑' z : Lattice, Real.exp (-a * euclNorm z)

theorem latticeExpSum_nonneg (a : ℝ) : 0 ≤ latticeExpSum a :=
  tsum_nonneg fun _ => Real.exp_nonneg _

theorem folded_exp_entry {X : Type} [AddCommGroup X] (P : Periods X) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (C : Lattice → Lattice → ℝ)
    (hC : ∀ x y, |C x y| ≤ M * Real.exp (-a * euclNorm (y - x))) (x y : X) :
    |foldKernel P.lift P.proj C x y| ≤
      (M * latticeExpSum (a / 2)) * Real.exp (-(a / 2) * P.dist x y) := by
  classical
  let U := {z : Lattice // P.proj z = y}
  let e (z : U) := z.val - P.lift x
  have he : Function.Injective e := fun z w h => Subtype.ext (sub_left_inj.mp h)
  let k (z : Lattice) := Real.exp (-(a / 2) * euclNorm z)
  have hk : Summable k := summable_exp_lattice (half_pos ha)
  let A := M * Real.exp (-(a / 2) * P.dist x y)
  have hA : 0 ≤ A := mul_nonneg hM (Real.exp_nonneg _)
  have hterm (z : U) : |C (P.lift x) z.val| ≤ A * k (e z) := by
    have hd : P.dist x y ≤ euclNorm (e z) := by
      have h := ObsTorus.dist_sub_le P z.val (P.lift x)
      rw [z.property, P.proj_lift] at h
      obtain ⟨_, _, ht⟩ := TorusSiteDist.proof
      exact ((ht X P).symm x y).trans_le h
    refine (hC _ _).trans ?_
    dsimp only [A, k, e]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hM
  have hs := (hk.comp_injective he).mul_left A
  have habs : Summable (fun z : U => |C (P.lift x) z.val|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) hterm
  calc
    _ ≤ ∑' z : U, |C (P.lift x) z.val| := by
      simpa only [foldKernel, Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun z : U => C (P.lift x) z.val)
          (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ ∑' z : U, A * k (e z) := habs.tsum_le_tsum hterm hs
    _ = A * ∑' z : U, k (e z) := tsum_mul_left
    _ ≤ A * latticeExpSum (a / 2) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact (hk.comp_injective he).tsum_le_tsum_of_inj e he (fun _ _ => Real.exp_nonneg _)
        (fun _ => le_rfl) hk
    _ = _ := by dsimp only [A]; ring

theorem period_exp_row {X : Type} [AddCommGroup X] [Fintype X] (P : Periods X)
    {a : ℝ} (ha : 0 < a) (x : X) :
    ∑ y, Real.exp (-a * P.dist x y) ≤ latticeExpSum a := by
  choose z hz hnorm using ObsTorus.exists_shortest P x
  have he : Function.Injective z := fun y w h => by
    simpa only [hz, sub_left_inj] using congrArg P.proj h
  let f (v : Lattice) := Real.exp (-a * euclNorm v)
  have hf : Summable f := summable_exp_lattice ha
  calc
    _ = ∑' y : X, f (z y) := by rw [tsum_fintype]; simp only [f, hnorm]
    _ ≤ _ := (hf.comp_injective he).tsum_le_tsum_of_inj z he
      (fun _ _ => Real.exp_nonneg _) (fun _ => le_rfl) hf

theorem quotient_kernel_bound {X : Type} [AddCommGroup X] [Fintype X] (P : Periods X)
    {b a M : ℝ} (hab : a < b) (hM : 0 ≤ M) {K : X → X → ℝ}
    (hK : ∀ x y, |K x y| ≤ M * Real.exp (-b * P.dist x y)) :
    let U := M * latticeExpSum (b - a)
    Bg.KernelBound P.dist a K U U := by
  classical
  dsimp only
  obtain ⟨_, _, ht⟩ := TorusSiteDist.proof
  have hsym := (ht X P).symm
  have hb (x y : X) :
      Real.exp (a * P.dist x y) * ‖K x y‖ ≤
        M * Real.exp (-(b - a) * P.dist x y) := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hK x y) (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  constructor
  · intro x
    refine ⟨hasSum_fintype _ |>.summable, ?_⟩
    rw [tsum_fintype]
    exact (sum_le_sum fun y _ => hb x y).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (period_exp_row P (sub_pos.mpr hab) x) hM)
  · intro y
    refine ⟨hasSum_fintype _ |>.summable, ?_⟩
    rw [tsum_fintype]
    exact (sum_le_sum fun x _ => hb x y).trans (by
      simp_rw [hsym _ y]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (period_exp_row P (sub_pos.mpr hab) y) hM)

theorem inverse_line_smooth {X E : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ev : Matrix X X ℝ →L[ℝ] E) (A B : Matrix X X ℝ) {u : ℝ}
    (hu : IsUnit (A + u • B)) (n : ℕ) :
    ContDiffAt ℝ n (fun v : ℝ => ev ((A + v • B)⁻¹)) u := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  obtain ⟨U, hU⟩ := hu
  have h : ContDiffAt ℝ n (Ring.inverse : Matrix X X ℝ → Matrix X X ℝ) (A + u • B) :=
    hU ▸ contDiffAt_ringInverse ℝ U
  have hs : ContDiffAt ℝ n (fun v : ℝ => A + v • B) u :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  change ContDiffAt ℝ n (ev ∘ (Ring.inverse ∘ fun v : ℝ => A + v • B)) u
  exact ev.contDiff.contDiffAt.comp u (h.comp u hs)

end

end SigmaModel.DriftMapRegularity
