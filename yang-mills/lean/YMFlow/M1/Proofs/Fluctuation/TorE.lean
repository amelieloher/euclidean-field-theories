module

public import YMFlow.M1.Proofs.Fluctuation.TorD
public import YMFlow.Lib.Misc.Misc03
import YMFlow.Lib.Taylor.Taylor20
import YMFlow.Lib.Torus.Torus11
import YMFlow.Lib.Torus.Torus13

/-!
# Box averaging: quadratic forms of periodic kernels on the torus (helper of Fluctuation)

For an `L`-periodic kernel `X` with exponential decay and a torus field `x`, the truncation `x_N` of
the periodic extension to the box `[0,NL)⁴` has `‖x_N‖² = N⁴|x|²` and
`|⟨x_N, X x_N⟩ - N⁴ x·X^Λx| ≤ K N³`. Hence bounds `c‖A‖² ≤ ⟨A,XA⟩ ≤ C‖A‖²` pass to `X^Λ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

variable {L : ℕ+}

/-- The truncation of the periodic extension to the box `[0, NL)⁴`. -/
def boxTr (L : ℕ+) (x : Link (Torus L) → ℝ) (N : ℕ) : Field ℤ ℝ :=
  fun e => if e.1 ∈ Lib.Misc.boxN (N * L) then periodic L x e else 0

theorem periodic_bound (x : Link (Torus L) → ℝ) (e : Link ℤ) :
    |periodic L x e| ≤ ∑ t, |x t| :=
  Finset.single_le_sum (f := fun t => |x t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

theorem periodic_shift (x : Link (Torus L) → ℝ) (y v : Pt ℤ) (i : Dir) :
    periodic L x (y + (L : ℤ) • v, i) = periodic L x (y, i) := by
  simp only [periodic, projLink, Lib.Taylor.proj_add_smul]

theorem periodic_lift (x : Link (Torus L) → ℝ) (y : Pt (Torus L)) (i : Dir) :
    periodic L x (liftPt y, i) = x (y, i) := by
  simp only [periodic, projLink, Lib.Torus.proj_liftPt]

theorem boxTr_out (x : Link (Torus L) → ℝ) (N : ℕ) {e : Link ℤ} (he : e ∉ boxL (N * L)) :
    boxTr L x N e = 0 := by
  rw [mem_boxL] at he; simp [boxTr, he]

theorem l2sq_boxTr (x : Link (Torus L) → ℝ) (N : ℕ) :
    l2sq (boxTr L x N) = (N : ℝ) ^ 4 * ∑ t, x t ^ 2 := by
  unfold l2sq
  rw [tsum_eq_sum (s := boxL (N * L)) fun e he => by rw [boxTr_out x N he]; ring]
  have h1 : ∑ e ∈ boxL (N * L), boxTr L x N e ^ 2 =
      ∑ y ∈ Lib.Misc.boxN (N * L), ∑ i : Dir, periodic L x (y, i) ^ 2 := by
    rw [boxL, Finset.sum_product]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun i _ => ?_
    simp [boxTr, hy]
  rw [h1, sum_box_periodic L N _ fun y v => by simp only [periodic_shift]]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [periodic_lift]

theorem pair_boxTr (X : Kern) (x : Link (Torus L) → ℝ) (N : ℕ) :
    X.pair (boxTr L x N) (boxTr L x N) = ∑ e ∈ boxL (N * L), periodic L x e *
      ∑ e' ∈ boxL (N * L), X e e' * periodic L x e' := by
  unfold Kern.pair l2inner Kern.act
  rw [tsum_eq_sum (s := boxL (N * L)) fun e he => by rw [boxTr_out x N he, zero_mul]]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [tsum_eq_sum (s := boxL (N * L)) fun e' he' => by rw [boxTr_out x N he', smul_zero]]
  have h : ∀ f ∈ boxL (N * L), boxTr L x N f = periodic L x f := fun f hf => by
    rw [mem_boxL] at hf; simp [boxTr, hf]
  rw [h e he]
  congr 1
  exact Finset.sum_congr rfl fun e' he' => by rw [h e' he', smul_eq_mul]

section Avg

variable {X : Kern} {C₀ a : ℝ} (hC : 0 ≤ C₀) (ha : 0 < a)
  (hD : ∀ e e', |X e e'| ≤ C₀ * Real.exp (-a * ldist e e'))
  (hP : ∀ (v : Pt ℤ) (e e' : Link ℤ),
    X (e.1 + (L : ℤ) • v, e.2) (e'.1 + (L : ℤ) • v, e'.2) = X e e')

include ha hD

theorem summable_row_per (x : Link (Torus L) → ℝ) (e : Link ℤ) :
    Summable fun e' => |X e e' * periodic L x e'| :=
  ((rowB_of_decay ha hD e).1.mul_left (∑ t, |x t|)).of_nonneg_of_le (fun _ => abs_nonneg _)
    fun e' => by
      rw [abs_mul, mul_comm (∑ t, |x t|)]
      exact mul_le_mul_of_nonneg_left (periodic_bound x e') (abs_nonneg _)

include hP

/-- The full sum over the box is `N⁴` times the torus form. -/
theorem box_full (x : Link (Torus L) → ℝ) (N : ℕ) :
    ∑ e ∈ boxL (N * L), periodic L x e * ∑' e', X e e' * periodic L x e' =
      (N : ℝ) ^ 4 * ∑ t, x t * ∑ t', perKern L L X t t' * x t' := by
  rw [boxL, Finset.sum_product]
  have hper : ∀ (y v : Pt ℤ) (i : Dir), ∑' e', X (y + (L : ℤ) • v, i) e' * periodic L x e' =
      ∑' e', X (y, i) e' * periodic L x e' := fun y v i => by
    rw [← (Lib.Torus.shE ((L : ℤ) • v)).tsum_eq]
    refine tsum_congr fun e' => ?_
    rw [Lib.Torus.shE_apply, hP v (y, i) e', periodic_shift]
  rw [sum_box_periodic L N _ fun y v => by simp only [periodic_shift, hper]]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  rw [periodic_lift]
  congr 1
  rw [perKern_act L L X (y, i) x ((summable_row_per ha hD x _).of_abs)]
  rfl

include hC in
theorem box_err (x : Link (Torus L) → ℝ) (N : ℕ) :
    |X.pair (boxTr L x N) (boxTr L x N) -
      (N : ℝ) ^ 4 * ∑ t, x t * ∑ t', perKern L L X t t' * x t'| ≤
      16 * (∑ t, |x t|) ^ 2 * (∑' w, gw C₀ a w * ∑ α, ((w α).natAbs : ℝ)) *
        ((N * L : ℕ) : ℝ) ^ 3 := by
  set m := ∑ t, |x t|
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [pair_boxTr, ← box_full ha hD hP, ← Finset.sum_sub_distrib]
  have hpt : ∀ e ∈ boxL (N * L), |periodic L x e * ∑ e' ∈ boxL (N * L), X e e' * periodic L x e' -
      periodic L x e * ∑' e', X e e' * periodic L x e'| ≤
      m * (m * (4 * ∑' w, (if e.1 + w ∈ Lib.Misc.boxN (N * L) then 0 else gw C₀ a w))) := fun e _ => by
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul (periodic_bound x e)
      (tail_le hC ha hD (N * L) (fun e' => periodic_bound x e') e) (abs_nonneg _) hm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [boxL, Finset.sum_product]
  dsimp only
  have e1 : ∀ y, ∑ _i : Dir, m * (m * (4 * ∑' w, (if y + w ∈ Lib.Misc.boxN (N * L) then 0 else
      gw C₀ a w))) = 16 * m ^ 2 * ∑' w, (if y + w ∈ Lib.Misc.boxN (N * L) then 0 else gw C₀ a w) :=
    fun y => by simp; ring
  rw [Finset.sum_congr rfl fun y _ => e1 y, ← Finset.mul_sum]
  have hS := sum_out (N * L) hC ha
  have : 0 ≤ 16 * m ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hS this]

end Avg

end YMFlow.M1.Fluctuation
