module

public import SigmaModel.Proofs.Screen.Wave.Projection
public import SigmaModel.Proofs.Screen.Wave.Coupling

/-!
# The mixed form across a cut for `ScreenWaveLayer`
The ordered bond sum in the degree-one localisation identity gives the coupling at L5983.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenWaveProof

open FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

open Classical in
/-- The directed weights from the complement of the cut into the retained sites. -/
@[expose] noncomputable def cutWeight (s : Set ι) (h : ℝ) (c : ι → ι → ℝ) (x y : ι) : ℝ :=
  if x ∈ s ∧ y ∉ s then h ^ 2 * c x y else 0

private noncomputable def bondValue (u v : Arr ℂ ι n 1) (x y : ι) : ℝ :=
  ∑ i : Fin n, (star (u (fun _ => (x, i))) * v (fun _ => (y, i))).re

private theorem bondValue_symm (u : Arr ℂ ι n 1) (x y : ι) :
    bondValue u u x y = bondValue u u y x :=
  Finset.sum_congr rfl fun i _ => by
    simpa only [RCLike.inner_apply', ← RCLike.star_def, RCLike.re_to_complex] using
      (inner_re_symm (𝕜 := ℂ) (u (fun _ => (x, i))) (u (fun _ => (y, i))))

private theorem integrable_bondValue (u v : FormSp ℂ ν 1) (x y : ι) :
    Integrable (fun q => bondValue (u.val q) (v.val q) x y) ν := by
  classical
  apply integrable_finsetSum Finset.univ
  intro i _
  let L : Arr ℂ ι n 1 →L[ℂ] ℂ := PiLp.proj 2 _ (fun _ => (x, i))
  let M : Arr ℂ ι n 1 →L[ℂ] ℂ := PiLp.proj _ _ (fun _ => (y, i))
  refine (L2.integrable_inner (𝕜 := ℂ) (L.compLp u.val) (M.compLp v.val)).re.congr ?_
  filter_upwards [L.coeFn_compLp u.val, M.coeFn_compLp v.val] with q hq hq'
  rw [hq, hq', RCLike.inner_apply', ← RCLike.star_def]
  rfl

private theorem re_inner_coupling (a : ι → ι → ℝ) (u v : FormSp ℂ ν 1) :
    (⟪u, coupling ν a v⟫_ℂ).re =
      ∑ x, ∑ y, a x y * ∫ q, bondValue (u.val q) (v.val q) x y ∂ν := by
  classical
  rw [inner_coupling, L2.inner_def, ← RCLike.re_to_complex,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u.val (couplingLp ν a v.val))]
  simp_rw [← integral_const_mul]
  have hsum (x : ι) :
      (∑ y, ∫ q, a x y * bondValue (u.val q) (v.val q) x y ∂ν) =
        ∫ q, ∑ y, a x y * bondValue (u.val q) (v.val q) x y ∂ν :=
    (integral_finsetSum Finset.univ fun y _ =>
      (integrable_bondValue u v x y).const_mul (a x y)).symm
  simp_rw [hsum]
  rw [← integral_finsetSum Finset.univ fun x _ =>
    integrable_finsetSum Finset.univ fun y _ =>
      (integrable_bondValue u v x y).const_mul (a x y)]
  apply integral_congr_ae
  filter_upwards [couplingLp_apply a v.val] with q hq
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_one_index]
  simp only [Pi.star_apply, hq, Finset.sum_mul, RCLike.re_to_complex, Complex.re_sum, bondValue,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show (a x y : ℂ) * v.val q (fun _ => (y, i)) * star (u.val q (fun _ => (x, i))) =
      (a x y : ℂ) * (star (u.val q (fun _ => (x, i))) * v.val q (fun _ => (y, i))) by ring,
    Complex.re_ofReal_mul]

omit [Fintype ι] in
private theorem cons_one (a : ι × Fin n) (I : Idx ι n 0) : Fin.cons a I = fun _ => a := by
  funext i
  change Fin 1 at i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

open Classical in
theorem cutoff_eq_coupling (s : Set ι) {β : ℝ} (hβ : 0 < β) (h : ℝ)
    (c : ι → ι → ℝ) (hc : ∀ x y, c x y = c y x) (u : FormSp ℂ ν 1) :
    cutoffError β c (fun _ => h / √β) (fun l => if l 0 ∈ s then 1 else 0) u =
      (⟪u, coupling ν (cutWeight s h c) u⟫_ℂ).re := by
  let J (x y : ι) := ∫ q, bondValue (u.val q) (u.val q) x y ∂ν
  have hJ (x y : ι) : J x y = J y x :=
    integral_congr_ae (.of_forall fun q => bondValue_symm (u.val q) x y)
  have hscale (b : ℝ) : β * b * (h / √β) * (h / √β) = h ^ 2 * b := by
    have hh := Real.sq_sqrt hβ.le
    field_simp
    linear_combination -(b * h ^ 2) * hh
  let a := cutWeight s h c
  rw [re_inner_coupling]
  change _ = ∑ x, ∑ y, a x y * J x y
  unfold cutoffError
  simp only [Nat.zero_add, Nat.cast_one, hscale, cutoffDiff, Fin.cons_zero,
    Fintype.sum_unique, cons_one, RCLike.re_to_complex]
  change (1 : ℝ) / 2 * (∑ x, ∑ y, h ^ 2 * c x y *
    ∫ q, ∑ i : Fin n, (((if x ∈ s then 1 else 0) -
      (if y ∈ s then 1 else 0)) ^ 2 : ℝ) *
      (star (u.val q (fun _ => (x, i))) * u.val q (fun _ => (y, i))).re ∂ν) = _
  simp_rw [← Finset.mul_sum, integral_const_mul]
  change (1 : ℝ) / 2 * (∑ x, ∑ y, h ^ 2 * c x y *
    ((((if x ∈ s then 1 else 0) - (if y ∈ s then 1 else 0)) : ℝ) ^ 2 * J x y)) = _
  have hterm (x y : ι) :
      h ^ 2 * c x y * ((((if x ∈ s then 1 else 0) -
        (if y ∈ s then 1 else 0)) : ℝ) ^ 2 * J x y) =
      a x y * J x y + a y x * J y x := by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
      simp [a, cutWeight, hx, hy, ← hc x y, ← hJ x y]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => a y x * J y x)]
  ring

theorem coupling_kills_retained (s : Set ι) (h : ℝ) (c : ι → ι → ℝ)
    (u : FormSp ℂ ν 1) (hu : u ∈ retained s) : coupling ν (cutWeight s h c) u = 0 := by
  classical
  rw [← map_zero (coupling ν (cutWeight s h c))]
  apply coupling_eq_of_ae
  filter_upwards [retained_components_zero s u hu, Lp.coeFn_zero (Arr ℂ ι n 1) 2 ν]
    with q hq hz x y i hxy
  have his : x ∈ s ∧ y ∉ s := by
    by_contra hh
    exact hxy (by simp [cutWeight, hh])
  exact (hq (fun _ => (y, i)) his.2).trans (congrArg (fun v : Arr ℂ ι n 1 => v _) hz).symm

theorem orthogonal_inner_coupling (s : Set ι) (h : ℝ) (c : ι → ι → ℝ)
    (u v : FormSp ℂ ν 1) (hu : u ∈ (retained s)ᗮ) :
    (⟪u, coupling ν (cutWeight s h c) v⟫_ℂ).re = 0 := by
  classical
  rw [re_inner_coupling]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases hs : x ∈ s ∧ y ∉ s
  · have hz : (∫ q, bondValue (u.val q) (v.val q) x y ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [orthogonal_components_zero s u hu] with q hq
      simp [bondValue, fun i : Fin n => hq (fun _ => (x, i)) hs.1]
    rw [hz, mul_zero]
  · simp [cutWeight, hs]

end SigmaModel.ScreenWaveProof
