module

public import SigmaModel.Proofs.Stiff.FrameFieldDifference.Maps
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# The rescaled parameters of the coarse field
For `FrameFieldDifference` (P2:L2684–2688). The derivative in the direction of the block `I j` is
rescaled by `exp (a/16 · δ (I j))`. The rescaled unnormalized prediction has uniformly bounded
derivatives, since the prediction kernel decays at the rate `a` and the order is at most eight.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.LiftFlatScore

namespace SigmaModel.FrameFieldDifference

variable {n m : ℕ} {ι : Type*}

/-- The smoothed unnormalized prediction from the ambient coarse field. -/
noncomputable def softSum [Fintype ι] (p : ι → ℝ) (w : ι → Amb n) : Amb n :=
  ∑ Y, p Y • softHat (w Y)

/-- The smoothed prediction. -/
noncomputable def softPred [Fintype ι] (p : ι → ℝ) (w : ι → Amb n) : Amb n :=
  softHat (softSum p w)

theorem softPred_eq [Fintype ι] (p : ι → ℝ) (w : ι → Amb n) :
    softPred p w = softHat (softSum p w) := by
  rw [softPred]

theorem softSum_eq [Fintype ι] (p : ι → ℝ) (w : ι → Amb n) :
    softSum p w = ∑ Y, p Y • softHat (w Y) := by
  rw [softSum]

theorem softSum_contDiff [Fintype ι] {k : ℕ∞} (p : ι → ℝ) :
    ContDiff ℝ k (softSum (n := n) p) := by
  unfold softSum
  exact ContDiff.sum fun Y _ =>
    (softHat_contDiff.comp (contDiff_apply ℝ (Amb n) Y)).const_smul (p Y)

theorem softPred_contDiff [Fintype ι] {k : ℕ∞} (p : ι → ℝ) :
    ContDiff ℝ k (softPred (n := n) p) := by
  unfold softPred
  exact softHat_contDiff.comp (softSum_contDiff p)

theorem softSum_unit [Fintype ι] (p : ι → ℝ) {w : ι → Amb n} (hw : ∀ Y, ‖w Y‖ = 1) :
    softSum p w = ∑ Y, p Y • w Y := by
  rw [softSum_eq]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [softHat_eq (by rw [hw Y]; norm_num), hat, hw Y, inv_one, one_smul]

variable [DecidableEq ι]

/-- The affine directions of the rescaled parameters. -/
noncomputable def dirs (I : Fin m → ι) (e : Fin m → Amb n) (c : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (ι → Amb n) :=
  ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight
    (Pi.single (I j) (c j • e j))

private theorem dirs_apply (I : Fin m → ι) (e : Fin m → Amb n) (c : Fin m → ℝ) (t : Fin m → ℝ) :
    dirs I e c t = ∑ j, t j • (Pi.single (I j) (c j • e j) : ι → Amb n) := by
  simp [dirs, ContinuousLinearMap.proj_apply]

theorem dirs_single (I : Fin m → ι) (e : Fin m → Amb n) (c : Fin m → ℝ) (k : Fin m) :
    dirs I e c (Pi.single k 1) = c k • (Pi.single (I k) (e k) : ι → Amb n) := by
  rw [dirs_apply, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, one_smul, Pi.single_smul']
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · simp

private theorem norm_coordinate_dirs (I : Fin m → ι) (e : Fin m → Amb n) (he : ∀ j, ‖e j‖ ≤ 1)
    (f : ι → ℝ) (Y : ι) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) Y).comp
      (dirs I e fun j => Real.exp (f (I j)))‖ ≤ m * Real.exp (f Y) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
  have h (j : Fin m) :
      ‖t j • (Pi.single (I j) (Real.exp (f (I j)) • e j) : ι → Amb n) Y‖ ≤
        Real.exp (f Y) * ‖t‖ := by
    rw [norm_smul, mul_comm]
    refine mul_le_mul ?_ (norm_le_pi_norm t j) (norm_nonneg _) (Real.exp_nonneg _)
    by_cases hY : Y = I j
    · subst hY
      rw [Pi.single_eq_same, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (he j)
    · rw [Pi.single_eq_of_ne hY, norm_zero]
      exact Real.exp_nonneg _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, dirs_apply,
    Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The jet of one smoothed spin along the rescaled parameters. -/
private theorem spin_jet (hm : m ≤ 8) {a A : ℝ} (ha : 0 ≤ a) (I : Fin m → ι)
    (e : Fin m → Amb n) (he : ∀ j, ‖e j‖ ≤ 1) (δ : ι → ℕ) (Y : ι) (z : Amb n)
    (hz : JetAt m softHat z A) :
    JetAt m (fun t => softHat (z + dirs I e (fun j => Real.exp (a / 16 * δ (I j))) t Y)) 0
      (A * 9 ^ 8 * Real.exp (a / 2 * δ Y)) := by
  set L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Amb n) Y).comp
    (dirs I e fun j => Real.exp (a / 16 * δ (I j))) with hL
  have h := JetAt.affine (g := softHat) (x := (0 : Fin m → ℝ)) L z (A := A) (r := m)
    (by rwa [map_zero, add_zero])
  refine h.mono ?_
  have hE : 1 ≤ Real.exp (a / 16 * δ Y) := Real.one_le_exp (by positivity)
  have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
  have hn : max 1 ‖L‖ ≤ 9 * Real.exp (a / 16 * δ Y) := by
    refine max_le (by linarith) ?_
    exact (norm_coordinate_dirs I e he (fun Y => a / 16 * δ Y) Y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  have hp : (max 1 ‖L‖) ^ m ≤ 9 ^ 8 * Real.exp (a / 2 * δ Y) := by
    refine (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hn m).trans ?_
    refine (pow_le_pow_right₀ (by linarith) hm).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp hz.nonneg

private theorem weight_shift {a B x d : ℝ} (hx : |x| ≤ B * Real.exp (-a * d)) :
    |x| * Real.exp (a / 2 * d) ≤ B * Real.exp (-(a / 2) * d) := by
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

variable [Fintype ι]

/-- The unnormalized prediction along the rescaled parameters. -/
theorem sum_jet (hm : m ≤ 8) {a A B M : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hball : ∀ z : Amb n, ‖z‖ ≤ 2 → JetAt m softHat z A) (p : ι → ℝ) (δ : ι → ℕ)
    (hp : ∀ Y, |p Y| ≤ B * Real.exp (-a * δ Y)) (hsum : ∑ Y, Real.exp (-(a / 4) * δ Y) ≤ M)
    (w : ι → Amb n) (hw : ∀ Y, ‖w Y‖ = 1) (I : Fin m → ι) (e : Fin m → Amb n)
    (he : ∀ j, ‖e j‖ ≤ 1) :
    JetAt m (fun t => softSum p (w + dirs I e (fun j => Real.exp (a / 16 * δ (I j))) t)) 0
      (A * 9 ^ 8 * B * M) := by
  set L := dirs I e fun j => Real.exp (a / 16 * δ (I j)) with hL
  have hterm (Y : ι) : JetAt m (fun t => p Y • softHat (w Y + L t Y)) 0
      (A * 9 ^ 8 * B * Real.exp (-(a / 4) * δ Y)) := by
    refine ((spin_jet hm ha I e he δ Y (w Y)
      (hball _ (by rw [hw Y]; norm_num))).smul (p Y)).mono ?_
    rw [Real.norm_eq_abs]
    have h : Real.exp (-(a / 2) * δ Y) ≤ Real.exp (-(a / 4) * δ Y) := by
      rw [Real.exp_le_exp]
      have := mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (δ Y))
      linarith
    calc |p Y| * (A * 9 ^ 8 * Real.exp (a / 2 * δ Y))
        = A * 9 ^ 8 * (|p Y| * Real.exp (a / 2 * δ Y)) := by ring
      _ ≤ A * 9 ^ 8 * (B * Real.exp (-(a / 4) * δ Y)) :=
          mul_le_mul_of_nonneg_left
            ((weight_shift (hp Y)).trans (mul_le_mul_of_nonneg_left h hB)) (by positivity)
      _ = _ := by ring
  have h := JetAt.sum Finset.univ fun Y (_ : Y ∈ Finset.univ) => hterm Y
  have hfun : (fun t => softSum p (w + L t)) =
      fun t => ∑ Y, p Y • softHat (w Y + L t Y) := by
    funext t
    rw [softSum_eq]
    rfl
  rw [hfun]
  refine h.mono ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The difference of the unnormalized predictions of two fields which agree within distance `r`
along the rescaled parameters. -/
theorem sum_difference_jet (hm : m ≤ 8) {a A B M r : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hball : ∀ z : Amb n, ‖z‖ ≤ 2 → JetAt m softHat z A) (p : ι → ℝ) (δ : ι → ℕ)
    (hp : ∀ Y, |p Y| ≤ B * Real.exp (-a * δ Y)) (hsum : ∑ Y, Real.exp (-(a / 4) * δ Y) ≤ M)
    (w₀ w₁ : ι → Amb n) (hw₀ : ∀ Y, ‖w₀ Y‖ = 1) (hw₁ : ∀ Y, ‖w₁ Y‖ = 1)
    (hr : ∀ Y, w₀ Y ≠ w₁ Y → r ≤ δ Y) (I : Fin m → ι) (e : Fin m → Amb n)
    (he : ∀ j, ‖e j‖ ≤ 1) :
    JetAt m (fun t => softSum p (w₁ + dirs I e (fun j => Real.exp (a / 16 * δ (I j))) t) -
        softSum p (w₀ + dirs I e (fun j => Real.exp (a / 16 * δ (I j))) t)) 0
      (2 * (A * 9 ^ 8 * B * M) * Real.exp (-(a / 4) * r)) := by
  set L := dirs I e fun j => Real.exp (a / 16 * δ (I j)) with hL
  set E := Real.exp (-(a / 4) * r) with hE
  have hY (Y : ι) : JetAt m
      (fun t => p Y • softHat (w₁ Y + L t Y) - p Y • softHat (w₀ Y + L t Y)) 0
      (2 * A * 9 ^ 8 * B * E * Real.exp (-(a / 4) * δ Y)) := by
    by_cases hc : w₀ Y = w₁ Y
    · simp only [hc, sub_self]
      refine (JetAt.const m (0 : Amb n) (0 : Fin m → ℝ)).mono ?_
      rw [norm_zero, hE]
      positivity
    have h₁ := (spin_jet hm ha I e he δ Y (w₁ Y)
      (hball _ (by rw [hw₁ Y]; norm_num))).smul (p Y)
    have h₀ := (spin_jet hm ha I e he δ Y (w₀ Y)
      (hball _ (by rw [hw₀ Y]; norm_num))).smul (p Y)
    refine (h₁.sub h₀).mono ?_
    rw [Real.norm_eq_abs]
    have h : Real.exp (-(a / 2) * δ Y) ≤ E * Real.exp (-(a / 4) * δ Y) := by
      rw [hE, ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (hr Y hc) (show 0 ≤ a / 4 by positivity)
      linarith
    calc |p Y| * (A * 9 ^ 8 * Real.exp (a / 2 * δ Y)) +
          |p Y| * (A * 9 ^ 8 * Real.exp (a / 2 * δ Y))
        = 2 * A * 9 ^ 8 * (|p Y| * Real.exp (a / 2 * δ Y)) := by ring
      _ ≤ 2 * A * 9 ^ 8 * (B * (E * Real.exp (-(a / 4) * δ Y))) :=
          mul_le_mul_of_nonneg_left
            ((weight_shift (hp Y)).trans (mul_le_mul_of_nonneg_left h hB)) (by positivity)
      _ = _ := by ring
  have h := JetAt.sum Finset.univ fun Y (_ : Y ∈ Finset.univ) => hY Y
  have hfun : (fun t => softSum p (w₁ + L t) - softSum p (w₀ + L t)) =
      fun t => ∑ Y, (p Y • softHat (w₁ Y + L t Y) - p Y • softHat (w₀ Y + L t Y)) := by
    funext t
    rw [softSum_eq, softSum_eq, ← Finset.sum_sub_distrib]
    rfl
  rw [hfun]
  refine h.mono ?_
  rw [← Finset.mul_sum]
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

omit [Fintype ι] [DecidableEq ι] in
/-- A mixed derivative is bounded by the jet along the rescaled parameters. -/
theorem norm_le_of_rescaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a K : ℝ} (I : Fin m → ι) (δ : ι → ℕ) {φ : (Fin m → ℝ) → F} {D : F}
    (h : iteratedFDeriv ℝ m φ 0 (fun j => Pi.single j 1) =
      (∏ j, Real.exp (a / 16 * δ (I j))) • D)
    (hK : JetAt m φ 0 K) : ‖D‖ ≤ K * Real.exp (-(a / 16) * ∑ j, (δ (I j) : ℝ)) := by
  have hb : ‖iteratedFDeriv ℝ m φ 0 (fun j => Pi.single j 1)‖ ≤ K := by
    refine ((iteratedFDeriv ℝ m φ 0).le_opNorm _).trans ?_
    simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
    exact hK.norm_le m le_rfl
  rw [h, ← Real.exp_sum, ← Finset.mul_sum, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hb
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hb

end SigmaModel.FrameFieldDifference
