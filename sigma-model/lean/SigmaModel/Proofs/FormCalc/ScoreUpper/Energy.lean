module

public import SigmaModel.Proofs.FormCalc.ScoreUpper.Labels
import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
import SigmaModel.Proofs.Bg.Forms.Localisation.Proof
import SigmaModel.Proofs.Bg.Forms.Localisation.Blocks
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
import SigmaModel.Proofs.Bg.Forms.SiteSplit.Split

/-!
# The signed bond error of ScoreUpper (L5451–L5469)

The two localisation identities identify the mixed block sum without repeating
the calculation of the tangent Hessian.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.ScoreUpperAux

open Bg ScreenEnergy

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem adjoint_unique {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {w : ι → ℝ} {p : ℕ}
    {V : FormSp ℝ (expLaw U) (p + 1)} {a b : FormSp ℝ (expLaw U) p}
    (ha : GraphAdjoint (extGraph ℝ (expLaw U) w p) V a)
    (hb : GraphAdjoint (extGraph ℝ (expLaw U) w p) V b) : a = b := by
  apply (ExtGraphClosed.proof ℝ ι n p U hU w).2.1.eq_of_inner_left ℝ
  rintro v ⟨t, ht⟩
  exact (ha _ ht).trans (hb _ ht).symm

private theorem exterior_unique {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {w : ι → ℝ} {p : ℕ}
    {V : FormSp ℝ (expLaw U) p} {a b : FormSp ℝ (expLaw U) (p + 1)}
    (ha : WithLp.toLp 2 (V, a) ∈ extGraph ℝ (expLaw U) w p)
    (hb : WithLp.toLp 2 (V, b) ∈ extGraph ℝ (expLaw U) w p) : a = b := by
  apply sub_eq_zero.mp
  apply (ExtGraphClosed.proof ℝ ι n p U hU w).1
  simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using
    (extGraph ℝ (expLaw U) w p).sub_mem ha hb

omit [Fintype ι] in
private theorem avg_diff (f : ι → ℝ) (x y : ι) (l : Fin 1 → ι) :
    cutoffDiff (avg f) x y l = (f x - f y) / 2 := by
  simp [cutoffDiff, avg]
  ring

private theorem local_error {β : ℝ} {c : ι → ι → ℝ} {g : ι → Amb n}
    {K : (ι → Amb n) → ℝ} {P : Set ι} {f s : ι → ℝ}
    (h : IsScoreData β c g K P f s) (hn : 2 ≤ n)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => pairPotential β c g u + K u))
    (w : ι → ℝ) (hw : ∀ x, w x ≠ 0)
    (T : FormSp ℝ (scoreLaw β c g K) 2) (D : FormSp ℝ (scoreLaw β c g K) 1)
    (hD : GraphAdjoint (extGraph ℝ (scoreLaw β c g K) w 1) T D)
    (hT : WithLp.toLp 2 (T, 0) ∈ extGraph ℝ (scoreLaw β c g K) w 2) :
    Localisation.mixedCutoffError (fun u => pairPotential β c g u + K u) w (avg f) T =
      -cutoffError β c w (avg f) T := by
  let ν := scoreLaw β c g K
  let T₁ := avgCut f T
  let T₂ := labelMul (fun l => avg f l ^ 2) (fun σ l => by rw [avg_symm f σ l]) T
  have h₁ := avgCut_ae f T
  have h₂ := labelMul_ae (fun l => avg f l ^ 2) (fun σ l => by rw [avg_symm f σ l]) T
  obtain ⟨a, b, e, k, ha, he, hb, hk, hv⟩ :=
    Localisation.proof ℝ ι n 1 hn _ hU w hw (avg f) (avg_symm f) T T₁ T₂ D 0 hD hT h₁ h₂
  obtain ⟨a', b', e', k', ha', he', hb', hk', hv'⟩ :=
    LocalisationPair.proof ℝ ι n 1 hn β c g K P h.bond_symm h.weight_smooth h.weight_local
      w hw (avg f) (avg_symm f)
      (fun x hx y hy l => by rw [avg_diff, h.profile_const x hx y hy]; ring)
      T T₁ T₂ D 0 hD hT h₁ h₂
  rw [adjoint_unique hU ha' ha, adjoint_unique hU hb' hb,
    exterior_unique hU he' he, exterior_unique hU hk' hk] at hv'
  change _ = _ + Localisation.mixedCutoffError _ w (avg f) T at hv
  rw [sub_eq_add_neg] at hv'
  exact add_left_cancel (hv.symm.trans hv')

open Classical in
private theorem mixed_error_sum {U : (ι → Amb n) → ℝ}
    {ν : Measure (Config ι n)} (f w : ι → ℝ) (T : FormSp ℝ ν 2) :
    8 * Localisation.mixedCutoffError U w (avg f) T =
      ∑ x, ∑ y, (if x = y then 0 else w x * w y) * (f x - f y) ^ 2 *
        hessBlock U T x y := by
  classical
  unfold Localisation.mixedCutoffError hessBlock
  simp only [avg_diff, RCLike.ofReal_real_eq_id, id_eq, RCLike.re_to_real,
    starRingEnd_apply, star_trivial]
  push_cast
  simp only [Finset.mul_sum, ← integral_const_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  apply integral_congr_ae
  filter_upwards [] with q
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun I _ => ?_
  ring

private theorem cutoff_error_sum {ν : Measure (Config ι n)} (β : ℝ) (c : ι → ι → ℝ)
    (s f : ι → ℝ) (hb : 0 < β) (T : FormSp ℝ ν 2) :
    4 * cutoffError β c (fun x => s x / √β) (avg f) T =
      ∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) * sitePair T x y := by
  unfold cutoffError sitePair
  simp only [avg_diff, RCLike.re_to_real, starRingEnd_apply, star_trivial]
  push_cast
  simp only [Finset.mul_sum, ← integral_const_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hprod : β * (s x / √β) * (s y / √β) = s x * s y := by
    calc
      _ = β / (√β) ^ 2 * (s x * s y) := by ring
      _ = _ := by rw [Real.sq_sqrt hb.le, div_self (ne_of_gt hb), one_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => ?_
  linear_combination (c x y * (f x - f y) ^ 2 *
    (T.val q (Fin.cons (x, i) I) * T.val q (Fin.cons (y, i) I))) * hprod

private theorem quadratic_difference {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f w : ι → ℝ) (V : ι → H) :
    ‖∑ x, (w x * f x) • V x‖ ^ 2 -
        ⟪∑ x, (w x * f x ^ 2) • V x, ∑ y, w y • V y⟫_ℝ =
      -(∑ x, ∑ y, (f x - f y) ^ 2 * (w x * w y) * ⟪V x, V y⟫_ℝ) / 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  let A := ∑ x, ∑ y, w x * f x * (w y * f y * ⟪V y, V x⟫_ℝ)
  let B := ∑ x, ∑ y, w x * (w y * f y ^ 2 * ⟪V y, V x⟫_ℝ)
  let B' := ∑ x, ∑ y, w y * (w x * f x ^ 2 * ⟪V x, V y⟫_ℝ)
  have he : B = B' := by
    unfold B B'
    exact Finset.sum_comm
  change A - B = _
  have hsum : A * 2 - B - B' =
      -(∑ x, ∑ y, (f x - f y) ^ 2 * (w x * w y) * ⟪V x, V y⟫_ℝ) := by
    unfold A B B'
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_comm (V y) (V x)]
    ring
  linarith only [he, hsum]


/-- The mixed contribution of the two speed profiles, with the sign retained.
L5451–L5469. -/
theorem site_energy_bound {β : ℝ} {c : ι → ι → ℝ} {g : ι → Amb n}
    {K : (ι → Amb n) → ℝ} {P : Set ι} {f s : ι → ℝ}
    (h : IsScoreData β c g K P f s) (hn : 2 ≤ n)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => pairPotential β c g u + K u))
    (hw : ∀ x, s x / √β ≠ 0)
    (T : FormSp ℝ (scoreLaw β c g K) 2) (D : FormSp ℝ (scoreLaw β c g K) 1)
    (hD : GraphAdjoint (extGraph ℝ (scoreLaw β c g K) (fun x => s x / √β) 1) T D)
    (hT : WithLp.toLp 2 (T, 0) ∈ extGraph ℝ (scoreLaw β c g K) (fun x => s x / √β) 2)
    (Ds : ι → FormSp ℝ (scoreLaw β c g K) 1)
    (Es : ι → FormSp ℝ (scoreLaw β c g K) 3)
    (hDs : D = ∑ x, (s x / √β) • Ds x)
    (hEs : (0 : FormSp ℝ (scoreLaw β c g K) 3) = ∑ x, (s x / √β) • Es x)
    (hmix : ∀ x y, x ≠ y → ⟪Es x, Es y⟫_ℝ + ⟪Ds y, Ds x⟫_ℝ =
      hessBlock (fun u => pairPotential β c g u + K u) T y x) :
    ‖∑ x, (s x / √β * f x) • Ds x‖ ^ 2 -
        ⟪∑ x, (s x / √β * f x ^ 2) • Ds x, D⟫_ℝ ≤
      ∑ x, ∑ y, c x y * (f x - f y) ^ 2 * (s x * s y) * sitePair T x y := by
  classical
  let w := fun x => s x / √β
  let U := fun u => pairPotential β c g u + K u
  have he := local_error h hn hU w hw T D hD hT
  have hmixsum := mixed_error_sum (U := U) f w T
  have hbond := cutoff_error_sum β c s f h.beta_pos T
  have hqD := quadratic_difference f w Ds
  have hqE := quadratic_difference f w Es
  change D = ∑ x, w x • Ds x at hDs
  change (0 : FormSp ℝ (scoreLaw β c g K) 3) = ∑ x, w x • Es x at hEs
  rw [← hDs] at hqD
  rw [← hEs, inner_zero_right, sub_zero] at hqE
  have hsum :
      (∑ x, ∑ y, (f x - f y) ^ 2 * (w x * w y) * ⟪Ds x, Ds y⟫_ℝ) +
        (∑ x, ∑ y, (f x - f y) ^ 2 * (w x * w y) * ⟪Es x, Es y⟫_ℝ) =
        8 * Localisation.mixedCutoffError U w (avg f) T := by
    rw [hmixsum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst y
      simp
    · rw [ite_eq_right hxy, ← hmix y x (Ne.symm hxy), real_inner_comm (Es x) (Es y)]
      ring
  change Localisation.mixedCutoffError U w (avg f) T = -cutoffError β c w (avg f) T at he
  change 4 * cutoffError β c w (avg f) T = _ at hbond
  change ‖∑ x, (w x * f x) • Ds x‖ ^ 2 -
      ⟪∑ x, (w x * f x ^ 2) • Ds x, D⟫_ℝ ≤ _
  linarith only [hqD, hqE, hsum, he, hbond, sq_nonneg ‖∑ x, (w x * f x) • Es x‖]

end SigmaModel.FormCalc.ScoreUpperAux
