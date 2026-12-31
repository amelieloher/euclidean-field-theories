module

public import Phi44Eps.Proofs.Foundations.Semigroup.Exponential
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# The Yosida approximation of a contraction semigroup

A family `R κ`, `κ > 0`, of contractions of a real Banach space with the resolvent identity of `κ (κ − 𝓛)⁻¹` and with dense range determines a semigroup: the limit `yosidaLimit R t` of `exp (t A_l)`,
`A_l = l (R l − 1)`, as `l → ∞`. Here: the limit exists.
-/

public section

open NormedSpace Set Filter Topology

namespace Phi44Eps.Proofs.Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The family `R κ = κ (κ − 𝓛)⁻¹` of the normalised resolvents of a contraction semigroup. -/
structure IsResolventFamily (R : ℝ → E →L[ℝ] E) : Prop where
  norm_le : ∀ κ, 0 < κ → ‖R κ‖ ≤ 1
  identity : ∀ κ l, 0 < κ → 0 < l → l • R κ - κ • R l = (l - κ) • (R κ * R l)
  dense : DenseRange fun y => R 1 (R 1 y)

/-- The bounded generator `A_l = l (R l − 1)`. -/
@[expose] def yosida (R : ℝ → E →L[ℝ] E) (l : ℝ) : E →L[ℝ] E := l • (R l - 1)

/-- The semigroup: the limit of `exp (t A_l)` as `l → ∞`. -/
@[expose] noncomputable def yosidaLimit (R : ℝ → E →L[ℝ] E) (t : ℝ) (f : E) : E := limUnder atTop fun l : ℝ => exp (t • yosida R l) f

namespace IsResolventFamily

variable {R : ℝ → E →L[ℝ] E} (hR : IsResolventFamily R)

include hR

theorem apply_le {κ : ℝ} (hκ : 0 < κ) (x : E) : ‖R κ x‖ ≤ ‖x‖ := apply_le_of_norm_le_one (hR.norm_le κ hκ) x

theorem commute {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) : Commute (R κ) (R l) := by
  rcases eq_or_ne κ l with rfl | h
  · exact Commute.refl _
  · have h₁ := hR.identity κ l hκ hl
    have h₂ := hR.identity l κ hl hκ
    have h₃ : (l - κ) • (R κ * R l) = (l - κ) • (R l * R κ) := by
      rw [← h₁, ← neg_sub κ l, neg_smul, ← h₂]
      abel
    exact smul_right_injective _ (sub_ne_zero.2 h.symm) h₃

theorem commute_yosida {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) : Commute (R κ) (yosida R l) :=
  ((hR.commute hκ hl).sub_right (Commute.one_right _)).smul_right _

theorem yosida_commute {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) : Commute (yosida R κ) (yosida R l) :=
  ((hR.commute_yosida hκ hl).sub_left (Commute.one_left _)).smul_left _

/-- `A_l R_κ = R_l A_κ`. -/
theorem yosida_resolvent {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (x : E) : yosida R l (R κ x) = R l (yosida R κ x) := by
  have h := congrArg (fun L : E →L[ℝ] E => L x) (hR.identity κ l hκ hl)
  have hc : R κ (R l x) = R l (R κ x) := congrArg (fun L : E →L[ℝ] E => L x) (hR.commute hκ hl).eq
  simp only [sub_apply, smul_apply, mul_apply_eq_comp, hc, sub_smul] at h
  simp only [yosida, smul_apply, sub_apply, one_apply_eq_self, map_smul, map_sub, smul_sub]
  rw [sub_eq_sub_iff_add_eq_add] at h ⊢
  rw [← sub_eq_zero] at h ⊢
  rw [← neg_eq_zero, ← h]
  abel

theorem yosida_one_le (x : E) : ‖yosida R 1 x‖ ≤ 2 * ‖x‖ := by
  rw [yosida, one_smul]
  exact (norm_sub_le _ _).trans ((add_le_add_left (hR.apply_le one_pos x) _).trans_eq (two_mul _).symm)

theorem norm_yosida_apply_le {l : ℝ} (hl : 0 < l) (z : E) : ‖yosida R l (R 1 z)‖ ≤ 2 * ‖z‖ := by
  rw [hR.yosida_resolvent one_pos hl]
  exact (hR.apply_le hl _).trans (hR.yosida_one_le z)

/-- `R l → 1` on the range of `R 1`, with a rate. -/
theorem norm_resolvent_sub_le {l : ℝ} (hl : 0 < l) (z : E) : ‖R l (R 1 z) - R 1 z‖ ≤ 2 * ‖z‖ / l := by
  have h : R l (R 1 z) - R 1 z = l⁻¹ • yosida R l (R 1 z) := by
    rw [yosida, smul_apply, inv_smul_smul₀ hl.ne']
    rfl
  rw [h, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hR.norm_yosida_apply_le hl z) (inv_pos.2 hl).le

theorem norm_yosida_sub_le {l : ℝ} (hl : 0 < l) (y : E) : ‖yosida R l (R 1 (R 1 y)) - R 1 (yosida R 1 y)‖ ≤ 4 * ‖y‖ / l := by
  have h : yosida R l (R 1 (R 1 y)) = R l (R 1 (yosida R 1 y)) := by
    rw [hR.yosida_resolvent one_pos hl, hR.yosida_resolvent one_pos one_pos]
  rw [h]
  exact (hR.norm_resolvent_sub_le hl _).trans (div_le_div_of_nonneg_right (by linarith only [hR.yosida_one_le y]) hl.le)

theorem norm_yosida_sq_le {l : ℝ} (hl : 0 < l) (y : E) : ‖yosida R l (yosida R l (R 1 (R 1 y)))‖ ≤ 4 * ‖y‖ := by
  have h : yosida R l (yosida R l (R 1 (R 1 y))) = R l (yosida R l (R 1 (yosida R 1 y))) := by
    rw [hR.yosida_resolvent one_pos hl (R 1 y), hR.yosida_resolvent one_pos one_pos]
    exact congrArg (fun L : E →L[ℝ] E => L _) (hR.commute_yosida hl hl).eq.symm
  rw [h]
  refine (hR.apply_le hl _).trans ((hR.norm_yosida_apply_le hl _).trans ?_)
  linarith only [hR.yosida_one_le y]

/-- Approximation by the range of `(R 1)²`. -/
theorem exists_near (f : E) {δ : ℝ} (hδ : 0 < δ) : ∃ y, ‖f - R 1 (R 1 y)‖ < δ := by
  obtain ⟨y, hy⟩ := hR.dense.exists_dist_lt f hδ
  exact ⟨y, by rwa [← dist_eq_norm]⟩

theorem tendsto_resolvent (f : E) : Tendsto (fun l : ℝ => R l f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨y, hy⟩ := hR.exists_near f (δ := δ / 4) (by positivity)
  refine ⟨4 * (‖R 1 y‖ + 1) / δ, fun l hl => ?_⟩
  have hl₀ : 0 < l := lt_of_lt_of_le (by positivity) hl
  have h₁ := hR.norm_resolvent_sub_le hl₀ (R 1 y)
  have h₂ : 2 * ‖R 1 y‖ / l < δ / 2 := by
    rw [ge_iff_le, div_le_iff₀ hδ] at hl
    rw [div_lt_iff₀ hl₀]
    linarith only [hl]
  have e : R l f - f = R l (f - R 1 (R 1 y)) + (R l (R 1 (R 1 y)) - R 1 (R 1 y)) - (f - R 1 (R 1 y)) := by
    rw [map_sub]
    abel
  rw [dist_eq_norm, e]
  have h₃ := hR.apply_le hl₀ (f - R 1 (R 1 y))
  have h₄ := (norm_sub_le (R l (f - R 1 (R 1 y)) + (R l (R 1 (R 1 y)) - R 1 (R 1 y))) (f - R 1 (R 1 y))).trans (add_le_add_left (norm_add_le _ _) _)
  linarith only [h₁, h₂, h₃, h₄, hy]

variable [CompleteSpace E]

theorem norm_exp_le {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) : ‖exp (t • yosida R l)‖ ≤ 1 := by
  rw [yosida, smul_smul]
  exact norm_exp_sub_one_le (hR.norm_le l hl) (mul_nonneg ht hl.le)

theorem exp_apply_le {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (x : E) : ‖exp (t • yosida R l) x‖ ≤ ‖x‖ := apply_le_of_norm_le_one (hR.norm_exp_le hl ht) x

private theorem norm_exp_sub_exp {l m t : ℝ} (hl : 0 < l) (hm : 0 < m) (ht : 0 ≤ t) (y : E) :
    ‖exp (t • yosida R l) (R 1 (R 1 y)) - exp (t • yosida R m) (R 1 (R 1 y))‖ ≤ t * (4 * ‖y‖ / l + 4 * ‖y‖ / m) := by
  refine (norm_exp_sub_exp_le (hR.yosida_commute hl hm) (fun s hs => hR.norm_exp_le hl hs) (fun s hs => hR.norm_exp_le hm hs) ht _).trans (mul_le_mul_of_nonneg_left ?_ ht)
  rw [← sub_sub_sub_cancel_right _ _ (R 1 (yosida R 1 y))]
  exact (norm_sub_le _ _).trans (add_le_add (hR.norm_yosida_sub_le hl y) (hR.norm_yosida_sub_le hm y))

/-- The limit exists. -/
theorem tendsto_yosidaLimit {t : ℝ} (ht : 0 ≤ t) (f : E) : Tendsto (fun l : ℝ => exp (t • yosida R l) f) atTop (𝓝 (yosidaLimit R t f)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun δ hδ => ?_)
  obtain ⟨y, hy⟩ := hR.exists_near f (δ := δ / 4) (by positivity)
  let N : ℝ := 16 * (t * ‖y‖ + 1) / δ
  have hN : 0 < N := by positivity
  refine ⟨N, fun l hl => ?_⟩
  have hl₀ : 0 < l := hN.trans_le hl
  have h₁ := hR.norm_exp_sub_exp hl₀ hN ht y
  have h₂ : t * (4 * ‖y‖ / l + 4 * ‖y‖ / N) < δ / 2 := by
    have a : 4 * ‖y‖ / l ≤ 4 * ‖y‖ / N := div_le_div_of_nonneg_left (by positivity) hN hl
    have b : t * (4 * ‖y‖ / N) < δ / 4 := by
      rw [← mul_div_assoc, div_lt_iff₀ hN]
      have : δ / 4 * N = 4 * (t * ‖y‖ + 1) := by
        simp only [N]
        field_simp
        norm_num
      rw [this]
      linarith only
    linarith only [mul_le_mul_of_nonneg_left a ht, b]
  have e : exp (t • yosida R l) f - exp (t • yosida R N) f = exp (t • yosida R l) (f - R 1 (R 1 y))
      + (exp (t • yosida R l) (R 1 (R 1 y)) - exp (t • yosida R N) (R 1 (R 1 y))) - exp (t • yosida R N) (f - R 1 (R 1 y)) := by
    rw [map_sub, map_sub]
    abel
  rw [dist_eq_norm, e]
  have h₃ := hR.exp_apply_le hl₀ ht (f - R 1 (R 1 y))
  have h₄ := hR.exp_apply_le hN ht (f - R 1 (R 1 y))
  have h₅ := (norm_sub_le (exp (t • yosida R l) (f - R 1 (R 1 y)) + (exp (t • yosida R l) (R 1 (R 1 y)) - exp (t • yosida R N) (R 1 (R 1 y)))) (exp (t • yosida R N) (f - R 1 (R 1 y)))).trans
    (add_le_add_left (norm_add_le _ _) _)
  linarith only [h₁, h₂, h₃, h₄, h₅, hy]

end IsResolventFamily

end Phi44Eps.Proofs.Semigroup
