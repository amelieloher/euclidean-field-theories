module

public import KPZ.Proofs.Sec08.Resolvent.BlockKernel
public import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.ParticleHeat
import KPZ.Proofs.Sec08.Resolvent.SpatialTime
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import KPZ.Proofs.Weak.SmallTorus.Weight
import KPZ.Proofs.Weak.SmallTorus.SpatialTime

/-!
# Off-diagonal Schur rows

Copy of `lean/KPZ/Proofs/Sec08/Resolvent/OffDiagonal.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.

For (n=3) the two pairs have one common particle. Conditioning on the
difference for the input factor leaves heat time (3s/2) for the other
difference, so its weight can be averaged uniformly.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SmallTorus

private theorem resolvent_shared_particle (e e' : ResolventPair 3) (hne : e ≠ e') :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (e'.1 = (i, j) ∨ e'.1 = (j, i)) ∧ (e.1 = (i, k) ∨ e.1 = (k, i)) := by
  revert e e'
  decide

private theorem resolvent_conditional_weight {D : ℝ} (hD : 0 < D)
    (h : ∀ {d : ℝ}, 0 < d → ∀ {l : ℝ≥0∞}, 1 ≤ l →
      ∀ {s : ℝ}, 0 < s → ∀ x : Plane,
      (∫⁻ u, ENNReal.ofReal (heatKernel (2 * s) u) *
        ENNReal.ofReal (resolventWeight d l (x + u))) ≤
        ENNReal.ofReal (D * (1 + s ^ (-(1 / 2) : ℝ))))
    {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞} (hl : 1 ≤ l) {s : ℝ} (hs : 0 < s) (x z : Plane) :
    (∫⁻ a, ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z)) *
      ENNReal.ofReal (resolventWeight d l (x + a))) ≤
      ENNReal.ofReal ((2 * D) * (1 + s ^ (-(1 / 2) : ℝ))) := by
  let c := (1 / 2 : ℝ) • z
  conv_lhs => rw [← lintegral_add_right_eq_self _ c]
  simp only [show ∀ a : Plane, a + c - (1 / 2 : ℝ) • z = a from fun a => add_sub_cancel_right a c,
    show ∀ a : Plane, x + (a + c) = (x + c) + a from fun _ => by ac_rfl,
    show 3 * s / 2 = 2 * (3 * s / 4) by ring]
  refine (h hd hl (show 0 < 3 * s / 4 by positivity) (x + c)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hsq : Real.sqrt s / 2 ≤ Real.sqrt (3 * s / 4) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (by positivity)]
    linarith
  have hp : (Real.sqrt (3 * s / 4))⁻¹ ≤ 2 * (Real.sqrt s)⁻¹ := by
    calc
      _ ≤ (Real.sqrt s / 2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = _ := by rw [inv_div, div_eq_mul_inv]
  rw [Real.rpow_neg (by positivity : 0 ≤ 3 * s / 4), Real.rpow_neg hs.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  nlinarith only [mul_le_mul_of_nonneg_left hp hD.le, hD.le]

private theorem resolvent_offDiagonal_heat {D : ℝ} (hD : 0 < D)
    (h : ∀ {d : ℝ}, 0 < d → ∀ {l : ℝ≥0∞}, 1 ≤ l →
      ∀ {s : ℝ}, 0 < s → ∀ x : Plane,
      (∫⁻ u, ENNReal.ofReal (heatKernel (2 * s) u) *
        ENNReal.ofReal (resolventWeight d l (x + u))) ≤
        ENNReal.ofReal (D * (1 + s ^ (-(1 / 2) : ℝ))))
    (η : Mollifier) {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞} (hl : 1 ≤ l)
    (hdl : ENNReal.ofReal d ≤ l) {s : ℝ} (hs : 0 < s)
    (x : Fin 3 → Plane) (e e' : ResolventPair 3) (hne : e ≠ e') :
    (∫⁻ y : Fin 3 → Plane, (∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) *
      ((ENNReal.ofReal (pairFactor η d l e' y)) ^ (2 : ℕ) *
        ENNReal.ofReal (resolventWeight d l (y e.1.1 - y e.1.2)))) ≤
      ENNReal.ofReal ((2 * D) * (1 + s ^ (-(1 / 2) : ℝ))) *
        resolventHeatAverage η d l s (x e'.1.1 - x e'.1.2) := by
  obtain ⟨i, j, k, hij, hik, hjk, h₁, h₂⟩ := resolvent_shared_particle e e' hne
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let ρ := periodize l (rescale d η.autocorr)
  let W := resolventWeight d l
  let F : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (W z.2)
  have hρ : Measurable ρ := (resolvent_continuous_periodize_autocorr η hd hl₀).measurable
  have hW : Measurable W := resolventWeight_measurable d l
  have hF : Measurable F :=
    ((hρ.comp measurable_fst).ennreal_ofReal).mul ((hW.comp measurable_snd).ennreal_ofReal)
  have hs₁ (y : Fin 3 → Plane) : ρ (y e'.1.1 - y e'.1.2) = ρ (y i - y j) := by
    rcases h₁ with h₁ | h₁
    · rw [h₁]
    · rw [h₁, show y j - y i = -(y i - y j) by abel]
      exact resolvent_periodize_autocorr_even η d l _
  have hs₂ (y : Fin 3 → Plane) : W (y e.1.1 - y e.1.2) = W (y i - y k) := by
    rcases h₂ with h₂ | h₂
    · rw [h₂]
    · rw [h₂, show y k - y i = -(y i - y k) by abel]
      exact resolventWeight_neg d l _
  have hA : resolventHeatAverage η d l s (x e'.1.1 - x e'.1.2) =
      resolventHeatAverage η d l s (x i - x j) := by
    rcases h₁ with h₁ | h₁
    · rw [h₁]
    · rw [h₁]
      unfold resolventHeatAverage
      conv_lhs => rw [← lintegral_neg_eq_self]
      apply lintegral_congr
      intro y
      change ENNReal.ofReal (heatKernel (2 * s) (-y)) * ENNReal.ofReal (ρ (x j - x i + -y)) =
        ENNReal.ofReal (heatKernel (2 * s) y) * ENNReal.ofReal (ρ (x i - x j + y))
      have he : ρ (-(x i - x j + y)) = ρ (x i - x j + y) :=
        resolvent_periodize_autocorr_even η d l _
      rw [show x j - x i + -y = -(x i - x j + y) by abel, he]
      simp only [heatKernel, norm_neg]
  simp_rw [resolvent_pairFactor_sq η hd hl₀ hdl]
  change (∫⁻ y : Fin 3 → Plane, (∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) *
    (ENNReal.ofReal (ρ (y e'.1.1 - y e'.1.2)) * ENNReal.ofReal (W (y e.1.1 - y e.1.2)))) ≤ _
  simp_rw [hs₁, hs₂]
  rw [hA]
  change (∫⁻ y : Fin 3 → Plane, (∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) *
    F (y i - y j, y i - y k)) ≤ _
  rw [resolvent_particleHeat_triple hs x hij hik hjk hF]
  let C := ENNReal.ofReal ((2 * D) * (1 + s ^ (-(1 / 2) : ℝ)))
  change (∫⁻ z, ∫⁻ a, _) ≤ C * resolventHeatAverage η d l s (x i - x j)
  unfold resolventHeatAverage
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  let P := ENNReal.ofReal (heatKernel (2 * s) z)
  let Q := ENNReal.ofReal (ρ (x i - x j + z))
  have hp₁ : Measurable (fun a : Plane =>
      ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z))) :=
    ENNReal.measurable_ofReal.comp (resolvent_measurable_heatKernel.comp
      ((measurable_const (a := 3 * s / 2)).prodMk
        (measurable_id.sub_const ((1 / 2 : ℝ) • z))))
  have hp₂ : Measurable (fun a : Plane => ENNReal.ofReal (W (x i - x k + a))) :=
    (hW.comp ((measurable_const (a := x i - x k)).add measurable_id)).ennreal_ofReal
  have hm : Measurable (fun a : Plane =>
      ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z)) *
      ENNReal.ofReal (W (x i - x k + a))) := hp₁.mul hp₂
  calc
    _ = (P * Q) * (∫⁻ a, ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z)) *
         ENNReal.ofReal (W (x i - x k + a))) := by
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr
      intro a
      unfold F
      dsimp only [P, Q]
      ac_rfl
    _ ≤ (P * Q) * C := mul_le_mul' le_rfl (resolvent_conditional_weight hD h hd hl hs _ _)
    _ = _ := by change _ = C * (P * Q); ac_rfl

public theorem resolvent_offDiagonal_row (η : Mollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → ∀ {l : ℝ≥0∞}, 1 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ {lam : ℝ}, 1 ≤ lam → ∀ (e e' : ResolventPair 3), e ≠ e' → ∀ x : Fin 3 → Plane,
      (∫⁻ y, freeResolventKernel lam x y *
        ((ENNReal.ofReal (pairFactor η d l e' y)) ^ (2 : ℕ) *
          ENNReal.ofReal (resolventWeight d l (y e.1.1 - y e.1.2)))) ≤
        ENNReal.ofReal C * ENNReal.ofReal (resolventWeight d l (x e'.1.1 - x e'.1.2)) := by
  obtain ⟨D, hD, hheat⟩ := resolvent_average_weight
  obtain ⟨A, hA, htime⟩ := resolventHeatAverage_weight η
  refine ⟨2 * D * A, by positivity, ?_⟩
  intro d hd l hl hdl lam hlam e e' hne x
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let z := x e'.1.1 - x e'.1.2
  have hW : Measurable (fun y : Fin 3 → Plane =>
      ENNReal.ofReal (resolventWeight d l (y e.1.1 - y e.1.2))) :=
    ((resolventWeight_measurable d l).comp
      ((measurable_pi_apply e.1.1).sub (measurable_pi_apply e.1.2))).ennreal_ofReal
  have hF : Measurable (fun y : Fin 3 → Plane =>
      (ENNReal.ofReal (pairFactor η d l e' y)) ^ (2 : ℕ) *
        ENNReal.ofReal (resolventWeight d l (y e.1.1 - y e.1.2))) :=
    ((resolvent_measurable_pairFactor η hd hl₀ e').pow_const (2 : ℕ)).mul hW
  rw [resolvent_freeResolvent_row lam x hF]
  calc
    _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (2 * D) *
        (ENNReal.ofReal (Real.exp (-s) * (1 + s ^ (-(1 / 2) : ℝ))) *
          resolventHeatAverage η d l s z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hh := resolvent_offDiagonal_heat hD hheat η hd hl hdl hs x e e' hne
      have he : Real.exp (-lam * s) ≤ Real.exp (-s) := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul]
        exact neg_le_neg (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam hs.le)
      have hp : 0 ≤ 1 + s ^ (-(1 / 2) : ℝ) := by
        linarith only [Real.rpow_nonneg hs.le (-(1 / 2) : ℝ)]
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal he) hh).trans_eq ?_
      rw [ENNReal.ofReal_mul (show 0 ≤ 2 * D by positivity),
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      ac_rfl
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (show 0 ≤ 2 * D by positivity)]
      have h := htime hd hl hdl z
      rw [ENNReal.ofReal_mul hA.le] at h
      rw [mul_assoc]
      exact mul_le_mul' le_rfl h

end KPZ.SmallTorus
