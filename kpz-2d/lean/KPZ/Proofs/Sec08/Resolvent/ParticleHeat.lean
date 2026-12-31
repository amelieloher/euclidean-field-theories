module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import KPZ.Proofs.Sec08.Resolvent.Differences
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import Mathlib.MeasureTheory.Group.LIntegral
import KPZ.Proofs.Common.GaussianKernels

/-!
# Projection of the free evolution onto particle differences

The projection formulas are used for the diagonal and off-diagonal blocks
of the resolvent in Step 2 of the proof of Lemma 8.4.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem resolvent_lintegral_fin_two {F : (Fin 2 → Plane) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ u : Plane, ∫⁻ v : Plane, F ![u, v] := by
  let e : (Fin 2 → Plane) ≃ᵐ Plane × Plane := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow Plane
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding F]
  change (∫⁻ z : Plane × Plane, F ![z.1, z.2]) = _
  exact lintegral_prod _ (hF.comp e.symm.measurable).aemeasurable

private theorem resolvent_lintegral_fin_three {F : (Fin 3 → Plane) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ u : Plane, ∫⁻ v : Plane, ∫⁻ w : Plane, F ![u, v, w] := by
  let e : (Fin 3 → Plane) ≃ᵐ Plane × (Fin 2 → Plane) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Plane) 0
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding F]
  have hm₀ : Measurable (fun z => F (e.symm z)) := hF.comp e.symm.measurable
  change (∫⁻ z, F (e.symm z) ∂(volume : Measure Plane).prod volume) = _
  rw [lintegral_prod _ hm₀.aemeasurable]
  apply lintegral_congr
  intro u
  have hm' : Measurable (fun v => F (e.symm (u, v))) :=
    hF.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ v : Fin 2 → Plane, F (e.symm (u, v))) = _
  rw [resolvent_lintegral_fin_two hm']
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro w
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem resolvent_lintegral_perm {n : ℕ} (e : Fin n ≃ Fin n)
    (F : (Fin n → Plane) → ℝ≥0∞) :
    (∫⁻ z, F z) = ∫⁻ z : Fin n → Plane, F (fun i => z (e.symm i)) := by
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : Fin n => Plane) e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Plane) e).measurableEmbedding F]
  apply lintegral_congr
  intro z
  congr 1
  funext i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

public theorem resolvent_lintegral_particle_heat {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : Fin n → Plane) :
    (∫⁻ y : Fin n → Plane, ∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) = 1 := by
  let p : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (heatKernel s z)
  have hp : Measurable p := KPZ.measurable_ofReal_heatKernel s
  change (∫⁻ y : Fin n → Plane, ∏ i, p (y i - x i)) = _
  conv_lhs => rw [← lintegral_add_right_eq_self _ x]
  simp only [Pi.add_apply, add_sub_cancel_right]
  clear x
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one]
    exact Measure.pi_empty_univ _
  | succ n ih =>
    let e : (Fin (n + 1) → Plane) ≃ᵐ Plane × (Fin n → Plane) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0
    have hm : Measurable (fun y : Fin (n + 1) → Plane => ∏ i, p (y i)) :=
      Finset.measurable_prod _ fun i _ => hp.comp (measurable_pi_apply i)
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hm₀ : Measurable (fun z => ∏ i, p (e.symm z i)) := hm.comp e.symm.measurable
    change (∫⁻ z, ∏ i, p (e.symm z i) ∂(volume : Measure Plane).prod volume) = _
    rw [lintegral_prod _ hm₀.aemeasurable]
    simp_rw [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero]
    change (∫⁻ u : Plane, ∫⁻ y : Fin n → Plane, p u * (∏ i, p (y i))) = _
    have hm' : Measurable (fun y : Fin n → Plane => ∏ i, p (y i)) :=
      Finset.measurable_prod _ fun i _ => hp.comp (measurable_pi_apply i)
    simp_rw [lintegral_const_mul _ hm', ih, mul_one]
    exact resolvent_lintegral_heatKernel hs

private theorem resolvent_fin_two_first {i j : Fin 2} (hij : i ≠ j) :
    ∃ e : Fin 2 ≃ Fin 2, e 0 = i ∧ e 1 = j := by
  let f : Fin 2 → Fin 2 := ![i, j]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩, rfl, rfl⟩

private theorem resolvent_fin_three_first {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Fin 3 ≃ Fin 3, e 0 = i ∧ e 1 = j ∧ e 2 = k := by
  let f : Fin 3 → Fin 3 := ![i, j, k]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩, rfl, rfl, rfl⟩

public theorem resolvent_particleHeat_triple {s : ℝ} (hs : 0 < s)
    (x : Fin 3 → Plane) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : Fin 3 → Plane, (∏ i', ENNReal.ofReal (heatKernel s (y i' - x i'))) *
      F (y i - y j, y i - y k)) =
      ∫⁻ z, ∫⁻ a, ENNReal.ofReal (heatKernel (2 * s) z) *
        ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z)) *
          F (x i - x j + z, x i - x k + a) := by
  let p : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (heatKernel s z)
  have hp : Measurable p := KPZ.measurable_ofReal_heatKernel s
  change (∫⁻ y : Fin 3 → Plane, (∏ h, p (y h - x h)) * F (y i - y j, y i - y k)) = _
  rw [← lintegral_add_right_eq_self _ x]
  simp only [Pi.add_apply, add_sub_cancel_right]
  let G : Plane × Plane → ℝ≥0∞ := fun z => F (x i - x j + z.1, x i - x k + z.2)
  have hG : Measurable G := hF.comp
    ((measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd))
  have ha (y : Fin 3 → Plane) : F (y i + x i - (y j + x j), y i + x i - (y k + x k)) =
      G (y i - y j, y i - y k) := by
    unfold G
    congr 2 <;> simp only [sub_eq_add_neg, neg_add_rev] <;> ac_rfl
  simp_rw [ha]
  obtain ⟨e, he₀, he₁, he₂⟩ := resolvent_fin_three_first hij hik hjk
  rw [resolvent_lintegral_perm e]
  have hprod (y : Fin 3 → Plane) : (∏ h, p (y (e.symm h))) = ∏ h, p (y h) :=
    e.symm.prod_comp (fun h => p (y h))
  have h₀ : e.symm i = 0 := e.symm_apply_eq.mpr he₀.symm
  have h₁ : e.symm j = 1 := e.symm_apply_eq.mpr he₁.symm
  have h₂ : e.symm k = 2 := e.symm_apply_eq.mpr he₂.symm
  simp_rw [hprod, h₀, h₁, h₂]
  have hm : Measurable (fun y : Fin 3 → Plane => (∏ h, p (y h)) * G (y 0 - y 1, y 0 - y 2)) := by
    apply Measurable.mul
    · exact Finset.measurable_prod _ fun i _ => hp.comp (measurable_pi_apply i)
    · exact hG.comp (((measurable_pi_apply 0).sub (measurable_pi_apply 1)).prodMk
        ((measurable_pi_apply 0).sub (measurable_pi_apply 2)))
  rw [resolvent_lintegral_fin_three hm]
  simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] using resolvent_three_differences hs hG

public theorem resolvent_particleHeat_pair {s : ℝ} (hs : 0 < s) {n : ℕ}
    (hn : n = 2 ∨ n = 3) (x : Fin n → Plane) {i j : Fin n} (hij : i ≠ j)
    {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : Fin n → Plane, (∏ h, ENNReal.ofReal (heatKernel s (y h - x h))) *
      F (y i - y j)) =
      ∫⁻ z, ENNReal.ofReal (heatKernel (2 * s) z) * F (x i - x j + z) := by
  rcases hn with rfl | rfl
  · let p : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (heatKernel s z)
    have hp : Measurable p := KPZ.measurable_ofReal_heatKernel s
    change (∫⁻ y : Fin 2 → Plane, (∏ h, p (y h - x h)) * F (y i - y j)) = _
    rw [← lintegral_add_right_eq_self _ x]
    simp only [Pi.add_apply, add_sub_cancel_right]
    let G : Plane → ℝ≥0∞ := fun z => F (x i - x j + z)
    have hG : Measurable G := hF.comp (measurable_const.add measurable_id)
    have ha (y : Fin 2 → Plane) : F (y i + x i - (y j + x j)) = G (y i - y j) := by
      unfold G
      congr 1
      simp only [sub_eq_add_neg, neg_add_rev]
      ac_rfl
    simp_rw [ha]
    obtain ⟨e, he₀, he₁⟩ := resolvent_fin_two_first hij
    rw [resolvent_lintegral_perm e]
    have hprod (y : Fin 2 → Plane) : (∏ h, p (y (e.symm h))) = ∏ h, p (y h) :=
      e.symm.prod_comp (fun h => p (y h))
    have h₀ : e.symm i = 0 := e.symm_apply_eq.mpr he₀.symm
    have h₁ : e.symm j = 1 := e.symm_apply_eq.mpr he₁.symm
    simp_rw [hprod, h₀, h₁]
    have hm : Measurable (fun y : Fin 2 → Plane => (∏ h, p (y h)) * G (y 0 - y 1)) := by
      apply Measurable.mul
      · exact Finset.measurable_prod _ fun i _ => hp.comp (measurable_pi_apply i)
      · exact hG.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
    rw [resolvent_lintegral_fin_two hm]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using resolvent_two_differences hs hG
  · have hex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide +revert
    obtain ⟨k, hki, hkj⟩ := hex
    have h := resolvent_particleHeat_triple hs x hij hki.symm hkj.symm
      (hF.comp (measurable_fst : Measurable (Prod.fst : Plane × Plane → Plane)))
    refine h.trans (lintegral_congr fun z => ?_)
    have hm : Measurable (fun a =>
        ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z))) :=
      (KPZ.measurable_ofReal_heatKernel (3 * s / 2)).comp (measurable_id.sub_const _)
    change (∫⁻ a, ENNReal.ofReal (heatKernel (2 * s) z) *
      ENNReal.ofReal (heatKernel (3 * s / 2) (a - (1 / 2 : ℝ) • z)) *
      F (x i - x j + z)) = _
    simp_rw [mul_right_comm _ _ (F _)]
    rw [lintegral_const_mul _ hm]
    change _ * (∫⁻ a, ENNReal.ofReal (heatKernel (3 * s / 2) (a + -((1 / 2 : ℝ) • z)))) = _
    rw [lintegral_add_right_eq_self (fun a => ENNReal.ofReal (heatKernel (3 * s / 2) a))
      (-((1 / 2 : ℝ) • z)), resolvent_lintegral_heatKernel (by positivity : 0 < 3 * s / 2),
      mul_one]

end KPZ
