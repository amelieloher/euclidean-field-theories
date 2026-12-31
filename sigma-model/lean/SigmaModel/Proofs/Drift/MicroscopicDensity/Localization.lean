module

public import SigmaModel.Statements.Drift.MeanDirection
public import SigmaModel.Proofs.Bg.Lattice.Green.TorusGreen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Localization for DriftMicroscopicDensity, L2499–L2507 -/

public section

open Finset Matrix MeasureTheory Set
open SigmaModel.Bg SigmaModel.Bg.TorusGreenLemmas
open scoped Matrix RealInnerProductSpace

namespace SigmaModel.DriftMicroDensity

noncomputable section

variable {s n : ℕ} [NeZero s]

@[expose] def spinEnergy (q : Site s s → Amb n) : ℝ :=
  (∑ x, ∑ i : Fin 2, ‖q (x + step s s i) - q x‖ ^ 2) / 2

theorem continuous_spinEnergy : Continuous (spinEnergy (s := s) (n := n)) := by
  unfold spinEnergy
  fun_prop

private theorem spinEnergy_nonneg (q : Site s s → Amb n) : 0 ≤ spinEnergy q := by
  unfold spinEnergy
  positivity

theorem torusEnergy_eq_spinEnergy (β : ℝ) (q : Config (Site s s) n) :
    torusEnergy β q = β * spinEnergy (fun x => (q x : Amb n)) := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ, bondEnergy, spinEnergy]
  rw [sum_comm]
  rw [show β * ((∑ x : Site s s, ∑ i : Fin 2,
      ‖(q (x + step s s i) : Amb n) - (q x : Amb n)‖ ^ 2) / 2) =
      (β / 2) * ∑ x : Site s s, ∑ i : Fin 2,
      ‖(q (x + step s s i) : Amb n) - (q x : Amb n)‖ ^ 2 by ring]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [norm_sub_rev (q x : Amb n) (q (x + step s s i) : Amb n)]

private theorem coordinate_constant {f : Site s s → ℝ}
    (hf : ∀ x i, f (x + step s s i) = f x) :
    ∀ x, f x = ((s : ℝ) * s)⁻¹ * ∑ y, f y := by
  let D := siteGradient s s
  have hD : D *ᵥ f = 0 := by
    funext x
    rw [gradient_apply, hf, sub_self]
    rfl
  have h := congrArg (fun u => (greenMatrix * Dᵀ) *ᵥ u) hD
  rw [mulVec_mulVec, Matrix.mul_assoc, greenMatrix_laplacian, Matrix.mulVec_zero,
    sub_mulVec, one_mulVec, sub_eq_zero] at h
  intro x
  have hx := congrFun h x
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, ← mul_sum] using hx

private theorem alignment_of_energy_zero (q : Site s s → Amb n) (hq : spinEnergy q = 0) :
    ∀ x, q x = q 0 := by
  have hs : (∑ x, ∑ i : Fin 2, ‖q (x + step s s i) - q x‖ ^ 2) = 0 := by
    unfold spinEnergy at hq
    linarith
  have hb (x : Site s s) (i : Fin 2) : q (x + step s s i) = q x := by
    have h₁ := single_le_sum (f := fun y : Site s s =>
      ∑ j : Fin 2, ‖q (y + step s s j) - q y‖ ^ 2)
      (fun y _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ x)
    have h₂ := single_le_sum (f := fun j : Fin 2 =>
      ‖q (x + step s s j) - q x‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    rw [hs] at h₁
    have h₃ : ‖q (x + step s s i) - q x‖ = 0 := by
      nlinarith [h₂.trans h₁]
    exact sub_eq_zero.mp (norm_eq_zero.mp h₃)
  intro x
  apply WithLp.ofLp_injective
  funext j
  let f (x : Site s s) := (q x).ofLp j
  have hf := coordinate_constant (f := f) (fun y i =>
    congrArg (fun u : Amb n => u.ofLp j) (hb y i))
  exact (hf x).trans (hf 0).symm

@[expose] def nearMean (a : ℝ) (q : Site s s → Amb n) : Prop :=
  ∀ x, a * ‖∑ y, q y‖ < ⟪∑ y, q y, q x⟫

private theorem open_nearMean (a : ℝ) : IsOpen {q : Site s s → Amb n | nearMean a q} := by
  have he : {q : Site s s → Amb n | nearMean a q} =
      ⋂ x : Site s s, {q | a * ‖∑ y, q y‖ < ⟪∑ y, q y, q x⟫} := by
    ext q
    simp [nearMean]
  rw [he]
  exact isOpen_iInter_of_finite fun x => isOpen_lt (by fun_prop) (by fun_prop)

theorem nearMean_rotate (a : ℝ) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Site s s → Amb n) :
    nearMean a (fun x => g (q x)) ↔ nearMean a q := by
  have hg : (∑ y, g (q y)) = g (∑ y, q y) := (map_sum g q univ).symm
  simp only [nearMean, hg, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]

private theorem nearMean_aligned {a : ℝ} (ha : a < 1) (q : Site s s → Amb n)
    (h : ∀ x, q x = q 0) (hn : ‖q 0‖ = 1) : nearMean a q := by
  have hsum : ∑ y, q y = (Fintype.card (Site s s) : ℝ) • q 0 := by
    rw [show (fun y => q y) = (fun _ => q 0) from funext h]
    rw [sum_const, card_univ, Nat.cast_smul_eq_nsmul ℝ]
  have hp : (0 : ℝ) < Fintype.card (Site s s) := by positivity
  intro x
  rw [hsum, h x, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    Real.norm_eq_abs, abs_of_pos hp]
  simpa only [mul_one, one_pow] using mul_lt_of_lt_one_left hp ha

private theorem energy_gap {a : ℝ} (ha : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Config (Site s s) n,
      ¬nearMean a (fun x => (q x : Amb n)) → δ ≤ spinEnergy (fun x => (q x : Amb n)) := by
  let S := {q : Config (Site s s) n | ¬nearMean a (fun x => (q x : Amb n))}
  have hc : Continuous (fun (q : Config (Site s s) n) x => (q x : Amb n)) := by fun_prop
  have hk : IsCompact S :=
    ((open_nearMean a).preimage hc).isClosed_compl.isCompact
  by_cases hs : S.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hk.exists_isMinOn hs (continuous_spinEnergy.comp hc).continuousOn
    let δ := spinEnergy (fun x => (q x : Amb n))
    refine ⟨δ, lt_of_le_of_ne (spinEnergy_nonneg _) ?_, fun r hr => hmin hr⟩
    intro hzero
    exact hq (nearMean_aligned ha _ (alignment_of_energy_zero _ hzero.symm)
      (by simpa only [Metric.mem_sphere, dist_zero_right] using (q 0).property))
  · exact ⟨1, one_pos, fun q hq => (hs ⟨q, hq⟩).elim⟩

@[expose] def localWeight (a t : ℝ) (q : Site s s → Amb n) : ℝ :=
  open Classical in if nearMean a q then Real.exp (-(t⁻¹ * spinEnergy q)) else 0

theorem measurable_localWeight (a t : ℝ) : Measurable (localWeight (s := s) (n := n) a t) := by
  exact Measurable.ite ((open_nearMean a).measurableSet)
    (Real.continuous_exp.comp (continuous_const.mul continuous_spinEnergy).neg).measurable
    measurable_const

theorem localWeight_bound (a : ℝ) {t : ℝ} (ht : 0 < t) (q : Site s s → Amb n) :
    |localWeight a t q| ≤ 1 := by
  unfold localWeight
  split
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr ht.le)
      (spinEnergy_nonneg _)))
  · simp

theorem localWeight_rotate (a t : ℝ) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Site s s → Amb n) :
    localWeight a t (fun x => g (q x)) = localWeight a t q := by
  have he : spinEnergy (fun x => g (q x)) = spinEnergy q := by
    simp only [spinEnergy, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [localWeight, localWeight, nearMean_rotate, he]

theorem localWeight_hemisphere {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (q : Site s s → Amb n)
    (h : ∃ x, ⟪∑ y, q y, q x⟫ ≤ 0) : localWeight a t q = 0 := by
  obtain ⟨x, hx⟩ := h
  rw [localWeight, ite_eq_right]
  intro h
  exact (not_lt_of_ge (hx.trans (mul_nonneg ha (norm_nonneg _)))) (h x)

theorem localization_error {a : ℝ} (ha : a < 1) (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t →
      |partitionFn t⁻¹ s s n -
        (∫ q : Config (Site s s) n, localWeight a t (fun x => (q x : Amb n))
          ∂productUnif (Site s s) n)| ≤ Real.exp (-(δ / t)) := by
  obtain ⟨δ, hδ, hgap⟩ := energy_gap (s := s) (n := n) ha
  refine ⟨δ, hδ, fun t ht => ?_⟩
  let μ := productUnif (Site s s) n
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [productUnif]
    infer_instance
  let E (q : Config (Site s s) n) := Real.exp (-torusEnergy t⁻¹ q)
  let W (q : Config (Site s s) n) := localWeight a t (fun x => (q x : Amb n))
  have hc : Continuous (fun (q : Config (Site s s) n) x => (q x : Amb n)) := by fun_prop
  have he (q : Config (Site s s) n) :
      E q = Real.exp (-(t⁻¹ * spinEnergy (fun x => (q x : Amb n)))) := by
    dsimp only [E]
    rw [torusEnergy_eq_spinEnergy]
  have hEc : Continuous E := by
    rw [show E = fun q => Real.exp (-(t⁻¹ * spinEnergy (fun x => (q x : Amb n)))) from funext he]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_spinEnergy.comp hc)).neg
  have hE : Integrable E μ := (integrable_const (1 : ℝ)).mono'
    hEc.measurable.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [he, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr ht.le)
        (spinEnergy_nonneg _))))
  have hW : Integrable W μ := (integrable_const (1 : ℝ)).mono'
    ((measurable_localWeight a t).comp hc.measurable).aestronglyMeasurable
    (ae_of_all _ fun q => Real.norm_eq_abs _ ▸ localWeight_bound a ht _)
  change |(∫ q, E q ∂μ) - ∫ q, W q ∂μ| ≤ _
  rw [← integral_sub hE hW, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ : Config (Site s s) n, Real.exp (-(δ / t)) ∂μ := by
      apply norm_integral_le_of_norm_le (integrable_const _)
      apply ae_of_all
      intro q
      change ‖E q - W q‖ ≤ _
      rw [he]
      dsimp only [W, localWeight]
      split_ifs with h
      · simpa only [sub_self, norm_zero] using (Real.exp_pos (-(δ / t))).le
      · rw [sub_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        rw [div_eq_inv_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (hgap q h) (inv_nonneg.mpr ht.le))
    _ = _ := by simp

end

end SigmaModel.DriftMicroDensity
