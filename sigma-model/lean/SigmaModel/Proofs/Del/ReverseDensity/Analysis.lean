module

public import SigmaModel.Defs.Compact.Energy
import SigmaModel.Proofs.Compact.LocalCentres.Pullback
import SigmaModel.Proofs.Stiff.RegularAgreement.Jets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Analytic estimates for u.del.reverseDensity (P2:L3776–3796)
The normalisation of vectors is Lipschitz, a regular energy is Lipschitz in the
sum of the spin distances, and a logarithmic width beats a polynomial volume.
-/

public section

open SigmaModel.Compact


namespace SigmaModel.DelReverseDensity

variable {n : ℕ}

theorem norm_hat_sub_le {u w : Amb n} (hu : 1 / 2 ≤ ‖u‖) (hw : 1 / 2 ≤ ‖w‖) :
    ‖hat u - hat w‖ ≤ 4 * ‖u - w‖ := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have h : hat u - hat w = ‖u‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • w := by
    unfold hat; module
  have h1 : ‖‖u‖⁻¹ • (u - w)‖ = ‖u‖⁻¹ * ‖u - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(‖u‖⁻¹ - ‖w‖⁻¹) • w‖ ≤ ‖u‖⁻¹ * ‖u - w‖ := by
    have he : ‖u‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖u‖) / (‖u‖ * ‖w‖) := by
      field_simp
    rw [norm_smul, he, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hu0 hw0),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hw0.ne', div_eq_inv_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
  have h3 : ‖u‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hu0 two_pos]; linarith
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (u - w))
  linarith

theorem norm_hat_sub_unit_le {q v : Amb n} (hq : ‖q‖ = 1) (h : ‖v - q‖ ≤ 1 / 2) :
    ‖hat v - q‖ ≤ 2 * ‖v - q‖ := by
  have h1 := abs_norm_sub_norm_le v q
  rw [hq] at h1
  have hv : 0 < ‖v‖ := by
    have := (abs_le.1 (h1.trans h)).1
    linarith
  have h2 : hat v - v = (‖v‖⁻¹ - 1) • v := by unfold hat; module
  have h3 : ‖hat v - v‖ = |1 - ‖v‖| := by
    rw [h2, norm_smul, Real.norm_eq_abs]
    conv_lhs => arg 2; rw [← abs_of_pos hv]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ hv.ne', one_mul]
  calc ‖hat v - q‖ ≤ ‖hat v - v‖ + ‖v - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖v - q‖ + ‖v - q‖ := by
        rw [h3, abs_sub_comm]; exact add_le_add h1 le_rfl
    _ = _ := by ring

/-- A function of spins with bounded single-site jets on a set of configurations is
Lipschitz along segments whose normalisation stays in that set. -/
theorem abs_sub_le_of_jet {X : Type*} [Fintype X] [DecidableEq X]
    (U : Config X n → ℝ) (D : Set (Config X n)) (hD : IsOpen D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (q q' : Config X n) (hclose : ∀ x, ‖(q x : Amb n) - q' x‖ ≤ 1 / 2)
    (hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Config X n,
      (∀ x, (u x : Amb n) = hat ((1 - t) • (q x : Amb n) + t • (q' x : Amb n))) → u ∈ D)
    (M : ℝ) (hM : 0 ≤ M)
    (hjet : ∀ u ∈ D, ∀ x (v : Amb n), ‖v‖ ≤ 1 → |jet U u ![x] ![v]| ≤ M) :
    |U q - U q'| ≤ 2 * M * ∑ x, ‖(q x : Amb n) - q' x‖ := by
  classical
  set a : X → Amb n := fun x => (q x : Amb n) with ha
  set e : X → Amb n := fun x => (q' x : Amb n) - q x with he
  set F := normalizedExtension U with hF
  have hline : ∀ (t : ℝ) x, a x + t • e x = (1 - t) • (q x : Amb n) + t • (q' x : Amb n) := by
    intro t x; simp only [ha, he]; module
  have hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, 1 / 2 ≤ ‖a x + t • e x‖ := by
    intro t ht x
    have h1 : ‖t • e x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1, he]
      have := hclose x
      rw [norm_sub_rev] at this
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ht.2) this
    have h2 := norm_sub_le_norm_add (a x) (t • e x)
    have h3 : ‖a x‖ = 1 := norm_eq_of_mem_sphere (q x)
    linarith
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ u : Config X n, u ∈ D ∧
      (∀ x, (u x : Amb n) = hat (a x + t • e x)) ∧ a + t • e ∈ ambientChart D := by
    intro t ht
    have hne : ∀ x, (a + t • e) x ≠ 0 := by
      intro x h
      have := hnorm t ht x
      rw [show a x + t • e x = (a + t • e) x from rfl, h, norm_zero] at this
      linarith
    have hu := hpath t ht (fun x => unitSpin ((a + t • e) x) (hne x)) (fun x => by
      rw [← hline]; rfl)
    exact ⟨fun x => unitSpin ((a + t • e) x) (hne x), hu, fun x => rfl, hne, hu⟩
  have hopen := CompactLocalCentres.isOpen_ambientChart D hD
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => F (a + s • e)) (fderiv ℝ F (a + t • e) e) t := by
    intro t ht
    obtain ⟨-, -, -, hm⟩ := hmem t ht
    have hd : DifferentiableAt ℝ F (a + t • e) :=
      (hU.contDiffAt (hopen.mem_nhds hm)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => a + s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add a
    exact hd.hasFDerivAt.comp_hasDerivAt t hl
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ F (a + t • e) e‖ ≤ 2 * M * ∑ x, ‖(q x : Amb n) - q' x‖ := by
    intro t ht
    obtain ⟨u, hu, huv, -⟩ := hmem t ht
    set c : X → ℝ := fun x => ‖a x + t • e x‖⁻¹ with hc
    have hcpos : ∀ x, 0 < c x := fun x => by
      have := hnorm t ht x
      exact inv_pos.2 (by linarith)
    have hscale : fderiv ℝ F (a + t • e) e =
        fderiv ℝ F (fun x => (u x : Amb n)) (fun x => c x • e x) := by
      have h := RegularAgreement.iteratedFDeriv_normalizedExtension_smul U hcpos (a + t • e)
        (m := 1) (fun _ => e)
      simp only [iteratedFDeriv_one_apply, ← hF] at h
      have huv' : (fun x => (u x : Amb n)) = fun x => c x • (a + t • e) x := funext huv
      rw [huv']; exact h
    have hsum : (fun x => c x • e x) = ∑ x, Pi.single x (c x • e x) :=
      (Finset.univ_sum_single _).symm
    have hsingle : ∀ x, ‖fderiv ℝ F (fun x => (u x : Amb n)) (Pi.single x (c x • e x))‖ ≤
        2 * M * ‖(q x : Amb n) - q' x‖ := by
      intro x
      set w := c x • e x with hw
      have hwn : ‖w‖ ≤ 2 * ‖(q x : Amb n) - q' x‖ := by
        have hc2 : c x ≤ 2 := by
          have := hnorm t ht x
          rw [hc]
          exact (inv_le_comm₀ (by linarith) two_pos).2 (by linarith)
        rw [hw, norm_smul, Real.norm_of_nonneg (hcpos x).le, he, norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
      by_cases h0 : w = 0
      · rw [h0, Pi.single_zero, map_zero, norm_zero]; positivity
      have hwpos : 0 < ‖w‖ := norm_pos_iff.2 h0
      set v := ‖w‖⁻¹ • w with hv
      have hv1 : ‖v‖ ≤ 1 := by
        rw [hv, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hwpos.ne']
      have hwv : w = ‖w‖ • v := by
        rw [hv, smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul]
      have hj := hjet u hu x v hv1
      have hjv : jet U u ![x] ![v] = fderiv ℝ F (fun x => (u x : Amb n)) (Pi.single x v) := by
        unfold jet
        rw [iteratedFDeriv_one_apply]
        rfl
      rw [hwv, Pi.single_smul, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg w),
        ← hjv, Real.norm_eq_abs]
      calc _ ≤ (2 * ‖(q x : Amb n) - q' x‖) * M :=
            mul_le_mul hwn hj (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [hscale, hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hsingle x
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hder t ht).hasDerivWithinAt) hbound
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have h0 : F (a + (0 : ℝ) • e) = U q := by
    rw [zero_smul, add_zero]
    exact CompactLocalCentres.normalizedExtension_coe U q
  have h1 : F (a + (1 : ℝ) • e) = U q' := by
    have : a + (1 : ℝ) • e = fun x => (q' x : Amb n) := by
      funext x; simp [ha, he]
    rw [this]
    exact CompactLocalCentres.normalizedExtension_coe U q'
  rw [h0, h1, sub_zero, norm_one, mul_one, Real.norm_eq_abs, abs_sub_comm] at hmv
  exact hmv

/-- The quadratic part is Lipschitz with the largest absolute row sum. -/
theorem abs_spinQuadratic_sub_le {X : Type*} [Fintype X] (K : Matrix X X ℝ)
    (hK : K.transpose = K) (S : ℝ) (hS : ∀ x, ∑ y, |K x y| ≤ S) (q q' : Config X n) :
    |spinQuadratic K q - spinQuadratic K q'| ≤ S * ∑ x, ‖(q x : Amb n) - q' x‖ := by
  set d : X → ℝ := fun x => ‖(q x : Amb n) - q' x‖ with hd
  have hsym : ∀ x y, K x y = K y x := fun x y => by
    conv_lhs => rw [← hK]
    rfl
  have hpt : ∀ x y, |K x y * inner ℝ (q x : Amb n) (q y) - K x y * inner ℝ (q' x : Amb n) (q' y)|
      ≤ |K x y| * d x + |K x y| * d y := by
    intro x y
    have h : inner ℝ (q x : Amb n) (q y) - inner ℝ (q' x : Amb n) (q' y) =
        inner ℝ ((q x : Amb n) - q' x) (q y : Amb n) +
          inner ℝ (q' x : Amb n) ((q y : Amb n) - q' y) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [← mul_sub, abs_mul, ← mul_add, h]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_eq_of_mem_sphere (q y), mul_one]
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_eq_of_mem_sphere (q' x), one_mul]
  have h1 : ∑ x, ∑ y, |K x y| * d x ≤ S * ∑ x, d x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hS x) (norm_nonneg _)
  have h2 : ∑ x, ∑ y, |K x y| * d y ≤ S * ∑ x, d x := by
    rw [Finset.sum_comm]
    refine le_of_eq_of_le ?_ h1
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hsym]
  unfold spinQuadratic
  rw [← sub_div, abs_div, abs_two, div_le_iff₀ two_pos, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h3 : ∑ x, |∑ y, K x y * inner ℝ (q x : Amb n) (q y) -
        ∑ y, K x y * inner ℝ (q' x : Amb n) (q' y)| ≤
      ∑ x, ∑ y, (|K x y| * d x + |K x y| * d y) := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hpt x y)
  refine h3.trans ?_
  simp only [Finset.sum_add_distrib]
  linarith

/-- A logarithmic width beats a quadratic volume and every accuracy. -/
theorem exists_width {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ C₀ : ℝ, N ≤ C₀ → ∀ a eps acc w : ℝ, 1 ≤ a → 0 < eps → eps ≤ 1 →
      0 < acc → acc ≤ 1 → C₀ * (1 + Real.log ((2 + a) / (eps * acc))) ≤ w →
      a * (4 * w + 1)^2 * Real.exp (-κ * w) ≤ δ * eps * acc := by
  set K := (max (16 / κ) 1)^2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max (max (4 / κ) (2 * Real.log (K / δ) / κ)) 0, ?_⟩
  intro C₀ hC a eps acc w ha heps heps1 hacc hacc1 hw
  have hC0 : 0 ≤ C₀ := (le_max_right _ _).trans hC
  have hC4 : 4 ≤ κ * C₀ := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hC)
    rw [div_le_iff₀ hκ] at this
    linarith
  have hCK : Real.log (K / δ) ≤ κ * C₀ / 2 := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hC)
    rw [div_le_iff₀ hκ] at this
    linarith
  set X := (2 + a) / (eps * acc) with hX
  have hea : 0 < eps * acc := mul_pos heps hacc
  have hea1 : eps * acc ≤ 1 := (mul_le_mul heps1 hacc1 hacc.le zero_le_one).trans (one_mul _).le
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hea]; linarith
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hw0 : 0 ≤ w := le_trans (mul_nonneg hC0 (by linarith)) hw
  -- the polynomial is absorbed by half of the exponential
  have hpoly : (4 * w + 1)^2 ≤ K * Real.exp (κ * w / 2) := by
    have h1 : 4 * w + 1 ≤ max (16 / κ) 1 * (1 + κ * w / 4) := by
      have h2 : 16 / κ * (κ * w / 4) = 4 * w := by field_simp; ring
      have h3 : 4 * w ≤ max (16 / κ) 1 * (κ * w / 4) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h4 := le_max_right (16 / κ) 1
      nlinarith
    have h5 : 4 * w + 1 ≤ max (16 / κ) 1 * Real.exp (κ * w / 4) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (by rw [add_comm]; exact Real.add_one_le_exp _) (by positivity))
    have h6 := pow_le_pow_left₀ (by linarith : 0 ≤ 4 * w + 1) h5 2
    rw [mul_pow, ← Real.exp_nat_mul] at h6
    refine h6.trans_eq ?_
    rw [hK]; congr 2; push_cast; ring
  -- the other half is small and decays in X
  have hdecay : Real.exp (-(κ * w / 2)) ≤ Real.exp (-(κ * C₀ / 2)) * (X^2)⁻¹ := by
    have h1 : κ * C₀ / 2 + 2 * Real.log X ≤ κ * w / 2 := by
      have h2 : κ * (C₀ * (1 + Real.log X)) ≤ κ * w := mul_le_mul_of_nonneg_left hw hκ.le
      have h3 : 4 * Real.log X ≤ κ * C₀ * Real.log X := mul_le_mul_of_nonneg_right hC4 hlog
      nlinarith
    have h4 : (X^2)⁻¹ = Real.exp (-(2 * Real.log X)) := by
      rw [Real.exp_neg, show 2 * Real.log X = Real.log (X^2) by
        rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    rw [h4, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hsmall : K * Real.exp (-(κ * C₀ / 2)) ≤ δ := by
    have h1 : K / δ ≤ Real.exp (κ * C₀ / 2) := by
      calc K / δ = Real.exp (Real.log (K / δ)) := (Real.exp_log (div_pos hK0 hδ)).symm
        _ ≤ _ := Real.exp_le_exp.2 hCK
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hδ] at h1
    linarith
  have haX : a * (X^2)⁻¹ ≤ eps * acc := by
    have h1 : a * (eps * acc) ≤ (2 + a)^2 := by
      have : a * (eps * acc) ≤ a * 1 := mul_le_mul_of_nonneg_left hea1 (by linarith)
      nlinarith
    have h2 : (X^2)⁻¹ = (eps * acc)^2 / (2 + a)^2 := by
      rw [hX, div_pow, inv_div]
    rw [h2, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hea.le
    nlinarith
  have hsplit : Real.exp (-κ * w) = Real.exp (-(κ * w / 2)) * Real.exp (-(κ * w / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hcancel : Real.exp (κ * w / 2) * Real.exp (-(κ * w / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ha0 : 0 ≤ a := by linarith
  calc a * (4 * w + 1)^2 * Real.exp (-κ * w)
      ≤ a * (K * Real.exp (κ * w / 2)) * Real.exp (-κ * w) := by
        gcongr
    _ = a * K * Real.exp (-(κ * w / 2)) *
          (Real.exp (κ * w / 2) * Real.exp (-(κ * w / 2))) := by rw [hsplit]; ring
    _ = a * K * Real.exp (-(κ * w / 2)) := by rw [hcancel, mul_one]
    _ ≤ a * K * (Real.exp (-(κ * C₀ / 2)) * (X^2)⁻¹) := by gcongr
    _ = (K * Real.exp (-(κ * C₀ / 2))) * (a * (X^2)⁻¹) := by ring
    _ ≤ δ * (eps * acc) := mul_le_mul hsmall haX (by positivity) hδ.le
    _ = _ := by ring

end SigmaModel.DelReverseDensity
