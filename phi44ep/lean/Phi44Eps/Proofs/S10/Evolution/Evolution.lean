module

public import Phi44Eps.Statements.S10.Calculus
import Phi44Eps.Proofs.S10.Evolution.Bound
import Phi44Eps.Proofs.S10.Evolution.Dilation
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Ring

/-!
# Lemma 10.6 (iii): the evolution (paper, lines 3573–3578 and 3614–3640)

The evolution on `[R₀,R]` is extended to all lengths by the projection to the interval. The bound for the dilated measures at the final length, where the dilation is the identity, and the contraction by a
dilation give the claim.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

variable {m : ℕ}

/-- The projection to the interval of lengths. -/
private def clamp {x y : ℝ} (h : x ≤ y) (r : ℝ) : ℝ := projIcc x y h r

private theorem clamp_mem {x y : ℝ} (h : x ≤ y) (r : ℝ) : clamp h r ∈ Icc x y := (projIcc x y h r).2

private theorem clamp_eq {x y : ℝ} (h : x ≤ y) {r : ℝ} (hr : r ∈ Icc x y) : clamp h r = r := by rw [clamp, projIcc_of_mem h hr]

private theorem continuous_clamp {x y : ℝ} (h : x ≤ y) : Continuous (clamp h) := continuous_subtype_val.comp continuous_projIcc

private theorem isFlow_clamp {M b R₀ R₁ R : ℝ} {j bR : ℝ → ℝ} {Q : ℝ → Measure Space} {μ f : ℝ → SignedMeasure (Fin m → Space)} (h0 : 0 < R₀)
    (h : IsKernelEvolution M b R₀ R₁ j bR Q μ f) (hR : R ∈ Icc R₀ R₁) :
    ∃ A : ℝ, IsFlow M A R₀ R (clamp hR.1) (fun r => j (clamp hR.1 r)) (fun r => bR (clamp hR.1 r)) (fun r => Q (clamp hR.1 r)) (fun r => μ (clamp hR.1 r))
      (fun r => f (clamp hR.1 r)) := by
  obtain ⟨A, hA⟩ := h.norm_bounded
  have hc := continuous_clamp hR.1
  have hm (r : ℝ) : clamp hR.1 r ∈ Icc R₀ R₁ := ⟨(clamp_mem hR.1 r).1, (clamp_mem hR.1 r).2.trans hR.2⟩
  have hsub : Icc R₀ R ⊆ Icc R₀ R₁ := Icc_subset_Icc_right hR.2
  have hAm : ENNReal.ofReal A ≤ ENNReal.ofReal (max A 0) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine ⟨max A 0, ?_⟩
  exact
    { pos := h0
      le := hR.1
      p_continuous := hc
      p_mem := clamp_mem hR.1
      p_eq := fun r hr => clamp_eq hR.1 hr
      j_continuous := h.jump_continuous.comp_continuous hc hm
      j_nonneg := fun r => h.jump_nonneg _ (hm r)
      j_le := fun r => h.jump_le _ (hm r)
      b_continuous := h.rate_continuous.comp_continuous hc hm
      prob := fun r => (h.law _ (hm r)).1
      moment := fun r => (h.law _ (hm r)).2
      law_continuous := fun F hF hb => (h.law_continuous F hF hb).comp_continuous hc hm
      weak :=
        { nonneg := le_max_right _ _
          bound := fun r => (hA _ (hm r)).1.trans hAm
          continuous := fun F hF => by
            have h1 : ContinuousOn (fun r => ∫ᵛ z, F z ∂•(μ r)) (Icc R₀ R₁) := fun r hr => (h.equation F hF r hr).continuousWithinAt
            exact h1.comp_continuous hc hm }
      forcing :=
        { nonneg := le_max_right _ _
          bound := fun r => (hA _ (hm r)).2.trans hAm
          continuous := fun F hF => (h.forcing_continuous F hF).comp_continuous hc hm }
      equation := fun F hF r hr => by
        have h1 := (h.equation F hF r (hsub hr)).mono hsub
        rw [clamp_eq hR.1 hr]
        exact h1.congr (fun y hy => by rw [clamp_eq hR.1 hy]) (by rw [clamp_eq hR.1 hr]) }

private theorem rpow_gap {x y b s : ℝ} (hx : 0 < x) (hy : 0 < y) : (y / x) ^ b * (x / y) ^ s = (y / x) ^ (b - s) := by
  rw [Real.rpow_sub (div_pos hy hx), ← inv_div y x, Real.inv_rpow (div_pos hy hx).le, div_eq_mul_inv ((y / x) ^ b)]

/-- The bound (e.fix.gap) for the exponent `s`, from the contraction with the exponent `s` for the initial measure and the forcing. -/
private theorem gap_of_dilation (hm : 1 ≤ m) {M b R₀ R₁ s D : ℝ} {j bR : ℝ → ℝ} {Q : ℝ → Measure Space} {μ f : ℝ → SignedMeasure (Fin m → Space)} (h0 : 0 < R₀)
    (h : IsKernelEvolution M b R₀ R₁ j bR Q μ f) (hD : 0 ≤ D)
    (hμ : ∀ u : ℝ, 0 < u → u ≤ 1 → configNorm ((μ R₀).map fun z i => u • z i) ≤ ENNReal.ofReal (D * u ^ s) * configNorm (μ R₀))
    (hf : ∀ r ∈ Icc R₀ R₁, ∀ u : ℝ, 0 < u → u ≤ 1 → configNorm ((f r).map fun z i => u • z i) ≤ ENNReal.ofReal (D * u ^ s) * configNorm (f r)) :
    KernelGapBound (Real.exp (2 * m * max M 0) * D) b s R₀ R₁ μ f := by
  intro R hR
  obtain ⟨A, hF⟩ := isFlow_clamp h0 h hR
  have hR0 : 0 < R := h0.trans_le hR.1
  have hE : 0 ≤ Real.exp (2 * m * max M 0) := (Real.exp_pos _).le
  have h1 := hF.gap hm (B := b) fun r => h.rate_le _ ⟨(clamp_mem hR.1 r).1, (clamp_mem hR.1 r).2.trans hR.2⟩
  have e1 : dilated (clamp hR.1) R (fun r => μ (clamp hR.1 r)) R = μ R := by
    rw [dilated, clamp_eq hR.1 (right_mem_Icc.2 hR.1), div_self hR0.ne']
    simp only [one_smul]
    exact VectorMeasure.map_id (μ R)
  rw [e1] at h1
  refine h1.trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [dilated, clamp_eq hR.1 (left_mem_Icc.2 hR.1)]
    have h2 : 0 ≤ (R / R₀) ^ b := Real.rpow_nonneg (div_pos hR0 h0).le _
    refine (mul_le_mul_right (mul_le_mul_right (hμ (R₀ / R) (div_pos h0 hR0) ((div_le_one hR0).2 hR.1)) _) _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_mul (mul_nonneg hE h2), ← rpow_gap h0 hR0]
    congr 2
    ring
  · rw [ENNReal.ofReal_mul hE, mul_assoc (ENNReal.ofReal _)]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have hr0 : 0 < r := h0.trans hr.1
    have h2 : 0 ≤ (R / r) ^ b / r := div_nonneg (Real.rpow_nonneg (div_pos hR0 hr0).le _) hr0.le
    rw [dilated, clamp_eq hR.1 ⟨hr.1.le, hr.2⟩]
    refine (mul_le_mul_right (hf r ⟨hr.1.le, hr.2.trans hR.2⟩ (r / R) (div_pos hr0 hR0) ((div_le_one hR0).2 hr.2)) _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul hD, ← rpow_gap hr0 hR0]
    congr 2
    ring

end Phi44Eps.Proofs.KernelEvolution

namespace Phi44Eps.Proofs

open KernelEvolution in
/-- **Lemma 10.6 (iii)** (`l.fix.calculus`): the evolution of kernels. -/
public theorem kernelCalculusEvolution : KernelCalculus.partEvolution.Stmt := by
  intro m hm M
  obtain ⟨C, hC⟩ := kernelDilation m hm
  have hD : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hle {u : ℝ} (hu : 0 ≤ u) (N : ℝ≥0∞) : ENNReal.ofReal (C * u) * N ≤ ENNReal.ofReal (max C 1 * u) * N :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hu)) N
  refine ⟨Real.exp (2 * m * max M 0) * max C 1, mul_pos (Real.exp_pos _) hD, fun b R₀ R₁ j bR Q μ f h0 h01 h => ⟨?_, fun hμ hf => ⟨?_, fun h2 hμ' hf' => ?_⟩⟩⟩
  · have hz (ν : SignedMeasure (Fin m → Space)) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
        configNorm (ν.map fun z i => u • z i) ≤ ENNReal.ofReal (max C 1 * u ^ (0 : ℝ)) * configNorm ν := by
      rw [Real.rpow_zero]
      refine ((hC ν u hu hu1).1).trans (le_trans (le_of_eq ?_) (hle zero_le_one _))
      rw [mul_one]
    exact gap_of_dilation hm h0 h hD.le (hz _) fun r _ => hz _
  · have hz (ν : SignedMeasure (Fin m → Space)) (hν : ν univ = 0) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
        configNorm (ν.map fun z i => u • z i) ≤ ENNReal.ofReal (max C 1 * u ^ (1 : ℝ)) * configNorm ν := by
      rw [Real.rpow_one]
      exact ((hC ν u hu hu1).2 hν).1.trans (hle hu.le _)
    exact gap_of_dilation hm h0 h hD.le (hz _ hμ) fun r hr => hz _ (hf r hr)
  · obtain ⟨A, hA⟩ := h.norm_bounded
    have hz (ν : SignedMeasure (Fin m → Space)) (hν : ν univ = 0) (hν1 : configNormOne ν.variation ≤ ENNReal.ofReal A)
        (hν2 : ∀ k : Fin 3, ∫ᵛ z, (z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k ∂•ν = 0) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
        configNorm (ν.map fun z i => u • z i) ≤ ENNReal.ofReal (max C 1 * u ^ (2 : ℝ)) * configNorm ν := by
      rw [Real.rpow_two]
      exact (((hC ν u hu hu1).2 hν).2 h2 (hν1.trans_lt ENNReal.ofReal_lt_top) hν2).trans (hle (sq_nonneg u) _)
    exact gap_of_dilation hm h0 h hD.le (hz _ hμ (hA _ (left_mem_Icc.2 h01)).1 hμ') fun r hr => hz _ (hf r hr) (hA r hr).2 (hf' r hr)

end Phi44Eps.Proofs
