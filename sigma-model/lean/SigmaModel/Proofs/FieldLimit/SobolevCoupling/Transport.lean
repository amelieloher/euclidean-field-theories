module

public import SigmaModel.Proofs.Bg.Laws.Wasserstein.CoupledWithinCalculus

/-! Transport of coupling bounds and the joint reconstruction cost (L8299–L8304). -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

theorem CoupledWithin.mono_cost {A S : Type*}
    [PseudoEMetricSpace A] [MeasurableSpace A] [PseudoEMetricSpace S] [MeasurableSpace S]
    {μ ν : Measure (A × S)} {c d : ℝ} (h : CoupledWithin μ ν c)
    (hle : c ^ 2 ≤ d ^ 2) : CoupledWithin μ ν d := by
  obtain ⟨π, D, h₁, h₂, hD, hcost, hint⟩ := h
  exact ⟨π, D, h₁, h₂, hD, hcost, hint.trans (ENNReal.ofReal_le_ofReal hle)⟩

universe u v w

theorem coupledWithin_map_clm {A : Type u} {S : Type v} {T : Type w}
    [PseudoEMetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T]
    {μ ν : Measure (A × S)} {c C : ℝ} (h : CoupledWithin μ ν c)
    (L : S →L[ℝ] T) (hC : 1 ≤ C) (hL : ‖L‖ ≤ C) :
    CoupledWithin (μ.map (fun p => (p.1, L p.2)))
      (ν.map (fun p => (p.1, L p.2))) (C * c) := by
  let K : ℝ≥0 := ⟨C, by linarith⟩
  have hk : (1 : ℝ≥0∞) ≤ K := by
    exact_mod_cast hC
  have hLK : LipschitzWith K L := L.lipschitzWith.weaken (show ‖L‖₊ ≤ K from hL)
  apply (Bg.CoupledWithinCalculus.proof.{u, v, w, 0} A S T).2.2.1 μ ν c K
    (fun p => (p.1, L p.2)) (measurable_fst.prodMk (L.continuous.measurable.comp measurable_snd))
    _ h
  intro p q
  rw [mul_add]
  apply add_le_add
  · nth_rw 1 [← one_mul (edist p.1 q.1 ^ 2)]
    exact mul_le_mul_left (by simpa using pow_le_pow_left' hk 2) _
  · rw [← mul_pow]
    exact pow_le_pow_left' (hLK.edist_le_mul p.2 q.2) 2

/-- A joint realisation with a path error bounded by a multiple of a random norm. -/
theorem coupledWithin_of_norm_error {Ω A S H : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup H] {P : Measure Ω}
    {Z Z' : Ω → A × S} {V : Ω → H} {b M : ℝ}
    (hM : 0 ≤ M)
    (hm : AEMeasurable Z P) (hm' : AEMeasurable Z' P)
    (hdir : ∀ o, (Z o).1 = (Z' o).1)
    (herror : ∀ᵐ o ∂P, ‖(Z o).2 - (Z' o).2‖ ≤ b * ‖V o‖)
    (hbound : ∫⁻ o, ‖V o‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal M) :
    CoupledWithin (P.map Z) (P.map Z') (b * Real.sqrt M) := by
  apply (Bg.CoupledWithinCalculus.proof A S S).1 Ω P Z Z' _ hm hm'
  calc
    ∫⁻ o, edist (Z o).1 (Z' o).1 ^ 2 + edist (Z o).2 (Z' o).2 ^ 2 ∂P
        ≤ ∫⁻ o, ENNReal.ofReal (b ^ 2) * ‖V o‖ₑ ^ 2 ∂P := by
      apply lintegral_mono_ae
      filter_upwards [herror] with o ho
      rw [hdir, edist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
        edist_eq_enorm_sub, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg b), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ho 2)
    _ = ENNReal.ofReal (b ^ 2) * ∫⁻ o, ‖V o‖ₑ ^ 2 ∂P :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (b ^ 2) * ENNReal.ofReal M := mul_le_mul_right hbound _
    _ = ENNReal.ofReal ((b * Real.sqrt M) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hM, ENNReal.ofReal_mul (sq_nonneg b)]

end SigmaModel
