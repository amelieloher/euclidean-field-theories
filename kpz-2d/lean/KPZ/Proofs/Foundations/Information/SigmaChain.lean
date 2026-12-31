module

public import KPZ.Proofs.Foundations.Information.LogLikelihood

/-!
# Chain rule for nested sigma-fields

The log conditional masses telescope when the conditioning sigma-field is
enlarged. The finite negative parts can be cancelled in the extended-valued
identity, giving the sigma-field chain rule cited in
Section 9.1 and the proof of Lemma 9.5.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem ofReal_balance {a b c : ℝ} (h : a = b + c) :
    ENNReal.ofReal a + ENNReal.ofReal (-b) + ENNReal.ofReal (-c) =
    ENNReal.ofReal (-a) + ENNReal.ofReal b + ENNReal.ofReal c := by
  have hleft : ENNReal.ofReal a + ENNReal.ofReal (-b) + ENNReal.ofReal (-c) ≠ ⊤ := by
    finiteness
  have hright : ENNReal.ofReal (-a) + ENNReal.ofReal b + ENNReal.ofReal c ≠ ⊤ := by
    finiteness
  apply (ENNReal.toReal_eq_toReal_iff' hleft hright).1
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal']
  linarith only [h, max_zero_sub_max_neg_zero_eq_self a,
    max_zero_sub_max_neg_zero_eq_self b, max_zero_sub_max_neg_zero_eq_self c]

public theorem condMutualInfo_eq_add_of_logCondMass {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g h : Ω → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hadd : ∀ᵐ ω ∂μ, f ω = g ω + h ω) {A B C : ℝ≥0∞}
    (hA : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) ≤ 1 ∧
      A + (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ)
    (hB : (∫⁻ ω, ENNReal.ofReal (-g ω) ∂μ) ≤ 1 ∧
      B + (∫⁻ ω, ENNReal.ofReal (-g ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ)
    (hC : (∫⁻ ω, ENNReal.ofReal (-h ω) ∂μ) ≤ 1 ∧
      C + (∫⁻ ω, ENNReal.ofReal (-h ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (h ω) ∂μ) :
    A = B + C := by
  let N (u : Ω → ℝ) := ∫⁻ ω, ENNReal.ofReal (-u ω) ∂μ
  let P (u : Ω → ℝ) := ∫⁻ ω, ENNReal.ofReal (u ω) ∂μ
  have he : P f + N g + N h = N f + P g + P h := by
    have hgn : Measurable (fun ω => ENNReal.ofReal (-g ω)) := hg.neg.ennreal_ofReal
    have hhn : Measurable (fun ω => ENNReal.ofReal (-h ω)) := hh.neg.ennreal_ofReal
    dsimp only [P, N]
    rw [← lintegral_add_right _ hgn, ← lintegral_add_right _ hhn,
      ← lintegral_add_right _ hg.ennreal_ofReal, ← lintegral_add_right _ hh.ennreal_ofReal]
    exact lintegral_congr_ae (hadd.mono fun _ hw => ofReal_balance hw)
  have hn : N f + N g + N h ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨
      ne_top_of_le_ne_top ENNReal.one_ne_top hA.1,
      ne_top_of_le_ne_top ENNReal.one_ne_top hB.1⟩,
      ne_top_of_le_ne_top ENNReal.one_ne_top hC.1⟩
  apply (ENNReal.add_left_inj hn).1
  calc
    A + (N f + N g + N h) = (A + N f) + N g + N h := by ac_rfl
    _ = P f + N g + N h := by rw [show A + N f = P f from hA.2]
    _ = N f + P g + P h := he
    _ = N f + (B + N g) + (C + N h) := by
      rw [show B + N g = P g from hB.2, show C + N h = P h from hC.2]
    _ = B + C + (N f + N g + N h) := by ac_rfl

public theorem condMutualInfo_sup_eq_add {Ω α : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] {X : Ω → α}
    (hX : Measurable X) {𝒜 𝒜' 𝒢 : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) (h𝒜' : 𝒜' ≤ mΩ) (h𝒢 : 𝒢 ≤ mΩ) :
    condMutualInfo μ X (𝒜 ⊔ 𝒜') 𝒢 =
      condMutualInfo μ X 𝒜 𝒢 + condMutualInfo μ X 𝒜' (𝒜 ⊔ 𝒢) := by
  have hjoin : 𝒜' ⊔ (𝒜 ⊔ 𝒢) = (𝒜 ⊔ 𝒜') ⊔ 𝒢 := by ac_rfl
  have hA := condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) hX
    (sup_le h𝒜 h𝒜') h𝒢
  have hB := condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) hX h𝒜 h𝒢
  have hC := condMutualInfo_add_lintegral_logCondMass_neg (μ := μ) hX h𝒜' (sup_le h𝒜 h𝒢)
  rw [hjoin] at hC
  have hbase := measurable_logCondMass (μ := μ) hX h𝒢
  have hmid := measurable_logCondMass (μ := μ) hX (sup_le h𝒜 h𝒢)
  have htop := measurable_logCondMass (μ := μ) hX (sup_le (sup_le h𝒜 h𝒜') h𝒢)
  exact @condMutualInfo_eq_add_of_logCondMass Ω mΩ μ
    (logCondMass μ ((𝒜 ⊔ 𝒜') ⊔ 𝒢) X - logCondMass μ 𝒢 X) _ _
    (hmid.sub hbase) (htop.sub hmid)
    (ae_of_all _ fun _ => by simp only [Pi.sub_apply]; ring) _ _ _ hA hB hC

end KPZ
