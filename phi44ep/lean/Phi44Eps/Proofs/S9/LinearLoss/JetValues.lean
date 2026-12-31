module

public import Phi44Eps.Proofs.S9.LinearLoss.Mean
public import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S9.Transfer.JetIntegral

/-!
# The lattice jets evaluated along integral families of tests

Paper `paper/phi44eps.tex`, lines 3246–3256. `JetSeriesIntegral` controls the
value in the infinitely supported tangent directions by the integrand of
the norm at compactly supported unit tests.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearLoss

variable {l : ℕ}

/-- The direction in lattice units, obtained by sampling an integral family. -/
@[expose] noncomputable def latticeDirection (ε r : ℝ) (a : Fin l → Space → ℝ)
    (q : Fin l → Space → Space → ℝ) : Fin l → Field :=
  fun i x => ∫ b, a i b * unitSource ε r (q i b) x

/-- The norm majorant for functionals on the lattice. -/
@[expose] def IsLatticeBoundedBy (ε r : ℝ) (Φ : Field → (Fin l → Field) → ℝ)
    (G : (Fin l → Space) → ℝ≥0∞) : Prop :=
  ∀ f, IsC2Source f → ∀ a q, IsFamily a q →
    ENNReal.ofReal |Φ (unitSource ε r f) (latticeDirection ε r a q)| ≤
      ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal |a i (b i)|) * (G b * amp f b)

/-- For a jet with finite norm the majorant is precisely the form supremum. -/
theorem jetSeries_bounded {ε r : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (hr : 1 ≤ r) {T : SourceJet} (hl : 1 ≤ l)
    (hT : ∀ h, IsSource h → Transfer.IsLinearAt T l h)
    (hfin : jetNorm ε r T l < ⊤) :
    IsLatticeBoundedBy ε r (jetSeries T) (formSup (jetForm ε r T l)) := by
  intro f hf a q haq
  obtain ⟨A, c, hc, hab⟩ := haq.decay
  have hs := Transfer.isSource_unitSource (ε := ε) hr hf
  have h := jetSeriesIntegral ε hε r hr T l hl (fun h hh => hT h hh) hfin
    (unitSource ε r f) hs A c a q hc haq.measurable_weight hab haq.test haq.measurable_test
  change ENNReal.ofReal |jetSeries T (unitSource ε r f) (fun i x => ∫ b, a i b * unitSource ε r (q i b) x)| ≤ _
  rw [h.2.2, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun b => ?_)
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_prod,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => abs_nonneg _]
  exact mul_le_mul_right (value_le (jetForm ε r T l) hf fun i => haq.test i (b i)) _

/-- The mean estimate of line 3255 also applies to lattice functionals. -/
theorem lintegral_latticeValue_le (hl : 1 ≤ l) (D : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ {ε r : ℝ} {Φ : Field → (Fin l → Field) → ℝ} {G : (Fin l → Space) → ℝ≥0∞},
    IsLatticeBoundedBy ε r Φ G → Measurable G →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Space → ℝ}
      {V : Ω → Fin l → Field} {B c ρ κ : ℝ}, 0 < c → 0 < ρ → 0 ≤ κ →
    ∀ {f : Space → ℝ} {p : Fin l → Space},
    (∀ᵐ ω ∂P, IsC2Source (F ω) ∧ ∃ q : Fin l → Space → Space → ℝ,
      (∀ i b, IsUnitTest b (q i b)) ∧ (∀ i, Measurable (Function.uncurry (q i))) ∧
      V ω = latticeDirection ε r (pathWeight B c ρ p) q) →
    (∀ i b, HasAmplitudeMoment P (fun ω => c2Amplitude (F ω) b) (40 * l)
      (D * (1 + κ * c2Amplitude f (p i) * (1 + ‖ρ • b - p i‖)) ^ (40 * l))) →
    ∫⁻ ω, ENNReal.ofReal |Φ (unitSource ε r (F ω)) (V ω)| ∂P ≤
      ENNReal.ofReal (K * |B| ^ l) * ENNReal.ofReal ((1 + κ * maxAmp f p) ^ (40 * l)) *
      ∫⁻ b : Fin l → Space, (∏ i, ENNReal.ofReal ((1 + ‖ρ • b i - p i‖) ^ (40 * l)) *
        tail c (ρ • b i - p i)) * G b := by
  obtain ⟨K, hK, H⟩ := lintegral_value_le hl D
  refine ⟨K, hK, ?_⟩
  intro ε r Φ G hΦ hm Ω _ P F V B c ρ κ hc hρ hκ f p hV hmoment
  let Φ' : (Space → ℝ) → (Fin l → Space → ℝ) → ℝ :=
    fun h v => Φ (h ∘ siteToSpace) (fun i => v i ∘ siteToSpace)
  have hΦ' : IsBoundedBy ε r Φ' G := hΦ
  have hex (ω : Ω) : ∃ (q : Fin l → Space → Space → ℝ),
      (∃ q : Fin l → Space → Space → ℝ, (∀ i b, IsUnitTest b (q i b)) ∧
        (∀ i, Measurable (Function.uncurry (q i))) ∧
        V ω = latticeDirection ε r (pathWeight B c ρ p) q) →
      (∀ i b, IsUnitTest b (q i b)) ∧ (∀ i, Measurable (Function.uncurry (q i))) ∧
        V ω = latticeDirection ε r (pathWeight B c ρ p) q := by
    classical
    by_cases h : ∃ q : Fin l → Space → Space → ℝ, (∀ i b, IsUnitTest b (q i b)) ∧
        (∀ i, Measurable (Function.uncurry (q i))) ∧
        V ω = latticeDirection ε r (pathWeight B c ρ p) q
    · obtain ⟨q, hq⟩ := h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hex
  let V' : Ω → Fin l → Space → ℝ := fun ω => direction ε r (pathWeight B c ρ p) (q ω)
  have hV' : ∀ᵐ ω ∂P, IsC2Source (F ω) ∧ ∃ Q : Fin l → Space → Space → ℝ,
      (∀ i b, IsUnitTest b (Q i b)) ∧ (∀ i, Measurable (Function.uncurry (Q i))) ∧
      V' ω = direction ε r (pathWeight B c ρ p) Q := by
    filter_upwards [hV] with ω hω
    have h := hq ω hω.2
    exact ⟨hω.1, q ω, h.1, h.2.1, rfl⟩
  refine le_trans (le_of_eq (lintegral_congr_ae (g := fun ω => ENNReal.ofReal |Φ' (scaled ε r (F ω)) (V' ω)|) ?_))
    (H hΦ' hm hc hρ hκ hV' hmoment)
  filter_upwards [hV] with ω hω
  rw [(hq ω hω.2).2.2]
  rfl

end Phi44Eps.Proofs.LinearLoss
