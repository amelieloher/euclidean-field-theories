module

public import YMFlow.M1.Proofs.Legendre.LowerB
import YMFlow.Lib.Misc.Misc09

@[expose] public section

noncomputable section

open MeasureTheory Matrix Filter
open scoped ComplexConjugate Classical Topology

namespace YMFlow.M1.Legendre

open YMFlow

variable {FT : FourierSeq ≃ₗᵢ[ℂ] FourierL2} {η : ℝ} {K : Kern}

/-- The integrand `f̂* C_K f̂` (real part). -/
def qf (K : Kern) (f : Field ℤ ℝ) (k : Dir → ℝ) : ℝ :=
  (star (fourierField f k) ⬝ᵥ (K.transInv k *ᵥ fourierField f k)).re

theorem J_cut (hAct : ActClause FT) (hL : L1Clause FT) (hI : InvClause FT) (S : Setup η K)
    (L : Facts.LaplacianStmt) {f : Field ℤ ℝ} (hf : IsTestField f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Field ℤ ℝ) (_ : Memℓ2 A), 2 * l2inner f A - K.pair A A =
      ∫ k, (if δ < hsq k then qf K f k else 0) ∂fourierMeasure := by
  obtain ⟨A, hA, hae⟩ := exists_field hI S hf hδ
  obtain ⟨-, hE⟩ := J_repr hAct hL S.wnorm S.transInv hf hA
  refine ⟨A, hA, ?_⟩
  rw [hE]
  refine integral_congr_ae ?_
  filter_upwards [hae, ae_good L] with k hk hgood
  obtain ⟨hkb, hk0⟩ := hgood
  rw [hk]
  have hx := star_hvec_fourier hf k
  by_cases h : δ < hsq k
  · rw [if_pos h]
    have : gδ K f δ k = K.transInv k *ᵥ fourierField f k := by
      unfold gδ; rw [if_pos ⟨hkb, h⟩]
    rw [this]
    exact pw_eq S hk0 _ hx
  · rw [if_neg h]
    have : gδ K f δ k = 0 := by
      unfold gδ; rw [if_neg (fun hh => h hh.2)]
    rw [this]
    simp

theorem lub_main (hAct : ActClause FT) (hL : L1Clause FT) (hI : InvClause FT) (S : Setup η K)
    (L : Facts.LaplacianStmt) {f : Field ℤ ℝ} (hf : IsTestField f)
    (hV : Integrable (qf K f) fourierMeasure) :
    IsLUB (Set.range fun A : {A : Field ℤ ℝ // Memℓ2 A} => 2 * l2inner f A.1 - K.pair A.1 A.1)
      (∫ k, qf K f k ∂fourierMeasure) := by
  constructor
  · rintro _ ⟨A, rfl⟩
    exact upper_bound hAct hL S L hf hV A.2
  · intro b hb
    have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hle : ∀ n : ℕ, ∫ k, (if 1 / ((n : ℝ) + 1) < hsq k then qf K f k else 0) ∂fourierMeasure ≤ b := by
      intro n
      obtain ⟨A, hA, hE⟩ := J_cut hAct hL hI S L hf (hn n)
      rw [← hE]
      exact hb ⟨⟨A, hA⟩, rfl⟩
    refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun k => ‖qf K f k‖) ?_ hV.norm
      ?_ ?_) hle
    · intro n
      have := hV.aestronglyMeasurable.indicator
        (measurableSet_lt (measurable_const (a := 1 / ((n : ℝ) + 1))) measurable_hsq)
      refine this.congr (Filter.Eventually.of_forall fun k => ?_)
      simp [Set.indicator]
    · intro n
      exact Filter.Eventually.of_forall fun k => by
        split_ifs <;> simp
    · filter_upwards [ae_good L] with k hk
      have hpos : 0 < hsq k := Lib.Misc.hsq_pos_of_ne hk.2
      refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < hsq k := by
        have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact h1.eventually (gt_mem_nhds hpos)
      filter_upwards [this] with n hn
      rw [if_pos hn]

end YMFlow.M1.Legendre
