module

public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Statements.S17.LowerJunction
import Phi44Eps.Proofs.S16.Cost.Setting
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Covariance
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S17.Good.ErrorTerms

/-!
# The inputs of Proposition 17.5

Paper `paper/phi44eps.tex`, lines 7130–7168. `SatInputs` collects the estimates that enter the proof for one model: Lemma 17.4, the decay of `K_r` and of `K_R Ξ_R K_R`, and the mean size of an observation. The constants are chosen before
`k` and `Λ` (`exists_satInputs`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.GoodRate

/-- The estimates that enter the proof of Proposition 17.5, for one model. -/
structure SatInputs (c₁ C₁ C₂ C₃ C₄ : ℝ) (J : JunctionConstants) (M : ObsModel) (Rmax : ℝ) : Prop where
  /-- Lemma 17.4. -/
  err : ∀ T κ : ℝ, T ≤ Rmax → M.IsGoodRate J T κ ∨ M.IsGoodRate J T (κ / 2) →
    let ℓ := M.length (.ofReal T) κ
    ∀ ρ r s R : ℝ, ℓ ≤ ρ → ρ ≤ r → r ≤ s → s ≤ R → R ≤ T → ρ < R → ∀ (h b : M.Fld) (x₀ : TorusSite M.N), 0 ≤ b → ∀ u : M.Fld → M.Fld, Measurable u →
      let v : M.Fld → M.Fld := M.testVector r s ρ R h u
      .ofReal (|M.mobTerm ρ (.ofReal R) h κ κ v b| + |M.noiseTerm ρ (.ofReal R) h κ v (M.slowGrad (.ofReal R) h κ b)|) ≤
        .ofReal (C₁ * (J.Λ ^ 2 + Real.log (R / ℓ)) ^ 7 * (ℓ / ρ) ^ (M.α / 10) * √(M.rateNormSq c₁ T R h κ x₀ b) / M.invMob (.ofReal T) κ) * M.testSq R h x₀ ℓ ρ s u ^ (1 / 2 : ℝ)
  /-- The decay of the heat kernel. -/
  heat : ∀ r : ℝ, M.s₀ ≤ r → r ≤ Rmax → ∀ x, M.smooth r x 0 ≤ C₂ * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x
  /-- The decay of `K Ξ K`. -/
  cov : ∀ R : ℝ, 2 * M.s₀ ≤ R → R ≤ Rmax → ∀ x, (M.smooth R * M.xi (.ofReal R)) x 0 + (M.smooth R * M.xi (.ofReal R) * M.smooth R) x 0 ≤ C₃ * R ^ (M.α - 3) * decayWeight (4 * c₁) R x
  /-- The mean size of an observation. -/
  size : ∀ R T : ℝ, 4 * M.s₀ ≤ R → R ≤ T → T ≤ Rmax → ∀ x, Integrable (M.size R x) (M.obsLaw R (.ofReal T) 0) ∧ ∫ k, M.size R x k ∂M.obsLaw R (.ofReal T) 0 ≤ 2 * C₄

/-- The mean size at the field `0`. -/
private theorem size_mean {C : ℝ} {M : ObsModel} {Rmax : ℝ} (hC : 0 < C) (hM : M.IsAdmissible)
    (H : ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h → ∀ s : ℝ, M.s₀ ≤ s → .ofReal s ≤ R → s ≤ Rmax → ∀ (x : TorusSite M.N) (m : ℝ), 0 ≤ m → m = 1 →
      Integrable (fun k => M.size s x k ^ m) (M.obsLaw s R h) ∧ ∫ k, M.size s x k ^ m ∂M.obsLaw s R h ≤ C * (1 + (s / R.toReal) ^ ((3 - M.α) / 2) * M.size R.toReal x h) ^ m)
    (R T : ℝ) (hR : 4 * M.s₀ ≤ R) (hRT : R ≤ T) (hT : T ≤ Rmax) (x : TorusSite M.N) :
    Integrable (M.size R x) (M.obsLaw R (.ofReal T) 0) ∧ ∫ k, M.size R x k ∂M.obsLaw R (.ofReal T) 0 ≤ 2 * C := by
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T := by linarith
  have hb : M.IsSizedBase Rmax (.ofReal T) 0 := ⟨FastPart.isLongBase hM (hR.trans hRT) 0, Or.inl (ENNReal.ofReal_le_ofReal hT)⟩
  have h1 := H (.ofReal T) 0 hb R (by linarith) (ENNReal.ofReal_le_ofReal hRT) (hRT.trans hT) x 1 zero_le_one rfl
  simp only [Real.rpow_one, ENNReal.toReal_ofReal hT0.le] at h1
  have h2 : M.size T x 0 = 1 := by simp [ObsModel.size, obsSize]
  have h3 : (R / T) ^ ((3 - M.α) / 2) ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hT0).2 hRT) (by linarith [(alpha_mem hM).2])
  rw [h2, mul_one] at h1
  exact ⟨h1.1, h1.2.trans (by nlinarith)⟩

/-- **The inputs hold**, with constants that depend on `K` only. -/
theorem exists_satInputs (h : LowerJunction.Stmt) (K : GoodTorusConstants) : ∃ c₁ C₁ C₂ C₃ C₄ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
    ForJunctionSettings K (SatInputs c₁ C₁ C₂ C₃ C₄) := by
  have hs := CostBounds.forObsSettings_moment obsNaturalSizeMoments 1
    (Q := fun _ C M _ Rmax => ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h → ∀ s : ℝ, M.s₀ ≤ s → .ofReal s ≤ R → s ≤ Rmax → ∀ (x : TorusSite M.N) (m : ℝ), 0 ≤ m → m = 1 →
      Integrable (fun k => M.size s x k ^ m) (M.obsLaw s R h) ∧ ∫ k, M.size s x k ^ m ∂M.obsLaw s R h ≤ C * (1 + (s / R.toReal) ^ ((3 - M.α) / 2) * M.size R.toReal x h) ^ m)
    fun c₁ C M _ Rmax H R h hb s h1 h2 h3 x m hm e => by
      subst e
      exact H R h hb s h1 h2 h3 x 1 hm
  obtain ⟨c₁, ⟨C₁, hC₁, H₁⟩, ⟨C₂, hC₂, g₂, hg₂, H₂⟩, ⟨C₃, hC₃, g₃, hg₃, H₃⟩, ⟨C₄, hC₄, g₄, hg₄, H₄⟩, hc, hc'⟩ :=
    ((errorTerms_of h K).and ((obsHeatDecay K).and ((obsMobilityCovariance K).and ((hs K).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))))).exists
  refine ⟨c₁, C₁, C₂, C₃, C₄, hc, hc'.le, hC₁, hC₂, hC₃, hC₄, ?_⟩
  refine ((basics K 1).and (H₁.and ((toJunction hg₂ H₂).and ((toJunction hg₃ H₃).and (toJunction hg₄ H₄))))).mono ?_
  rintro J M Rmax ⟨B, a1, a2, a3, a4⟩
  refine ⟨a1, fun r hr hrR x => ?_, fun R hR hRR => (a3 R hR hRR).2.2, size_mean hC₄ B.adm a4⟩
  obtain ⟨-, h1, h2, h3⟩ := a2 r hr hrR x
  have h4 : 0 ≤ r ^ (-M.α) * (M.smooth r * M.cov (.ofReal r)) x 0 := mul_nonneg (Real.rpow_nonneg (B.adm.s₀_pos.le.trans hr) _) h2
  linarith

end Phi44Eps.Proofs.GoodRate
