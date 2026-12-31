module

public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Average.BaseIncrement
import Phi44.Proofs.S12.Average.GeneratorIncrement
import Phi44.Proofs.S12.Average.Increments
import Phi44.Proofs.S12.Average.SpinForce
import Phi44.Proofs.S1314.Cubic.EnergyNorms
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The gradient and generator sizes of the increments

Step 1 of Proposition 12.7 (paper lines 4234–4239), in the order of the
tuned setup and the bare coupling.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Average

open TwoGrad

/-- The response increment at level (j), with the wave subtracted
at level zero. -/
@[expose] public def scaleIncrement {E : Type*} [Sub E] (Z : ℕ → E) (X : E) : ℕ → E
  | 0 => Z 0 - X
  | j + 1 => Z (j + 1) - Z j

private theorem scale_sub_sq_norm {I : Type*} [Fintype I] {μ : Measure (I → ℝ)}
    {A : (I → ℝ) → I → ℂ} (S : ℝ) :
    sqNormField μ (fun φ i => -A φ i) ≤ ENNReal.ofReal S ↔ sqNormField μ A ≤ ENNReal.ofReal S := by
  simp only [sqNormField, enorm_neg]

/-- Uniform in depth, momentum and the size sequence, (e.incsize) holds
with the increment's generator in its true (L^2) domain. -/
public theorem scale_increment_size (hComp : ResponseComparison.Stmt)
    (hI : ResponseIdentities.Stmt) (hD : FlowDomain.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ (k : TorusSite (D.side M)) (A : ℝ → ℝ)
        (Z : ℝ → TorusField (D.side M) → ℂ) (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave k) (waveCoeff k) A Z G →
      ∀ (m : ℕ) (δ : ℕ → ℝ), ResponseHypothesis Ch k Z D.kap m δ →
      ∀ j ≤ m,
        let f := scaleIncrement (fun j => Z (D.ell j)) (wave k) j
        let v := scaleIncrement (fun j => G (D.ell j)) (fun _ => waveCoeff k) j
        sqNormField (T.gibbs M) v ≤ ENNReal.ofReal ((C * δ j) ^ 2) ∧
        ∃ h, IsWeakGenerator (T.gibbs M) f v h ∧
          D.ell j * Real.sqrt (sqNorm (T.gibbs M) h).toReal ≤ C * δ j := by
  refine MobilityAux.tunedEventually_mono ?_ hComp
  intro D ⟨B, hB, hComp⟩
  let L := (D.b : ℝ) * (D.b : ℝ) ^ D.kap
  let C := (2 * B + Real.sqrt B) + 2 * L
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hb' : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  have hL : 0 < L := mul_pos hb (Real.rpow_pos_of_pos hb _)
  have hc : 0 < C := add_pos (by positivity) (by positivity)
  have hC₀ : Real.sqrt B ≤ C := by dsimp [C]; linarith only [hB, hL]
  have hC₁ : 2 * B ≤ C := by dsimp [C]; linarith only [hL, Real.sqrt_nonneg B]
  have hC₂ : 2 * L ≤ C := by dsimp [C]; linarith only [hB, Real.sqrt_nonneg B]
  refine ⟨C, hc, ?_⟩
  filter_upwards [hComp] with g hComp
  intro hg T M hM Ch k A Z G hF m δ hδ j hj f v
  let μ := T.gibbs M
  have hcmp := hComp T M hM k A Z G hF
  cases j with
  | zero =>
    have hW (r : ℝ) (hr : 0 < r) := (hcmp r r hr le_rfl).1
    have hG (r : ℝ) (hr : 0 < r) :
        sqNormField μ (fun φ i => waveCoeff k i - G r φ i) ≤
          ENNReal.ofReal (((Real.sqrt B * g) * r) ^ 2) := by
      obtain ⟨_, _, _, _, _, _, hGrad, hA⟩ := hcmp r r hr le_rfl
      have hh := hGrad.trans (ENNReal.ofReal_le_ofReal hA)
      have h₁ : ((Real.sqrt B * g) * r) ^ 2 = B * g ^ 2 * r ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hB.le]
      rw [h₁]
      have h' := (scale_sub_sq_norm (A := fun φ i => G r φ i - waveCoeff k i) _).2 hh
      simpa only [neg_sub, μ, TunedFlow.gibbs, TunedSetup.side, spinLaw] using h'
    have hbase := base_increment_generator_le hI hD (T.lam M) g hg k hF
      (B := B * g) (K := Real.sqrt B * g) (by positivity) (by positivity) hW hG
    have hv : sqNormField μ (fun φ i => G 1 φ i - waveCoeff k i) ≤
        ENNReal.ofReal ((Real.sqrt B * g) ^ 2) := by
      have h' := (scale_sub_sq_norm (A := fun φ i => waveCoeff k i - G 1 φ i) _).2 (hG 1 zero_lt_one)
      simpa only [mul_one, neg_sub] using h' 
    have hgδ : g ≤ δ 0 := hδ.2.2.1
    have hhδ := mul_le_mul hC₀ hgδ hg.le hc.le
    refine ⟨hv.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hhδ _)), _, hbase.1, ?_⟩
    change (D.b : ℝ) ^ (0 : ℕ) * _ ≤ _
    rw [pow_zero, one_mul]
    exact hbase.2.trans ((show 2 * (B * g) = (2 * B) * g by ring).le.trans
      (mul_le_mul hC₁ hgδ hg.le hc.le))
  | succ j =>
    have hr : 0 < D.ell j := pow_pos hb _
    have hR : 0 < D.ell (j + 1) := pow_pos hb _
    have hjm : j < m := hj
    have hcmp' := hcmp (D.ell (j + 1)) (D.ell j) hr (pow_le_pow_right₀ hb' (Nat.le_succ j))
    have hgsize := increment_sq_le T M k Z G m δ hδ j hjm ⟨hcmp'.2.2.1, hcmp'.2.2.2.2.1⟩
    have hδr : 0 ≤ δ j := (hδ.2.1 j hjm.le).1.le
    have hδR : 0 ≤ δ (j + 1) := (hδ.2.1 _ hj).1.le
    have hX := (spin_wave_domains hD (T.lam M) g hg k).1.1.1
    have hgen := increment_generator_le hI (T.lam M) g hg k hF hX hR hr hδr (hδ.2.2.2 j hjm).2 hcmp'.2.1
    have hratio : D.ell (j + 1) / D.ell j = D.b := by
      change (D.b : ℝ) ^ (j + 1) / (D.b : ℝ) ^ j = D.b
      rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_pos hb j).ne']
    refine ⟨hgsize.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith only [hC₂, hL]) hδR) _)), _, hgen.1, ?_⟩
    exact hgen.2.trans (by
      rw [hratio]
      calc
        _ ≤ 2 * (D.b : ℝ) * ((D.b : ℝ) ^ D.kap * δ (j + 1)) :=
          mul_le_mul_of_nonneg_left (hδ.2.2.2 j hjm).1 (by positivity)
        _ = (2 * L) * δ (j + 1) := by dsimp [L]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ hδR)

end Phi44.Proofs.Average
