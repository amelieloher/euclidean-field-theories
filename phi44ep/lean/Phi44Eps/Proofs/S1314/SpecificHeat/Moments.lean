module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Proofs.S1314.SpecificHeat.Converge
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S1314.SpecificHeat.Lift
import Phi44Eps.Proofs.S1314.SpecificHeat.LinearVariance
import Phi44Eps.Proofs.S1314.SpecificHeat.TorusData
import Phi44Eps.Proofs.S5.Limits.Monotone

/-!
# The second moment of the row of the energy on large tori

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5388–5400), e.therm.both. `meanSq` is `E[J_R(h_R)²]` on the torus of side `n + 1`. A bound of the row on `ℤ³` by the amplitude of the source gives an upper bound of the limit superior
(`exists_meanSq`, first part). If the row is close to `b⟨v,h⟩`, `v ≥ 0`, the second moment of the linear part gives a lower bound (second part). The third part is a crude bound for all lengths in a bounded interval, for the dominated convergence.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

/-- `E[J_R(h_R)²]` on the torus of side `n + 1`. -/
@[expose] noncomputable def meanSq (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (n : ℕ) : ℝ := ∫ k, rowCov (n + 1) ε g lam (energy (n + 1) ε g lam) R k ^ 2 ∂torusObsLaw (n + 1) ε g lam R ⊤ 0

theorem meanSq_nonneg (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (n : ℕ) : 0 ≤ meanSq ε g lam R n := integral_nonneg fun _ => sq_nonneg _

private theorem sq_le_of_abs {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem exists_meanSq : ∃ (D : ℝ) (Cm : ℕ → ℝ), 1 ≤ D ∧ (∀ m, 0 ≤ Cm m) ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsFerroParam g (-lam) → criticalMass ε g < lam → chiTop ε g lam ⊤ < ⊤ →
    (∀ {R Q : ℝ} {p : ℕ}, 2 ≤ R → 0 ≤ Q → 2 ≤ p → (∀ f : Space → ℝ, IsC2Source f → |latticeRow ε g lam R (unitSource ε R f)| ≤ Q * (1 + c2Amplitude f 0) ^ p) →
      ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, meanSq ε g lam R n ≤ (D ^ p * Q + η) ^ 2 * Cm (p * 2)) ∧
    (∀ {R Q b d : ℝ} {p : ℕ} {v : Site → ℝ} {s : Finset Site}, 2 ≤ R → 0 ≤ Q → 2 ≤ p → Summable v → (∀ y, 0 ≤ v y) →
      (∀ (N : ℕ) [NeZero N], ∀ y ∈ s, ∀ y' ∈ s, d ≤ torusCutKernel N ε R (torusProj N (y - y'))) →
      (∀ f : Space → ℝ, IsC2Source f → |latticeRow ε g lam R (unitSource ε R f) - b * ∑' y, unitSource ε R f y * v y| ≤ Q * (1 + c2Amplitude f 0) ^ p) →
      ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop, b ^ 2 * (d * (∑ y ∈ s, v y) ^ 2) / 2 - (D ^ p * Q + η) ^ 2 * Cm (p * 2) ≤ meanSq ε g lam R n) ∧
    ∀ R₁ : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ R ∈ Set.Icc 2 R₁, meanSq ε g lam R n ≤ B := by
  obtain ⟨D, hD, htr⟩ := exists_transfer
  obtain ⟨C₁, hball⟩ := eventually_ballMass
  obtain ⟨Cm, hmom⟩ := exists_moment C₁
  refine ⟨D, fun m => max (Cm m) 0, hD, fun m => le_max_right _ _, fun {ε g lam} hε hg hlam hχ => ?_⟩
  have hball := hball hε hg hlam hχ
  have hmon {R : ℝ} (hR : 2 ≤ R) : cutSusceptibility ε g lam R ≤ chiTop ε g lam ⊤ := by
    rw [← chiTop_ofReal ε g lam (by linarith : (0 : ℝ) < R)]
    exact ((freeLawLimitsMonotone ε hε g lam ⊤ hg ENNReal.zero_lt_top).2.2.2.2 _ lam (ENNReal.ofReal_pos.2 (by linarith)) le_top le_rfl hg).1
  have hmom' {n : ℕ} (hn : HasBallMass ε C₁ torusNorm (twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0))) {R : ℝ} (hR : 2 ≤ R) (hRn : R ≤ n) {q : ℕ} (hq : 1 ≤ q) :=
    hmom (n + 1) ε g lam hε.1 hε.2 hg hlam hn R (by linarith) (by push_cast; linarith) (q * 2) (by omega)
  have hprob (n : ℕ) (R : ℝ) : IsProbabilityMeasure (torusObsLaw (n + 1) ε g lam R ⊤ 0) := ObsLaws.isProbabilityMeasure_obsLaw hg.1 R ⊤ 0
  have hcont {n : ℕ} {R : ℝ} (hR : 2 ≤ R) : Continuous (rowCov (n + 1) ε g lam (energy (n + 1) ε g lam) R) :=
    continuous_rowCov hε hg (continuous_energy ε g lam) (growth_energy ε g lam) (by linarith)
  -- the square of a function that is bounded by the amplitude
  have hsq {n : ℕ} (hn : HasBallMass ε C₁ torusNorm (twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0))) {R : ℝ} (hR : 2 ≤ R) (hRn : R ≤ n) {q : ℕ} (hq : 1 ≤ q) {F : TorusField (n + 1) → ℝ} (hF : AEStronglyMeasurable F (torusObsLaw (n + 1) ε g lam R ⊤ 0)) {S : ℝ}
      (h : ∀ k, |F k| ≤ S * (1 + torusDifferenceAmplitude (n + 1) ε R 0 k) ^ q) :
      Integrable (fun k => F k ^ 2) (torusObsLaw (n + 1) ε g lam R ⊤ 0) ∧ ∫ k, F k ^ 2 ∂torusObsLaw (n + 1) ε g lam R ⊤ 0 ≤ S ^ 2 * max (Cm (q * 2)) 0 := by
    obtain ⟨m1, m2⟩ := hmom' hn hR hRn hq
    have e (k : TorusField (n + 1)) : F k ^ 2 ≤ S ^ 2 * (1 + torusDifferenceAmplitude (n + 1) ε R 0 k) ^ (q * 2) := (sq_le_of_abs (h k)).trans_eq (by rw [mul_pow, ← pow_mul])
    have hi : Integrable (fun k => F k ^ 2) (torusObsLaw (n + 1) ε g lam R ⊤ 0) := (m1.const_mul (S ^ 2)).mono' (hF.pow 2) (ae_of_all _ fun k => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact e k)
    refine ⟨hi, (integral_mono hi (m1.const_mul (S ^ 2)) e).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (m2.trans (le_max_left _ _)) (sq_nonneg _)
  have hlarge (R : ℝ) : ∀ᶠ n : ℕ in atTop, R ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop R
  refine ⟨fun {R Q p} hR hQ hp H {η} hη => ?_, fun {R Q b d p v s} hR hQ hp hv hv0 hd H {η} hη => ?_, fun R₁ => ?_⟩
  · have h1 := htr hε hg hR ((hmon hR).trans_lt hχ) (L := fun _ => 0) hQ hp (by simpa using H) hη
    filter_upwards [h1, hball, hlarge R] with n h1 hn hRn
    simp only [sub_zero] at h1
    exact (hsq hn hR hRn (by omega) (hcont hR).aestronglyMeasurable h1).2
  · have h1 := htr hε hg hR ((hmon hR).trans_lt hχ) (L := fun k => b * ∑' y, k y * v y) hQ hp H hη
    filter_upwards [h1, hball, hlarge R] with n h1 hn hRn
    obtain ⟨a1, a2⟩ := second_moment_ge (N := n + 1) hε hg (by linarith : 0 < R) hv hv0 s (hd (n + 1))
    set μ := torusObsLaw (n + 1) ε g lam R ⊤ 0 with hμ
    have hX : Continuous (pairLift (N := n + 1) v) := continuous_pairLift hv
    set J := rowCov (n + 1) ε g lam (energy (n + 1) ε g lam) R with hJ
    have h2 : ∀ k, |J k - b * pairLift v k| ≤ (D ^ p * Q + η) * (1 + torusDifferenceAmplitude (n + 1) ε R 0 k) ^ p := h1
    obtain ⟨b1, b2⟩ := hsq hn hR hRn (by omega) (((hcont hR).sub (hX.const_mul b)).aestronglyMeasurable) h2
    have b1 : Integrable (fun k => (J k - b * pairLift v k) ^ 2) μ := b1
    have b2 : ∫ k, (J k - b * pairLift v k) ^ 2 ∂μ ≤ (D ^ p * Q + η) ^ 2 * max (Cm (p * 2)) 0 := b2
    have i1 : Integrable (fun k => pairLift v k ^ 2) μ := a1.integrable_sq
    have hJ2 : MemLp J 2 μ := by
      have m1 : MemLp (fun k => J k - b * pairLift v k) 2 μ := (memLp_two_iff_integrable_sq ((hcont hR).sub (hX.const_mul b)).aestronglyMeasurable).2 b1
      have := m1.add (a1.const_mul b)
      refine this.ae_eq (ae_of_all _ fun k => ?_)
      simp
    have i2 : ∫ k, (b ^ 2 * pairLift v k ^ 2 / 2 - (J k - b * pairLift v k) ^ 2) ∂μ ≤ ∫ k, J k ^ 2 ∂μ := by
      refine integral_mono (((i1.const_mul (b ^ 2)).div_const 2).sub b1) hJ2.integrable_sq fun k => ?_
      have := sq_nonneg (2 * J k - b * pairLift v k)
      change b ^ 2 * pairLift v k ^ 2 / 2 - (J k - b * pairLift v k) ^ 2 ≤ J k ^ 2
      nlinarith
    rw [integral_sub ((i1.const_mul (b ^ 2)).div_const 2) b1, integral_div, integral_const_mul] at i2
    have h6 := mul_le_mul_of_nonneg_left a2 (sq_nonneg b)
    change _ ≤ ∫ k, J k ^ 2 ∂μ
    linarith
  · obtain ⟨C, hC, N₀, hcr⟩ := exists_rowCov_le hε hg R₁ (chiTop ε g lam ⊤).toReal
    refine ⟨C ^ 2 * max (Cm (1 * 2)) 0, by positivity, ?_⟩
    filter_upwards [hball, hlarge R₁, eventually_ge_atTop N₀] with n hn hRn hn0 R hR
    refine (hsq hn hR.1 (hR.2.trans hRn) le_rfl (hcont hR.1).aestronglyMeasurable fun k => ?_).2
    rw [pow_one]
    exact hcr R hR.1 hR.2 ((hmon hR.1).trans_eq (ENNReal.ofReal_toReal hχ.ne).symm) (n + 1) (hn0.trans (Nat.le_succ n)) _ (torusDifferenceAmplitude_nonneg (by linarith [hR.1]) 0 k) k
      fun z => abs_le_amplitude hε.1 (by linarith [hR.1]) k z

end Phi44Eps.Proofs.SpecificHeat
