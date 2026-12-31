module

public import Phi44.Statements.S12.ResponseComparison
import Phi44.Proofs.S12.Step.GradientTelescope
import Phi44.Proofs.S12.Step.Recent
import Phi44.Proofs.S12.Step.Telescope
import Phi44.Proofs.S12.Exist.Wave
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-! The estimates of (e.recent), paper lines 4372–4377. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

theorem recent_response {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) {M : ℕ}
    (hb : 1 < (D.b : ℝ)) (hkap : 0 < D.kap)
    (k : TorusSite (D.side M)) (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
    (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    [IsProbabilityMeasure (T.gibbs M)] (hX : MemLp (wave k) 2 (T.gibbs M))
    (hresp : IsResponseFamily (T.gibbs M) (wave k) (waveCoeff k) A Z G)
    {a m : ℕ} (ham : a < m) (δ : ℕ → ℝ)
    (hδ : ResponseHypothesis (depthChain D.b D.Q M (T.lam M) g) k Z D.kap m δ)
    {R : ℝ} (hR : R ∈ Set.Icc (D.ell m) (D.ell (m + 1))) :
    let μ := T.gibbs M
    let W := fun r => nonlinearResponse μ (wave k) (Z r)
    let α := fun r => responseCoeff μ (wave k) (Z r)
    let U := fun r => nonlinearResponseGrad μ (wave k) (Z r) (G r) (waveCoeff k)
    let q := (D.b : ℝ) ^ D.kap
    (∀ r s : ℝ, 0 < s → s ≤ r →
      sqNormField μ (fun φ x => G r φ x - G s φ x) ≤ ENNReal.ofReal (α r - α s) ∧ α s ≤ α r ∧
      α r - α s ≤ ((r / s) ^ 2 - 1) * (sqNorm μ (W s)).toReal / s ^ 2) →
    Real.sqrt (sqNorm μ (W (D.ell a))).toReal ≤ q ^ (m - a) * δ m * D.ell a ∧
    (0 ≤ α R - α (D.ell a) ∧ α R - α (D.ell a) ≤
      (D.b : ℝ) ^ 4 * (q ^ 2 / (q ^ 2 - 1)) * (q ^ (m - a) * δ m) ^ 2) ∧
    Real.sqrt (sqNormField μ (fun φ x => U R φ x - U (D.ell a) φ x)).toReal ≤
      2 * (D.b : ℝ) ^ 4 * (q / (q - 1)) * (q ^ (m - a) * δ m) := by
  intro μ W α U q hcmp
  have hb₀ : 0 < (D.b : ℝ) := by linarith
  have hell (i : ℕ) : 0 < D.ell i := pow_pos hb₀ _
  have hq : 1 < q := Real.one_lt_rpow hb hkap
  have hδ₀ (i : ℕ) (hi : i ≤ m) : 0 ≤ δ i := (hδ.2.1 i hi).1.le
  have hdec (i : ℕ) (hi : i < m) : δ i ≤ q * δ (i + 1) := (hδ.2.2.2 i hi).1
  obtain ⟨hea, hsum, hsq⟩ := recent_size_sums hq δ ham.le hδ₀ hdec
  have hsize (i : ℕ) (hi : i < m) :
      (sqNorm μ (W (D.ell i))).toReal ≤ (δ i * D.ell i) ^ 2 := by
    have hbound : sqNorm μ (W (D.ell i)) ≤ ENNReal.ofReal ((δ i * D.ell i) ^ 2) := (hδ.2.2.2 i hi).2
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hh
  have hR₀ : 0 < R := (hell m).trans_le hR.1
  let r (i : ℕ) := if i < m then D.ell i else R
  have hlength (i : ℕ) (hi : i < m) :
      r i = D.ell i ∧ r i ≤ r (i + 1) ∧ r (i + 1) ≤ (D.b : ℝ) ^ 2 * r i := by
    have ht : D.ell (i + 2) = D.ell i * (D.b : ℝ) ^ 2 := by
      exact pow_add _ _ _
    have hmono (u v : ℕ) (h : u ≤ v) : D.ell u ≤ D.ell v := pow_le_pow_right₀ hb.le h
    refine ⟨ite_eq_left hi, ?_, ?_⟩
    · simp only [r, ite_eq_left hi]
      split_ifs with h
      · exact hmono _ _ (by omega)
      · exact (hmono _ _ hi.le).trans hR.1
    · simp only [r, ite_eq_left hi]
      rw [mul_comm, ← ht]
      split_ifs with h
      · exact hmono _ _ (by omega)
      · have he : i + 2 = m + 1 := by omega
        exact he.symm ▸ hR.2
  have hr (i : ℕ) : 0 < r i := by
    dsimp only [r]
    split_ifs
    · exact hell _
    · exact hR₀
  have hW (s : ℝ) (hs : 0 < s) : IsWeakGrad μ (W s) (U s) := by
    have hx := S12Exist.waveWeakGrad (μ := μ) hX
    have h := TwoGrad.weakGrad_lincomb (hresp s hs).2.1 hx 1 (-(α s : ℂ))
    change IsWeakGrad μ (fun φ => Z s φ - (α s : ℂ) * wave k φ)
      (fun φ x => G s φ x - (α s : ℂ) * waveCoeff k x)
    simpa only [one_mul, neg_mul, sub_eq_add_neg] using h
  have hinterval (i : ℕ) (hi : i < m) :
      0 ≤ α (r (i + 1)) - α (r i) ∧
      α (r (i + 1)) - α (r i) ≤ (D.b : ℝ) ^ 4 * δ i ^ 2 ∧
      Real.sqrt (sqNormField μ (fun φ x => U (r (i + 1)) φ x - U (r i) φ x)).toReal ≤
        2 * (D.b : ℝ) ^ 4 * δ i := by
    obtain ⟨hri, hle, hband⟩ := hlength i hi
    obtain ⟨hgrad, hα, hα'⟩ := hcmp (r (i + 1)) (r i) (hr i) hle
    let dα := α (r (i + 1)) - α (r i)
    have hδα : 0 ≤ dα := sub_nonneg.mpr hα
    have hsmall := recent_one_interval hb.le (hr i) hle hband (hδ₀ i hi.le) (hδ.2.1 i hi.le).2
      (by rw [hri]; exact hsize i hi) hα'
    refine ⟨hδα, hsmall.1, ?_⟩
    let E := fun φ x => G (r (i + 1)) φ x - G (r i) φ x
    let c := fun (_ : TorusField (D.side M)) x => waveCoeff k x
    have hE (x) : MemLp (fun φ => E φ x) 2 μ :=
      ((hresp _ (hr (i + 1))).2.1.2.1 x).sub ((hresp _ (hr i)).2.1.2.1 x)
    have hc (x) : MemLp (fun φ => c φ x) 2 μ := memLp_const _
    have hh : (fun φ x => U (r (i + 1)) φ x - U (r i) φ x) =
        fun φ x => E φ x + (-(dα : ℂ)) * c φ x := by
      funext φ x
      simp only [U, nonlinearResponseGrad, E, c, dα, α, Complex.ofReal_sub]
      ring
    have hc₁ : Real.sqrt (sqNormField μ c).toReal = 1 := by
      dsimp only [c]
      have he : classicalGrad (wave k) = c := funext fun φ => funext fun x => S12Exist.wavePartial k x φ
      have hn := S12Exist.waveGrad_sqNorm (μ := μ) k
      rw [he] at hn
      change Real.sqrt (sqNormField μ c).toReal = 1
      rw [hn, ENNReal.toReal_one, Real.sqrt_one]
    rw [hh]
    refine (field_norm_add hE (fun x => (hc x).const_mul _)).trans ?_
    rw [field_norm_scale _ hc, hc₁, mul_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδα]
    have hg := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgrad
    rw [ENNReal.toReal_ofReal hδα] at hg
    exact (add_le_add (Real.sqrt_le_sqrt hg) (le_refl dα)).trans hsmall.2
  have hfinal : r (a + (m - a)) = R := ite_eq_right (by omega)
  have hstart : r a = D.ell a := ite_eq_left ham
  refine ⟨?_, ⟨sub_nonneg.mpr (hcmp R (D.ell a) (hell a)
    ((pow_le_pow_right₀ hb.le ham.le).trans hR.1)).2.1, ?_⟩, ?_⟩
  · have hh := Real.sqrt_le_sqrt (hsize a ham)
    rw [Real.sqrt_sq (mul_nonneg (hδ₀ a ham.le) (hell a).le)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hea (hell a).le)
  · have htel (d : ℕ) (hd : a + d ≤ m) :
        α (r (a + d)) - α (r a) ≤ ∑ i ∈ Finset.range d, (D.b : ℝ) ^ 4 * δ (a + i) ^ 2 := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        have hh := (hinterval (a + d) (by omega)).2.1
        linarith only [hh, ih (by omega)]
    have hh := htel (m - a) (by omega)
    rw [hfinal, hstart, ← Finset.mul_sum] at hh
    exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hb₀.le _))
  · have hh := gradient_telescope (fun i => U (r i)) (fun i => (hW (r i) (hr i)).2.1)
      a (m - a) (fun i => 2 * (D.b : ℝ) ^ 4 * δ (a + i))
      (fun i hi => (hinterval (a + i) (by omega)).2.2)
    rw [hfinal, hstart, ← Finset.mul_sum] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * (D.b : ℝ) ^ 4 by positivity)).trans_eq ?_)
    ring

end Phi44.Proofs.S12Step
