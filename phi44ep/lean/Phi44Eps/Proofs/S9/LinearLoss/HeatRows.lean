module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Statements.S9.Amplitude
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S9.Tangent.Moment
import Phi44Eps.Proofs.S9.BackwardPath.Rates

/-!
# Uniform heat rows in the lattice proof

Paper `paper/phi44eps.tex`, lines 970 and 3270. The differences of `Q_r`
through order four have the size of two unit probes, with the factor
`r⁻ᵏ` for a difference of order `k`.
-/

public section

namespace Phi44Eps.Proofs.LinearLoss

theorem iteratedLatticeDiff_shift (dirs : List (Fin 3)) (s : ℝ)
    (f : Field) (z x : Site) : iteratedLatticeDiff dirs (fun w => s * f (w - z)) x =
      s * iteratedLatticeDiff dirs f (x - z) := by
  induction dirs generalizing x with
  | nil => rfl
  | cons i l ih =>
    change iteratedLatticeDiff l _ (x + Pi.single i 1) - iteratedLatticeDiff l _ x =
      s * (iteratedLatticeDiff l f (x - z + Pi.single i 1) - iteratedLatticeDiff l f (x - z))
    rw [ih, ih, show x + Pi.single i 1 - z = x - z + Pi.single i 1 by abel]
    ring

/-- The factor `r^{-(3+α)}` in the differentiated heat kernel. -/
theorem exists_flowRow_bound : ∃ C : ℝ, 0 < C ∧
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 1 ≤ r → ∀ (dirs : List (Fin 3)), dirs.length ≤ 4 →
    ∀ (x y : Site),
      |iteratedLatticeDiff dirs (fun z => flowKernel ε r (z - y)) x| ≤
      C * r⁻¹ ^ dirs.length * (r ^ (-((3 + alphaExp ε) / 2))) ^ 2 *
        Real.exp (-‖scaledSite r x - scaledSite r y‖) := by
  choose K hK using fun k : ℕ => heatKernelBounds.1 k 1 one_pos
  set S := |K 0| + |K 1| + |K 2| + |K 3| + |K 4| + 1 with hS
  have hS0 : 0 < S := by positivity
  have hKS (k : ℕ) (hk : k ≤ 4) : K k ≤ S := by
    have h0 := abs_nonneg (K 0)
    have h1 := abs_nonneg (K 1)
    have h2 := abs_nonneg (K 2)
    have h3 := abs_nonneg (K 3)
    have h4 := abs_nonneg (K 4)
    interval_cases k
    · linarith [le_abs_self (K 0)]
    · linarith [le_abs_self (K 1)]
    · linarith [le_abs_self (K 2)]
    · linarith [le_abs_self (K 3)]
    · linarith [le_abs_self (K 4)]
  refine ⟨2 * S, by positivity, fun ε hε r hr dirs hk x y => ?_⟩
  set k := dirs.length
  have hr0 := one_pos.trans_le hr
  have hd := BackPath.cutMass_pos' hε hr0
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have hα' : alphaExp ε ≤ 2 := by unfold alphaExp; linarith [hε.2]
  have hdle : cutMass ε r ≤ r ^ (-alphaExp ε) := by
    rw [Real.rpow_neg hr0.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hr0 _)]
    exact SourceTangent.cutMass_mul_rpow_le hε.1 hε.2 hr0
  have e1 : (fun z => flowKernel ε r (z - y)) = fun z =>
      (alphaExp ε * cutMass ε r) * heatKernel (r ^ 2) (z - y) := rfl
  rw [e1, iteratedLatticeDiff_shift, abs_mul, abs_of_nonneg (mul_nonneg hα hd.le)]
  have h := hK k (r ^ 2) (one_le_pow₀ hr) (x - y) dirs rfl
  have e2 : (r ^ 2) ^ (-((3 + (k : ℝ)) / 2)) = r⁻¹ ^ k * (r ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, inv_pow, ← mul_inv, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le]
    congr 1
    push_cast
    ring
  have e3 : siteNorm (x - y) / r = ‖scaledSite r x - scaledSite r y‖ := by
    rw [scaledSite, scaledSite, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, siteNorm_sub, div_eq_inv_mul]
  rw [e2, Real.sqrt_sq hr0.le, one_mul, e3] at h
  have hpow : r ^ (-alphaExp ε) * (r ^ 3)⁻¹ = (r ^ (-((3 + alphaExp ε) / 2))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0, ← Real.rpow_natCast,
      ← Real.rpow_mul hr0.le]
    congr 1
    ring
  calc _ ≤ (alphaExp ε * cutMass ε r) * (K k * (r⁻¹ ^ k * (r ^ 3)⁻¹) * Real.exp (-‖scaledSite r x - scaledSite r y‖)) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hα hd.le)
    _ ≤ (2 * r ^ (-alphaExp ε)) * (S * (r⁻¹ ^ k * (r ^ 3)⁻¹) * Real.exp (-‖scaledSite r x - scaledSite r y‖)) := by
      refine mul_le_mul (mul_le_mul hα' hdle hd.le (by norm_num)) ?_ ((abs_nonneg _).trans h) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKS k hk) (by positivity)) (Real.exp_pos _).le
    _ = _ := by rw [← hpow]; ring

end Phi44Eps.Proofs.LinearLoss
