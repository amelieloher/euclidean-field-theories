module

public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S7b.Inv.Coercivity
import Phi44.Proofs.S7b.Inv.OneSite
import Phi44.Proofs.S7.Coercive.Geometry

/-! Proposition 7.10 (paper, lines 1287–1315). -/

open Filter MeasureTheory Finset
open scoped Matrix Topology ENNReal

namespace Phi44.Proofs

/-- The two transfer estimates of Proposition 7.10. -/
public theorem transferBounds_of (h1 : Phi44.MixtureCoercivity.Stmt)
    (h2 : Phi44.TorusSobolevHardy.Stmt) (h3 : Phi44.HSInverse.WeightedBound.Stmt)
    (h4 : Phi44.GibbsLaw.ExpMoments.Stmt) : Phi44.TransferBounds.Stmt := by
  obtain ⟨c, hc, hMix⟩ := h1
  obtain ⟨Cₛ, hSob⟩ := h2
  let S := max 1 Cₛ
  let K := (Real.exp (4 / 3) * 8202) ^ (3 / 4 : ℝ)
  let C := max (K * S / c) c⁻¹
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := (inv_pos.mpr hc).trans_le (le_max_right _ _)
  unfold TransferBounds.Stmt
  filter_upwards [hMix, Ioc_mem_nhdsGT zero_lt_one] with c₀ hMix hc₀
  filter_upwards [hMix] with ϱ hMix
  filter_upwards [hMix] with κ hMix
  filter_upwards [hMix] with δ hMix
  filter_upwards [hMix] with Λ hMix
  filter_upwards [hMix, Ioc_mem_nhdsGT zero_lt_one] with ζ hMix hζ
  filter_upwards [hMix] with ϱ' hMix
  refine ⟨C, hC, ?_⟩
  filter_upwards [hMix] with b hMix
  filter_upwards [hMix] with ε₀ hMix
  intro θ hθ Λ' ς hb hbodd n hn hne m V hV p
  let X := TorusSite (b * n)
  let W := conditionalPotential b V p
  let a := c * ((b : ℝ) ^ 2)⁻¹
  let d (i j : X) := c₀ * torusDist i j / b
  have hb₁ : 1 ≤ b := NeZero.pos b
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr hb₁
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hVs, hco⟩ := hMix θ hθ Λ' ς hbodd n hne m V hV
  have hW := shift_conditional_bounded hVs p
  have hH : HessianGE a W :=
    shift_conditional_hessianGE (hVs.contDiff.of_le (by simp)) hc p (fun φ f => by
      simpa only [one_mul, div_one] using hco _ (inv_one_isMultiplier hc₀.1.le hζ.1.le) φ f)
  obtain ⟨hDensity, hProb, _⟩ := h4 X W a ha (hW.contDiff.of_le (by simp)) hH
  refine ⟨hDensity, ?_, ?_⟩
  · intro J hJ x y
    have hs (f : TorusField (b * n)) :
        Real.sqrt (∑ z, f z ^ 4) ≤ S *
          (f ⬝ᵥ ((-laplacian (b * n) +
            ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix X X ℝ)) *ᵥ f)) := by
      have hh := hSob b (b * n) hb₁ (Nat.le_mul_of_pos_right _ (NeZero.pos n)) f x
      have hnonneg : 0 ≤ ∑ z, f z ^ 2 / (1 + torusDist z x) ^ 2 :=
        sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      refine (le_add_of_nonneg_right hnonneg).trans (hh.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) ((by positivity :
        0 ≤ ((b : ℝ) ^ 2)⁻¹ * ∑ z, f z ^ 2).trans (inv_mass_le_form f))
    refine (inv_oneSite hbodd p hVs hProb hc hS hc₀.2 hζ.1.le hζ.2 hco hc₀.1.le hs hJ x y).trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left (K * S / c) c⁻¹) (Real.rpow_nonneg hb₀.le _)) (Real.exp_nonneg _)
  · intro k hk p' hp' F u hF₂ hFp hu I
    have hdd (i : X) : d i i = 0 := by simp only [d, coercive_dist_self, mul_zero, zero_div]
    have hWeighted (i₀ : X) (φ f : TorusField (b * n)) :
        a * ∑ i, f i ^ 2 ≤ ∑ i, ∑ j, Real.exp (d i i₀) * f i *
          sitePartial i (sitePartial j W) φ * (Real.exp (-d j i₀) * f j) := by
      let ρ (i : X) := Real.exp (d i i₀)
      have h := hco ρ (inv_exp_isMultiplier hc₀.1.le hζ.1.le i₀) φ f
      have hl := mul_le_mul_of_nonneg_left (inv_mass_le_form f) hc.le
      rw [← mul_assoc] at hl
      refine (hl.trans h).trans_eq ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [inv_conditional_secondPartial (hVs.contDiff.of_le (by simp)) p]
      change ρ i * f i * (_ * (f j / ρ j)) = _
      rw [Real.exp_neg, div_eq_mul_inv]
      dsimp only [ρ]
      ring
    have hk' : 1 ≤ k := by rcases hk with rfl | rfl <;> decide
    have h := (h3 X W a a d ha ha hW hH hdd hWeighted).2 k hk' p' hp' F u hF₂ hFp hu I
    have hkernel (I' : Fin k → X) : -(∑ j, d (I' j) (I j)) =
        -(c₀ / b) * ∑ j, torusDist (I j) (I' j) := by
      simp only [d, div_eq_mul_inv, neg_mul, mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      rw [coercive_dist_comm (I' j)]
      ring
    simp_rw [hkernel] at h
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hfactor : a⁻¹ = c⁻¹ * (b : ℝ) ^ 2 := by
      simp only [a, mul_inv, inv_inv]
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end Phi44.Proofs
