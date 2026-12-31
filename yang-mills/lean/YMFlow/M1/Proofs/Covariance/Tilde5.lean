module

public import YMFlow.M1.Proofs.Covariance.Tilde4
import YMFlow.Lib.Misc.Misc01

/-!
# Covariance: the diagonal bound and the expansion of the variance
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

theorem nsq_unit (e : Link ℤ) (k : Dir → ℝ) :
    nsq (fourierField ⇑(Finsupp.single e (1 : ℝ)) k) = 1 := by
  classical
  have h : ∀ i, fourierField ⇑(Finsupp.single e (1 : ℝ)) k i =
      if i = e.2 then star (ewave k e.1) else 0 := by
    intro i
    unfold fourierField
    rw [tsum_eq_single e.1]
    · by_cases hi : i = e.2
      · subst hi
        simp
      · have : e ≠ (e.1, i) := fun h' => hi (by rw [h']) 
        simp [this, hi]
    · intro x hx
      have : e ≠ (x, i) := fun h' => hx (by rw [h'])
      simp [this]
  unfold nsq
  simp only [h]
  rw [Finset.sum_eq_single e.2]
  · simp [Complex.normSq_eq_norm_sq, Lib.Misc.norm_wave]
  · intro i _ hi
    simp [hi]
  · simp

theorem unit_pair_le {Y : Kern} {κ : ℝ} (hκ : 0 ≤ κ)
    (hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)) (hLap : Facts.LaplacianStmt)
    (e : Link ℤ) :
    fourierPair Y.transInv ⇑(Finsupp.single e (1 : ℝ)) ⇑(Finsupp.single e (1 : ℝ)) ≤
      ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, κ * (hsq k)⁻¹ := by
  rw [fourierPair_eq hκ hG hLap]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg ?_ (hLap.2.2.1.const_mul κ) ?_
  · filter_upwards [ae_good hκ hG hLap ⇑(Finsupp.single e (1 : ℝ))] with k hk using hk.2.1
  · filter_upwards [ae_good hκ hG hLap ⇑(Finsupp.single e (1 : ℝ))] with k hk
    have := hk.2.2
    rwa [nsq_unit, mul_one] at this

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem quad_expand {L : Link ℤ → LieIdx N → Ω → ℝ} (hl : ∀ e a, MemLp (L e a) 2 P)
    (g : Link ℤ →₀ ℝ) (a : LieIdx N) :
    ∫ ω, gcomb (tfield L) g a ω ^ 2 ∂P =
      ∑ e ∈ g.support, ∑ e' ∈ g.support, g e * g e' * tcov P L (e, a) (e', a) := by
  have h1 : ∀ ω, gcomb (tfield L) g a ω ^ 2 =
      ∑ e ∈ g.support, ∑ e' ∈ g.support, g e * g e' * (L e a ω * L e' a ω) := by
    intro ω
    unfold gcomb
    simp only [yc_tfield, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
  have hi : ∀ e e', Integrable (fun ω => g e * g e' * (L e a ω * L e' a ω)) P := fun e e' =>
    ((hl e a).integrable_mul (hl e' a)).const_mul _
  simp_rw [h1]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun e' _ => hi e e']
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ fun e' _ => hi e e']
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [integral_const_mul]
  rfl

end YMFlow.M1.Covariance
