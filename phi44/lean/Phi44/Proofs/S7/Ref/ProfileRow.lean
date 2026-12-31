module

public import Phi44.Proofs.S7.Ref.ProfileDecay
import Phi44.Proofs.S7.Ref.WeightedForm
import Phi44.Proofs.Foundations.S7.RefChain.Chain
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage

/-!
# The one-link row sum

Paper line 679. The one-link identity identifies `refJ` with the
multilevel profile at successive levels, and the scaled exponential can
then be summed uniformly over the coarse torus.
-/

open scoped Matrix

namespace Phi44.Proofs

/-- Row sums for the single-step conditional mean are uniformly bounded
by a constant times the reciprocal block width. -/
public theorem refJ_row_sum_le (hp : GaussianReference.planeWave.Stmt)
    (ha : GaussianReference.alias.Stmt) (hf : TorusFourier.Stmt)
    (hpoisson : TorusPoissonSummation.Stmt) (hcontour : ContourShift.periodic.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ m → ∀ x : TorusSite (b * N), ∑ y, |refJ b (m - 1) N ν (t / (b : ℝ) ^ 2) x y| ≤ C / b := by
  obtain ⟨r, hr, K, hK, hprof⟩ := condMean_decay_graph hp ha hf hpoisson hcontour
  obtain ⟨L, hL, hsum⟩ := torusDist1_exp_row_le (half_pos hr)
  refine ⟨K * Real.exp (2 * r) * L, by positivity, ?_⟩
  intro b N _ _ hb hodd hN m ν hν t ht _hm x
  let m' := m - 1
  obtain ⟨u, _, _, _, hdist⟩ := profileOffset_exists x
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hbound (y : TorusSite N) :
      |refJ b m' N ν (t / (b : ℝ) ^ 2) x y| ≤
        K * (b : ℝ)⁻¹ * Real.exp (-r * (torusDist1 x (scaleSite b y) : ℝ) / b) := by
    let H (s : ℕ) [NeZero s] : Prop := ∀ w : TorusSite (s * N),
      |(refCov b m' (s * N) ν (t / (s : ℝ) ^ 2) * (blockAvg s N)ᵀ *
        (refCov b (m' + 1) N ν t)⁻¹) w y| ≤
        K * (s : ℝ)⁻¹ * Real.exp (-r * (torusDist1 w (scaleSite s y) : ℝ) / s)
    have hActual : H (b ^ (m' + 1 - m')) := by
      intro w
      simpa only [Nat.cast_pow, condMean] using (hprof b N hb hodd hN (m' + 1) ν hν t ht m' (Nat.le_succ m') w y).1
    have hside : b ^ (m' + 1 - m') = b := by rw [Nat.add_sub_cancel_left, pow_one]
    have htransport (s' : ℕ) [NeZero s'] (he : b ^ (m' + 1 - m') = s') : H s' := by
      subst s'
      exact hActual
    have hone : H b := htransport b hside
    have hB : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    have hlink := (referenceChain_of referenceMatricesPosDef blockAvgMulTranspose b hodd N m' ν
      (t / (b : ℝ) ^ 2) hνpos (div_pos ht.1 (pow_pos hB 2))).2.2
    rw [mul_div_cancel₀ _ (pow_pos hB 2).ne'] at hlink
    rw [hlink]
    exact hone x
  have he (y : TorusSite N) : Real.exp (-r * (torusDist1 x (scaleSite b y) : ℝ) / b) ≤
      Real.exp (2 * r) * Real.exp (-(r / 2) * (torusDist1 u y : ℝ)) := by
    have hh := profileDistance_ge x u y hdist
    have hd : torusDist x (scaleSite b y) / (b : ℝ) ≤
        (torusDist1 x (scaleSite b y) : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_right (torusDist_le_dist1 ..) (Nat.cast_nonneg _)
    rw [← Real.exp_add, mul_div_assoc]
    apply Real.exp_le_exp.mpr
    have hh' : (torusDist1 u y : ℝ) ≤ 4 + 2 * ((torusDist1 x (scaleSite b y) : ℝ) / (b : ℝ)) := by
      linarith only [hh, hd]
    have hhalf : 0 ≤ r / 2 := (half_pos hr).le
    nlinarith only [mul_le_mul_of_nonneg_left hh' hhalf]
  change ∑ y, |refJ b m' N ν (t / (b : ℝ) ^ 2) x y| ≤ _
  calc
    _ ≤ ∑ y, K * (b : ℝ)⁻¹ * (Real.exp (2 * r) * Real.exp (-(r / 2) * (torusDist1 u y : ℝ))) :=
      Finset.sum_le_sum fun y _ => (hbound y).trans (mul_le_mul_of_nonneg_left (he y) (by positivity))
    _ = K * (b : ℝ)⁻¹ * Real.exp (2 * r) * ∑ y, Real.exp (-(r / 2) * (torusDist1 u y : ℝ)) := by
      simp only [mul_assoc, Finset.mul_sum]
    _ ≤ K * (b : ℝ)⁻¹ * Real.exp (2 * r) * L :=
      mul_le_mul_of_nonneg_left (hsum N u) (by positivity)
    _ = _ := by ring

end Phi44.Proofs
