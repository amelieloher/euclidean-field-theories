module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Gaussian
public import KPZ.Proofs.Foundations.Flow.KernelBound.JetField
public import KPZ.Proofs.Foundations.Flow.KernelBound.HeatJet
import Mathlib.Data.List.OfFn

/-!
# Moments for the derivatives of the bridge exponential

Multilinear derivatives are controlled by finitely many coordinate derivatives.
The exponential of each coordinate evaluation has a uniform Gaussian bound.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.KernelProof

variable {N : ℕ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

/-- The finite tuples of at most the prescribed length used to evaluate a jet. -/
abbrev JetIndices (N j : ℕ) := Σ k : Fin (j + 1), Fin k.val → Fin N

instance (N j : ℕ) : Nonempty (JetIndices N j) :=
  ⟨⟨⟨0, Nat.zero_lt_succ j⟩, Fin.elim0⟩⟩

/-- A common bound on the derivative norms of the exponential. -/
def expJetBound (j : ℕ) (g : (Fin N → ℝ) → NoiseSpace l) (ξ : NoiseSpace l → Ω → ℝ)
    (z : Fin N → ℝ) (ω : Ω) : ℝ :=
  j.factorial * Real.exp ((j + 1 : ℝ) *
    (1 + ∑ u : JetIndices N j, |ξ (coordinateDeriv (List.ofFn u.2) g z) ω|))

omit [MeasurableSpace Ω] in
private theorem norm_iteratedFDeriv_noise_le (j : ℕ)
    {g : (Fin N → ℝ) → NoiseSpace l} {G : (Fin N → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (ω : Ω) (z : Fin N → ℝ)
    (heq : ∀ α, coordinateDeriv α G z = ξ (coordinateDeriv α g z) ω)
    (k : ℕ) (hk : k ≤ j) :
    ‖iteratedFDeriv ℝ k G z‖ ≤ ∑ u : JetIndices N j,
      |ξ (coordinateDeriv (List.ofFn u.2) g z) ω| := by
  classical
  let i : Fin (j + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  refine (opNorm_le_sum_coordinate (iteratedFDeriv ℝ k G z)).trans ?_
  rw [Fintype.sum_sigma]
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
    (Finset.mem_univ i))
  refine Finset.sum_le_sum fun u _ => ?_
  have he (k' : ℕ) (hl : (List.ofFn u).length = k') :
      coordinateDeriv (List.ofFn u) G z =
        iteratedFDeriv ℝ k' G z (fun i => Pi.single ((List.ofFn u).get (Fin.cast hl.symm i)) 1) := by
    subst k'
    exact coordinateDeriv_eq_iteratedFDeriv (List.ofFn u) hG z
  have he' := he k List.length_ofFn
  simp only [List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] at he'
  rw [← Real.norm_eq_abs, ← heq, he']

omit [MeasurableSpace Ω] in
/-- Every derivative of the exponential through order `j` is bounded by the same
random variable, expressed using only finitely many noise evaluations at the point. -/
theorem norm_iteratedFDeriv_exp_noise_le (j : ℕ)
    {g : (Fin N → ℝ) → NoiseSpace l} {G : (Fin N → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (ω : Ω) (z : Fin N → ℝ)
    (heq : ∀ α, coordinateDeriv α G z = ξ (coordinateDeriv α g z) ω)
    (k : ℕ) (hk : k ≤ j) :
    ‖iteratedFDeriv ℝ k (fun y => Real.exp (G y)) z‖ ≤ expJetBound j g ξ z ω := by
  let D := 1 + ∑ u : JetIndices N j, |ξ (coordinateDeriv (List.ofFn u.2) g z) ω|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hbound (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i G z‖ ≤ D :=
    (norm_iteratedFDeriv_noise_le j hG ω z heq i hi).trans (le_add_of_nonneg_left zero_le_one)
  have hpos : G z ≤ D := by
    have hh := hbound 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
  refine (norm_iteratedFDeriv_exp_le hG k z fun i hi hik =>
    (hbound i (hik.trans hk)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hD hi)).trans ?_
  change (k.factorial : ℝ) * Real.exp (G z) * D ^ k ≤
    j.factorial * Real.exp ((j + 1 : ℝ) * D)
  rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul, ← mul_assoc, mul_right_comm]
  gcongr
  exact (pow_le_pow_left₀ (zero_le_one.trans hD) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D)) k).trans
    (pow_le_pow_right₀ (Real.one_le_exp (zero_le_one.trans hD)) hk)

/-- All positive integer moments of the common bound are uniform over test families
whose coordinate derivatives through order `j` have Hilbert norm bounded by `B`. -/
theorem exists_expJetBound_moment (j N p : ℕ) (B : ℝ) :
    ∃ C ≥ 0, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P → ∀
      (g : (Fin N → ℝ) → NoiseSpace l) (z : Fin N → ℝ),
      (∀ α : List (Fin N), α.length ≤ j → ‖coordinateDeriv α g z‖ ≤ B) →
      ∫⁻ ω, ENNReal.ofReal (expJetBound j g ξ z ω ^ p) ∂P ≤ ENNReal.ofReal C := by
  classical
  let n : ℝ := Fintype.card (JetIndices N j)
  let a : ℝ := p * (j + 1)
  let c : ℝ := (j.factorial : ℝ) ^ p * Real.exp a
  refine ⟨c * (n * (2 * Real.exp (B ^ 2 * (a * n) ^ 2 / 2))), by positivity, ?_⟩
  intro Ω _ P ξ hξ g z hg
  let H (u : JetIndices N j) := coordinateDeriv (List.ofFn u.2) g z
  have hH (u : JetIndices N j) : ‖H u‖ ≤ B :=
    hg _ (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ u.1.isLt)
  let Q (u : JetIndices N j) (ω : Ω) := ENNReal.ofReal (Real.exp ((a * n) * |ξ (H u) ω|))
  have hm (u : JetIndices N j) : Measurable (Q u) := by
    have hu : Measurable (ξ (H u)) :=
      hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)
    exact ((continuous_abs.measurable.comp hu).const_mul (a * n)).exp.ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal c * ∑ u, Q u ω ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only [expJetBound]
      rw [mul_pow, ← Real.exp_nat_mul]
      have he : (p : ℝ) * ((j + 1 : ℝ) *
          (1 + ∑ u : JetIndices N j, |ξ (H u) ω|)) =
          a + a * ∑ u : JetIndices N j, |ξ (H u) ω| := by dsimp only [a]; ring
      rw [he, Real.exp_add, ← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
      obtain ⟨u, _, hu⟩ := Finset.exists_max_image (Finset.univ : Finset (JetIndices N j))
        (fun v => |ξ (H v) ω|) Finset.univ_nonempty
      have hsum : (∑ v : JetIndices N j, |ξ (H v) ω|) ≤ n * |ξ (H u) ω| := by
        simpa only [n, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
          Finset.sum_le_sum fun v hv => hu v hv
      apply mul_le_mul' le_rfl
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ u))
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [mul_assoc a n]
      exact mul_le_mul_of_nonneg_left hsum (by dsimp only [a]; positivity)
    _ = ENNReal.ofReal c * ∑ u, ∫⁻ ω, Q u ω ∂P := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun u _ => hm u),
        lintegral_finsetSum _ (fun u _ => hm u)]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
      apply mul_le_mul' le_rfl
      calc
        _ ≤ ∑ _u : JetIndices N j, ENNReal.ofReal (2 * Real.exp (B ^ 2 * (a * n) ^ 2 / 2)) :=
          Finset.sum_le_sum fun u _ => lintegral_exp_abs_eval_le hξ (hH u) _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ENNReal.ofReal_mul (by positivity : 0 ≤ n),
          ENNReal.ofReal_natCast]

end KPZ.Foundations.KernelProof
