module

public import SigmaModel.Statements.Reflection.Edge
import SigmaModel.Proofs.Reflection.Rayleigh.Polynomial
import SigmaModel.Proofs.Reflection.Rayleigh.SpinLower
import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
import SigmaModel.Proofs.Reflection.Form.Plane
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# PlaneRayleighExtension (L6616, L6618–L6623)

Approximate each local test on its finite marginal and center the polynomial
approximants. The reflection and shifted forms are continuous in the squared
integral norm. Bond Cauchy–Schwarz supplies the mixed inequality at unit shift.
-/

public section

open Filter MeasureTheory MvPolynomial
open scoped Topology ENNReal

namespace SigmaModel
namespace ReflectionRayleigh

local notation "Ω" => Config (Site 0 0)
variable {n : ℕ}

private theorem local_polynomial_density {μ : Measure (Ω n)} [IsProbabilityMeasure μ]
    {F : Ω n → ℝ} (hF : IsHalfLocal F) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Ω n → ℝ, IsHalfPolynomial P ∧ lpNorm (P - F) 2 μ < ε := by
  classical
  obtain ⟨A, hA, hdep⟩ := hF.2.2
  obtain ⟨q₀⟩ := nonempty_of_isProbabilityMeasure μ
  let extend (q : Config A n) (x : Site 0 0) : Sph n :=
    if hx : x ∈ A then q ⟨x, hx⟩ else q₀ x
  let H := F ∘ extend
  have hm : Measurable H := by
    apply hF.1.comp
    apply Measurable.of_eval
    intro x
    by_cases hx : x ∈ A
    · simpa [extend, hx] using (measurable_pi_apply (⟨x, hx⟩ : A) :
        Measurable (fun q : Config A n => q ⟨x, hx⟩))
    · simp [extend, hx]
  have heq : H ∘ A.restrict = F := by
    funext q
    apply hdep
    intro x hx
    change x ∈ A at hx
    simp [extend, Finset.restrict, hx]
  let ν := Measure.map A.restrict μ
  have hpres : MeasurePreserving (A.restrict (π := fun _ => Sph n)) μ ν :=
    ⟨A.measurable_restrict, rfl⟩
  have hH : MemLp H 2 ν := by
    obtain ⟨C, hC⟩ := hF.2.1
    exact MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun q => hC (extend q))
  obtain ⟨I, p, hclose⟩ := Bg.PolyDense.proof A ℝ n ν H hH ε hε
  let P := Bg.spinPolynomial A (rename (fun i : I × Fin n => (i.1.1, i.2)) p)
  have hp : Bg.spinPolynomial I p ∘ A.restrict = P := by
    funext q
    simp only [Function.comp_apply, P, Bg.spinPolynomial, eval_rename]
    rfl
  have he : eLpNorm (P - F) 2 μ = eLpNorm (fun q => Bg.spinPolynomial I p q - H q) 2 ν := by
    have hg : Measurable (fun q => Bg.spinPolynomial I p q - H q) :=
      (Bg.PolyDense.continuous_spinPolynomial I p).measurable.sub hm
    rw [← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hpres, ← heq, ← hp]
    rfl
  refine ⟨P, ⟨A, _, hA, rfl⟩, ?_⟩
  rw [← toReal_eLpNorm, he, ← ENNReal.toReal_ofReal hε.le]
  exact ENNReal.toReal_lt_toReal (ne_top_of_lt hclose) ENNReal.ofReal_ne_top |>.mpr hclose

private theorem abs_mean_le_lpNorm {μ : Measure (Ω n)} [IsProbabilityMeasure μ]
    {F : Ω n → ℝ} (hF : MemLp F 2 μ) : |∫ q, F q ∂μ| ≤ lpNorm F 2 μ := by
  calc
    _ ≤ ∫ q, ‖F q‖ ∂μ := norm_integral_le_integral_norm _
    _ = lpNorm F 1 μ := (lpNorm_one_eq_integral_norm hF.aestronglyMeasurable).symm
    _ ≤ _ := ENNReal.toReal_mono hF.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private theorem centered_polynomial_density {μ : Measure (Ω n)} [IsProbabilityMeasure μ]
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hmean : (∫ q, F q ∂μ) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Ω n → ℝ, IsHalfPolynomial P ∧ (∫ q, P q ∂μ) = 0 ∧ lpNorm (P - F) 2 μ < ε := by
  obtain ⟨P, hP, hclose⟩ := local_polynomial_density (μ := μ) hF (show 0 < ε / 2 by positivity)
  let m := ∫ q, P q ∂μ
  let Q (q : Ω n) := P q - m
  have hPl := halfPolynomial_local hP
  have hQ : IsHalfPolynomial Q := by
    obtain ⟨A, p, hA, he⟩ := hP
    refine ⟨A, p - C m, hA, ?_⟩
    funext q
    simp only [Q, he, Bg.spinPolynomial, map_sub, eval_C]
  have hPi : Integrable P μ := memLp_one_iff_integrable.mp (halfLocal_memLp hPl)
  have hFi : Integrable F μ := memLp_one_iff_integrable.mp (halfLocal_memLp hF)
  have hQmean : (∫ q, Q q ∂μ) = 0 := by
    simp only [Q, integral_sub hPi (integrable_const m), integral_const, probReal_univ,
      one_smul, m, sub_self]
  have hdiff : MemLp (P - F) 2 μ :=
    (halfLocal_memLp hPl).sub (halfLocal_memLp hF)
  have hm : |m| ≤ lpNorm (P - F) 2 μ := by
    have hl := abs_mean_le_lpNorm hdiff
    simpa only [Pi.sub_apply, integral_sub hPi hFi, hmean, sub_zero, m] using hl
  refine ⟨Q, hQ, hQmean, ?_⟩
  have heq : Q - F = (P - F) - (fun _ => m) := by
    funext q
    simp only [Pi.sub_apply, Q]
    ring
  rw [heq]
  calc
    _ ≤ lpNorm (P - F) 2 μ + lpNorm (fun _ => m) 2 μ :=
      lpNorm_sub_le hdiff (by norm_num)
    _ = lpNorm (P - F) 2 μ + |m| := by
      rw [lpNorm_const' (by norm_num) (by simp)]
      simp
    _ < ε := by linarith only [hm, hclose]

private theorem lpNorm_two_eq_sqrt {μ : Measure (Ω n)} {F : Ω n → ℝ}
    (hF : Measurable F) : lpNorm F 2 μ = √(∫ q, F q ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hF.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two, Real.norm_eq_abs]

private theorem shifted_form_bound {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ) {U : Ω n → Ω n}
    (hU : MeasurePreserving U μ.1 μ.1)
    (hlocal : ∀ H : Ω n → ℝ, IsHalfLocal H → IsHalfLocal (H ∘ U))
    {F G : Ω n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    |reflForm μ.1 F (G ∘ U)| ≤ lpNorm F 2 μ.1 * lpNorm G 2 μ.1 := by
  have hbound := (PlaneReflectionTransfer.proof n hn β hβ μ hμ F (G ∘ U) hF (hlocal G hG)).2.2.2
  have h := integral_preserving hU (hG.1.pow_const 2)
  rw [lpNorm_two_eq_sqrt hF.1, lpNorm_two_eq_sqrt hG.1]
  exact h ▸ hbound

private theorem diagonal_difference {μ : Measure (Ω n)} [IsFiniteMeasure μ] {U : Ω n → Ω n}
    (hlocal : ∀ H : Ω n → ℝ, IsHalfLocal H → IsHalfLocal (H ∘ U))
    {F P : Ω n → ℝ} (hF : IsHalfLocal F) (hP : IsHalfLocal P) (hD : IsHalfLocal (P - F)) :
    reflForm μ P (P ∘ U) - reflForm μ F (F ∘ U) =
      reflForm μ (P - F) (P ∘ U) + reflForm μ F ((P - F) ∘ U) := by
  have hsub := integral_sub (integrable_pair (μ := μ) hP (hlocal P hP))
    (integrable_pair hF (hlocal F hF))
  have hadd := integral_add (integrable_pair (μ := μ) hD (hlocal P hP))
    (integrable_pair hF (hlocal _ hD))
  unfold reflForm
  rw [← hsub, ← hadd]
  congr 1
  funext q
  simp only [Function.comp_apply, Pi.sub_apply]
  ring

private theorem diagonal_continuous {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ) {U : Ω n → Ω n}
    (hU : MeasurePreserving U μ.1 μ.1)
    (hlocal : ∀ H : Ω n → ℝ, IsHalfLocal H → IsHalfLocal (H ∘ U))
    {F : Ω n → ℝ} (hF : IsHalfLocal F) {P : ℕ → Ω n → ℝ}
    (hP : ∀ j, IsHalfLocal (P j))
    (hconv : Tendsto (fun j => lpNorm (P j - F) 2 μ.1) atTop (𝓝 0)) :
    Tendsto (fun j => reflForm μ.1 (P j) (P j ∘ U)) atTop (𝓝 (reflForm μ.1 F (F ∘ U))) := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let d (j : ℕ) := lpNorm (P j - F) 2 μ.1
  let N := lpNorm F 2 μ.1
  have hlim : Tendsto (fun j => d j * ((N + d j) + N)) atTop (𝓝 0) := by
    simpa only [add_zero, zero_mul] using hconv.mul ((hconv.const_add N).add_const N)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
  have hD : IsHalfLocal (P j - F) := by
    simpa only [Pi.sub_def, neg_one_mul, ← sub_eq_add_neg] using
      halfLocal_affine (hP j) hF (-1)
  have hnorm : lpNorm (P j) 2 μ.1 ≤ N + d j :=
    lpNorm_le_lpNorm_add_lpNorm_sub' (halfLocal_memLp hF) (by norm_num)
  rw [Real.norm_eq_abs, diagonal_difference hlocal hF (hP j) hD]
  calc
    _ ≤ |reflForm μ.1 (P j - F) (P j ∘ U)| + |reflForm μ.1 F ((P j - F) ∘ U)| :=
      abs_add_le _ _
    _ ≤ d j * lpNorm (P j) 2 μ.1 + N * d j :=
      add_le_add (shifted_form_bound hβ hμ hU hlocal hD (hP j))
        (shifted_form_bound hβ hμ hU hlocal hF hD)
    _ ≤ d j * (N + d j) + N * d j :=
      add_le_add (mul_le_mul_of_nonneg_left hnorm (lpNorm_nonneg (f := P j - F))) le_rfl
    _ = _ := by ring

private theorem local_diagonal {β ρ : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hn : 3 ≤ n) (hβ : 0 < β) (hμ : IsDyadicPlaneLimit (by omega : 0 < n) β μ)
    (hρ : ρ ∈ Set.Icc 0 1) (hrate : IsAxialRate μ.1 ρ)
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hmean : (∫ q, F q ∂μ.1) = 0) :
    reflForm μ.1 F (F ∘ shiftOne) ≤ ρ * reflForm μ.1 F F := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  choose P hpoly hcenter hclose using fun j : ℕ =>
    centered_polynomial_density hF hmean (show 0 < ε j by unfold ε; positivity)
  have hlocal j := halfPolynomial_local (hpoly j)
  have hconv : Tendsto (fun j => lpNorm (P j - F) 2 μ.1) atTop (𝓝 0) :=
    squeeze_zero (fun _ => lpNorm_nonneg) (fun j => (hclose j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift := diagonal_continuous hβ.le hμ (shift_preserving hμ)
    (fun _ => halfLocal_shift) hF hlocal hconv
  have hsite := diagonal_continuous hβ.le hμ (MeasurePreserving.id μ.1)
    (fun _ h => h) hF hlocal hconv
  simp only [Function.comp_id] at hsite
  exact le_of_tendsto_of_tendsto' hshift (hsite.const_mul ρ)
    (fun j => PlanePolynomialRayleigh.proof n hn β hβ μ hμ ρ hρ hrate _ (hpoly j) (hcenter j))

end ReflectionRayleigh

open ReflectionRayleigh

theorem PlaneRayleighExtension.proof : PlaneRayleighExtension.Stmt := by
  intro n hn β hβ μ hμ ρ hρ hrate F G hF hG hFmean hGmean
  let : IsProbabilityMeasure μ.1 := μ.2
  have hpos := PlaneCutPositivity.proof n (by omega) β hβ.le μ hμ
  calc
    _ ≤ √(reflForm μ.1 F (F ∘ shiftOne)) * √(reflForm μ.1 G (G ∘ shiftOne)) :=
      cut_cauchySchwarz shiftOne (fun _ => halfLocal_shift) (fun _ _ => bond_symm hβ.le hμ)
        (fun H hH => (hpos H hH).2) hF hG
    _ ≤ √(ρ * reflForm μ.1 F F) * √(ρ * reflForm μ.1 G G) :=
      mul_le_mul (Real.sqrt_le_sqrt (local_diagonal hn hβ hμ hρ hrate hF hFmean))
        (Real.sqrt_le_sqrt (local_diagonal hn hβ hμ hρ hrate hG hGmean))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hρ.1, Real.sqrt_mul hρ.1]
      calc
        _ = √ρ ^ 2 * (√(reflForm μ.1 F F) * √(reflForm μ.1 G G)) := by ring
        _ = _ := by rw [Real.sq_sqrt hρ.1]

end SigmaModel
