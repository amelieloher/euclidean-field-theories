module

public import SigmaModel.Proofs.Bg.Paths.Fourier.Pairing
public import SigmaModel.Proofs.Bg.Paths.Fourier.Periodic

/-! # DyadicNegativeSobolev
Prove L8289–L8293 by subtracting cell averages from finite Fourier tests and estimating
their translations directly at order `s`. -/

public section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace SigmaModel.Bg

open PeriodicFourier DyadicNegativeSobolev

private theorem translation_bound {n l : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (a : Amb 2) (L : ℝ) (hL : 0 < L) (I : Finset (Fin 2 → ℤ))
    (z : FourierSpace n) {h : Amb 2}
    (hh : h ∈ fourierSquare (shiftCorner (cellSide L l)) (2 * cellSide L l)) :
    (∫ x, ‖squarePoly a L I (fun k => negativeWeight s k • z k) (x + h) -
        squarePoly a L I (fun k => negativeWeight s k • z k) x‖ ^ 2 ∂fourierSquareMeasure a L) ≤
      (2 * (4 * Real.pi * (cellSide L l / L)) ^ s) ^ 2 * ∑ k ∈ I, ‖z k‖ ^ 2 := by
  simp_rw [squarePoly_translate]
  rw [squarePoly_parseval a L hL, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by unfold negativeWeight modeSq; positivity),
    ← mul_assoc, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by unfold negativeWeight modeSq; positivity) _ 2
  exact shift_weight_bound hs hs' hL (cellSide_pos hL l) k h
    (fun j => abs_le.mpr ⟨((shiftSquare_mem _ _).mp hh j).1, ((shiftSquare_mem _ _).mp hh j).2.le⟩)

private theorem inner_integrable {n : ℕ} {μ : Measure (Amb 2)}
    {f g : Amb 2 → EuclideanSpace ℂ (Fin n)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℂ (f x) (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  exact congrArg₂ (inner ℂ) hx hy

private theorem dyadic_pairing {n l : ℕ} {s : ℝ} (a : Amb 2) (L : ℝ) (hL : 0 < L)
    (I : Finset (Fin 2 → ℤ)) {g : Amb 2 → EuclideanSpace ℂ (Fin n)}
    (hg : MemLp g 2 (fourierSquareMeasure a L))
    (hc : ∀ i : CellIndex l, ∫ x in dyadicCell a L l i, g x = 0)
    (z : FourierSpace n) (hz : ∀ k, z k = weightedSquareCoeff a L s g k) :
    let f := squarePoly a L I (fun k => negativeWeight s k • z k)
    (∫ x, inner ℂ (f x - cellStep a L l f x) (g x) ∂fourierSquareMeasure a L) =
      ((∑ k ∈ I, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
  intro f
  let μ := fourierSquareMeasure a L
  let := squareMeasure_probability a L hL
  have hfp : MemLp f 2 μ :=
    MemLp.of_bound (squarePoly_continuous a L I _).aestronglyMeasurable _
      (Filter.Eventually.of_forall (squarePoly_bound a L I _))
  have hstep := cellStep_memLp a L hL l f
  simp only [inner_sub_left]
  rw [integral_sub (inner_integrable hfp hg) (inner_integrable hstep hg),
    cellStep_pairing_zero a L hL l f hg hc, sub_zero,
    squarePoly_pairing a L hL I _ hg, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  let w := negativeWeight s k
  let c := ∫ x, squareMode a L (-k) x • g x ∂μ
  have he : z k = w • c := hz k
  change inner ℂ (w • z k) c = ((‖z k‖ ^ 2 : ℝ) : ℂ)
  change inner ℂ ((w : ℂ) • z k) c = _
  rw [inner_smul_left, Complex.conj_ofReal, ← inner_smul_right]
  change inner ℂ (z k) (w • c) = _
  rw [← he, Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (z k)

private theorem dyadic_finite_bound {n l : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (a : Amb 2) (L : ℝ) (hL : 0 < L) (I : Finset (Fin 2 → ℤ))
    {g : Amb 2 → EuclideanSpace ℂ (Fin n)} (hg : MemLp g 2 (fourierSquareMeasure a L))
    (hc : ∀ i : CellIndex l, ∫ x in dyadicCell a L l i, g x = 0)
    (z : FourierSpace n) (hz : ∀ k, z k = weightedSquareCoeff a L s g k) :
    ∑ k ∈ I, ‖z k‖ ^ 2 ≤ (4 * (4 * Real.pi * (cellSide L l / L)) ^ s) ^ 2 * ‖hg.toLp g‖ ^ 2 := by
  let μ := fourierSquareMeasure a L
  let := squareMeasure_probability a L hL
  let K : ℝ := 2 * (4 * Real.pi * (cellSide L l / L)) ^ s
  let S := ∑ k ∈ I, ‖z k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzero : S = 0
  · change S ≤ _
    rw [hzero]
    positivity
  let f := squarePoly a L I (fun k => negativeWeight s k • z k)
  let r (x : Amb 2) := f x - cellStep a L l f x
  have hf := squarePoly_continuous a L I (fun k => negativeWeight s k • z k)
  have hb := squarePoly_bound a L I (fun k => negativeWeight s k • z k)
  have hfp : MemLp f 2 μ :=
    MemLp.of_bound hf.aestronglyMeasurable _ (Filter.Eventually.of_forall hb)
  have hr : MemLp r 2 μ := hfp.sub (cellStep_memLp a L hL l f)
  have hrbound : ‖hr.toLp r‖ ^ 2 ≤ 4 * (K ^ 2 * S) := by
    rw [lp_norm_sq_integral]
    exact cellStep_error hf hb a L hL l (K ^ 2 * S)
      (fun _ hh => translation_bound hs hs' a L hL I z hh)
  have hpair : S ≤ ‖hr.toLp r‖ * ‖hg.toLp g‖ := by
    have hbnd := pairing_norm_le hr hg
    rw [dyadic_pairing a L hL I hg hc z hz, Complex.norm_real, Real.norm_of_nonneg hS] at hbnd
    exact hbnd
  have hK : 2 * K = 4 * (4 * Real.pi * (cellSide L l / L)) ^ s := by
    dsimp [K]
    ring
  rw [← hK]
  change S ≤ (2 * K) ^ 2 * ‖hg.toLp g‖ ^ 2
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hS (Ne.symm hzero))).mp
  calc
    S * S = S ^ 2 := (pow_two _).symm
    _ ≤ (‖hr.toLp r‖ * ‖hg.toLp g‖) ^ 2 := pow_le_pow_left₀ hS hpair 2
    _ ≤ 4 * (K ^ 2 * S) * ‖hg.toLp g‖ ^ 2 := by
      rw [mul_pow]
      gcongr
    _ = _ := by ring

private theorem dyadic_scale {s L : ℝ} (hL : 0 < L) (l : ℕ) :
    (4 * Real.pi * (cellSide L l / L)) ^ s = (4 * Real.pi) ^ s * (2 : ℝ) ^ (-s * l) := by
  have h : cellSide L l / L = ((2 : ℝ) ^ l)⁻¹ := by
    unfold cellSide
    field_simp
  rw [h, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

theorem DyadicNegativeSobolev.proof : DyadicNegativeSobolev.Stmt := by
  intro s hs hs'
  refine ⟨4 * (4 * Real.pi) ^ s, by positivity, ?_⟩
  intro n a L hL l g hg hc
  obtain ⟨F, _, _, hF⟩ := PeriodicFourier.proof n a L s hL hs.le
  let z := F (hg.toLp g)
  have hz (k : Fin 2 → ℤ) : z k = weightedSquareCoeff a L s g k := hF g hg k
  refine ⟨z, hz, ?_⟩
  have hsum : HasSum (fun k => ‖z k‖ ^ 2) (‖z‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z
  have hbound : ‖z‖ ^ 2 ≤
      (4 * (4 * Real.pi * (cellSide L l / L)) ^ s) ^ 2 * ‖hg.toLp g‖ ^ 2 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.tsum_le_of_sum_le
      (fun _ => dyadic_finite_bound hs.le hs'.le a L hL _ hg hc z hz)
  have hd := cellSide_pos hL l
  have hsq := (sq_le_sq₀ (norm_nonneg z) (by positivity :
    0 ≤ (4 * (4 * Real.pi * (cellSide L l / L)) ^ s) * ‖hg.toLp g‖)).mp
    (by rw [mul_pow]; exact hbound)
  rw [dyadic_scale hL, ← mul_assoc] at hsq
  exact hsq

end SigmaModel.Bg
