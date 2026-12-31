module

public import YMFlow.M2.Proofs.Smoothing.Estimate
public import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Taylor.Taylor16

/-!
# l.smoothing: the main inequality for one pair of fields (10:118-131)

`‖E[D³𝓡(A+Z)] - E[D³𝓡(A'+Z)]‖_{e,D} ≤ 2(|Y_f|/c)^{1/2} max_Y|A - A'| (‖Φ(A+Z)‖₂ + ‖Φ(A'+Z)‖₂)
  + E[far(A+Z)] + E[far(A'+Z)]`, for `A = A'` on the tree, `Φ = nearRow`, `far = farRow`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace YMFlow.M2.Proofs.Smoothing

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The row norm is at most the sum over the basis directions. -/
theorem coefRowNorm_le_sum (d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ) (e : Link ℤ) (D : ℝ) :
    coefRowNorm (l' := 2) d e D ≤
      ∑' es' : Fin 2 → Link ℤ, wt e D es' * ∑ as, ‖d (Fin.cons e es') (basisXs as)‖ₑ := by
  unfold coefRowNorm
  refine ENNReal.tsum_le_tsum fun es' => ?_
  unfold wt
  gcongr
  unfold coordDerivMax
  exact iSup_le fun as => Finset.single_le_sum
    (f := fun as => ‖d (Fin.cons e es') (basisXs as)‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ as)

theorem sum_le_of_entry (w : (Fin 2 → Link ℤ) → ℝ≥0∞)
    (d U V : (Fin 2 → Link ℤ) → (Fin 3 → LieIdx N) → ℝ≥0∞) (h : ∀ es' as, d es' as ≤ U es' as + V es' as) :
    ∑' es', w es' * ∑ as, d es' as ≤
      (∑' es', w es' * ∑ as, U es' as) + ∑' es', w es' * ∑ as, V es' as := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es' => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_right (Finset.sum_le_sum fun as _ => h es' as) _

variable {β : ℝ} (R : WeaklyLocal N β) (e : Link ℤ) {c C : ℝ} (hdec : HasDecayOf R.a β c C)
  {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern} {b : ℕ}
  (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (hT : ∀ᵐ ω ∂P, ∀ f, inTree b f → Z ω f = 0)
  {Yf : Finset (Link ℤ)} (hYf : ∀ f, f ∈ Yf ↔ f ∈ nearLinks β e ∧ ¬ inTree b f)

include hdec hZ hT hYf in
/-- One entry: the near parts as integrals over the free links of `Y_m(e)`, the far parts bounded. -/
theorem entry_le {A A' : Field ℤ (Lie N)} (hAA : ∀ f, inTree b f → A f = A' f)
    (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖R.gaussDeriv Γ Kern.idK A es (basisXs as) - R.gaussDeriv Γ Kern.idK A' es (basisXs as)‖ₑ ≤
      ‖(∫ x, nearD R e (A + fieldOnCoord Yf (x + Lib.Haar.coordOn Yf (A' - A))) es (basisXs as)
          ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))) -
        ∫ x, nearD R e (A + fieldOnCoord Yf x) es (basisXs as)
          ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))‖ₑ +
      (∫⁻ ω, ‖farD R e (A + Z ω) es (basisXs as)‖ₑ ∂P +
        ∫⁻ ω, ‖farD R e (A' + Z ω) es (basisXs as)‖ₑ ∂P) := by
  have hA := (Lib.Taylor.gaussDeriv_eq_integral R hZ hdec (j' := 2) (by norm_num) A es (basisXs as)).1
  have hA' := (Lib.Taylor.gaussDeriv_eq_integral R hZ hdec (j' := 2) (by norm_num) A' es (basisXs as)).1
  have hn : ∀ B, Integrable (fun ω => nearD R e (B + Z ω) es (basisXs as)) P := fun B =>
    integrable_of_enorm_le ((measurable_nearD R e es _).comp ((Lib.Haar.measurable_add_field B).comp hZ.1))
      ENNReal.ofReal_ne_top fun ω => enorm_nearD_le R e hdec _ es as
  have hf : ∀ B, Integrable (fun ω => farD R e (B + Z ω) es (basisXs as)) P := fun B =>
    integrable_of_enorm_le ((measurable_farD R e es _).comp ((Lib.Haar.measurable_add_field B).comp hZ.1))
      ENNReal.ofReal_ne_top fun ω => enorm_farD_le R e hdec _ es as
  have hsplit : ∀ B, ∫ ω, R.deriv (B + Z ω) es (basisXs as) ∂P =
      (∫ ω, nearD R e (B + Z ω) es (basisXs as) ∂P) + ∫ ω, farD R e (B + Z ω) es (basisXs as) ∂P :=
    fun B => by simp_rw [deriv_eq_near_add_far R e hdec]; exact integral_add (hn B) (hf B)
  have hnA := integral_Y_eq hZ hT hYf (g := fun X => nearD R e X es (basisXs as))
    (measurable_nearD R e es _) (fun _ _ h => nearD_congr R e h es _) A
  have hnA' : ∫ ω, nearD R e (A' + Z ω) es (basisXs as) ∂P =
      ∫ x, nearD R e (A + fieldOnCoord Yf (x + Lib.Haar.coordOn Yf (A' - A))) es (basisXs as)
        ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf)) := by
    rw [integral_Y_eq hZ hT hYf (g := fun X => nearD R e X es (basisXs as))
      (measurable_nearD R e es _) (fun _ _ h => nearD_congr R e h es _) A']
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      nearD_congr R e (shift_congr hYf hAA x) es _)
  rw [hA, hA', hsplit, hsplit, hnA, hnA']
  set n := ∫ x, nearD R e (A + fieldOnCoord Yf x) es (basisXs as)
    ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))
  set n' := ∫ x, nearD R e (A + fieldOnCoord Yf (x + Lib.Haar.coordOn Yf (A' - A))) es (basisXs as)
    ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))
  set f := ∫ ω, farD R e (A + Z ω) es (basisXs as) ∂P
  set f' := ∫ ω, farD R e (A' + Z ω) es (basisXs as) ∂P
  calc ‖n + f - (n' + f')‖ₑ = ‖-(n' - n) + (f - f')‖ₑ := by ring_nf
    _ ≤ ‖n' - n‖ₑ + (‖f‖ₑ + ‖f'‖ₑ) :=
        (enorm_add_le _ _).trans (add_le_add (enorm_neg _).le enorm_sub_le)
    _ ≤ _ := add_le_add le_rfl (add_le_add (enorm_integral_le_lintegral_enorm _)
        (enorm_integral_le_lintegral_enorm _))

omit [IsProbabilityMeasure P] in
/-- The far parts, summed. -/
theorem far_sum_eq (A A' : Field ℤ (Lie N)) (hZm : Measurable Z) (D : ℝ) :
    ∑' es' : Fin 2 → Link ℤ, wt e D es' * ∑ as : Fin 3 → LieIdx N,
        (∫⁻ ω, ‖farD R e (A + Z ω) (Fin.cons e es') (basisXs as)‖ₑ ∂P +
          ∫⁻ ω, ‖farD R e (A' + Z ω) (Fin.cons e es') (basisXs as)‖ₑ ∂P) =
      ∫⁻ ω, farRow R e D (A + Z ω) ∂P + ∫⁻ ω, farRow R e D (A' + Z ω) ∂P := by
  have hm : ∀ (B : Field ℤ (Lie N)) (es' : Fin 2 → Link ℤ) (as : Fin 3 → LieIdx N),
      Measurable fun ω => ‖farD R e (B + Z ω) (Fin.cons e es' : Fin 3 → Link ℤ) (basisXs as)‖ₑ :=
    fun B es' as => ((measurable_farD R e _ _).comp ((Lib.Haar.measurable_add_field B).comp hZm)).enorm
  simp_rw [← lintegral_add_left (hm A _ _)]
  rw [swap_sum P (wt e D) (fun es' as ω =>
      ‖farD R e (A + Z ω) (Fin.cons e es' : Fin 3 → Link ℤ) (basisXs as)‖ₑ +
        ‖farD R e (A' + Z ω) (Fin.cons e es' : Fin 3 → Link ℤ) (basisXs as)‖ₑ)
      fun es' as => (hm A es' as).add (hm A' es' as),
    ← lintegral_add_left (f := fun ω => farRow R e D (A + Z ω))
      ((measurable_farRow R e D).comp ((Lib.Haar.measurable_add_field A).comp hZm))]
  refine lintegral_congr fun ω => ?_
  unfold farRow
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun es' => ?_
  rw [Finset.sum_add_distrib, mul_add]

omit [IsProbabilityMeasure P] in
theorem nearRow_congr (D : ℝ) {X X' : Field ℤ (Lie N)} (h : ∀ f ∈ nearLinks β e, X f = X' f) :
    nearRow R e D X = nearRow R e D X' := by
  unfold nearRow
  simp_rw [nearD_congr R e h]

theorem abs_le_of_enorm_le {r K : ℝ} (h : ‖r‖ₑ ≤ ENNReal.ofReal K) :
    |r| ≤ (ENNReal.ofReal K).toReal := by
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

omit [IsProbabilityMeasure P] in
include hdec hZ hT hYf in
/-- The near parts, summed, against the likelihood ratio, with Cauchy-Schwarz. -/
theorem near_sum_le_chi (A : Field ℤ (Lie N)) {ρ : EuclideanSpace ℝ (Yf × LieIdx N) → ℝ}
    (hρm : Measurable ρ) (hρi : Integrable ρ (multivariateGaussian 0 (covMatOn (N := N) Γ Yf)))
    {v : EuclideanSpace ℝ (Yf × LieIdx N)}
    (hshift : ∀ H : EuclideanSpace ℝ (Yf × LieIdx N) → ℝ, Measurable H →
      ∫ x, H (x + v) ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf)) =
        ∫ x, ρ x * H x ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))) (D : ℝ) :
    ∑' es' : Fin 2 → Link ℤ, wt e D es' * ∑ as : Fin 3 → LieIdx N,
        ‖(∫ x, nearD R e (A + fieldOnCoord Yf (x + v)) (Fin.cons e es') (basisXs as)
            ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))) -
          ∫ x, nearD R e (A + fieldOnCoord Yf x) (Fin.cons e es') (basisXs as)
            ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))‖ₑ ≤
      (∫⁻ ω, nearRow R e D (A + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ‖ρ x - 1‖ₑ ^ (2 : ℝ) ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))) ^ (1 / 2 : ℝ) := by
  set μY := multivariateGaussian 0 (covMatOn (N := N) Γ Yf)
  have hH : ∀ (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N),
      Measurable fun x => nearD R e (A + fieldOnCoord Yf x) es (basisXs as) := fun es as =>
    (measurable_nearD R e es _).comp ((Lib.Haar.measurable_add_field A).comp (Lib.Haar.continuous_fieldOnCoord Yf).measurable)
  have hr : Measurable fun x => ‖ρ x - 1‖ₑ := (hρm.sub_const 1).enorm
  have hrow : Measurable fun x => nearRow R e D (A + fieldOnCoord Yf x) :=
    (measurable_nearRow R e D).comp ((Lib.Haar.measurable_add_field A).comp (Lib.Haar.continuous_fieldOnCoord Yf).measurable)
  calc _ ≤ ∑' es' : Fin 2 → Link ℤ, wt e D es' * ∑ as : Fin 3 → LieIdx N,
        ∫⁻ x, ‖nearD R e (A + fieldOnCoord Yf x) (Fin.cons e es') (basisXs as)‖ₑ * ‖ρ x - 1‖ₑ ∂μY := by
        refine ENNReal.tsum_le_tsum fun es' => mul_le_mul_right (Finset.sum_le_sum fun as _ => ?_) _
        exact enorm_shift_sub_le hρi hshift (hH _ as)
          (fun x => abs_le_of_enorm_le (enorm_nearD_le R e hdec _ _ as))
    _ = ∫⁻ x, ∑' es' : Fin 2 → Link ℤ, wt e D es' * ∑ as : Fin 3 → LieIdx N,
          ‖nearD R e (A + fieldOnCoord Yf x) (Fin.cons e es') (basisXs as)‖ₑ * ‖ρ x - 1‖ₑ ∂μY :=
        swap_sum μY (wt e D) (fun es' as x =>
          ‖nearD R e (A + fieldOnCoord Yf x) (Fin.cons e es') (basisXs as)‖ₑ * ‖ρ x - 1‖ₑ)
          fun es' as => (hH _ as).enorm.mul hr
    _ = ∫⁻ x, (fun x => nearRow R e D (A + fieldOnCoord Yf x)) x * (fun x => ‖ρ x - 1‖ₑ) x ∂μY := by
        refine lintegral_congr fun x => ?_
        unfold nearRow
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun es' => ?_
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ (∫⁻ x, nearRow R e D (A + fieldOnCoord Yf x) ^ (2 : ℝ) ∂μY) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖ρ x - 1‖ₑ ^ (2 : ℝ) ∂μY) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μY Real.HolderConjugate.two_two hrow.aemeasurable
          hr.aemeasurable
    _ = _ := by
        rw [lintegral_Y_eq hZ hT hYf (g := fun X => nearRow R e D X ^ (2 : ℝ))
          ((measurable_nearRow R e D).pow_const _)
          (fun _ _ h => by rw [nearRow_congr R e D h]) A]

include hZ hT hYf in
/-- The near parts, summed, bounded by the two endpoints. -/
theorem near_sum_le_triv {A A' : Field ℤ (Lie N)} (hAA : ∀ f, inTree b f → A f = A' f) (D : ℝ) :
    ∑' es' : Fin 2 → Link ℤ, wt e D es' * ∑ as : Fin 3 → LieIdx N,
        ‖(∫ x, nearD R e (A + fieldOnCoord Yf (x + Lib.Haar.coordOn Yf (A' - A))) (Fin.cons e es') (basisXs as)
            ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))) -
          ∫ x, nearD R e (A + fieldOnCoord Yf x) (Fin.cons e es') (basisXs as)
            ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf))‖ₑ ≤
      (∫⁻ ω, nearRow R e D (A' + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
        (∫⁻ ω, nearRow R e D (A + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  set μY := multivariateGaussian 0 (covMatOn (N := N) Γ Yf)
  set v := Lib.Haar.coordOn Yf (A' - A)
  have hc : Continuous fun x : EuclideanSpace ℝ (Yf × LieIdx N) => x + v := by fun_prop
  have hH : ∀ (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N),
      Measurable fun x => nearD R e (A + fieldOnCoord Yf x) es (basisXs as) := fun es as =>
    (measurable_nearD R e es _).comp ((Lib.Haar.measurable_add_field A).comp (Lib.Haar.continuous_fieldOnCoord Yf).measurable)
  have hrow : ∀ B, Measurable fun x => nearRow R e D (B + fieldOnCoord Yf x) := fun B =>
    (measurable_nearRow R e D).comp ((Lib.Haar.measurable_add_field B).comp (Lib.Haar.continuous_fieldOnCoord Yf).measurable)
  have hY : ∀ B, ∫⁻ x, nearRow R e D (B + fieldOnCoord Yf x) ∂μY = ∫⁻ ω, nearRow R e D (B + Z ω) ∂P :=
    fun B => (lintegral_Y_eq hZ hT hYf (g := nearRow R e D) (measurable_nearRow R e D)
      (fun _ _ h => nearRow_congr R e D h) B).symm
  have hZm : ∀ B, Measurable fun ω => nearRow R e D (B + Z ω) := fun B =>
    (measurable_nearRow R e D).comp ((Lib.Haar.measurable_add_field B).comp hZ.1)
  calc _ ≤ ∑' es' : Fin 2 → Link ℤ, wt e D es' * ∑ as : Fin 3 → LieIdx N,
        ∫⁻ x, (‖nearD R e (A + fieldOnCoord Yf (x + v)) (Fin.cons e es') (basisXs as)‖ₑ +
          ‖nearD R e (A + fieldOnCoord Yf x) (Fin.cons e es') (basisXs as)‖ₑ) ∂μY := by
        refine ENNReal.tsum_le_tsum fun es' => mul_le_mul_right (Finset.sum_le_sum fun as _ => ?_) _
        rw [lintegral_add_left (f := fun x =>
          ‖nearD R e (A + fieldOnCoord Yf (x + v)) (Fin.cons e es') (basisXs as)‖ₑ)
          ((hH _ as).comp hc.measurable).enorm]
        exact enorm_sub_le.trans (add_le_add (enorm_integral_le_lintegral_enorm _)
          (enorm_integral_le_lintegral_enorm _))
    _ = ∫⁻ x, (nearRow R e D (A + fieldOnCoord Yf (x + v)) + nearRow R e D (A + fieldOnCoord Yf x)) ∂μY := by
        rw [swap_sum μY (wt e D) (fun es' as x =>
          ‖nearD R e (A + fieldOnCoord Yf (x + v)) (Fin.cons e es') (basisXs as)‖ₑ +
            ‖nearD R e (A + fieldOnCoord Yf x) (Fin.cons e es') (basisXs as)‖ₑ)
          fun es' as => ((hH _ as).comp hc.measurable).enorm.add (hH _ as).enorm]
        refine lintegral_congr fun x => ?_
        unfold nearRow
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun es' => ?_
        rw [Finset.sum_add_distrib, mul_add]
    _ = ∫⁻ ω, nearRow R e D (A' + Z ω) ∂P + ∫⁻ ω, nearRow R e D (A + Z ω) ∂P := by
        rw [lintegral_add_left (f := fun x => nearRow R e D (A + fieldOnCoord Yf (x + v)))
          ((hrow A).comp hc.measurable), hY A, ← hY A']
        congr 1
        exact lintegral_congr fun x => (nearRow_congr R e D (shift_congr hYf hAA x)).symm
    _ ≤ _ := add_le_add (lintegral_le_sqrt (hZm A').aemeasurable) (lintegral_le_sqrt (hZm A).aemeasurable)

include hdec hZ hT hYf in
/-- **The main inequality** for one pair `A = A'` on the tree. -/
theorem main_estimate {cΓ : ℝ} (hcΓ : 0 < cΓ)
    (hΓlow : ∀ g : Field ℤ ℝ, FreeL2 b g → cΓ * l2sq g ≤ Γ.pair g g) (D : ℝ)
    {A A' : Field ℤ (Lie N)} (hAA : ∀ f, inTree b f → A f = A' f) :
    coefRowNorm (l' := 2) (fun es Xs =>
        R.gaussDeriv Γ Kern.idK A es Xs - R.gaussDeriv Γ Kern.idK A' es Xs) e D ≤
      ENNReal.ofReal (2 * Real.sqrt (Yf.card / cΓ)) * fieldSup (A - A') (nearLinks β e) *
        ((∫⁻ ω, nearRow R e D (A + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
          (∫⁻ ω, nearRow R e D (A' + Z ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) +
      (∫⁻ ω, farRow R e D (A + Z ω) ∂P + ∫⁻ ω, farRow R e D (A' + Z ω) ∂P) := by
  obtain ⟨hpsd, -⟩ := Lib.Haar.map_coordOn hZ Yf
  obtain ⟨ρ, q, hρm, -, hρi, hq0, hcq, hshift, hχ⟩ := gauss_shift hpsd hcΓ
    (fun x => covMatOn_lower hΓlow (fun f hf => ((hYf f).1 hf).2) x) (Lib.Haar.coordOn Yf (A' - A))
  have h1 := near_sum_le_chi R e hdec hZ hT hYf A hρm hρi hshift D
  rw [hχ] at h1
  have h2 := (near_sum_le_triv R e hZ hT hYf hAA D).trans_eq (add_comm _ _)
  have hq := two_sqrt_le (fun f hf => ((hYf f).1 hf).1) hcΓ hq0 hcq
  rw [← fieldSup_sub_comm] at hq
  refine (coefRowNorm_le_sum _ e D).trans ((sum_le_of_entry (wt e D) _ _ _ fun es' as =>
    entry_le R e hdec hZ hT hYf hAA _ as).trans ?_)
  exact add_le_add ((min_bound hq0 h1 h2).trans (mul_le_mul_left hq _))
    (far_sum_eq R e A A' hZ.1 D).le

end YMFlow.M2.Proofs.Smoothing
