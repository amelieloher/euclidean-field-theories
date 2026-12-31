module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Taylor

/-!
# Paper 1, Remark 6.7, step 1: expectations of the linear and quadratic terms

For a random field `L` on a probability space `(α, m)`, jointly measurable and bounded by a
square-integrable `S`, with covariance `K(x, x') = E[L(x) L(x')]`, the centred field
`g = L - ∫ L dm` has `E[g(y) g(z)] = K(y, z) - K₁(y) - K₁(z) + K₂` (`K₁(y) = ∫ K(y, w) m(dw)`,
`K₂ = ∫∫ K dm dm`), and if `K(w, w) = κ` for all `w` (stationarity), the quadratic term has
`E[(g(y) + g(z))²/2 - ∫ g² dm] = K(y, z) - 2 K₁(y) - 2 K₁(z) + 3 K₂`. If `E L(x)` does not
depend on `x`, the linear term `g(y) + g(z)` has mean zero.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {m : Measure α}
  {L : Ω → α → ℝ} {S : Ω → ℝ}

/-- A random field, jointly measurable and bounded by a square-integrable `S ≥ 0`. -/
structure IsBoundedField (P : Measure Ω) (L : Ω → α → ℝ) (S : Ω → ℝ) : Prop where
  measurable : Measurable (Function.uncurry L)
  bound : ∀ᵐ ω ∂P, ∀ x, |L ω x| ≤ S ω
  integrable : Integrable S P
  integrable_sq : Integrable (fun ω => S ω ^ 2) P

/-- The covariance `K(x, x') = E[L(x) L(x')]`. -/
def fieldCov (P : Measure Ω) (L : Ω → α → ℝ) (x x' : α) : ℝ := ∫ ω, L ω x * L ω x' ∂P

/-- `K₁(y) = ∫ K(y, w) m(dw)`. -/
def fieldCov1 (P : Measure Ω) (m : Measure α) (L : Ω → α → ℝ) (y : α) : ℝ :=
  ∫ w, fieldCov P L y w ∂m

/-- `K₂ = ∫∫ K(w, w') m(dw) m(dw')`. -/
def fieldCov2 (P : Measure Ω) (m : Measure α) (L : Ω → α → ℝ) : ℝ :=
  ∫ w, ∫ w', fieldCov P L w w' ∂m ∂m

theorem abs_mul_le_sq {β : Type*} {h : β → ℝ} {s : ℝ} (hb : ∀ x, |h x| ≤ s) (x x' : β) :
    |h x * h x'| ≤ s ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (hb x) (hb x') (abs_nonneg _) ((abs_nonneg _).trans (hb x))

/-- The variance identity `∫ (h - ∫ h dm)² dm = ∫ h² dm - (∫ h dm)²`. -/
theorem sqMean_eq [IsProbabilityMeasure m] {h : α → ℝ} (hm : Measurable h) {s : ℝ} (hb : ∀ x, |h x| ≤ s) :
    sqMean m h = ∫ x, h x ^ 2 ∂m - pmean m h ^ 2 := by
  have hi : Integrable h m := integrable_of_abs_le hm hb
  have hi2 : Integrable (fun x => h x ^ 2) m :=
    integrable_of_abs_le (hm.pow_const 2) (fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have he : (fun x => centred m h x ^ 2) =
      fun x => h x ^ 2 - 2 * pmean m h * h x + pmean m h ^ 2 := by
    funext x; simp only [centred]; ring
  have i1 : Integrable (fun x => h x ^ 2 - 2 * pmean m h * h x) m := hi2.sub (hi.const_mul _)
  rw [sqMean, he, integral_add i1 (integrable_const _), integral_sub hi2 (hi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  simp only [pmean]
  ring

namespace IsBoundedField

variable (hL : IsBoundedField P L S)
include hL

theorem measurable_eval (x : α) : Measurable fun ω => L ω x :=
  hL.measurable.comp (measurable_id.prodMk measurable_const)

theorem measurable_pmean [SFinite m] : Measurable fun ω => pmean m (L ω) :=
  (hL.measurable.stronglyMeasurable.integral_prod_right' (ν := m)).measurable

theorem measurable_centred [SFinite m] :
    Measurable (Function.uncurry fun ω x => centred m (L ω) x) :=
  hL.measurable.sub (hL.measurable_pmean.comp measurable_fst)

theorem measurable_sqMean [SFinite m] : Measurable fun ω => sqMean m (L ω) :=
  ((hL.measurable_centred.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := m)).measurable

theorem integrable_of_le {F : Ω → ℝ} (hF : AEStronglyMeasurable F P) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, |F ω| ≤ C * S ω ^ 2) : Integrable F P :=
  (hL.integrable_sq.const_mul C).mono' hF (hb.mono fun ω h => by rwa [Real.norm_eq_abs])

theorem integrable_prod_of_le {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsFiniteMeasure ν] [SFinite P] {F : Ω × β → ℝ} (hF : AEStronglyMeasurable F (P.prod ν))
    {C : ℝ} (hb : ∀ᵐ ω ∂P, ∀ x, |F (ω, x)| ≤ C * S ω ^ 2) : Integrable F (P.prod ν) := by
  refine ((hL.integrable_sq.const_mul C).mul_prod (integrable_const (1 : ℝ))).mono' hF ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with p hp
  rw [Real.norm_eq_abs, mul_one]
  exact hp p.2

theorem integrable_eval_mul (x x' : α) : Integrable (fun ω => L ω x * L ω x') P :=
  hL.integrable_of_le (C := 1)
    ((hL.measurable_eval x).mul (hL.measurable_eval x')).aestronglyMeasurable
    (hL.bound.mono fun ω h => by rw [one_mul]; exact abs_mul_le_sq h x x')

variable [IsProbabilityMeasure m]

theorem abs_pmean_le : ∀ᵐ ω ∂P, |pmean m (L ω)| ≤ S ω :=
  hL.bound.mono fun _ h => FixedCutoff.abs_pmean_le (m := m) h

theorem integrable_mul_pmean (x : α) : Integrable (fun ω => L ω x * pmean m (L ω)) P :=
  hL.integrable_of_le (C := 1) ((hL.measurable_eval x).mul hL.measurable_pmean).aestronglyMeasurable
    (by
      filter_upwards [hL.bound, hL.abs_pmean_le (m := m)] with ω h hp
      rw [one_mul, abs_mul, pow_two]
      exact mul_le_mul (h x) hp (abs_nonneg _) ((abs_nonneg _).trans (h x)))

theorem integrable_pmean_sq : Integrable (fun ω => pmean m (L ω) ^ 2) P :=
  hL.integrable_of_le (C := 1) (hL.measurable_pmean.pow_const 2).aestronglyMeasurable
    (by
      filter_upwards [hL.abs_pmean_le (m := m)] with ω hp
      rw [one_mul, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hp 2)

/-- `E[L(y) ∫ L dm] = K₁(y)`. -/
theorem integral_mul_pmean [SFinite P] (y : α) :
    ∫ ω, L ω y * pmean m (L ω) ∂P = fieldCov1 P m L y := by
  have he (ω : Ω) : L ω y * pmean m (L ω) = ∫ w, L ω y * L ω w ∂m :=
    (integral_const_mul _ _).symm
  simp_rw [he]
  refine integral_integral_swap (f := fun ω w => L ω y * L ω w) ?_
  refine hL.integrable_prod_of_le (C := 1) (((hL.measurable_eval y).comp measurable_fst).mul
    hL.measurable).aestronglyMeasurable ?_
  filter_upwards [hL.bound] with ω h x
  rw [one_mul]
  exact abs_mul_le_sq h y x

/-- `E[(∫ L dm)²] = K₂`. -/
theorem integral_pmean_sq [SFinite P] :
    ∫ ω, pmean m (L ω) ^ 2 ∂P = fieldCov2 P m L := by
  have he (ω : Ω) : pmean m (L ω) ^ 2 = ∫ w, L ω w * pmean m (L ω) ∂m := by
    rw [integral_mul_const, pow_two]; rfl
  simp_rw [he]
  rw [integral_integral_swap (f := fun ω w => L ω w * pmean m (L ω))]
  · exact integral_congr_ae (ae_of_all _ fun w => hL.integral_mul_pmean w)
  refine hL.integrable_prod_of_le (C := 1) (hL.measurable.mul
    (hL.measurable_pmean.comp measurable_fst)).aestronglyMeasurable ?_
  filter_upwards [hL.bound, hL.abs_pmean_le (m := m)] with ω h hp x
  change |L ω x * pmean m (L ω)| ≤ 1 * S ω ^ 2
  rw [one_mul, abs_mul, pow_two]
  exact mul_le_mul (h x) hp (abs_nonneg _) ((abs_nonneg _).trans (h x))

/-- `E[g(y) g(z)] = K(y, z) - K₁(y) - K₁(z) + K₂`. -/
theorem integral_centred_mul [SFinite P] (y z : α) :
    ∫ ω, centred m (L ω) y * centred m (L ω) z ∂P =
      fieldCov P L y z - fieldCov1 P m L y - fieldCov1 P m L z + fieldCov2 P m L := by
  have he (ω : Ω) : centred m (L ω) y * centred m (L ω) z =
      L ω y * L ω z - L ω y * pmean m (L ω) - L ω z * pmean m (L ω) + pmean m (L ω) ^ 2 := by
    simp only [centred]; ring
  simp_rw [he]
  have i1 := hL.integrable_eval_mul y z
  have i2 := hL.integrable_mul_pmean (m := m) y
  have i3 := hL.integrable_mul_pmean (m := m) z
  have i12 : Integrable (fun ω => L ω y * L ω z - L ω y * pmean m (L ω)) P := i1.sub i2
  have i123 : Integrable (fun ω => L ω y * L ω z - L ω y * pmean m (L ω) -
      L ω z * pmean m (L ω)) P := i12.sub i3
  rw [integral_add i123 hL.integrable_pmean_sq, integral_sub i12 i3, integral_sub i1 i2,
    hL.integral_mul_pmean, hL.integral_mul_pmean, hL.integral_pmean_sq]
  rfl

theorem measurable_slice (ω : Ω) : Measurable (L ω) :=
  hL.measurable.comp (measurable_const.prodMk measurable_id)

/-- `E[∫ g² dm] = ∫ K(w, w) m(dw) - K₂`. -/
theorem integral_sqMean [SFinite P] :
    ∫ ω, sqMean m (L ω) ∂P = ∫ w, fieldCov P L w w ∂m - fieldCov2 P m L := by
  have he : ∀ᵐ ω ∂P, sqMean m (L ω) = ∫ x, L ω x ^ 2 ∂m - pmean m (L ω) ^ 2 := by
    filter_upwards [hL.bound] with ω h
    exact sqMean_eq (hL.measurable_slice ω) h
  have hsq : Measurable (Function.uncurry fun ω x => L ω x ^ 2) := hL.measurable.pow_const 2
  have hF : Integrable (Function.uncurry fun ω x => L ω x ^ 2) (P.prod m) :=
    hL.integrable_prod_of_le (C := 1) hsq.aestronglyMeasurable (by
      filter_upwards [hL.bound] with ω h x
      change |L ω x ^ 2| ≤ 1 * S ω ^ 2
      rw [one_mul, pow_two]
      exact abs_mul_le_sq h x x)
  have hF1 : Integrable (fun ω => ∫ x, L ω x ^ 2 ∂m) P := hF.integral_prod_left
  have hswap := integral_integral_swap hF
  rw [integral_congr_ae he, integral_sub hF1 hL.integrable_pmean_sq, hswap, hL.integral_pmean_sq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [fieldCov, pow_two]

theorem abs_centred_le' : ∀ᵐ ω ∂P, ∀ x, |centred m (L ω) x| ≤ 2 * S ω :=
  hL.bound.mono fun _ h x => FixedCutoff.abs_centred_le h x

theorem integrable_centred_mul (x x' : α) :
    Integrable (fun ω => centred m (L ω) x * centred m (L ω) x') P :=
  hL.integrable_of_le (C := 4)
    ((hL.measurable_centred.comp (measurable_id.prodMk measurable_const)).mul
      (hL.measurable_centred.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    (by
      filter_upwards [hL.abs_centred_le' (m := m)] with ω h
      exact (abs_mul_le_sq h x x').trans_eq (by ring))

theorem integrable_sqMean : Integrable (fun ω => sqMean m (L ω)) P :=
  hL.integrable_of_le (C := 4) hL.measurable_sqMean.aestronglyMeasurable (by
    filter_upwards [hL.bound] with ω h
    rw [abs_of_nonneg sqMean_nonneg]
    exact (sqMean_le h).trans_eq (by ring))

/-- **The mean of the quadratic term.** If `K(w, w) = κ` for all `w`, then
`E[(g(y) + g(z))²/2 - ∫ g² dm] = K(y, z) - 2 K₁(y) - 2 K₁(z) + 3 K₂`. -/
theorem integral_quadTerm [SFinite P] {κ : ℝ} (hdiag : ∀ w, fieldCov P L w w = κ) (y z : α) :
    ∫ ω, quadTerm m (L ω) (y, z) ∂P = fieldCov P L y z - 2 * fieldCov1 P m L y -
      2 * fieldCov1 P m L z + 3 * fieldCov2 P m L := by
  have he (ω : Ω) : quadTerm m (L ω) (y, z) =
      (1 / 2 : ℝ) * (centred m (L ω) y * centred m (L ω) y) +
        centred m (L ω) y * centred m (L ω) z +
        (1 / 2 : ℝ) * (centred m (L ω) z * centred m (L ω) z) - sqMean m (L ω) := by
    simp only [quadTerm, linTerm]; ring
  simp_rw [he]
  have i1 := (hL.integrable_centred_mul (m := m) y y).const_mul (1 / 2 : ℝ)
  have i2 := hL.integrable_centred_mul (m := m) y z
  have i3 := (hL.integrable_centred_mul (m := m) z z).const_mul (1 / 2 : ℝ)
  have i12 : Integrable (fun ω => (1 / 2 : ℝ) * (centred m (L ω) y * centred m (L ω) y) +
      centred m (L ω) y * centred m (L ω) z) P := i1.add i2
  have i123 : Integrable (fun ω => (1 / 2 : ℝ) * (centred m (L ω) y * centred m (L ω) y) +
      centred m (L ω) y * centred m (L ω) z +
      (1 / 2 : ℝ) * (centred m (L ω) z * centred m (L ω) z)) P := i12.add i3
  rw [integral_sub i123 hL.integrable_sqMean, integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, hL.integral_centred_mul, hL.integral_centred_mul,
    hL.integral_centred_mul, hL.integral_sqMean, hdiag, hdiag]
  simp_rw [hdiag]
  rw [integral_const, probReal_univ, one_smul]
  ring

/-- `E[g(y) + g(z)] = 0` if `E L(x)` does not depend on `x`. -/
theorem integral_linTerm [SFinite P] {c : ℝ} (hconst : ∀ x, ∫ ω, L ω x ∂P = c) (y z : α) :
    ∫ ω, linTerm m (L ω) (y, z) ∂P = 0 := by
  have hev (x : α) : Integrable (fun ω => L ω x) P :=
    hL.integrable.mono' (hL.measurable_eval x).aestronglyMeasurable
      (hL.bound.mono fun ω h => by rw [Real.norm_eq_abs]; exact h x)
  have hF : Integrable (Function.uncurry L) (P.prod m) :=
    (hL.integrable.mul_prod (integrable_const (1 : ℝ))).mono'
      hL.measurable.aestronglyMeasurable (by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hL.bound] with p hp
        rw [Real.norm_eq_abs, mul_one]
        exact hp p.2)
  have hpm : ∫ ω, pmean m (L ω) ∂P = c := by
    simp only [pmean]
    rw [integral_integral_swap hF]
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul]
  have hpmI : Integrable (fun ω => pmean m (L ω)) P := hF.integral_prod_left
  have hi (x : α) : Integrable (fun ω => centred m (L ω) x) P := (hev x).sub hpmI
  have hc (x : α) : ∫ ω, centred m (L ω) x ∂P = 0 := by
    simp only [centred]
    rw [integral_sub (hev x) hpmI, hconst, hpm, sub_self]
  simp only [linTerm]
  rw [integral_add (hi y) (hi z), hc, hc, add_zero]

theorem integrable_prod_of_le_S {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsFiniteMeasure ν] [SFinite P] {F : Ω × β → ℝ} (hF : AEStronglyMeasurable F (P.prod ν))
    {C : ℝ} (hb : ∀ᵐ ω ∂P, ∀ x, |F (ω, x)| ≤ C * S ω) : Integrable F (P.prod ν) := by
  refine ((hL.integrable.const_mul C).mul_prod (integrable_const (1 : ℝ))).mono' hF ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with p hp
  rw [Real.norm_eq_abs, mul_one]
  exact hp p.2

theorem measurable_linTerm' :
    Measurable (Function.uncurry fun ω (p : α × α) => linTerm m (L ω) p) :=
  (hL.measurable_centred.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
    (hL.measurable_centred.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem measurable_quadTerm' :
    Measurable (Function.uncurry fun ω (p : α × α) => quadTerm m (L ω) p) :=
  ((hL.measurable_linTerm'.pow_const 2).div_const 2).sub (hL.measurable_sqMean.comp measurable_fst)

/-- Fubini for the quadratic term against a test `|f| ≤ 1`. -/
theorem integral_test_quadTerm [SFinite P] {f : α × α → ℝ} (hf : Measurable f)
    (hf1 : ∀ p, |f p| ≤ 1) :
    ∫ ω, ∫ p, f p * quadTerm m (L ω) p ∂(m.prod m) ∂P =
      ∫ p, f p * ∫ ω, quadTerm m (L ω) p ∂P ∂(m.prod m) := by
  have hF : Integrable (Function.uncurry fun ω p => f p * quadTerm m (L ω) p)
      (P.prod (m.prod m)) :=
    hL.integrable_prod_of_le (C := 12) ((hf.comp measurable_snd).mul
      hL.measurable_quadTerm').aestronglyMeasurable (by
      filter_upwards [hL.bound] with ω h p
      change |f p * quadTerm m (L ω) p| ≤ 12 * S ω ^ 2
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 p)).trans (abs_quadTerm_le h p))
  rw [integral_integral_swap hF]
  exact integral_congr_ae (ae_of_all _ fun p => integral_const_mul _ _)

/-- Fubini for the linear term against a test `|f| ≤ 1`. -/
theorem integral_test_linTerm [SFinite P] {f : α × α → ℝ} (hf : Measurable f)
    (hf1 : ∀ p, |f p| ≤ 1) :
    ∫ ω, ∫ p, f p * linTerm m (L ω) p ∂(m.prod m) ∂P =
      ∫ p, f p * ∫ ω, linTerm m (L ω) p ∂P ∂(m.prod m) := by
  have hF : Integrable (Function.uncurry fun ω p => f p * linTerm m (L ω) p)
      (P.prod (m.prod m)) :=
    hL.integrable_prod_of_le_S (C := 4) ((hf.comp measurable_snd).mul
      hL.measurable_linTerm').aestronglyMeasurable (by
      filter_upwards [hL.bound] with ω h p
      change |f p * linTerm m (L ω) p| ≤ 4 * S ω
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 p)).trans (abs_linTerm_le h p))
  rw [integral_integral_swap hF]
  exact integral_congr_ae (ae_of_all _ fun p => integral_const_mul _ _)

end IsBoundedField

end KPZ.Weak.TwoPoints.FixedCutoff
