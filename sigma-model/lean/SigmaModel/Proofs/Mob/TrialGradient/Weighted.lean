module

public import SigmaModel.Proofs.Mob.TrialGradient.Moments
public import SigmaModel.Proofs.Mob.TrialGradient.Matrix

/-! The weighted scalar Gram comparison in L5537–L5539. -/

public section

open MeasureTheory
open scoped NNReal ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobTrialGradientProof

theorem weighted_error {I : Type} [Fintype I] [Nonempty I] (w g err : I → ℝ)
    {a T lam W : ℝ} (hlam : 0 ≤ lam) (hW : 0 ≤ W)
    (ha : |a| ≤ 1) (hw₀ : ∀ i, 0 ≤ w i)
    (hw : ∀ i, w i ≤ (Fintype.card I : ℝ)⁻¹ * W)
    (hgs : ∀ i, |g i-a| ≤ err i) :
    |lam * ∑ i, w i * g i - a*T| ≤
      lam * W * average err + |lam-1| * W + |(∑ i, w i)-T| := by
  have hN : 0 < (Fintype.card I : ℝ) := by positivity
  have hsum : ∑ i, w i ≤ W := by
    calc
      _ ≤ ∑ _ : I, (Fintype.card I : ℝ)⁻¹ * W := Finset.sum_le_sum fun i _ => hw i
      _ = _ := by simp
  have hsum₀ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw₀ i)
  have hE (i : I) := (abs_nonneg _).trans (hgs i)
  have herr : |∑ i, w i*(g i-a)| ≤ W * average err := by
    calc
      _ ≤ ∑ i, |w i*(g i-a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ((Fintype.card I : ℝ)⁻¹*W)*err i := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hw₀ i)]
        exact mul_le_mul (hw i) (hgs i) (abs_nonneg _) (by positivity)
      _ = _ := by rw [← Finset.mul_sum, average, smul_eq_mul]; ring
  have he : lam * ∑ i, w i*g i - a*T =
      lam * (∑ i, w i*(g i-a)) + (lam-1)*a*(∑ i, w i) + a*((∑ i,w i)-T) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [he]
  have htri := (abs_add_le (lam * ∑ i, w i*(g i-a) + (lam-1)*a*(∑ i,w i))
    (a*((∑ i,w i)-T))).trans (add_le_add (abs_add_le _ _) le_rfl)
  simp only [abs_mul, abs_of_nonneg hlam, abs_of_nonneg hsum₀] at htri
  refine htri.trans ?_
  have h1 := mul_le_mul_of_nonneg_left herr hlam
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg (lam-1))) hsum hsum₀
    (by positivity : 0 ≤ |lam-1| * 1)
  have h3 := mul_le_mul_of_nonneg_right ha (abs_nonneg ((∑ i,w i)-T))
  linarith [h1, h2, h3]

theorem weighted_gram_moment {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p) {n : ℕ}
    (i : Fin n) (G : I → Ω → Matrix (Fin n) (Fin n) ℝ) (u : I → Ω → Amb n)
    (v : Ω → Amb n) (w : I → ℝ) {T lam W Cg Cd Clam Cp ε : ℝ}
    (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd) (hClam : 0 ≤ Clam) (hCp : 0 ≤ Cp)
    (hlam : 0 ≤ lam) (hlamErr : |lam-1| ≤ Clam*ε)
    (hw₀ : ∀ o, 0 ≤ w o) (hw : ∀ o, w o ≤ (Fintype.card I : ℝ)⁻¹*W)
    (hcount : |(∑ o,w o)-T| ≤ Cp*ε)
    (hG : ∀ o, StronglyMeasurable (G o)) (hv : StronglyMeasurable v)
    (hu₀ : ∀ o q, ‖u o q‖ ≤ 1) (hv₀ : ∀ q, ‖v q‖ ≤ 1)
    (hgram : ∀ o, SpinLpLe μ p (fun q => G o q - mobProjection (u o q)) (Cg*ε))
    (hchord : SpinLpLe μ p (fun q => average fun o => ‖u o q-v q‖) (Cd*ε)) :
    SpinLpLe μ p
      (fun q => |lam * ∑ o, w o * G o q i i - mobProjection (v q) i i * T|)
      (((1+Clam)*W*(Cg+2*Cd)+Clam*W+Cp)*ε) := by
  let x (q : Ω) := average fun o => ‖G o q-mobProjection (u o q)‖
  let y (q : Ω) := average fun o => ‖u o q-v q‖
  let a (q : Ω) := mobProjection (v q) i i
  let f (q : Ω) := |lam * ∑ o, w o * G o q i i - a q*T|
  have hx : SpinLpLe μ p x (Cg*ε) := average_moment hp _ (by positivity)
    (fun o => (hgram o).norm)
  have hy := hchord.smul 2
  have hy' : SpinLpLe μ p ((2 : ℝ) • y) (2*Cd*ε) := by
    simpa [mul_assoc] using hy
  have hxy := (hx.add hp hy' (by positivity) (by positivity)).smul ((1+Clam)*W)
  have hconst : SpinLpLe μ p (fun _ : Ω => (Clam*W+Cp)*ε) ((Clam*W+Cp)*ε) :=
    SpinLpLe.uniform stronglyMeasurable_const (fun _ => by
      rw [Real.norm_of_nonneg (by positivity)])
  have htot := hxy.add hp hconst (by positivity) (by positivity)
  have hlam' : lam ≤ 1+Clam := by
    have h := (le_abs_self (lam-1)).trans (hlamErr.trans (mul_le_of_le_one_right hClam hε₁))
    linarith
  have hf : StronglyMeasurable f := by
    have ha : StronglyMeasurable a := by
      simp_rw [a, projection_diag]
      have h := ((PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable hv).pow 2
      exact stronglyMeasurable_const.sub h
    have hs : StronglyMeasurable (fun q => ∑ o, w o * G o q i i) := by
      have h := Finset.stronglyMeasurable_sum (s := Finset.univ) fun o _ =>
        (stronglyMeasurable_const (b := w o)).mul
          ((continuous_apply i).comp_stronglyMeasurable
            ((continuous_apply i).comp_stronglyMeasurable (hG o)))
      convert h using 1
      funext q
      simp only [Finset.sum_apply, Pi.mul_apply]
    have h := ((stronglyMeasurable_const (b := lam)).mul hs).sub
      (ha.mul (stronglyMeasurable_const (b := T)))
    convert h.norm using 1
  have ha (q : Ω) : |a q| ≤ 1 := by
    have h := (PiLp.norm_apply_le (v q) i).trans (hv₀ q)
    rw [Real.norm_eq_abs] at h
    unfold a
    rw [projection_diag]
    apply abs_le.mpr
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hsq
    constructor <;> nlinarith [sq_nonneg (v q i)]
  have hpoint (q : Ω) : ‖f q‖ ≤
      ‖((((1+Clam)*W) • (x + (2 : ℝ) • y) +
        (fun _ => (Clam*W+Cp)*ε)) : Ω → ℝ) q‖ := by
    let err (o : I) := ‖G o q-mobProjection (u o q)‖ + 2*‖u o q-v q‖
    have h := weighted_error (T := T) w (fun o => G o q i i) err hlam hW (ha q) hw₀ hw
      (fun o => gram_diag_error (G o q) (u o q) (v q) (hu₀ o q) (hv₀ q) i)
    have hxy' : average err = x q+2*y q := by
      simp only [average, err, x, y, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]
      ring
    have hnon : 0 ≤ average err := by
      unfold average err
      positivity
    have hnon' : 0 ≤ x q + 2*y q := hxy' ▸ hnon
    rw [hxy'] at h
    have h₁ := mul_le_mul_of_nonneg_right hlam'
      (mul_nonneg hW hnon')
    have h₂ := mul_le_mul_of_nonneg_right hlamErr hW
    have h₃ := hcount
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_abs]
    rw [abs_of_nonneg (add_nonneg
      (mul_nonneg (by positivity : 0 ≤ (1+Clam)*W) hnon') (by positivity))]
    nlinarith
  exact (htot.of_pointwise hf hpoint).mono (by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+Clam)*W)]
    ring_nf
    exact le_rfl)

end SigmaModel.MobTrialGradientProof

