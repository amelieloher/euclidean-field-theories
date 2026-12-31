module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mixed second difference of a log partition function

A general lemma for `DiskIncrement` (Paper 2, P2:L2858–2871). For an integrable weight `w ≥ 0`
and bounded `A`, `B`, `C` let
`Z(u,v) = ∫ w exp (-b (u A + v B + u v C))`. The derivative of `log Z / b` in `u` and `v` is
`b Cov (A + v C, B + u C) - E C`, so bounds for the covariance on the unit square and for `C`
bound the mixed second difference of `log Z / b`.
-/

public section

open MeasureTheory Set

namespace SigmaModel

namespace MixtureLog

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A bounded factor keeps integrability. -/
private theorem integrable_factor {w : Ω → ℝ} (hw : Integrable w μ) {φ : Ω → ℝ} {K : ℝ}
    (hφ : AEStronglyMeasurable φ μ) (hK : ∀ᵐ z ∂μ, |φ z| ≤ K) :
    Integrable (fun z => φ z * w z) μ :=
  hw.bdd_mul hφ (hK.mono fun z h => by rwa [Real.norm_eq_abs])

/-- The exponential of a bounded function is a bounded factor. -/
private theorem abs_exp_le {b P K : ℝ} (h : |P| ≤ K) :
    |Real.exp (-b * P)| ≤ Real.exp (|b| * K) := by
  rw [Real.abs_exp, Real.exp_le_exp]
  calc -b * P ≤ |-b * P| := le_abs_self _
    _ = |b| * |P| := by rw [abs_mul, abs_neg]
    _ ≤ |b| * K := mul_le_mul_of_nonneg_left h (abs_nonneg _)

private theorem ae_bound_const_mul (t : ℝ) {Q : Ω → ℝ} {K : ℝ} (h : ∀ᵐ z ∂μ, |Q z| ≤ K) :
    ∀ᵐ z ∂μ, |t * Q z| ≤ |t| * K := by
  filter_upwards [h] with z h
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

private theorem ae_bound_add_mul {P Q : Ω → ℝ} {KP KQ : ℝ} (t : ℝ)
    (hP : ∀ᵐ z ∂μ, |P z| ≤ KP) (hQ : ∀ᵐ z ∂μ, |Q z| ≤ KQ) :
    ∀ᵐ z ∂μ, |P z + t * Q z| ≤ KP + |t| * KQ := by
  filter_upwards [hP, ae_bound_const_mul t hQ] with z h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Differentiation under the integral in a parameter which enters the exponent affinely. -/
private theorem hasDerivAt_integral_exp (b : ℝ) {w : Ω → ℝ} (hw : Integrable w μ)
    {φ P Q : Ω → ℝ} {Kφ KP KQ : ℝ} (hφ : AEStronglyMeasurable φ μ)
    (hP : AEStronglyMeasurable P μ) (hQ : AEStronglyMeasurable Q μ)
    (bφ : ∀ᵐ z ∂μ, |φ z| ≤ Kφ) (bP : ∀ᵐ z ∂μ, |P z| ≤ KP) (bQ : ∀ᵐ z ∂μ, |Q z| ≤ KQ)
    (t : ℝ) :
    HasDerivAt (fun x => ∫ z, φ z * (w z * Real.exp (-b * (P z + x * Q z))) ∂μ)
      (-b * ∫ z, φ z * Q z * (w z * Real.exp (-b * (P z + t * Q z))) ∂μ) t := by
  set F := fun x z => φ z * (w z * Real.exp (-b * (P z + x * Q z)))
  set F' := fun x z => -b * (φ z * Q z * (w z * Real.exp (-b * (P z + x * Q z))))
  set K := KP + (|t| + 1) * KQ
  have hE : ∀ x : ℝ, AEStronglyMeasurable (fun z => Real.exp (-b * (P z + x * Q z))) μ :=
    fun x => Real.continuous_exp.comp_aestronglyMeasurable
      ((hP.add (hQ.const_mul x)).const_mul (-b))
  have hsum : ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball t 1, |P z + x * Q z| ≤ K := by
    filter_upwards [bP, bQ] with z h1 h2 x hx
    have hx' : |x| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have := abs_sub_abs_le_abs_sub x t
      linarith
    calc |P z + x * Q z| ≤ |P z| + |x * Q z| := abs_add_le _ _
      _ = |P z| + |x| * |Q z| := by rw [abs_mul]
      _ ≤ K := add_le_add h1 (mul_le_mul hx' h2 (abs_nonneg _) (by positivity))
  have hF_int : Integrable (F t) μ := by
    have h := integrable_factor hw (φ := fun z => φ z * Real.exp (-b * (P z + t * Q z)))
      (K := Kφ * Real.exp (|b| * K)) (hφ.mul (hE t)) (by
        filter_upwards [bφ, hsum] with z h1 h2
        rw [abs_mul]
        exact mul_le_mul h1 (abs_exp_le (h2 t (Metric.mem_ball_self one_pos))) (abs_nonneg _)
          ((abs_nonneg _).trans h1))
    exact h.congr (ae_of_all _ fun z => by simp only [F]; ring)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := t) (s := Metric.ball t 1)
    (bound := fun z => |b| * (Kφ * KQ * Real.exp (|b| * K)) * |w z|)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun x => hφ.mul (hw.aestronglyMeasurable.mul (hE x)))
    hF_int
    (((hφ.mul hQ).mul (hw.aestronglyMeasurable.mul (hE t))).const_mul (-b))
    (by
      filter_upwards [hsum, bφ, bQ] with z h1 h2 h3 x hx
      have hKφ : 0 ≤ Kφ := (abs_nonneg _).trans h2
      have hKQ : 0 ≤ KQ := (abs_nonneg _).trans h3
      simp only [F', Real.norm_eq_abs, abs_mul, abs_neg]
      rw [show |b| * (Kφ * KQ * Real.exp (|b| * K)) * |w z| =
        |b| * (Kφ * KQ * (|w z| * Real.exp (|b| * K))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact mul_le_mul (mul_le_mul h2 h3 (abs_nonneg _) hKφ)
        (mul_le_mul_of_nonneg_left (abs_exp_le (h1 x hx)) (abs_nonneg _))
        (by positivity) (mul_nonneg hKφ hKQ))
    (hw.abs.const_mul _)
    (ae_of_all _ fun z x _ => by
      have h := ((((hasDerivAt_id x).mul_const (Q z)).const_add (P z)).const_mul
        (-b)).exp.const_mul (w z) |>.const_mul (φ z)
      exact h.congr_deriv (by simp only [F', id_eq]; ring))
  exact key.2.congr_deriv (integral_const_mul _ _)

/-- The data of a two-parameter mixture: a weight and the three coefficients of the exponent. -/
structure Data (μ : Measure Ω) where
  (w A B C : Ω → ℝ)
  (KA KB KC : ℝ)
  hw : Integrable w μ
  hw0 : ∀ᵐ z ∂μ, 0 ≤ w z
  hpos : 0 < ∫ z, w z ∂μ
  hA : AEStronglyMeasurable A μ
  hB : AEStronglyMeasurable B μ
  hC : AEStronglyMeasurable C μ
  bA : ∀ᵐ z ∂μ, |A z| ≤ KA
  bB : ∀ᵐ z ∂μ, |B z| ≤ KB
  bC : ∀ᵐ z ∂μ, |C z| ≤ KC

namespace Data

variable (D : Data μ) (b u v : ℝ)

/-- The density of the mixture. -/
private noncomputable def ρ (z : Ω) : ℝ :=
  D.w z * Real.exp (-b * (u * D.A z + v * D.B z + u * v * D.C z))

private noncomputable def Z : ℝ := ∫ z, D.ρ b u v z ∂μ

private theorem expo_bound :
    ∀ᵐ z ∂μ, |u * D.A z + v * D.B z + u * v * D.C z| ≤
      |u| * D.KA + |v| * D.KB + |u * v| * D.KC := by
  filter_upwards [ae_bound_const_mul u D.bA, ae_bound_const_mul v D.bB,
    ae_bound_const_mul (u * v) D.bC] with z h1 h2 h3
  exact (abs_add_three _ _ _).trans (by linarith)

private theorem integrable_ρ : Integrable (D.ρ b u v) μ := by
  have hm : AEStronglyMeasurable
      (fun z => Real.exp (-b * (u * D.A z + v * D.B z + u * v * D.C z))) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((((D.hA.const_mul u).add (D.hB.const_mul v)).add (D.hC.const_mul (u * v))).const_mul (-b))
  exact (integrable_factor D.hw hm ((D.expo_bound u v).mono fun z h => abs_exp_le h)).congr
    (ae_of_all _ fun z => mul_comm _ _)

private theorem ρ_nonneg : ∀ᵐ z ∂μ, 0 ≤ D.ρ b u v z :=
  D.hw0.mono fun _ h => mul_nonneg h (Real.exp_pos _).le

private theorem Z_pos : 0 < D.Z b u v := by
  set K := |u| * D.KA + |v| * D.KB + |u * v| * D.KC
  have h : ∫ z, Real.exp (-(|b| * K)) * D.w z ∂μ ≤ D.Z b u v := by
    refine integral_mono_ae (D.hw.const_mul _) (D.integrable_ρ b u v) ?_
    filter_upwards [D.expo_bound u v, D.hw0] with z h1 h2
    rw [ρ, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h2
    have h3 : |b * (u * D.A z + v * D.B z + u * v * D.C z)| ≤ |b| * K := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith [le_abs_self (b * (u * D.A z + v * D.B z + u * v * D.C z))]
  rw [integral_const_mul] at h
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) D.hpos) h

private theorem hasDerivAt_u {φ : Ω → ℝ} {Kφ : ℝ} (hφ : AEStronglyMeasurable φ μ)
    (bφ : ∀ᵐ z ∂μ, |φ z| ≤ Kφ) :
    HasDerivAt (fun x => ∫ z, φ z * D.ρ b x v z ∂μ)
      (-b * ∫ z, φ z * (D.A z + v * D.C z) * D.ρ b u v z ∂μ) u := by
  have h := hasDerivAt_integral_exp b D.hw (φ := φ) (P := fun z => v * D.B z)
    (Q := fun z => D.A z + v * D.C z) hφ (D.hB.const_mul v) (D.hA.add (D.hC.const_mul v)) bφ
    (ae_bound_const_mul v D.bB) (ae_bound_add_mul v D.bA D.bC) u
  have e : ∀ x z, v * D.B z + x * (D.A z + v * D.C z) =
      x * D.A z + v * D.B z + x * v * D.C z := fun x z => by ring
  simp only [e] at h
  exact h

private theorem hasDerivAt_v {φ : Ω → ℝ} {Kφ : ℝ} (hφ : AEStronglyMeasurable φ μ)
    (bφ : ∀ᵐ z ∂μ, |φ z| ≤ Kφ) :
    HasDerivAt (fun x => ∫ z, φ z * D.ρ b u x z ∂μ)
      (-b * ∫ z, φ z * (D.B z + u * D.C z) * D.ρ b u v z ∂μ) v := by
  have h := hasDerivAt_integral_exp b D.hw (φ := φ) (P := fun z => u * D.A z)
    (Q := fun z => D.B z + u * D.C z) hφ (D.hA.const_mul u) (D.hB.add (D.hC.const_mul u)) bφ
    (ae_bound_const_mul u D.bA) (ae_bound_add_mul u D.bB D.bC) v
  have e : ∀ x z, u * D.A z + x * (D.B z + u * D.C z) =
      u * D.A z + x * D.B z + u * x * D.C z := fun x z => by ring
  simp only [e] at h
  exact h

/-- The mean of the derivative of the exponent in `u`. -/
private noncomputable def E : ℝ := (∫ z, (D.A z + v * D.C z) * D.ρ b u v z ∂μ) / D.Z b u v

private theorem hasDerivAt_logZ :
    HasDerivAt (fun x => Real.log (D.Z b x v) / b) (-(b * D.E b u v) / b) u := by
  have h := D.hasDerivAt_u b u v (φ := fun _ => 1) (Kφ := 1) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp)
  simp only [one_mul] at h
  refine ((h.log (D.Z_pos b u v).ne').div_const b).congr_deriv ?_
  rw [E]
  unfold Z
  ring

/-- The numerator of `E` differentiated in `v`. -/
private theorem hasDerivAt_num :
    HasDerivAt (fun x => ∫ z, (D.A z + x * D.C z) * D.ρ b u x z ∂μ)
      ((∫ z, D.C z * D.ρ b u v z ∂μ) -
        b * ∫ z, (D.A z + v * D.C z) * (D.B z + u * D.C z) * D.ρ b u v z ∂μ) v := by
  have h := (D.hasDerivAt_v b u v D.hA D.bA).add
    ((hasDerivAt_id v).mul (D.hasDerivAt_v b u v D.hC D.bC))
  have hf : (fun x => ∫ z, (D.A z + x * D.C z) * D.ρ b u x z ∂μ) =
      ((fun x => ∫ z, D.A z * D.ρ b u x z ∂μ) + id * fun x => ∫ z, D.C z * D.ρ b u x z ∂μ) := by
    funext x
    have iA := integrable_factor (D.integrable_ρ b u x) D.hA D.bA
    have iC := integrable_factor (D.integrable_ρ b u x) D.hC D.bC
    simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    rw [← integral_const_mul, ← integral_add iA (iC.const_mul x)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [hf]
  refine h.congr_deriv ?_
  have bQ := ae_bound_add_mul u D.bB D.bC
  have hQ := D.hB.add (D.hC.const_mul u)
  have prod : ∀ {φ : Ω → ℝ} {K : ℝ}, AEStronglyMeasurable φ μ → (∀ᵐ z ∂μ, |φ z| ≤ K) →
      Integrable (fun z => φ z * (D.B z + u * D.C z) * D.ρ b u v z) μ := by
    intro φ K hφ bφ
    refine integrable_factor (D.integrable_ρ b u v) (K := K * (D.KB + |u| * D.KC))
      (hφ.mul hQ) ?_
    filter_upwards [bφ, bQ] with z h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hfh : ∫ z, (D.A z + v * D.C z) * (D.B z + u * D.C z) * D.ρ b u v z ∂μ =
      (∫ z, D.A z * (D.B z + u * D.C z) * D.ρ b u v z ∂μ) +
        v * ∫ z, D.C z * (D.B z + u * D.C z) * D.ρ b u v z ∂μ := by
    rw [← integral_const_mul,
      ← integral_add (prod D.hA D.bA) ((prod D.hC D.bC).const_mul v)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [hfh]
  simp only [id_eq]
  ring

/-- `b` times the covariance of the two first derivatives of the exponent. -/
private noncomputable def cov : ℝ :=
  (∫ z, (D.A z + v * D.C z) * (D.B z + u * D.C z) * D.ρ b u v z ∂μ) / D.Z b u v -
    D.E b u v * ((∫ z, (D.B z + u * D.C z) * D.ρ b u v z ∂μ) / D.Z b u v)

private theorem hasDerivAt_E :
    HasDerivAt (fun x => D.E b u x)
      ((∫ z, D.C z * D.ρ b u v z ∂μ) / D.Z b u v - b * D.cov b u v) v := by
  have hZv : HasDerivAt (fun x => D.Z b u x)
      (-b * ∫ z, (D.B z + u * D.C z) * D.ρ b u v z ∂μ) v := by
    have h := D.hasDerivAt_v b u v (φ := fun _ => 1) (Kφ := 1) aestronglyMeasurable_const
      (ae_of_all _ fun _ => by simp)
    simp only [one_mul] at h
    exact h
  have hz := (D.Z_pos b u v).ne'
  refine ((D.hasDerivAt_num b u v).div hZv hz).congr_deriv ?_
  rw [cov, E]
  generalize ∫ z, D.C z * D.ρ b u v z ∂μ = c
  generalize ∫ z, (D.A z + v * D.C z) * (D.B z + u * D.C z) * D.ρ b u v z ∂μ = p
  generalize ∫ z, (D.B z + u * D.C z) * D.ρ b u v z ∂μ = q
  generalize ∫ z, (D.A z + v * D.C z) * D.ρ b u v z ∂μ = f
  field_simp
  ring

private theorem abs_mean_C_le : |(∫ z, D.C z * D.ρ b u v z ∂μ) / D.Z b u v| ≤ D.KC := by
  have hz := D.Z_pos b u v
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz]
  have h := norm_integral_le_of_norm_le (μ := μ) (f := fun z => D.C z * D.ρ b u v z)
    ((D.integrable_ρ b u v).const_mul D.KC) (by
      filter_upwards [D.bC, D.ρ_nonneg b u v] with z h1 h2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h2]
      exact mul_le_mul_of_nonneg_right h1 h2)
  rwa [integral_const_mul] at h

private theorem abs_secondDiff_le {b X₂ : ℝ} (hb : 0 < b)
    (hcov : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → b * |D.cov b u v| ≤ X₂) :
    let F := fun u v : ℝ => Real.log (D.Z b u v) / b
    |(F 1 1 - F 0 1) - (F 1 0 - F 0 0)| ≤ D.KC + X₂ := by
  intro F
  have hEdiff : ∀ u, 0 ≤ u → u ≤ 1 → |D.E b u 1 - D.E b u 0| ≤ D.KC + X₂ := by
    intro u hu0 hu1
    refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun x => D.E b u x)
      (fun v _ => (D.hasDerivAt_E b u v).hasDerivWithinAt) (fun v hv => ?_)
    refine (norm_sub_le _ _).trans (add_le_add (D.abs_mean_C_le b u v) ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb]
    exact hcov u v hu0 hu1 hv.1 hv.2.le
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u => F u 1 - F u 0)
    (C := D.KC + X₂)
    (fun u _ => ((D.hasDerivAt_logZ b u 1).sub (D.hasDerivAt_logZ b u 0)).hasDerivWithinAt)
    (fun u hu => by
      have e : -(b * D.E b u 1) / b - -(b * D.E b u 0) / b = -(D.E b u 1 - D.E b u 0) := by
        field_simp
        ring
      rw [e, Real.norm_eq_abs, abs_neg]
      exact hEdiff u hu.1 hu.2.le)
  rw [Real.norm_eq_abs] at h
  rwa [show (F 1 1 - F 0 1) - (F 1 0 - F 0 0) = (F 1 1 - F 1 0) - (F 0 1 - F 0 0) by ring]

end Data

end MixtureLog

open MixtureLog in
/-- The mixed second difference of `log Z / b` on the unit square is at most `X₁ + X₂`, when the
mixed coefficient `C` is at most `X₁` and `b` times the covariance of the two first derivatives
of the exponent is at most `X₂` on the square. -/
theorem MixtureLog.abs_secondDiff_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w A B C : Ω → ℝ} {b X₁ X₂ KA KB : ℝ} (hb : 0 < b)
    (hw : Integrable w μ) (hw0 : ∀ᵐ z ∂μ, 0 ≤ w z) (hpos : 0 < ∫ z, w z ∂μ)
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    (hC : AEStronglyMeasurable C μ) (bA : ∀ᵐ z ∂μ, |A z| ≤ KA) (bB : ∀ᵐ z ∂μ, |B z| ≤ KB)
    (bC : ∀ᵐ z ∂μ, |C z| ≤ X₁)
    (hcov : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      let ρ := fun z => w z * Real.exp (-b * (u * A z + v * B z + u * v * C z))
      b * |(∫ z, (A z + v * C z) * (B z + u * C z) * ρ z ∂μ) / (∫ z, ρ z ∂μ) -
        (∫ z, (A z + v * C z) * ρ z ∂μ) / (∫ z, ρ z ∂μ) *
          ((∫ z, (B z + u * C z) * ρ z ∂μ) / (∫ z, ρ z ∂μ))| ≤ X₂) :
    let F := fun u v : ℝ =>
      Real.log (∫ z, w z * Real.exp (-b * (u * A z + v * B z + u * v * C z)) ∂μ) / b
    |(F 1 1 - F 0 1) - (F 1 0 - F 0 0)| ≤ X₁ + X₂ := by
  let D : MixtureLog.Data μ := ⟨w, A, B, C, KA, KB, X₁, hw, hw0, hpos, hA, hB, hC, bA, bB, bC⟩
  exact D.abs_secondDiff_le hb hcov

end SigmaModel
