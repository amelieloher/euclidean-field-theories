module

public import YMFlow.M1.Proofs.Mean.Core
public import YMFlow.M1.Statements.Large
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc10

/-!
# Mean: the bound of `|E_μ[Υ]| + α² E_μ[𝒩_{τ/2}]` for one flow

From the lower bound of the core, the upper bound `Υ ≤ C α² 𝒩_τ ≤ C α² 𝒩_{τ/2}` and the tail bound of `E_μ[𝒩_{τ/2}]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `α τ² ≥ c² exp(2 (log log α)²)`. -/
theorem tau_sq_lower {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) :
    c ^ 2 * Real.exp (2 * Real.log (Real.log α) ^ 2) ≤ α * d.τ ^ 2 := by
  have hc : 0 < c := d.W.c_pos
  have hα : 0 < α := by linarith [d.three_le]
  have h1 := d.tau_bounds.1
  rw [← Real.sqrt_eq_rpow] at h1
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have h2 : c * Real.exp (Real.log (Real.log α) ^ 2) ≤ d.τ * Real.sqrt α := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (Real.log (Real.log α) ^ 2)).le
    rw [mul_assoc, ← Real.exp_add] at this
    simpa using this
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have e1 : (c * Real.exp (Real.log (Real.log α) ^ 2)) ^ 2 =
      c ^ 2 * Real.exp (2 * Real.log (Real.log α) ^ 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  have e2 : (d.τ * Real.sqrt α) ^ 2 = α * d.τ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα.le]; ring
  rw [e1, e2] at h3
  exact h3

theorem plaqCount_mono {L : ℕ+} {t t' : ℝ} (h : t ≤ t') (U : Field (Torus L) (SU N)) :
    plaqCount t' U ≤ plaqCount t U := by
  classical
  unfold plaqCount
  exact Finset.card_le_card (fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact lt_of_le_of_lt h hp)

section Flow

variable {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp ct Ct Ccu : ℝ}

theorem flow_estimate (hb : Pointwise.Body F m hm Cp) (htail : Tail.Body F m hm ct Ct) (S : SUF N)
    (hCcu : 0 ≤ Ccu) (hm1 : 1 ≤ m) {R : ℕ} (hR : 0 < R)
    {Q : ℝ} (hQ : 0 ≤ Q) (hSY : ∀ V, |F.SY0 m hm R V| ≤ Q) (hZ0 : Real.exp (-Q) ≤ F.Z0 m hm R)
    (hadd : ∀ U, |F.S m hm U - F.S m hm 1 -
      ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k).pull U)| ≤
        Ccu * F.βs m * ((F.side m : ℕ) : ℝ) ^ 4 / R)
    (hglue : (Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) : ℝ) * Real.log (F.Z0 m hm R) -
        Ccu * F.βs m * ((F.side m : ℕ) : ℝ) ^ 4 / R ≤ Real.log (F.Zfull m hm)) :
    Integrable (F.Upsilon m hm) (F.law m hm) ∧
    Integrable (fun U => (plaqCount (F.tau m hm / 2) U : ℝ)) (F.law m hm) ∧
    |∫ U, F.Upsilon m hm U ∂(F.law m hm)| +
        F.βs m ^ 2 * ∫ U, (plaqCount (F.tau m hm / 2) U : ℝ) ∂(F.law m hm) ≤
      ((F.side m : ℕ) : ℝ) ^ 4 *
        (6 * (Cp + 1) * F.βs m ^ 2 *
            (F.βs m ^ Ct * Real.exp (-(ct * F.βs m * (F.tau m hm ^ 2 / 4)))) +
          Real.exp (-Q) + 18 * Q * (F.βs m ^ Ct * Real.exp (-(ct * F.βs m * (F.tau m hm ^ 2 / 64)))) +
          2 * Ccu * F.βs m / R) := by
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  have hα : 0 < F.βs m := by linarith [(F.adm m hm).three_le]
  have hτ : 0 < F.tau m hm := (Lib.Gaussian.tau_lower (F.adm m hm)).1
  set α := F.βs m with hαdef
  set τ := F.tau m hm with hτdef
  set L4 : ℝ := ((F.side m : ℕ) : ℝ) ^ 4 with hL4
  have hL40 : 0 ≤ L4 := by positivity
  set x : ℝ := α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 64))) with hx
  set y : ℝ := α ^ Ct * Real.exp (-(ct * α * (τ ^ 2 / 4))) with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hCp : 0 ≤ Cp := by
    have := (lineBound_S hb).nonneg
    exact nonneg_of_mul_nonneg_left this hα
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRr0 : (0 : ℝ) < R := by linarith
  -- integrability
  have hUps_int : Integrable (F.Upsilon m hm) (F.law m hm) :=
    integrable_cont (continuous_ups hb S.log S.pos) _
  have hN_int : Integrable (fun U => (plaqCount (τ / 2) U : ℝ)) (F.law m hm) :=
    Lib.Misc.integrable_of_bdd (measurable_plaqCount _) (B := 6 * ((F.side m : ℕ) : ℝ) ^ 4) fun U => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact plaqCount_le _ U
  refine ⟨hUps_int, hN_int, ?_⟩
  -- the tail bound for 𝒩_{τ/2}
  have hN : ∫ U, (plaqCount (τ / 2) U : ℝ) ∂(F.law m hm) ≤ 6 * L4 * y := by
    have := integral_plaqCount_le htail hα (t := τ / 2) (by positivity)
    have hmin : min ((τ / 2) ^ 2) (τ * (τ / 2)) = τ ^ 2 / 4 := by
      rw [min_eq_left (by nlinarith)]; ring
    rwa [hmin] at this
  have hN0 : 0 ≤ ∫ U, (plaqCount (τ / 2) U : ℝ) ∂(F.law m hm) :=
    integral_nonneg fun U => Nat.cast_nonneg _
  -- the upper bound for Υ
  have hup : ∫ U, F.Upsilon m hm U ∂(F.law m hm) ≤ Cp * α ^ 2 * (6 * L4 * y) := by
    have h1 : ∫ U, F.Upsilon m hm U ∂(F.law m hm) ≤
        ∫ U, Cp * α ^ 2 * (plaqCount (τ / 2) U : ℝ) ∂(F.law m hm) := by
      refine integral_mono hUps_int (hN_int.const_mul _) fun U => ?_
      have h2 := hb.2.2.2.1 U
      have h3 : (plaqCount τ U : ℝ) ≤ plaqCount (τ / 2) U := by
        exact_mod_cast plaqCount_mono (by linarith) U
      calc F.Upsilon m hm U ≤ Cp * α ^ 2 * (plaqCount τ U : ℝ) := h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hN (by positivity))
  -- the lower bound
  set X : ℝ := (Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) : ℝ) with hX
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hXR : X * (R : ℝ) ^ 4 ≤ L4 := cube_count_le (L := F.side m) R
  have hXL : X ≤ L4 := by
    have : X ≤ X * (R : ℝ) ^ 4 := le_mul_of_one_le_right hX0 (one_le_pow₀ hRr)
    linarith
  have hlow := lower_core hb S hm1 hR hQ hSY hZ0 hadd hglue (q := 6 * (R : ℝ) ^ 4 * x)
    (fun k => by simpa [hx] using bad_prob htail hα hτ k)
  have hlow2 : X * (Real.exp (-Q) + 3 * Q * (6 * (R : ℝ) ^ 4 * x)) + 2 * (Ccu * α * L4 / R) ≤
      L4 * (Real.exp (-Q) + 18 * Q * x + 2 * Ccu * α / R) := by
    have h1 : X * Real.exp (-Q) ≤ L4 * Real.exp (-Q) :=
      mul_le_mul_of_nonneg_right hXL (Real.exp_pos _).le
    have h2 : X * (3 * Q * (6 * (R : ℝ) ^ 4 * x)) ≤ L4 * (18 * Q * x) := by
      have : X * (3 * Q * (6 * (R : ℝ) ^ 4 * x)) = (X * (R : ℝ) ^ 4) * (18 * Q * x) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hXR (by positivity)
    have h3 : 2 * (Ccu * α * L4 / R) = L4 * (2 * Ccu * α / R) := by ring
    nlinarith
  -- conclusion
  set E : ℝ := ∫ U, F.Upsilon m hm U ∂(F.law m hm) with hE
  set EN : ℝ := ∫ U, (plaqCount (τ / 2) U : ℝ) ∂(F.law m hm) with hEN
  set lowErr : ℝ := L4 * (Real.exp (-Q) + 18 * Q * x + 2 * Ccu * α / R) with hlowErr
  have hlowE : -lowErr ≤ E := by
    refine le_trans ?_ hlow
    have : X * (Real.exp (-Q) + 3 * Q * (6 * (R : ℝ) ^ 4 * x)) + 2 * (Ccu * α * L4 / R) ≤ lowErr := by
      simpa only [hlowErr] using hlow2
    linarith
  have habs : |E| ≤ Cp * α ^ 2 * (6 * L4 * y) + lowErr := by
    have hl0 : 0 ≤ Cp * α ^ 2 * (6 * L4 * y) := by positivity
    have hlow0 : 0 ≤ lowErr := by simp only [hlowErr]; positivity
    rw [abs_le]
    constructor <;> linarith
  have : α ^ 2 * EN ≤ α ^ 2 * (6 * L4 * y) := mul_le_mul_of_nonneg_left hN (by positivity)
  have hfin : |E| + α ^ 2 * EN ≤ L4 * (6 * (Cp + 1) * α ^ 2 * y + Real.exp (-Q) + 18 * Q * x + 2 * Ccu * α / R) := by
    simp only [hlowErr] at habs
    nlinarith
  exact hfin

end Flow

end YMFlow.M1.Mean
