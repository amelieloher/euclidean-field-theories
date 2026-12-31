module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Products in the mean recursion

Cauchy–Schwarz bounds the two small factors in the mean errors of
paper lines 3980 and 3986. Deterministic entry majorants can be composed
before summing rows and columns for Schur's test.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem metric_holder_221 : ENNReal.HolderTriple 2 2 1 :=
  ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)

/-- A bounded multiplier preserves the absolute first moment of two
square-integrable factors, with its pointwise bound as prefactor. -/
public theorem metric_mean_product {f g B : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hBm : AEStronglyMeasurable B μ)
    (hB : ∀ᵐ ω ∂μ, |B ω| ≤ K) :
    Integrable (fun ω => B ω * f ω * g ω) μ ∧
      (∫ ω, |B ω * f ω * g ω| ∂μ) ≤ K * (lpNorm f 2 μ * lpNorm g 2 μ) := by
  let := metric_holder_221
  have hfg : MemLp (f * g) 1 μ := hf.mul hg
  have hnorm : eLpNorm (f * g) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ :=
    eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hfin := ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin hnorm
  simp only [ENNReal.toReal_mul, toReal_eLpNorm, lpNorm_one_eq_integral_norm
    hfg.aestronglyMeasurable, Pi.mul_apply, Real.norm_eq_abs] at hreal
  have hmajor : ∀ᵐ ω ∂μ, |B ω * f ω * g ω| ≤ K * |f ω * g ω| := by
    filter_upwards [hB] with ω hω
    simp only [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hω (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hi : Integrable (fun ω => K * |f ω * g ω|) μ :=
    (memLp_one_iff_integrable.mp hfg).abs.const_mul _
  have hI : Integrable (fun ω => B ω * f ω * g ω) μ :=
    hi.mono' ((hBm.mul hf.aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using hmajor)
  refine ⟨hI, (integral_mono_ae hI.abs hi hmajor).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hreal hK

/-- Summing absolute moment bounds over the intermediate sites gives
both integrability of the matrix product and the entry majorant. -/
public theorem metric_mean_matrix_product {X Y Z : Type*} [Fintype Y]
    (A : Ω → Matrix X Y ℝ) (B : Ω → Matrix Y Z ℝ)
    (P : Matrix X Y ℝ) (Q : Matrix Y Z ℝ)
    (h : ∀ x u z, Integrable (fun ω => A ω x u * B ω u z) μ ∧
      (∫ ω, |A ω x u * B ω u z| ∂μ) ≤ P x u * Q u z) (x : X) (z : Z) :
    Integrable (fun ω => (A ω * B ω) x z) μ ∧
      |∫ ω, (A ω * B ω) x z ∂μ| ≤ (P * Q) x z := by
  simp only [Matrix.mul_apply]
  have hi (u : Y) := (h x u z).1
  refine ⟨integrable_finsetSum _ (fun u _ => hi u), ?_⟩
  rw [integral_finsetSum _ (fun u _ => hi u)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  exact abs_integral_le_integral_abs.trans (h x u z).2

/-- The version with three factors covers all four products of paper line
3978, with the bounded multiplier in any of the three positions. -/
public theorem metric_mean_matrix_sandwich {X Y Z W : Type*} [Fintype Y] [Fintype Z]
    (A : Ω → Matrix X Y ℝ) (B : Ω → Matrix Y Z ℝ) (C : Ω → Matrix Z W ℝ)
    (P : Matrix X Y ℝ) (Q : Matrix Y Z ℝ) (R : Matrix Z W ℝ)
    (h : ∀ x u v y, Integrable (fun ω => A ω x u * B ω u v * C ω v y) μ ∧
      (∫ ω, |A ω x u * B ω u v * C ω v y| ∂μ) ≤ P x u * Q u v * R v y)
    (x : X) (y : W) :
    Integrable (fun ω => (A ω * B ω * C ω) x y) μ ∧
      |∫ ω, (A ω * B ω * C ω) x y ∂μ| ≤ (P * Q * R) x y := by
  simp only [Matrix.mul_apply, sum_mul]
  have hi (u : Y) (v : Z) := (h x u v y).1
  have hj (v : Z) := integrable_finsetSum univ (fun u _ => hi u v)
  refine ⟨integrable_finsetSum _ (fun v _ => hj v), ?_⟩
  rw [integral_finsetSum _ (fun v _ => hj v)]
  simp_rw [integral_finsetSum _ (fun u _ => hi u _)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  exact abs_integral_le_integral_abs.trans (h x u v y).2

/-- The four terms at paper line 3978 can be estimated with only joint
second moments. Combining its last two terms retains the pointwise
bound on the unexpanded link in the rightmost position. -/
public theorem metric_mean_remainder {X Y : Type*} [Fintype X]
    (J : Matrix X Y ℝ) (Qbar : Matrix X X ℝ) (E : Ω → Matrix X Y ℝ)
    (Q₀ : Ω → Matrix X X ℝ)
    (P T : Matrix X Y ℝ) (U V : Matrix X X ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hT : ∀ x y, 0 ≤ T x y)
    (hU : ∀ x z, 0 ≤ U x z) (hV : ∀ x z, 0 ≤ V x z)
    (hJ : ∀ x y, |J x y| ≤ P x y)
    (hL : ∀ x y, ∀ᵐ ω ∂μ, |J x y + E ω x y| ≤ P x y)
    (hQbar : ∀ x z, |Qbar x z| ≤ U x z)
    (hE : ∀ x y, MemLp (fun ω => E ω x y) 2 μ ∧ lpNorm (fun ω => E ω x y) 2 μ ≤ T x y)
    (hQ : ∀ x z, MemLp (fun ω => Q₀ ω x z) 2 μ ∧ lpNorm (fun ω => Q₀ ω x z) 2 μ ≤ V x z)
    (y z : Y) :
    let F := fun ω => ((E ω)ᵀ * Qbar * E ω + Jᵀ * Q₀ ω * E ω +
      (E ω)ᵀ * Q₀ ω * (J + E ω)) y z
    Integrable F μ ∧ |∫ ω, F ω ∂μ| ≤ (Tᵀ * U * T + Pᵀ * V * T + Tᵀ * V * P) y z := by
  have h₁ := metric_mean_matrix_sandwich (fun ω => (E ω)ᵀ) (fun _ => Qbar) E
    Tᵀ U T (fun y x u z => by
      simp only [Matrix.transpose_apply]
      have h := metric_mean_product (hU x u) (hE x y).1 (hE u z).1
        aestronglyMeasurable_const (ae_of_all μ fun _ => hQbar x u)
      have he (ω : Ω) : E ω x y * Qbar x u * E ω u z =
          Qbar x u * E ω x y * E ω u z := by rw [mul_comm (E ω x y) (Qbar x u)]
      simp_rw [he]
      refine ⟨h.1, h.2.trans ?_⟩
      calc
        _ ≤ U x u * (T x y * T u z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hE x y).2 (hE u z).2 lpNorm_nonneg (hT x y))
            (hU x u)
        _ = _ := by ring) y z
  have h₂ := metric_mean_matrix_sandwich (fun _ => Jᵀ) Q₀ E
    Pᵀ V T (fun y x u z => by
      simp only [Matrix.transpose_apply]
      have h := metric_mean_product (hP x y) (hQ x u).1 (hE u z).1
        aestronglyMeasurable_const (ae_of_all μ fun _ => hJ x y)
      refine ⟨h.1, h.2.trans ?_⟩
      calc
        _ ≤ P x y * (V x u * T u z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hQ x u).2 (hE u z).2 lpNorm_nonneg (hV x u))
            (hP x y)
        _ = _ := by ring) y z
  have h₃ := metric_mean_matrix_sandwich (fun ω => (E ω)ᵀ) Q₀ (fun ω => J + E ω)
    Tᵀ V P (fun y x u z => by
      simp only [Matrix.transpose_apply, Matrix.add_apply]
      have hm : AEStronglyMeasurable (fun ω => J u z + E ω u z) μ :=
        aestronglyMeasurable_const.add (hE u z).1.aestronglyMeasurable
      have h := metric_mean_product (hP u z) (hE x y).1 (hQ x u).1 hm (hL u z)
      have he (ω : Ω) : E ω x y * Q₀ ω x u * (J u z + E ω u z) =
          (J u z + E ω u z) * E ω x y * Q₀ ω x u := by ring
      simp_rw [he]
      refine ⟨h.1, h.2.trans ?_⟩
      calc
        _ ≤ P u z * (T x y * V x u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hE x y).2 (hQ x u).2 lpNorm_nonneg (hT x y))
            (hP u z)
        _ = _ := by ring) y z
  simp only [Matrix.add_apply]
  refine ⟨(h₁.1.add h₂.1).add h₃.1, ?_⟩
  have hi := integral_add (h₁.1.add h₂.1) h₃.1
  simp only [Pi.add_apply] at hi
  rw [hi]
  rw [integral_add h₁.1 h₂.1]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₁.2 h₂.2)) h₃.2)

private theorem metric_nonneg_mul_row {X Y Z : Type*} [Fintype Y] [Fintype Z]
    {A : Matrix X Y ℝ} {B : Matrix Y Z ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ x y, 0 ≤ A x y) (ha : ∀ x, ∑ y, A x y ≤ a)
    (hB : ∀ y, ∑ z, B y z ≤ b) (x : X) :
    ∑ z, (A * B) x z ≤ a * b := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hB y) (hA x y)).trans
    (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (ha x) hb)

/-- Schur's test for the expectation of the combined remainder. Each
majorant is supplied with a common bound for its rows and columns. -/
public theorem metric_mean_remainder_form (hSchur : SchurTest.Stmt)
    {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix Y Y ℝ) (P T : Matrix X Y ℝ) (U V : Matrix X X ℝ)
    {p t u v : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hP : ∀ x y, 0 ≤ P x y) (hT : ∀ x y, 0 ≤ T x y)
    (hU : ∀ x z, 0 ≤ U x z) (hV : ∀ x z, 0 ≤ V x z)
    (hp₁ : ∀ x, ∑ y, P x y ≤ p) (hp₂ : ∀ y, ∑ x, P x y ≤ p)
    (ht₁ : ∀ x, ∑ y, T x y ≤ t) (ht₂ : ∀ y, ∑ x, T x y ≤ t)
    (hu₁ : ∀ x, ∑ z, U x z ≤ u) (hu₂ : ∀ z, ∑ x, U x z ≤ u)
    (hv₁ : ∀ x, ∑ z, V x z ≤ v) (hv₂ : ∀ z, ∑ x, V x z ≤ v)
    (hM : ∀ y z, |M y z| ≤ (Tᵀ * U * T + Pᵀ * V * T + Tᵀ * V * P) y z)
    (f g : Y → ℝ) :
    |f ⬝ᵥ (M *ᵥ g)| ≤ (t ^ 2 * u + 2 * p * v * t) *
      Real.sqrt (∑ y, f y ^ 2) * Real.sqrt (∑ y, g y ^ 2) := by
  let L := t ^ 2 * u + 2 * p * v * t
  let D := Tᵀ * U * T + Pᵀ * V * T + Tᵀ * V * P
  have hn : 0 ≤ L := by dsimp [L]; positivity
  have hrow {A C : Matrix X Y ℝ} {B : Matrix X X ℝ} {a b c : ℝ}
      (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x z, 0 ≤ B x z)
      (ha : ∀ y, ∑ x, A x y ≤ a) (hB' : ∀ x, ∑ z, B x z ≤ b)
      (hC : ∀ x, ∑ y, C x y ≤ c) (y : Y) :
      ∑ z, (Aᵀ * B * C) y z ≤ a * b * c := by
    refine metric_nonneg_mul_row hc (fun i j => ?_)
      (metric_nonneg_mul_row hb (fun i j => hA j i) ha hB') hC y
    exact sum_nonneg fun k _ => mul_nonneg (hA k i) (hB k j)
  have hrows (y : Y) : ∑ z, D y z ≤ L := by
    have h₁ := hrow hu ht hT hU ht₂ hu₁ ht₁ y
    have h₂ := hrow hv ht hP hV hp₂ hv₁ ht₁ y
    have h₃ := hrow hv hp hT hV ht₂ hv₁ hp₁ y
    simp only [D, Matrix.add_apply, sum_add_distrib, L]
    nlinarith only [h₁, h₂, h₃]
  have hcols (y : Y) : ∑ z, D z y ≤ L := by
    have h₁ := hrow (B := Uᵀ) hu ht hT (fun i j => hU j i) ht₂ hu₂ ht₁ y
    have h₂ := hrow (B := Vᵀ) hv hp hT (fun i j => hV j i) ht₂ hv₂ hp₁ y
    have h₃ := hrow (B := Vᵀ) hv ht hP (fun i j => hV j i) hp₂ hv₂ ht₁ y
    change ∑ z, Dᵀ y z ≤ L
    simp only [D, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, Matrix.add_apply, sum_add_distrib, L] at h₁ h₂ h₃ ⊢
    nlinarith only [h₁, h₂, h₃]
  have hh := hSchur Y Y M 1 1 L L (fun _ => by simp) (fun _ => by simp)
    (fun y => by simpa only [Pi.one_apply, mul_one] using
      (sum_le_sum fun z _ => hM y z).trans (hrows y))
    (fun y => by simpa only [Pi.one_apply, mul_one] using
      (sum_le_sum fun z _ => hM z y).trans (hcols y)) f g
  simpa only [Real.sqrt_mul_self hn] using hh

end Phi44.Proofs
