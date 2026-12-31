module

public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Defs.S1011.Domains
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp

/-!
# Passing reflection inequalities to the critical two-point function

Products of finitely many spin coordinates are among the local-moment tests.
For the bond reflection, the image of any fixed positive-half test eventually
lies in the positive half of the tuned torus (paper, line 3153).
-/

open Filter MeasureTheory Finset
open scoped Topology

namespace Phi44.Proofs.Poisson

public theorem pair_limit {μs : ℕ → Measure Field} {μ : Measure Field}
    (h : ConvergesLocallyWithMoments μs μ) (x y : Site) :
    Integrable (fun φ => φ x * φ y) μ ∧
      (∀ᶠ n in atTop, Integrable (fun φ => φ x * φ y) (μs n)) ∧
      Tendsto (fun n => ∫ φ, φ x * φ y ∂μs n) atTop (𝓝 (∫ φ, φ x * φ y ∂μ)) := by
  classical
  let s : Finset Site := {x, y}
  let i : s := ⟨x, by simp [s]⟩
  let j : s := ⟨y, by simp [s]⟩
  let F (z : s → ℝ) := z i * z j
  have hF : Continuous F := by unfold F; fun_prop
  have hP : PolyBounded F := by
    refine ⟨1, 2, fun z => ?_⟩
    have hbound (k : s) : |z k| ≤ 1 + ∑ l, |z l| :=
      (single_le_sum (fun l _ => abs_nonneg (z l)) (mem_univ k)).trans (by linarith)
    simp only [F, abs_mul, one_mul, pow_two]
    exact mul_le_mul (hbound i) (hbound j) (abs_nonneg _) (by positivity)
  exact h s F hF hP

public theorem spin_product_eq_twoPoint {g : ℝ} (h : IsTranslationInvariant (criticalLaw g))
    (x y : Site) : (∫ φ, φ x * φ y ∂criticalLaw g) = twoPoint g (y - x) := by
  have hm : Measurable (shiftField x) :=
    Measurable.of_eval fun z => measurable_pi_apply (z + x)
  have hobs : AEStronglyMeasurable (fun φ : Field => φ 0 * φ (y - x))
      ((criticalLaw g).map (shiftField x)) := by fun_prop
  calc
    (∫ φ, φ x * φ y ∂criticalLaw g) =
        ∫ φ, (shiftField x φ) 0 * (shiftField x φ) (y - x) ∂criticalLaw g := by
      simp [shiftField]
    _ = ∫ φ, φ 0 * φ (y - x) ∂(criticalLaw g).map (shiftField x) :=
      (integral_map hm.aemeasurable hobs).symm
    _ = twoPoint g (y - x) := by rw [h x, twoPoint]

/-- Reflection inequality for a local-moment limit, in the two-point coordinates
used in the Fourier identity. -/
public theorem reflection_limit {ι : Type*} [Fintype ι] {g : ℝ}
    {μ : ℕ → Measure Field}
    (hm : ConvergesLocallyWithMoments μ (criticalLaw g))
    (ht : IsTranslationInvariant (criticalLaw g))
    (x y : ι → Site) (v : ι → ℝ)
    (hp : ∀ᶠ n in atTop, 0 ≤ ∫ φ, (∑ i, v i * φ (x i)) * (∑ j, v j * φ (y j)) ∂μ n) :
    0 ≤ ∑ i, ∑ j, (v i * v j) * twoPoint g (y j - x i) := by
  classical
  have hevent : ∀ᶠ n in atTop, ∀ i j, Integrable (fun φ => φ (x i) * φ (y j)) (μ n) :=
    eventually_all.2 fun i => eventually_all.2 fun j => (pair_limit hm _ _).2.1
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ ∑ i, ∑ j, (v i * v j) * ∫ φ, φ (x i) * φ (y j) ∂μ n := by
    filter_upwards [hp, hevent] with n hn hi
    have hprod (φ : Field) :
        (∑ i, v i * φ (x i)) * (∑ j, v j * φ (y j)) =
          ∑ i, ∑ j, (v i * v j) * (φ (x i) * φ (y j)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp_rw [hprod] at hn
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ => (hi i j).const_mul _)] at hn
    simp_rw [integral_finsetSum _ (fun j _ => (hi _ j).const_mul _), integral_const_mul] at hn
    exact hn
  have hlim : Tendsto (fun n => ∑ i, ∑ j, (v i * v j) * ∫ φ, φ (x i) * φ (y j) ∂μ n)
      atTop (𝓝 (∑ i, ∑ j, (v i * v j) * twoPoint g (y j - x i))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    rw [← spin_product_eq_twoPoint ht]
    exact ((pair_limit hm _ _).2.2).const_mul _
  exact ge_of_tendsto hlim hnonneg

/-- Reflection in `x₁ = 1/2` (paper line 3153). -/
@[expose] public def axisBond (x : Site) : Site := fun k => if k = 0 then 1 - x k else x k

private def project (N : ℕ) (x : Site) : TorusSite N := fun k => (x k : ZMod N)

private theorem torus_bond_integral {g : ℝ} (hg : 0 < g) (hrp : TorusBondReflectionPositive.Stmt)
    {N : ℕ} [NeZero N] (he : Even N) (mass : ℝ)
    {ι : Type*} [Fintype ι] (x : ι → Site) (v : ι → ℝ)
    (hx : ∀ i, 1 ≤ x i 0 ∧ x i 0 ≤ (N / 2 : ℕ)) :
    0 ≤ ∫ φ, (∑ i, v i * φ (axisBond (x i))) * (∑ i, v i * φ (x i))
      ∂torusLaw N (torusGibbs N mass g) := by
  classical
  let V : TorusField N := fun z => ∑ i, if project N (x i) = z then v i else 0
  have hV (z : TorusSite N) (hz : V z ≠ 0) : 1 ≤ (z 0).val ∧ (z 0).val ≤ N / 2 := by
    have hi : ∃ i, project N (x i) = z := by
      by_contra! h
      exact hz (by simp [V, h])
    obtain ⟨i, rfl⟩ := hi
    have hN := NeZero.pos N
    have hxi := hx i
    have hlt : (x i 0).toNat < N := by omega
    have heq : project N (x i) 0 = ((x i 0).toNat : ZMod N) := by
      change (x i 0 : ZMod N) = _
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [heq, ZMod.val_natCast_of_lt hlt]
    omega
  have hsum (A : TorusSite N → ℝ) :
      ∑ z, V z * A z = ∑ i, v i * A (project N (x i)) := by
    simp only [V, sum_mul]
    rw [sum_comm]
    simp
  have heq (i : ι) : project N (axisBond (x i)) =
      fun k => if k = 0 then 1 - project N (x i) k else project N (x i) k := by
    funext k
    by_cases hk : k = 0 <;> simp [axisBond, project, hk]
  have hper : Measurable (periodize N) := Measurable.of_eval fun y => measurable_pi_apply (project N y)
  rw [torusLaw, integral_map hper.aemeasurable (by fun_prop)]
  have h := (hrp g hg N he mass 0 V hV).2.2
  simp_rw [hsum] at h
  simp_rw [← heq] at h
  change 0 ≤ ∫ φ, (∑ i, v i * φ (project N (axisBond (x i)))) *
    (∑ i, v i * φ (project N (x i))) ∂torusGibbs N mass g
  convert h using 1
  apply integral_congr_ae
  exact ae_of_all _ fun φ => mul_comm _ _

/-- The axial bond Hankel inequality for the critical covariance. -/
public theorem bond_covariance_nonneg {g : ℝ} (hg : 0 < g) (D : TunedSetup)
    (he : Even D.Q) (hb : 3 ≤ D.b) (mass : ℕ → ℝ)
    (hm : ConvergesLocallyWithMoments
      (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (mass M) g)) (criticalLaw g))
    (hrp : TorusBondReflectionPositive.Stmt) (ht : IsTranslationInvariant (criticalLaw g))
    {ι : Type*} [Fintype ι] (x : ι → Site) (v : ι → ℝ) (hx : ∀ i, 1 ≤ x i 0) :
    0 ≤ ∑ i, ∑ j, (v i * v j) * twoPoint g (x j - axisBond (x i)) := by
  apply reflection_limit hm ht (axisBond ∘ x) x v
  have hside (M : ℕ) : Even (D.side M) := by
    rw [TunedSetup.side, levelSide]
    exact he.mul_right _
  have hlarge (i : ι) : ∀ᶠ M : ℕ in atTop, x i 0 ≤ (D.side M / 2 : ℕ) := by
    filter_upwards [eventually_ge_atTop (2 * (x i 0).toNat)] with M hM
    have hpow : M ≤ D.b ^ M := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < D.b))
    have hpow' : D.b ^ M ≤ D.side M := by
      rw [TunedSetup.side, levelSide, Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ D.Q_pos
    omega
  filter_upwards [eventually_all.2 hlarge] with M hM
  exact torus_bond_integral hg hrp (hside M) (mass M) x v fun i => ⟨hx i, hM i⟩

end Phi44.Proofs.Poisson
