module

public import SigmaModel.Proofs.Spin.SameAncestor.JetSeries
public import SigmaModel.Proofs.Spin.SameAncestor.JointMoments
public import SigmaModel.Proofs.Spin.Contraction.FixedPoleTest
public import SigmaModel.Proofs.Spin.Linear.Selected
public import SigmaModel.Proofs.Spin.Source.LeadingPolynomials

/-! L3683–L3686 and L3727: bounds and identification of the signed
harmonic test in the free chart. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg SpinContraction SpinSource SpinLinearBounds SpinActionExpansion
open scoped RealInnerProductSpace

/-- On the small Gaussian supremum ball each site vector is in the
Taylor coefficient identification region. -/
theorem site_norm_small {X : Type} [Fintype X] {n : ℕ} {σ : ℝ} (hσ : 1 < σ)
    (hnσ : (n : ℝ) ≤ σ^2) (z : X × Fin n → ℝ) (hz : ‖z‖ ≤ σ^16) :
    (∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤ σ^18) ∧
    (∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ < σ^20) := by
  have h (x : X) : ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤
      (n : ℝ)*‖z‖ := by
    let E := EuclideanSpace.basisFun (Fin n) ℝ
    have he : (WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n) =
        ∑ j, z (x,j) • E j := (E.sum_repr _).symm
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, ‖z‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,E.orthonormal.norm_eq_one,mul_one]
        exact norm_le_pi_norm z (x,j)
      _ = _ := by simp
  have hb (x : X) := (h x).trans ((mul_le_mul hnσ hz (norm_nonneg _) (sq_nonneg σ)
    ).trans_eq (by rw [← pow_add]))
  refine ⟨hb,fun x => (hb x).trans_lt ?_⟩
  exact pow_lt_pow_right₀ hσ (by norm_num)

/-- Signed mass-one harmonic readouts have a uniform bound on all Gaussian
configurations, with no dependence on the number of starting rows. -/
theorem signed_readout_bound (n l : ℕ) (hn : 2 ≤ n) (hl : 1 ≤ l) (K : ℝ) (_hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U : Type} [Fintype X] (e : Sph n)
      (g σ : ℝ) (_hσ : 0 < σ) (_hg : |g| * (2*σ^20) ≤ 1/2)
      (s : Finset U) (u : U → ℝ) (p : U → X → ℝ),
      (∑ x ∈ s, |u x|) ≤ 1 → (∀ x ∈ s, (∑ y, |p x y|) ≤ K) →
      let f := fun z => ∑ x ∈ s, u x •
        (spinLinear l (p x) (ambientConfig (spinChartReadAmbient e g σ z)) -
          harmonic l (e : Amb n))
      Continuous f ∧ ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Amb n) K).exists_bound_of_continuousOn
    (selected_smooth (n := n) l hn).continuous.continuousOn
  let C := max 1 D + 1
  refine ⟨C,by dsimp [C]; linarith [le_max_left 1 D],?_⟩
  intro X U _ e g σ hσ hg s u p hu hp f
  have hc (x : U) := (chart_source_bounded e hσ hg (spinLinear l (p x))
    (spinLinear_smooth hn (p x))).1.continuous
  have hF (x : U) : Continuous (fun z => u x •
      (spinLinear l (p x) (ambientConfig (spinChartReadAmbient e g σ z)) -
        harmonic l (e : Amb n))) := by
    have h := hc x
    fun_prop
  refine ⟨continuous_finsetSum _ (fun x _ => hF x),?_⟩
  intro z
  have hb (x : U) (hx : x ∈ s) :
      ‖spinLinear l (p x) (ambientConfig (spinChartReadAmbient e g σ z))‖ ≤ max 1 D := by
    let a : Amb n := ∑ y, p x y • (spinChartReadAmbient e g σ z y : Amb n)
    have ha : a ∈ Metric.closedBall (0 : Amb n) K := by
      rw [Metric.mem_closedBall,dist_zero_right]
      refine (norm_sum_le _ _).trans ?_
      simpa [norm_smul,Real.norm_eq_abs] using hp x hx
    exact (hD a ha).trans (le_max_right _ _)
  have hH : ‖harmonic l (e : Amb n)‖ = 1 := (HarmonicNorm.proof n l hn hl e).2
  change ‖∑ x ∈ s, u x • _‖ ≤ C
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ s, |u x| * C := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
        rw [hH]
        exact add_le_add_left (hb x hx) 1))
        (abs_nonneg _)
    _ ≤ C := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by dsimp [C]; linarith [le_max_left 1 D]) hu

/-- The first signed polynomial is the first harmonic derivative applied
to the projected signed row, including when that row has zero mass. -/
theorem signed_first_polynomial {X U : Type} [Fintype X] {n l : ℕ}
    (hn : 2 ≤ n) (hl : 1 ≤ l) (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (s : Finset U) (u : U → ℝ) (p : U → X → ℝ)
    (hp : ∀ x ∈ s, ∑ y, p x y = 1)
    (A : (Fin l → Fin n) → (Fin 1 → X × Fin n) → ℝ)
    (hA : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ^20) →
      spinWickEval (A j) z = ∑ x ∈ s, u x * spinHarmonicJet e σ (p x) 1 z j)
    (z : X × Fin n → ℝ) :
    vectorWickEval A z = fderiv ℝ (harmonic l) (e : Amb n)
      (spinProj e (WithLp.toLp 2 (coordinateRow (fun y => ∑ x ∈ s, u x*p x y) z))) := by
  obtain ⟨t,ht,htz⟩ := site_scaling_small σ hσ z
  let R : X → ℝ := fun y => ∑ x ∈ s, u x*p x y
  let D := fderiv ℝ (harmonic l) (e : Amb n)
  have he : vectorWickEval A (t • z) =
      ∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) 1 (t • z) := by
    ext j
    simpa [vectorWickEval,PiLp.smul_apply] using hA j _ htz
  have hjet (x : U) (hx : x ∈ s) :
      spinHarmonicJet (l := l) e σ (p x) 1 (t • z) =
        D (spinProj e (WithLp.toLp 2 (coordinateRow (p x) (t • z)))) :=
    (harmonic_jet_first_two_uncut hn hl e σ hσ (p x) (hp x hx) _ htz).1
  rw [vectorWickEval_smul,pow_one] at he
  have hsum : (∑ x ∈ s, u x • spinHarmonicJet (l := l) e σ (p x) 1 (t • z)) =
      D (spinProj e (WithLp.toLp 2 (coordinateRow R (t • z)))) := by
    rw [coordinateRow_project,map_sum]
    simp only [R,Finset.sum_smul,map_sum,map_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hjet x hx,coordinateRow_project,map_sum,Finset.smul_sum]
    simp only [map_smul,mul_smul]
  rw [hsum] at he
  have hscale : (WithLp.toLp 2 (coordinateRow R (t • z)) : Amb n) =
      t • WithLp.toLp 2 (coordinateRow R z) := by
    ext j
    simp [coordinateRow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hscale,← chartTangentCLM_apply,map_smul,map_smul,chartTangentCLM_apply] at he
  exact smul_right_injective _ ht.ne' he

end SigmaModel.SpinSameAncestor
