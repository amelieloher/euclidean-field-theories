module

public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.OneStep
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc20
import YMFlow.Lib.Poly.Poly01

/-!
# Backstep, helper: positive semidefinite covariances (copied in part from Interpolation, Covariance)

By 4.9(vi) (with `K̃_m` in the class by 6.1) `M^Λ` is positive definite, so `Γ^Λ = (M^Λ)⁻¹`
extended by zero is positive semidefinite, and so is `covMatT Γ^Λ = Γ^Λ ⊗ 1`.
-/

@[expose] public section

noncomputable section

open YMFlow
open scoped Matrix

namespace YMFlow.M1.Backstep

variable {N : ℕ} {ε : ℝ}

/-! ## The covariance `Γ` of `ℤ⁴` (copied from Covariance) -/

theorem sum_ite_mul' {l : ℕ} {S : Finset (Link ℤ)} {g : Fin l → Link ℤ} {c : Fin l → ℝ}
    (hg : ∀ i, g i ∈ S) (W : Link ℤ → ℝ) :
    ∑ x ∈ S, (∑ i, if g i = x then c i else 0) * W x = ∑ i, c i * W (g i) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul, Finset.sum_ite_eq, hg i]

/-- `Γ` is positive semidefinite on every finite family of links (from the Legendre identity). -/
theorem gammaZ_psd {p : BlockParams} {K : Kern} (hV : Fluctuation.Variational p K) {l : ℕ}
    (g : Fin l → Link ℤ) (c : Fin l → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * K.gamma p (g i) (g j) := by
  classical
  set B : Link ℤ →₀ ℝ := ∑ i, c i • Finsupp.single (g i) 1 with hB
  set S : Finset (Link ℤ) := Finset.univ.image g with hS
  have hBx : ∀ x, B x = ∑ i, if g i = x then c i else 0 := by
    intro x
    simp only [hB, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g i = x <;> simp [h]
  have hg : ∀ i, g i ∈ S := fun i => Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hsupp : B.support ⊆ S := by
    intro x hx
    by_contra hxS
    apply (Finsupp.mem_support_iff.1 hx)
    rw [hBx]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : g i ≠ x := fun h => hxS (h ▸ hg i)
    simp [this]
  have h1 : (K.gamma p).pair B B = ∑ i, ∑ j, c i * c j * K.gamma p (g i) (g j) := by
    rw [Kern.pair_eq_quad, Lib.Misc.quad_eq_sum_superset _ B S hsupp]
    have step1 : ∀ x, ∑ y ∈ S, B x * K.gamma p x y * B y =
        B x * ∑ y ∈ S, K.gamma p x y * B y := fun x => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun x _ => step1 x]
    have step2 : ∀ i, ∑ y ∈ S, K.gamma p (g i) y * B y =
        ∑ j, c j * K.gamma p (g i) (g j) := by
      intro i
      have := sum_ite_mul' (S := S) (c := c) hg (fun y => K.gamma p (g i) y)
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hBx y, mul_comm]
    calc ∑ x ∈ S, B x * ∑ y ∈ S, K.gamma p x y * B y
        = ∑ x ∈ S, (∑ i, if g i = x then c i else 0) * ∑ y ∈ S, K.gamma p x y * B y :=
          Finset.sum_congr rfl fun x _ => by rw [← hBx x]
      _ = ∑ i, c i * ∑ y ∈ S, K.gamma p (g i) y * B y :=
          sum_ite_mul' hg (fun x => ∑ y ∈ S, K.gamma p x y * B y)
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [step2 i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := hV.2.2.1 B (Lib.Poly.memℓ2_finsupp B)
  have h3 := Lib.Misc.gammaSup_nonneg p K B
  rw [← h1, ← h2]
  exact h3

/-- The covariance matrix of the coordinates of the Gaussian field with covariance `Γ(e,e')δ_{ab}` at
every family of links is positive semidefinite. -/
theorem covMatGen_scalarCov_psd {p : BlockParams} {K : Kern} (hV : Fluctuation.Variational p K)
    {l : ℕ} (es : Fin l → Link ℤ) : (covMatGen (N := N) (scalarCov (K.gamma p)) es).PosSemidef := by
  classical
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext fun q q' => ?_
    simp only [covMatGen, scalarCov, star_trivial]
    by_cases h : q'.2 = q.2
    · rw [if_pos h, if_pos h.symm, Lib.Misc.gamma_symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  · have hrow : ∀ q : Fin l × LieIdx N,
        (covMatGen (N := N) (scalarCov (K.gamma p)) es *ᵥ x) q =
          ∑ j, K.gamma p (es q.1) (es j) * x (j, q.2) := by
      intro q
      simp only [Matrix.mulVec, dotProduct, covMatGen, scalarCov, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single q.2]
      · simp
      · intro a' _ h; simp [Ne.symm h]
      · simp
    have key : star x ⬝ᵥ (covMatGen (N := N) (scalarCov (K.gamma p)) es *ᵥ x) =
        ∑ a : LieIdx N, ∑ i, ∑ j, x (i, a) * x (j, a) * K.gamma p (es i) (es j) := by
      simp only [dotProduct, hrow, star_trivial, Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [key]
    exact Finset.sum_nonneg fun a _ => gammaZ_psd hV es (fun i => x (i, a))

/-- Restricting a covariance to the coordinates of a set `H` of links keeps it positive semidefinite. -/
theorem covMatGen_restrict_psd (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) (H : Link ℤ → Prop)
    [DecidablePred H] {l : ℕ} (es : Fin l → Link ℤ) (hΓ : (covMatGen Γ es).PosSemidef) :
    (covMatGen (fun q q' => if H q.1 ∧ H q'.1 then Γ q q' else 0) es).PosSemidef := by
  classical
  let D : Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ :=
    Matrix.diagonal fun q => if H (es q.1) then 1 else 0
  have h := hΓ.mul_mul_conjTranspose_same D
  have hD : D.conjTranspose = D := by
    simp [D]
  rw [hD] at h
  convert h using 1
  ext q q'
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, covMatGen]
  by_cases h1 : H (es q.1) <;> by_cases h2 : H (es q'.1) <;> simp [h1, h2]

end YMFlow.M1.Backstep
