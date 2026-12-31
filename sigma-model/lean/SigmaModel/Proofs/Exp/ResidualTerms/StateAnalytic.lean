module

public import SigmaModel.Proofs.Exp.ResidualTerms.Column
public import SigmaModel.Proofs.Exp.ResidualTerms.ResidualSeriesBudget

/-!
# Analytic residual budget at a restricted block set (L1604–L1628)

Separate the ordinary chord matrix from its inverse correction. The ordinary
insertions have a geometric budget and every differentiated difference carries
an inverse residual at an insertion or an endpoint.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Filter
open scoped Topology Matrix

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E]

/-- Entrywise multiplication by a factor depending on the output parameters. -/
def entryFactor (A : Finset I → Matrix J J ℝ) (g : J → J → E → ℝ) :
    E → Finset I → Matrix J J ℝ :=
  fun v R i j => A R i j * g i j v

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E] in
private theorem entryFactor_sub (A B : Finset I → Matrix J J ℝ) (g : J → J → E → ℝ) :
    entryFactor (fun R => A R - B R) g =
      fun v R => entryFactor A g v R - entryFactor B g v R := by
  funext v R
  ext i j
  simp [entryFactor, sub_mul]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E] in
private theorem entryFactor_transpose (A : Finset I → Matrix J J ℝ) (g : J → J → E → ℝ) :
    (fun v R => (entryFactor A g v R)ᵀ) =
      entryFactor (fun R => (A R)ᵀ) (fun i j => g j i) := rfl

omit [DecidableEq J] [FiniteDimensional ℝ E] [HasContDiffBump E] in
theorem entryFactor_rows {q B D : ℝ} {r : ℕ} {z : E}
    {A : Finset I → Matrix J J ℝ} (hq : 1 ≤ q) (hA : RowBound q A B)
    (g : J → J → E → ℝ) (hg : ∀ i j, ContDiffAt ℝ r (g i j) z)
    (hgb : ∀ i j, Bg.jetNorm r (g i j) z ≤ D) :
    JetRowBound q r z (entryFactor A g) (B * D) :=
  (hA.toJet r z).entry_mul hq g hg hgb

/-- The three residual contractions, before the strength and dimensional prefactors. -/
theorem residual_contraction_budgets (q e B d a : ℝ) (r : ℕ) (z : E)
    (hq : 1 ≤ q) (he : 0 < e) (he' : e < 1) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (A C U : Finset I → Matrix J J ℝ)
    (hA : RowBound q A B) (hA' : RowBound q (fun R => (A R)ᵀ) B)
    (hC : RowBound q C B) (hU : RowBound q U e) (hU' : RowBound q (fun R => (U R)ᵀ) e)
    (hunit : ∀ R, IsUnit (1 + U R))
    (chord angle direct : J → J → E → ℝ)
    (hc : ∀ i j, ContDiffAt ℝ r (chord i j) z)
    (hcb : ∀ i j, Bg.jetNorm r (chord i j) z ≤ 16)
    (hx : ∀ i j, ContDiffAt ℝ r (angle i j) z)
    (hxb : ∀ i j, Bg.jetNorm r (angle i j) z ≤ d)
    (hy : ∀ i j, ContDiffAt ℝ r (direct i j) z)
    (hyb : ∀ i j, Bg.jetNorm r (direct i j) z ≤ d)
    (hN : JetRowBound q r z (entryFactor A chord) a)
    (hres : e * B / (1 - e) ≤ B)
    (hsmall : B * (a + 16 * (e * B / (1 - e))) ≤ 1 / 8) :
    let ε := e * B / (1 - e)
    let H := fun R => (1 + U R)⁻¹ * A R
    let F := fun v R => -(C R * entryFactor H chord v R)
    let G := fun v R => -(C R * entryFactor A chord v R)
    let D := entryFactor H angle
    let D' := entryFactor A angle
    (JetRowBound q r z
      (fun v R i j => ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * ((k : ℝ) + 1)) *
        (((-F v R) ^ (k + 1)) - ((-G v R) ^ (k + 1))) i j)
      (8 * (B * (ε * 16))) ∧
      ∀ᶠ v in 𝓝 z, ∀ R i j, Summable fun k : ℕ =>
        (-1 : ℝ) ^ k / (2 * ((k : ℝ) + 1)) *
          (((-F v R) ^ (k + 1)) - ((-G v R) ^ (k + 1))) i j) ∧
    JetRowBound q r z (entryFactor (fun R => H R - A R) direct) (ε * d) ∧
    (JetRowBound q r z
      (fun v R i j => ∑' k : ℕ, (D v R * F v R ^ k * C R * (D v R)ᵀ -
        D' v R * G v R ^ k * C R * (D' v R)ᵀ) i j)
      (2 * (4 * (ε * d) * (2 * (2 * B * d)) ^ 2 +
        8 * (B * (ε * 16)) * (2 * (2 * B * d)) ^ 3)) ∧
      ∀ᶠ v in 𝓝 z, ∀ R i j, Summable fun k : ℕ =>
        (D v R * F v R ^ k * C R * (D v R)ᵀ -
          D' v R * G v R ^ k * C R * (D' v R)ᵀ) i j) := by
  intro ε H F G D D'
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hH : RowBound q (fun R => H R - A R) ε :=
    RowBound.inverse_sub hq he.le he' hU hA hunit
  have hH' : RowBound q (fun R => (H R - A R)ᵀ) ε :=
    RowBound.inverse_sub_transpose hq he.le he' hU' hA' hunit
  have hHfull : RowBound q H (2 * B) := by
    have h := hH.add (zero_le_one.trans hq) hA
    have heq : (fun R => H R - A R + A R) = H := by funext R; abel
    rw [heq] at h
    exact h.mono (by change ε ≤ B at hres; linarith)
  have hHfull' : RowBound q (fun R => (H R)ᵀ) (2 * B) := by
    have h := hH'.add (zero_le_one.trans hq) hA'
    have heq : (fun R => (H R - A R)ᵀ + (A R)ᵀ) = (fun R => (H R)ᵀ) := by
      funext R
      rw [Matrix.transpose_sub, sub_add_cancel]
    rw [heq] at h
    exact h.mono (by change ε ≤ B at hres; linarith)
  have hNr := entryFactor_rows hq hH chord hc hcb (r := r) (z := z)
  rw [entryFactor_sub] at hNr
  have hNfull : JetRowBound q r z (entryFactor H chord) (a + ε * 16) := by
    have h := hN.add (zero_le_one.trans hq) hNr
    have heq : (fun v R => entryFactor A chord v R +
        (entryFactor H chord v R - entryFactor A chord v R)) = entryFactor H chord := by
      funext v R; abel
    rw [heq] at h
    simpa only [add_comm] using h
  have hCj := hC.toJet r z
  have hFg : JetRowBound q r z F (1 / 8) := by
    refine ((hCj.mul hq hNfull).neg hq).mono ?_
    dsimp [ε] at *
    simpa only [mul_comm (16 : ℝ)] using hsmall
  have hGg : JetRowBound q r z G (1 / 8) := by
    refine ((hCj.mul hq hN).neg hq).mono ?_
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity :
      0 ≤ 16 * ε)) (by linarith)).trans hsmall
  have hdiff : JetRowBound q r z (fun v R => F v R - G v R) (B * (ε * 16)) := by
    have h := (hCj.mul hq hNr).neg hq
    have heq : (fun v R => -(C R * (entryFactor H chord v R - entryFactor A chord v R))) =
        fun v R => F v R - G v R := by
      funext v R
      dsimp [F, G]
      rw [mul_sub, neg_sub]
      abel
    rw [← heq]
    exact h
  refine ⟨trace_residual_rows hq (by positivity) (hFg.neg hq) (hGg.neg hq) ?_,
    entryFactor_rows hq hH direct hy hyb, ?_⟩
  · have heq : (fun v R => -(F v R - G v R)) = (fun v R => -F v R - -G v R) := by
      funext v R; abel
    rw [← heq]
    exact hdiff.neg hq
  · have hD' := entryFactor_rows hq hA angle hx hxb (r := r) (z := z)
    have hE := entryFactor_rows hq hHfull' (fun i j => angle j i) (fun i j => hx j i)
      (fun i j => hxb j i) (r := r) (z := z)
    rw [← entryFactor_transpose] at hE
    have hDD := entryFactor_rows hq hH angle hx hxb (r := r) (z := z)
    rw [entryFactor_sub] at hDD
    have hEE := entryFactor_rows hq hH' (fun i j => angle j i) (fun i j => hx j i)
      (fun i j => hxb j i) (r := r) (z := z)
    rw [← entryFactor_transpose, entryFactor_sub] at hEE
    simp only [Matrix.transpose_sub] at hEE
    refine tangent_residual_rows hq (by positivity : 0 < 2 * B * d)
      (by positivity : 0 < B * (ε * 16)) (by positivity : 0 < ε * d)
      hFg hGg hdiff (hCj.mono ?_) (hD'.mono ?_) hE hDD hEE
    · nlinarith
    · nlinarith

end SigmaModel.ResidualWalks

