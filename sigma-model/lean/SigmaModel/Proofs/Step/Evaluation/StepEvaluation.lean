module

public import SigmaModel.Proofs.Step.Evaluation.FiniteJets
public import SigmaModel.Proofs.Step.Evaluation.WickDegree
public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
StepEvaluation (L1943, L1962, L2036–L2060).
The formal expressions have bounded total letter degree. The literal evaluation legs
are zero outside finite site sets, including for the full coefficients. Thus only
finitely many monomials have nonzero tested jets.
-/

public section

namespace SigmaModel

namespace StepEvaluation

open Classical NormedSpace ObsJets

private theorem mean_bound {X X' : Type} {d : ℕ} (n : ℕ) (C : X → X → ℝ)
    {F : Gram X X'} (hF : LetterDegree d F) :
    LetterDegree (2 * d) (gramMean n C F) := by
  unfold gramMean
  apply LetterDegree.gramSum
  intro m
  by_cases hc : MvPowerSeries.coeff m F = 0
  · simp only [hc, zero_smul]
    exact LetterDegree.zero
  · have hm : m.sum (fun _ k => k) ≤ d := le_of_not_gt fun h => hc (hF m h)
    apply LetterDegree.smul
    apply LetterDegree.of_polynomial
    have h := polyMean_degree n C (MvPolynomial.monomial m 1)
    rw [MvPolynomial.totalDegree_monomial m one_ne_zero] at h
    omega

private theorem cov_bound {X X' : Type} (n : ℕ) (C : X → X → ℝ)
    {F H : Gram X X'} (hF : LetterDegree 3000 F) (hH : LetterDegree 3000 H) :
    LetterDegree 12000 (gramCov n C F H) := by
  exact (mean_bound n C (hF.mul hH)).sub ((mean_bound n C hF).mul (mean_bound n C hH))

section Formal

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')

private theorem term_bound (j : ℕ) (Y : X') : LetterDegree 3000 (I.term j Y) :=
  exponent_degree I Y (j + 2)

private theorem second_bound (Y : X') : LetterDegree 12000 (I.second Y) :=
  ((mean_bound I.n I.ops.cov (term_bound I 2 Y)).neg).mono (by decide)

private theorem fourth_bound (Y : X') : LetterDegree 12000 (I.fourth Y) := by
  have h1 := ((mean_bound I.n I.ops.cov (term_bound I 4 Y)).neg).mono
    (show 6000 ≤ 12000 by decide)
  have h2 := LetterDegree.gramSum _ fun Z =>
    cov_bound I.n I.ops.cov (term_bound I 2 Y) (term_bound I 2 Z)
  exact h1.sub (h2.smul _)

private theorem low_bound (j : ℕ) (Y : X') : LetterDegree 12000 (I.lowCoef j Y) := by
  have h1 := ((mean_bound I.n I.ops.cov (term_bound I j Y)).neg).mono
    (show 6000 ≤ 12000 by decide)
  have h2 : LetterDegree 12000 (gramSum fun Z =>
      ∑ p ∈ Finset.antidiagonal j, gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z)) :=
    LetterDegree.gramSum _ fun Z => LetterDegree.sum _ _ fun p _ =>
      cov_bound I.n I.ops.cov (term_bound I p.1 Y) (term_bound I p.2 Z)
  exact h1.sub (h2.smul _)

end Formal

private theorem spin_smooth {G : Type} {n j r : ℕ} (A : Fin j → G → Skew n)
    (V : Config G n) (x : G) :
    ContDiff ℝ r (fun z : Fin j → ℝ => (rotateSpins A z V x : Amb n)) := by
  simp only [rotateSpins_ambient]
  have hsum : ContDiff ℝ r
      (fun z : Fin j → ℝ => ∑ i, z i • matrixEnd n (A i x : Matrix (Fin n) (Fin n) ℝ)) := by
    apply ContDiff.sum
    intro i hi
    exact (contDiff_apply ℝ ℝ i).smul contDiff_const
  have hexp : ContDiff ℝ r (exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun v => (exp_analytic (𝕂 := ℝ) v).contDiffAt
  exact (hexp.comp hsum).clm_apply contDiff_const

private theorem legs_smooth {n j r : ℕ} (X : StepData) (Y : Lattice)
    (Z : Lattice → Amb n) (A : Fin j → Lattice → Skew n) (V : Config Lattice n)
    (a : Leg Lattice Lattice) :
    ContDiff ℝ r (fun z : Fin j → ℝ => X.legs Y (rotateSpins A z V) Z a) := by
  have hY := spin_smooth (r := r) A V Y
  cases a with
  | pole => exact hY
  | noise x => exact contDiff_const
  | out y =>
    classical
    by_cases hy : y ∈ Periods.plane.ball X.M' Y
    · simp only [StepData.legs, legValue, hy, ite_true, tang]
      have hy' := spin_smooth (r := r) A V y
      exact (hy'.sub ((hY.inner ℝ hy').smul hY)).const_smul _
    · simp only [StepData.legs, legValue, hy, ite_false]
      exact contDiff_const

private theorem finite_legs_jets {n d r : ℕ} (X : StepData) (Y : Lattice)
    (Z : Lattice → Amb n) (B : Finset Lattice) (hZ : ∀ x ∉ B, Z x = 0)
    (F : Gram Lattice Lattice) (hF : LetterDegree d F) (V : Config Lattice n) :
    F.HasEvalJets (fun V' => X.legs Y V' Z) r V := by
  classical
  let P := Periods.plane.ball X.M' Y
  let S : Finset (Leg Lattice Lattice) := insert Leg.pole (P.image Leg.out ∪ B.image Leg.noise)
  let T : Finset (Sym2 (Leg Lattice Lattice)) :=
    (S ×ˢ S).image fun p => Sym2.mk p.1 p.2
  have hz (a : Leg Lattice Lattice) (ha : a ∉ S) (V' : Config Lattice n) :
      X.legs Y V' Z a = 0 := by
    cases a with
    | pole => exact (ha (Finset.mem_insert_self _ _)).elim
    | out y =>
      have hy : y ∉ P := fun h => ha (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))
      simp [StepData.legs, legValue, P, hy]
    | noise x =>
      exact hZ x fun h => ha (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
  have ht (s : Sym2 (Leg Lattice Lattice)) (hs : s ∉ T) (V' : Config Lattice n) :
      letterEval (X.legs Y V' Z) s = 0 := by
    induction s using Sym2.inductionOn with
    | _ a b =>
      simp only [letterEval, Sym2.lift_mk]
      by_cases ha : a ∈ S
      · have hb : b ∉ S := fun h => hs
          (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha, h⟩))
        rw [hz b hb V', inner_zero_right]
      · rw [hz a ha V', inner_zero_left]
  exact hasEvalJets_of_finite_letters hF _ V T ht (fun j A a => legs_smooth X Y Z A V a)

private theorem plane_evaluations (n : ℕ) (X : StepData) (Y : Lattice) (V : Config Lattice n) :
    (∀ B : Finset Lattice, ∀ Z : (X.onPlane (𝕜 := ℝ) (n := n) ⟨0, 0, 0⟩).free B ∅ × Fin n → ℝ,
        ∀ j < 8,
        (PowerSeries.coeff j ((X.shortIn n).exponentAt Y)).HasEvalJets
          (fun V' => X.legs Y V' ((X.onPlane ⟨0, 0, 0⟩ :
            StepOn ℝ n Lattice Lattice).noiseField B Z)) 8 V) ∧
    (∀ j < 6, ((X.shortIn n).lowCoef j Y).HasEvalJets (fun V' => X.legs Y V' 0) 8 V) ∧
    ((X.formalIn n).second Y).HasEvalJets (fun V' => X.legs Y V' 0) 8 V ∧
    ((X.formalIn n).fourth Y).HasEvalJets (fun V' => X.legs Y V' 0) 8 V := by
  classical
  let O : StepOn ℝ n Lattice Lattice := X.onPlane ⟨0, 0, 0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B Z j hj
    have hZ (x : Lattice) (hx : x ∉ O.free B ∅) : O.noiseField B Z x = 0 := by
      simp [StepOn.noiseField, hx]
    exact finite_legs_jets X Y _ (O.free B ∅) hZ _ (exponent_degree (X.shortIn n) Y j) V
  · intro j hj
    exact finite_legs_jets X Y 0 ∅ (fun _ _ => rfl) _ (low_bound (X.shortIn n) j Y) V
  · exact finite_legs_jets X Y 0 ∅ (fun _ _ => rfl) _ (second_bound (X.formalIn n) Y) V
  · exact finite_legs_jets X Y 0 ∅ (fun _ _ => rfl) _ (fourth_bound (X.formalIn n) Y) V

end StepEvaluation

theorem StepEvaluation.proof : StepEvaluation.Stmt := by
  intro n Cl hn hCl
  refine ⟨0, 1, 1, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P hP =>
    ⟨1, fun H hH k hk X hX Y V hV => ?_⟩⟩⟩⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := StepEvaluation.plane_evaluations n X Y V
  exact ⟨fun B _ Z _ j hj => h1 B Z j hj, h2, h3, h4⟩

end SigmaModel
