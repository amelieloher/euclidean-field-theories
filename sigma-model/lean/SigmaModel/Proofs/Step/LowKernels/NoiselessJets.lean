module

public import SigmaModel.Proofs.Step.LowKernels.Evaluation
public import SigmaModel.Proofs.Tools.SpinJet.Relative
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Exp.IntegralBase.Wide
public import SigmaModel.Statements.Exp.Scales

/-! Bounds on the noiseless evaluated connected coefficient differences (L2036, L2050–L2060).
The exponential precision error absorbs a fixed power of the inverse noise scale. -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical Tools StepEvaluation

private theorem mean_degree {X X' : Type} {d : ℕ} (n : ℕ) (C : X → X → ℝ)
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

/-- The low coefficients have a fixed total letter degree even for truncated kernels. -/
theorem low_degree {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (I : FormalInput X X') (j : ℕ) (Y : X') : LetterDegree 12000 (I.lowCoef j Y) := by
  have ht (j : ℕ) (Y : X') : LetterDegree 3000 (I.term j Y) :=
    exponent_degree I Y (j + 2)
  have h1 := ((mean_degree I.n I.ops.cov (ht j Y)).neg).mono
    (show 6000 ≤ 12000 by decide)
  have h2 : LetterDegree 12000 (gramSum fun Z =>
      ∑ p ∈ Finset.antidiagonal j, gramCov I.n I.ops.cov (I.term p.1 Y) (I.term p.2 Z)) := by
    apply LetterDegree.gramSum
    intro Z
    apply LetterDegree.sum
    intro p hp
    exact (mean_degree I.n I.ops.cov ((ht p.1 Y).mul (ht p.2 Z))).sub
      ((mean_degree I.n I.ops.cov (ht p.1 Y)).mul (mean_degree I.n I.ops.cov (ht p.2 Z)))
  exact h1.sub (h2.smul _)

private noncomputable def alphabet (X : StepData) (Y : Lattice) :
    Finset (Sym2 (Leg Lattice Lattice)) :=
  let S : Finset (Leg Lattice Lattice) :=
    insert Leg.pole ((Periods.plane.ball X.M' Y).image Leg.out)
  (S ×ˢ S).image fun p => Sym2.mk p.1 p.2

private theorem alphabet_zero (X : StepData) (Y : Lattice) {n : ℕ} (V : Config Lattice n)
    (s : Sym2 (Leg Lattice Lattice)) (hs : s ∉ alphabet X Y) :
    letterEval (X.legs Y V 0) s = 0 := by
  let S : Finset (Leg Lattice Lattice) :=
    insert Leg.pole ((Periods.plane.ball X.M' Y).image Leg.out)
  have hz (a : Leg Lattice Lattice) (ha : a ∉ S) : X.legs Y V 0 a = 0 := by
    cases a with
    | pole => exact (ha (Finset.mem_insert_self _ _)).elim
    | out y =>
      have hy : y ∉ Periods.plane.ball X.M' Y := fun h => ha
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
      simp [StepData.legs, legValue, hy]
    | noise x => rfl
  induction s using Sym2.inductionOn with
  | _ a b =>
    simp only [letterEval, Sym2.lift_mk]
    by_cases ha : a ∈ S
    · have hb : b ∉ S := fun h => hs
        (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha, h⟩))
      rw [hz b hb, inner_zero_right]
    · rw [hz a ha, inner_zero_left]

theorem noiseless_eval_sub {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    {F H : Gram Lattice Lattice} (hF : LetterDegree 12000 F) (hH : LetterDegree 12000 H) :
    (F - H).eval (X.legs Y V 0) = F.eval (X.legs Y V 0) - H.eval (X.legs Y V 0) :=
  eval_sub hF hH (alphabet X Y) _ (fun s hs => alphabet_zero X Y V s hs)

private theorem leg_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepData), 1 ≤ X.b → ∀ (Y : Lattice) (V : Config Lattice n) a,
      JetAt 8 1 (fun v => X.legs Y v 0 a) V (C * X.b) := by
  obtain ⟨D, hD, hspin⟩ := spin_jet_bound n 8
  let U : ℝ := 2 ^ 8 * ((((8 : ℕ) : ℝ) + 1) ^ 8) ^ 2
  let C := D + U * U * D ^ 3
  have hU : 1 ≤ U := by dsimp [U]; norm_num
  have hC : 1 ≤ C := hD.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC, ?_⟩
  intro X hb Y V a
  have hy := hspin Lattice V Y 1 zero_le_one le_rfl
  have hC' : D ≤ C * X.b :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hC) hb)
  cases a with
  | pole => exact jetAt_mono hy hC'
  | noise x =>
    exact jetAt_mono (jetAt_const (G := Lattice) (r := 8) (u := 1) (V := V) (0 : Amb n))
      (by simp; positivity)
  | out z =>
    by_cases hz : z ∈ Periods.plane.ball X.M' Y
    · have hz' := hspin Lattice V z 1 zero_le_one le_rfl
      have hi := jetAt_inner hy hz'
      have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Amb n →L[ℝ] Amb n)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_lsmul_le
      have ht := jetAt_sub hz' (jetAt_bilinear _ hL hi hy)
      have h := jetAt_smul ht X.eps⁻¹
      simp only [StepData.legs, legValue, hz, ite_true, tang]
      apply jetAt_mono h
      have he : X.eps⁻¹ = √X.b := by simp [StepData.eps]
      rw [he, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hs : √X.b ≤ X.b := Real.sqrt_le_iff.mpr
        ⟨zero_le_one.trans hb, by nlinarith [mul_nonneg (zero_le_one.trans hb) (sub_nonneg.mpr hb)]⟩
      have hD0 := zero_le_one.trans hD
      have hU0 := zero_le_one.trans hU
      change √X.b * (D + U * (U * D * D) * D) ≤ C * X.b
      dsimp [C]
      calc
        _ ≤ X.b * (D + U * (U * D * D) * D) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by ring
    · simp only [StepData.legs, legValue, hz, ite_false]
      exact jetAt_mono (jetAt_const (G := Lattice) (r := 8) (u := 1) (V := V) (0 : Amb n))
        (by simp; positivity)

private theorem letter_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepData), 1 ≤ X.b → ∀ (Y : Lattice) (V : Config Lattice n) s,
      JetAt 8 1 (fun v => letterEval (X.legs Y v 0) s) V (C * X.b ^ 2) := by
  obtain ⟨D, hD, h⟩ := leg_jet n
  let U : ℝ := 2 ^ 8 * ((((8 : ℕ) : ℝ) + 1) ^ 8) ^ 2
  refine ⟨U * D ^ 2, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by dsimp [U]; norm_num) (one_le_pow₀ hD)
  intro X hb Y V s
  induction s using Sym2.inductionOn with
  | _ a b =>
    have h' := jetAt_inner (h X hb Y V a) (h X hb Y V b)
    apply jetAt_mono h'
    change U * (D * X.b) * (D * X.b) ≤ U * D ^ 2 * X.b ^ 2
    exact le_of_eq (by ring)

/-- The fixed-degree evaluation costs a fixed polynomial of the strength. -/
theorem noiseless_jet_budget (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepData), 1 ≤ X.b → ∀ (Y : Lattice) (V : Config Lattice n)
      (F : Gram Lattice Lattice) (N : ℝ), LetterDegree 12000 F →
      F.NormLe (fun _ => 1) N →
      JetAt 8 1 (fun v => F.eval (X.legs Y v 0)) V (N * (C * X.b ^ 48000)) := by
  obtain ⟨D, hD, h⟩ := letter_jet n
  let U : ℝ := 2 ^ 8 * ((((8 : ℕ) : ℝ) + 1) ^ 8) ^ 2
  have hU : 1 ≤ U := by dsimp [U]; norm_num
  refine ⟨(U * D) ^ 24000, one_le_pow₀ (one_le_mul_of_one_le_of_one_le hU hD), ?_⟩
  intro X hb Y V F N hF hN
  let B := D * X.b ^ 2
  let R := U * B
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hb)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hU hB
  have h' := eval_jet F hF hN (fun v => X.legs Y v 0) (alphabet X Y)
    (fun s hs v => alphabet_zero X Y v s hs) (h X hb Y V) hR
    (show U ≤ R from le_mul_of_one_le_right (zero_le_one.trans hU) hB)
    (show U * B ≤ R from le_rfl)
  apply jetAt_mono h'
  change N * R ^ 24000 ≤ N * ((U * D) ^ 24000 * X.b ^ 48000)
  dsimp [R, B]
  rw [← mul_assoc U D, mul_pow, ← pow_mul]

end SigmaModel.LowKernelEstimates

