module

public import SigmaModel.Proofs.Step.Taylor.PolyScale
public import SigmaModel.Proofs.Step.LowExpansion.LegJets
public import SigmaModel.Proofs.Step.LowKernels.Evaluation

/-! Quantitative rotation jets of bounded-degree series read at the moved origin (L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical Tools StepEvaluation

private noncomputable def activeLegs (X : StepData) (Y : Lattice) :
    Finset (Leg Lattice Lattice) :=
  insert Leg.pole ((Periods.plane.ball X.M' Y).image fun x => Leg.out (x - Y))

private noncomputable def activeLetters (X : StepData) (Y : Lattice) :
    Finset (Sym2 (Leg Lattice Lattice)) :=
  (activeLegs X Y ×ˢ activeLegs X Y).image fun p => Sym2.mk p.1 p.2

private theorem originLegs_zero {n : ℕ} (X : StepData) (Y : Lattice)
    (V : Config Lattice n) (a : Leg Lattice Lattice) (ha : a ∉ activeLegs X Y) :
    originLegs X Y V a = 0 := by
  cases a with
  | pole => exact (ha (Finset.mem_insert_self _ _)).elim
  | noise x => rfl
  | out x =>
    have hx : x + Y ∉ Periods.plane.ball X.M' Y := fun h => ha
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x + Y, h, by simp⟩))
    simp [originLegs, StepData.legs, Leg.mapOut, legValue, hx]

private theorem originLetter_zero {n : ℕ} (X : StepData) (Y : Lattice)
    (s : Sym2 (Leg Lattice Lattice)) (hs : s ∉ activeLetters X Y)
    (V : Config Lattice n) : letterEval (originLegs X Y V) s = 0 := by
  induction s using Sym2.inductionOn with
  | _ a b =>
    simp only [letterEval, Sym2.lift_mk]
    by_cases ha : a ∈ activeLegs X Y
    · have hb : b ∉ activeLegs X Y := fun h => hs
        (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha, h⟩))
      rw [originLegs_zero X Y V b hb, inner_zero_right]
    · rw [originLegs_zero X Y V a ha, inner_zero_left]

/-- A bounded-degree series of the scaled relative legs has a polynomial jet bound with
one common factor for its absolute coefficient budget. -/
theorem origin_eval_jet (n d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : StepData) (Y : Lattice) (V : Config Lattice n)
      (u B R : ℝ), 0 ≤ u → u ≤ 1 → u ≤ B → 1 ≤ R → X.eps⁻¹ * B ≤ R →
      (∀ y ∈ Periods.plane.ball X.M' Y, ‖(V y : Amb n) - V Y‖ ≤ B) →
      ∀ (F : Gram Lattice Lattice) (N : ℝ), LetterDegree d F →
      F.NormLe (fun _ => 1) N →
      JetAt 8 u (fun v => F.eval (originLegs X Y v)) V (C * N * R ^ (4 * d)) := by
  obtain ⟨D, hD, hleg⟩ := LowExpansionAux.leg_jet_of_chords n 8
  let Q : ℝ := 2 ^ 8 * (((8 : ℝ) + 1) ^ 8) ^ 2
  let C := (Q ^ 2 * D ^ 2) ^ (2 * d)
  have hQ : 1 ≤ Q := by dsimp [Q]; norm_num
  refine ⟨C, one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ) (one_le_pow₀ hD)),
    ?_⟩
  intro X Y V u B R hu hu₁ huB hR hscale hch F N hF hN
  have hL (a : Leg Lattice Lattice) :
      JetAt 8 u (fun v => originLegs X Y v a) V (D * R) :=
    hleg X Y V 0 u B R hu hu₁ huB hR hscale hch (fun _ => by simp; linarith)
      (Leg.mapOut (· + Y) a)
  have hS (s : Sym2 (Leg Lattice Lattice)) :
      JetAt 8 u (fun v => letterEval (originLegs X Y v) s) V (Q * (D * R) ^ 2) := by
    induction s using Sym2.inductionOn with
    | _ a b =>
      simpa only [letterEval, Sym2.lift_mk, Q, pow_two, mul_assoc, Nat.cast_ofNat] using
        jetAt_inner (hL a) (hL b)
  let A := Q * (Q * (D * R) ^ 2)
  have hA : 1 ≤ A := by
    dsimp [A]
    exact one_le_mul_of_one_le_of_one_le hQ
      (one_le_mul_of_one_le_of_one_le hQ
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD hR)))
  have hQA : Q ≤ A := le_mul_of_one_le_right (zero_le_one.trans hQ)
    (one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD hR)))
  have hj := LowKernelEstimates.eval_jet F hF hN (originLegs X Y) (activeLetters X Y)
    (fun s hs v => originLetter_zero X Y s hs v) hS hA hQA le_rfl
  apply jetAt_mono hj
  dsimp [A, C]
  rw [mul_pow D R, ← mul_assoc, ← pow_two, mul_pow, ← pow_mul]
  ring_nf
  rfl

end SigmaModel.ModelTaylorAux
