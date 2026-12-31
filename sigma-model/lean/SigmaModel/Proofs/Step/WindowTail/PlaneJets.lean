module

public import SigmaModel.Proofs.Step.WindowTail.Evaluation
public import SigmaModel.Proofs.Step.WindowTail.Geometry
public import SigmaModel.Proofs.Tools.StepScale.Scales

/-! LowWindowTailBound: evaluation on the tested output ball (L2057–L2060). -/

public section

namespace SigmaModel.WindowTail

open Classical Tools StepEvaluation

private noncomputable def alphabet (X : StepData) (Y : Lattice) :
    Finset (Sym2 (Leg Lattice Lattice)) :=
  let S : Finset (Leg Lattice Lattice) :=
    insert Leg.pole ((Periods.plane.ball X.M' Y).image Leg.out)
  (S ×ˢ S).image fun p => Sym2.mk p.1 p.2

private theorem alphabet_zero (X : StepData) (Y : Lattice) {n : ℕ}
    (s : Sym2 (Leg Lattice Lattice)) (hs : s ∉ alphabet X Y) (V : Config Lattice n) :
    letterEval (X.legs Y V 0) s = 0 := by
  let S : Finset (Leg Lattice Lattice) :=
    insert Leg.pole ((Periods.plane.ball X.M' Y).image Leg.out)
  have hz (a : Leg Lattice Lattice) (ha : a ∉ S) : X.legs Y V 0 a = 0 := by
    cases a with
    | pole => exact (ha (Finset.mem_insert_self _ _)).elim
    | noise x => rfl
    | out z =>
      have h : z ∉ Periods.plane.ball X.M' Y := fun hz =>
        ha (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))
      simp [StepData.legs, legValue, h]
  induction s using Sym2.inductionOn with
  | _ a b =>
    simp only [letterEval, Sym2.lift_mk]
    by_cases ha : a ∈ S
    · have hb : b ∉ S := fun h => hs
        (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha, h⟩))
      rw [hz b hb, inner_zero_right]
    · rw [hz a ha, inner_zero_left]

private theorem legs_smooth (X : StepData) (Y : Lattice) {n r j : ℕ}
    (V : Config Lattice n) (A : Fin j → Lattice → Skew n) (a : Leg Lattice Lattice) :
    ContDiff ℝ r (fun z => X.legs Y (rotateSpins A z V) 0 a) := by
  have hY := rotation_spin_smooth (r := r) A V Y
  cases a with
  | pole => exact hY
  | noise x => exact contDiff_const
  | out z =>
    by_cases hz : z ∈ Periods.plane.ball X.M' Y
    · simp only [StepData.legs, legValue, hz, ite_true, tang]
      have hZ := rotation_spin_smooth (r := r) A V z
      exact (hZ.sub ((hY.inner ℝ hZ).smul hY)).const_smul _
    · simp only [StepData.legs, legValue, hz, ite_false]
      exact contDiff_const

theorem noiseless_hasEvalJets (X : StepData) (Y : Lattice) {n r d : ℕ}
    (V : Config Lattice n) {F : Gram Lattice Lattice} (hF : LetterDegree d F) :
    F.HasEvalJets (fun v => X.legs Y v 0) r V :=
  hasEvalJets_of_finite_letters hF _ V (alphabet X Y)
    (alphabet_zero X Y) (fun _ A a => legs_smooth X Y V A a)

/-- Evaluation commutes with subtraction of bounded-degree series on the noiseless read set. -/
theorem noiseless_eval_sub (X : StepData) (Y : Lattice) {n d : ℕ}
    (V : Config Lattice n) {F H : Gram Lattice Lattice}
    (hF : LetterDegree d F) (hH : LetterDegree d H) :
    (F - H).eval (X.legs Y V 0) = F.eval (X.legs Y V 0) - H.eval (X.legs Y V 0) := by
  have hf := (noiseless_hasEvalJets (r := 0) X Y V hF).1
  have hh := (noiseless_hasEvalJets (r := 0) X Y V hH).1
  have hs : Summable (fun m => F.evalSummand (X.legs Y V 0) m) :=
    Summable.of_norm (by simpa [Gram.HasEval, Real.norm_eq_abs] using hf)
  have ht : Summable (fun m => H.evalSummand (X.legs Y V 0) m) :=
    Summable.of_norm (by simpa [Gram.HasEval, Real.norm_eq_abs] using hh)
  unfold Gram.eval
  simp only [map_sub, sub_mul]
  exact hs.tsum_sub ht

private theorem leg_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepData), 1 ≤ X.b → ∀ (Y : Lattice) (V : Config Lattice n) a,
      JetAt 8 1 (fun v => X.legs Y v 0 a) V (C * X.b) := by
  obtain ⟨D, hD, hspin⟩ := spin_jet_bound n 8
  let U : ℝ := 2 ^ 8 * (((8 : ℝ) + 1) ^ 8) ^ 2
  let C := D + U ^ 2 * D ^ 3
  have hU : 1 ≤ U := by dsimp [U]; norm_num
  have hC : 1 ≤ C := hD.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC, ?_⟩
  intro X hb Y V a
  have hy := hspin Lattice V Y 1 zero_le_one le_rfl
  have hCD : D ≤ C * X.b :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hC) hb)
  cases a with
  | pole => exact jetAt_mono hy hCD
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
      have hj := jetAt_smul ht X.eps⁻¹
      simp only [StepData.legs, legValue, hz, ite_true, tang]
      apply jetAt_mono hj
      rw [show X.eps⁻¹ = √X.b by simp [StepData.eps], abs_of_nonneg (Real.sqrt_nonneg _)]
      change √X.b * (D + U * (U * D * D) * D) ≤ C * X.b
      calc
        _ ≤ X.b * (D + U * (U * D * D) * D) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hb)) (by positivity)
        _ = _ := by dsimp [C]; ring
    · simp only [StepData.legs, legValue, hz, ite_false]
      exact jetAt_mono (jetAt_const (G := Lattice) (r := 8) (u := 1) (V := V) (0 : Amb n))
        (by simp; positivity)

/-- Fixed total degree permits a polynomial loss in strength when evaluating the window error. -/
theorem noiseless_jet (n d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepData), 1 ≤ X.b → ∀ (Y : Lattice) (V : Config Lattice n)
      (F : Gram Lattice Lattice) (N : ℝ), LetterDegree d F →
      F.NormLe (fun _ => 1) N →
      JetAt 8 1 (fun v => F.eval (X.legs Y v 0)) V (N * (C * X.b ^ (2 * d))) := by
  obtain ⟨D, hD, h⟩ := leg_jet n
  let U : ℝ := 2 ^ 8 * (((8 : ℝ) + 1) ^ 8) ^ 2
  have hU : 1 ≤ U := by dsimp [U]; norm_num
  refine ⟨(U ^ 3 * D ^ 2) ^ d, one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU) (one_le_pow₀ hD)), ?_⟩
  intro X hb Y V F N hF hN
  have ht := eval_jet hF hN (alphabet X Y) (fun v => X.legs Y v 0)
    (alphabet_zero X Y) (one_le_mul_of_one_le_of_one_le hD hb) (h X hb Y V)
  apply jetAt_mono ht
  change N * (U ^ 3 * (D * X.b) ^ 2) ^ d ≤ N * ((U ^ 3 * D ^ 2) ^ d * X.b ^ (2 * d))
  rw [mul_pow D X.b, ← mul_assoc, mul_pow, ← pow_mul]

theorem noiseless_depends (X : StepData) (Y : Lattice) {n : ℕ}
    (F : Gram Lattice Lattice) :
    DependsOn (fun v : Config Lattice n => F.eval (X.legs Y v 0))
      (Periods.plane.ball X.M' Y : Set Lattice) := by
  intro V W he
  have hmem : Y ∈ Periods.plane.ball X.M' Y := by
    simpa [Periods.ball, Periods.plane] using
      ExpLocalTerms.centre_mem_ball Y (Nat.cast_nonneg (α := ℝ) X.M')
  have hY := he Y hmem
  have hphi : X.legs Y V 0 = X.legs Y W 0 := by
    funext a
    cases a with
    | pole => simp [StepData.legs, legValue, hY]
    | noise x => rfl
    | out z =>
      by_cases hz : z ∈ Periods.plane.ball X.M' Y
      · simp [StepData.legs, legValue, hz, he z hz, hY]
      · simp [StepData.legs, legValue, hz]
  change F.eval (X.legs Y V 0) = F.eval (X.legs Y W 0)
  rw [hphi]

/-- A uniform unit-rotation budget on a function read in the ball gives the anchored tests. -/
theorem smoothLe_of_unit_jet {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    (X : StepData) (Y : Lattice) {f : Config Lattice n → 𝕜} {N : ℝ}
    (h : ∀ V, JetAt r 1 f V N)
    (hl : DependsOn f (Periods.plane.ball X.M' Y : Set Lattice))
    (hu : X.u' * (1 + 2 * (X.M' : ℝ)) ^ 8 ≤ 1) (hu₀ : 0 ≤ X.u') :
    Periods.plane.SmoothLe r X.u' Y (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) f
      ((r + 1 : ℝ) * N) := by
  refine ⟨fun q _ m A => (h q).1 m A, fun _ => N, by
    simp [Finset.sum_const, nsmul_eq_mul], ?_⟩
  intro m hm V hV A hA
  let P := Periods.plane.ball X.M' Y
  let A' : Fin m → Lattice → Skew n := fun j x => if x ∈ P then A j x else 0
  have hdir j x v :
      ‖Matrix.toEuclideanLin (A' j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ 1 * ‖v‖ := by
    by_cases hx : x ∈ P
    · have hd := Tools.graphDist_le_two_dist Periods.plane x Y
      rw [Tools.dist_symm] at hd
      have hdist := (ball_iff Y x _).mp hx
      have hsize : (Periods.plane.graphDist x Y : ℝ) ≤ 2 * X.M' := by linarith
      have ht : X.u' * (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by gcongr) hu₀).trans hu
      calc
        _ ≤ (X.u' * (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8) * ‖v‖ := by
          simpa [A', hx] using hA j x v
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    · simp [A', hx]
  have he : (fun z => f (rotateSpins A z V)) = fun z => f (rotateSpins A' z V) := by
    funext z
    apply hl
    intro x hx
    change x ∈ P at hx
    simp [rotateSpins, A', hx]
  rw [he]
  exact (h V).2 m hm A' hdir

end SigmaModel.WindowTail
