module

public import SigmaModel.Proofs.Step.LowExpansion.GramJets
public import SigmaModel.Proofs.Step.LowExpansion.BallChord
public import SigmaModel.Proofs.Step.LowExpansion.NoiseBounds
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Proofs.Step.FormalContraction.Adapted
public import SigmaModel.Proofs.Step.Evaluation.DegreeBounds
public import SigmaModel.Proofs.Exp.LogTuples.Jets
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! Convert the quantitative evaluated coefficient bounds to the anchored rotation jets
used in LowExpansionParts (L2036–L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical Tools StepEvaluation FormalContraction

private theorem mem_plane_ball_dist (M : ℕ) (Y x : Lattice) :
    x ∈ Periods.plane.ball M Y ↔ Periods.plane.dist Y x ≤ M := by
  have he : Periods.plane.ball M Y = planeBall Y M := by
    simp [Periods.ball, Periods.plane]
  rw [he, Tools.mem_plane_ball, plane_dist_eq]

private theorem evaluation_local {n : ℕ} (X : StepData) (Y : Lattice)
    (Z : Lattice → Amb n) (F : Gram Lattice Lattice) :
    DependsOn (fun v : Config Lattice n => F.eval (X.legs Y v Z))
      (Periods.plane.ball X.M' Y : Set Lattice) := by
  intro v w h
  have hY : Y ∈ Periods.plane.ball X.M' Y := by
    rw [mem_plane_ball_dist, plane_dist_eq, sub_self]
    simp [euclNorm]
  apply congrArg F.eval
  funext a
  have he : v Y = w Y := h Y hY
  cases a with
  | pole => simp [StepData.legs, legValue, he]
  | noise x => rfl
  | out z =>
    by_cases hz : z ∈ Periods.plane.ball X.M' Y
    · simp [StepData.legs, legValue, hz, he, h z hz]
    · simp [StepData.legs, legValue, hz]

/-- A uniform rotation jet on the support of a function controls its anchored tested jet. -/
theorem tested_jet_of_uniform {n r : ℕ} (T : Periods Lattice) (Y : Lattice)
    (P : Finset Lattice) (u α N : ℝ) (f : Config Lattice n → ℝ)
    (hα : 0 ≤ α) (hlocal : DependsOn f (P : Set Lattice))
    (hsize : ∀ x ∈ P, u * (1 + (T.graphDist x Y : ℝ)) ^ 8 ≤ α)
    (hjet : ∀ V, (∀ e ∈ T.bondsIn P, ‖T.diff V e‖ < 4 * u) → JetAt r α f V N) :
    T.SmoothLe r u Y (T.bondsIn P) f ((r + 1 : ℝ) * N) := by
  classical
  refine ⟨fun V hV m A => (hjet V hV).1 m A, ?_⟩
  refine ⟨fun _ => N, ?_, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  intro m hm V hV A hA
  let A' : Fin m → Lattice → Skew n := fun i x => if x ∈ P then A i x else 0
  have hA' (i : Fin m) (x : Lattice) (v : Amb n) :
      ‖Matrix.toEuclideanLin (A' i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ α * ‖v‖ := by
    by_cases hx : x ∈ P
    · simp only [A', hx, ite_true]
      exact (hA i x v).trans (mul_le_mul_of_nonneg_right (hsize x hx) (norm_nonneg _))
    · simp [A', hx, mul_nonneg hα (norm_nonneg _)]
  rw [← ExpLogTuples.chart_restrict A V P f hlocal]
  convert (hjet V hV).2 m hm A' hA' using 3
  apply congrArg (fun ff => iteratedFDeriv ℝ m ff 0)
  funext z
  apply congrArg f
  apply congrArg (fun A => rotateSpins A z V)
  funext i x
  by_cases hx : x ∈ P <;> simp [A', hx]

/-- The evaluated formal coefficient has a polynomial loss in the cutoff scales,
uniformly in the finite Gaussian carrier. -/
theorem coefficient_smoothLe (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X₀ : StepData) (J : ℝ),
      X₀.IsLarge 9 J → 4 * (3 : ℝ) ^ 8 ≤ J →
      let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
      ∀ (Y : Lattice) (B : Finset Lattice) (Z : X.free B ∅ × Fin n → ℝ) (K : ℝ),
        1 ≤ K → Z ∈ X.calm B K →
        ∀ (F : Gram Lattice Lattice) (d : ℕ) (N : ℝ),
          LetterDegree d F → F.NormLe (fun _ => 1) N →
          Periods.plane.SmoothLe 8 X₀.u' Y
            (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
            (fun V : Config Lattice n => F.eval (X₀.legs Y V (X.noiseField B Z)))
            (9 * N * (C * X₀.big ^ 9) ^ (4 * d)) := by
  obtain ⟨D, hD, hgram⟩ := gram_jet_of_chords n 8
  let C₀ : ℝ := 4 * ((3 : ℝ) ^ 8 + 8) + 1
  have hC₀ : 1 ≤ C₀ := by norm_num [C₀]
  let C := D * C₀
  refine ⟨C, one_le_mul_of_one_le_of_one_le hD hC₀, ?_⟩
  intro X₀ J hX hJ X Y B Z K hK hZ F d N hd hN
  let P := Periods.plane.ball X₀.M' Y
  let α := X₀.u' * (3 * X₀.big) ^ 8
  let B₀ := α + 8 * X₀.u' * X₀.M'
  let R := C₀ * X₀.big ^ 9
  have hbig := hX.normal.big
  have hp0 : 0 ≤ X₀.p := zero_le_one.trans hX.one_le_p
  have hu : 0 ≤ X₀.u' := hX.ratioU.1.le.trans hX.ratioU.2.1
  have heps : 0 < X₀.eps := by
    unfold StepData.eps
    exact inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hX.normal.strength))
  have hMt : (X₀.M' : ℝ) ≤ X₀.big := by
    have hM : (X₀.M' : ℝ) ≤ X₀.M := by exact_mod_cast hX.ratioM.1
    unfold StepData.big
    linarith
  have hp : X₀.p ≤ X₀.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X₀.M]
  have hu' : X₀.u' ≤ 4 * (X₀.eps * X₀.p) := by
    linarith [hX.ratioU.2.2, hX.window.2]
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := by
    calc
      α ≤ (4 * (3 : ℝ) ^ 8) * X₀.big ^ 9 * X₀.eps := by
        dsimp [α]
        calc
          _ ≤ (4 * (X₀.eps * X₀.p)) * (3 * X₀.big) ^ 8 :=
            mul_le_mul_of_nonneg_right hu' (by positivity)
          _ ≤ (4 * (X₀.eps * X₀.big)) * (3 * X₀.big) ^ 8 := by gcongr
          _ = _ := by ring
      _ ≤ J * X₀.big ^ 9 * X₀.eps := by gcongr
      _ ≤ 1 := hX.small
  have hB₀ : α ≤ B₀ := le_add_of_nonneg_right (by positivity)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hbig)
  have hRscale : X₀.eps⁻¹ * B₀ ≤ R := by
    have he : X₀.eps⁻¹ * X₀.u' ≤ 4 * X₀.p := by
      have h := mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr heps.le)
      calc
        _ ≤ X₀.eps⁻¹ * (4 * (X₀.eps * X₀.p)) := h
        _ = _ := by field_simp
    have hpow : X₀.big ≤ X₀.big ^ 8 := by
      simpa using (pow_le_pow_right₀ hbig (show 1 ≤ 8 by decide))
    dsimp [B₀, α, R, C₀]
    calc
      _ = (X₀.eps⁻¹ * X₀.u') * ((3 * X₀.big) ^ 8 + 8 * X₀.M') := by ring
      _ ≤ (4 * X₀.p) * ((3 * X₀.big) ^ 8 + 8 * X₀.M') := by gcongr
      _ ≤ (4 * X₀.big) * ((3 * X₀.big) ^ 8 + 8 * X₀.big ^ 8) := by gcongr; exact hMt.trans hpow
      _ = (4 * ((3 : ℝ) ^ 8 + 8)) * X₀.big ^ 9 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsize (x : Lattice) (hx : x ∈ P) :
      X₀.u' * (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 ≤ α := by
    have hdist := graphDist_le_two_dist Periods.plane x Y
    have hxy := (mem_plane_ball_dist X₀.M' Y x).mp hx
    rw [Tools.dist_symm Periods.plane x Y] at hdist
    apply mul_le_mul_of_nonneg_left _ hu
    apply pow_le_pow_left₀ (by positivity)
    linarith
  let f := fun V : Config Lattice n => F.eval (X₀.legs Y V (X.noiseField B Z))
  have hlocal := evaluation_local X₀ Y (X.noiseField B Z) F
  have hjet (V : Config Lattice n) (hV : ∀ e ∈ Periods.plane.bondsIn P,
      ‖Periods.plane.diff V e‖ < 4 * X₀.u') :
      JetAt 8 α f V (N * (C * X₀.big ^ 9) ^ (4 * d)) := by
    have hch (y : Lattice) (hy : y ∈ P) : ‖(V y : Amb n) - V Y‖ ≤ B₀ := by
      have hb := ball_chord V Y X₀.M' X₀.u' hu hV y hy
      have hd := (mem_plane_ball_dist X₀.M' Y y).mp hy
      rw [plane_dist_eq] at hd
      have hlen : (stepNorm (y - Y) : ℝ) ≤ 2 * X₀.M' :=
        (DriftHighPrediction.stepNorm_le_two_eucl (y - Y)).trans (by linarith)
      refine hb.trans ?_
      dsimp [B₀]
      have hmul := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 4 * X₀.u' by positivity)
      linarith
    have hnoise (x : Lattice) : ‖X.noiseField B Z x‖ ≤ R :=
      (calm_noise_norm X B hK hp0 Z hZ x).trans
        (hp.trans (by dsimp [R]; calc
          X₀.big ≤ X₀.big ^ 9 := by simpa using (pow_le_pow_right₀ hbig (show 1 ≤ 9 by decide))
          _ ≤ C₀ * X₀.big ^ 9 := le_mul_of_one_le_left (by positivity) hC₀))
    have hh := hgram X₀ Y V (X.noiseField B Z) (X.free B ∅) α B₀ R hα hα₁ hB₀ hR
      hRscale hch hnoise (noiseField_zero_outside X B Z) F d N hd hN
    simpa [f, C, R, mul_assoc] using hh
  convert tested_jet_of_uniform Periods.plane Y P X₀.u' α
    (N * (C * X₀.big ^ 9) ^ (4 * d)) f hα hlocal hsize hjet using 1
  norm_num
  ring

end SigmaModel.LowExpansionAux
