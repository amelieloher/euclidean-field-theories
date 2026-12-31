module

public import SigmaModel.Statements.Lift.ErrorLocal
public import SigmaModel.Proofs.Lift.Gluing.BallChord
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-! The geometry of the common completion in LiftGluing, L4018–L4020 and L4058. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftGluingProof

open Tools

variable {n L : ℕ} [NeZero L]

theorem parent_pull (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (hg : D.grid.IsLawful) (hc : (X.per i).IsCoarse D.grid (X.per (i + 1)))
    (o : Lattice) (y : (liftAux L D.strength).Grp 0) :
    (X.per i).blockOf D.grid (X.per (i + 1))
        ((X.per i).proj (D.grid.mat *ᵥ o + D.inputLift y)) =
      (X.per (i + 1)).proj
        (o + ((liftAux L D.strength).per 1).lift (D.chart.parent y)) := by
  let A := liftAux L D.strength
  let v := (A.per 0).lift y
  let j := D.grid.index v
  let k := v - D.grid.mat *ᵥ j
  let p := (A.per 1).lift ((A.per 1).proj j)
  have hindex : D.grid.index k = 0 := by
    have h := hg.index_add k j
    rw [show k + D.grid.mat *ᵥ j = v by dsimp [k]; abel] at h
    change j = D.grid.index k + j at h
    exact add_right_cancel (h.symm.trans (zero_add j).symm)
  rw [blockOf_proj hg hc]
  change (X.per (i + 1)).proj (D.grid.index
      (D.grid.mat *ᵥ o + (D.grid.mat *ᵥ p + k))) = _
  rw [show D.grid.mat *ᵥ o + (D.grid.mat *ᵥ p + k) =
    k + D.grid.mat *ᵥ (o + p) by rw [Matrix.mulVec_add]; abel,
    hg.index_add, hindex, zero_add]
  rfl

theorem parent_chord_bound (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (Y : X.Grp (i + 1)) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : D.grid.IsLawful) (hc : (X.per i).IsCoarse D.grid (X.per (i + 1)))
    (hs : 0 ≤ Real.log D.strength)
    (hgood : X.LiftGood D.grid D.strength D.nextStrength i
      (liftGluingBlocks D X i Y) q V) (y : (liftAux L D.strength).Grp 0) :
    let S := liftGluingBlocks D X i Y
    let q' := liftCompleteInput D X i Y S q V
    let V' := liftCompleteOutput D X i Y S V
    Real.sqrt D.strength * ‖(q' y : Amb n) - V' (D.chart.parent y)‖ ≤
      Real.log D.strength := by
  classical
  intro S q' V'
  let a := (X.per i).proj (D.grid.mat *ᵥ (X.per (i + 1)).lift Y + D.inputLift y)
  let p := (X.per i).blockOf D.grid (X.per (i + 1)) a
  have hp := parent_pull D X i hg hc ((X.per (i + 1)).lift Y) y
  change p = _ at hp
  by_cases hm : p ∈ S
  · have hq : q' y = q a := by
      change (if p ∈ S then q a else V' (D.chart.parent y)) = q a
      simp only [hm, ite_true]
    have hv : V' (D.chart.parent y) = V p := by
      simp [V', liftCompleteOutput, ← hp, hm]
    have h := hgood (.inr (.inr a))
    change (if a ∈ X.liftBlockSites D.grid i S then
      Real.sqrt D.strength * ‖(q a : Amb n) - V p‖ else 0) ≤ _ at h
    have ha : a ∈ X.liftBlockSites D.grid i S := by
      simpa only [TorusChain.liftBlockSites, Finset.mem_filter, Finset.mem_univ,
        true_and] using hm
    simp only [ha, ite_true] at h
    rwa [hq, hv]
  · have hq : q' y = V' (D.chart.parent y) := by
      change (if p ∈ S then q a else V' (D.chart.parent y)) = _
      simp only [hm, ite_false]
    rw [hq, sub_self, norm_zero, mul_zero]
    exact hs

theorem output_chord_bound (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (Y : X.Grp (i + 1)) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hs : 0 ≤ Real.log D.strength) (hb' : 0 < D.nextStrength)
    (hgood : X.LiftGood D.grid D.strength D.nextStrength i
      (liftGluingBlocks D X i Y) q V) (Z : X.Grp (i + 1))
    (hZ : Z ∈ liftGluingBlocks D X i Y) :
    ‖(V Z : Amb n) - V Y‖ ≤
      (Real.log D.strength / Real.sqrt D.nextStrength) *
        (2 * (Real.log D.strength ^ 20 / L)) := by
  classical
  let U := X.per (i + 1)
  let s := Real.log D.strength
  let r := s ^ 20 / L
  let u := s / Real.sqrt D.nextStrength
  let f := fun z : Lattice => (V (U.proj z + Y) : Amb n)
  have hl : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hmem (z : Lattice) (hz : euclNorm z ≤ r) :
      U.proj z + Y ∈ liftGluingBlocks D X i Y := by
    simp only [liftGluingBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    have hd : U.dist Y (U.proj z + Y) ≤ euclNorm z :=
      ObsTorus.dist_le U (by simp)
    rw [dist_symm]
    exact (mul_le_mul_of_nonneg_left (hd.trans hz) hl.le).trans_eq
      (by dsimp [r, s]; field_simp)
  have hZ' : (L : ℝ) * U.dist Z Y ≤ s ^ 20 := by
    simpa [liftGluingBlocks, U, s] using hZ
  obtain ⟨z, hz, hdist⟩ := ObsTorus.exists_shortest U Y Z
  have hz' : euclNorm z ≤ r := by
    rw [hdist, dist_symm]
    exact (le_div_iff₀ hl).mpr (by linarith)
  have hf (x : Lattice) (μ : Fin 2) (hx : euclNorm x ≤ r)
      (hxt : euclNorm (x + unitStep μ) ≤ r) :
      ‖f (x + unitStep μ) - f x‖ ≤ u := by
    let e : EdgeOf (X.Grp (i + 1)) := (U.proj x + Y, μ)
    have he : e.1 ∈ liftGluingBlocks D X i Y := hmem x hx
    have het : U.tip e = U.proj (x + unitStep μ) + Y := by
      simp only [e, Periods.tip, Periods.step, map_add]
      abel
    have he' : U.tip e ∈ liftGluingBlocks D X i Y :=
      het.symm ▸ hmem _ hxt
    have h := hgood (.inr (.inl e))
    change (if e.1 ∈ liftGluingBlocks D X i Y ∧ U.tip e ∈ liftGluingBlocks D X i Y
      then Real.sqrt D.nextStrength * ‖U.diff V e‖ else 0) ≤ s at h
    simp only [he, he', and_self, ite_true] at h
    change Real.sqrt D.nextStrength * ‖(V (U.tip e) : Amb n) - V e.1‖ ≤ s at h
    rw [het] at h
    rw [le_div_iff₀ (Real.sqrt_pos.2 hb'), mul_comm]
    exact h
  have h := LiftGluingTools.ball_chord f 0 z (R := r) (u := u) (by positivity)
    (by simpa using hz') (fun x μ hx hxt => hf x μ (by simpa using hx)
      (by simpa using hxt))
  have hstep := DriftHighPrediction.stepNorm_le_two_eucl z
  have hh : (stepNorm (z - 0) : ℝ) ≤ 2 * r := by
    simpa using hstep.trans (mul_le_mul_of_nonneg_left hz' (by norm_num))
  have hz'' : U.proj z + Y = Z := by rw [hz]; abel
  calc
    _ = ‖f z - f 0‖ := by simp [f, hz'']
    _ ≤ u * stepNorm (z - 0) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

private theorem positive_chart {b R : ℝ} {e q : Sph n}
    (hb : 0 < b) (hR : R ≤ Real.sqrt b)
    (h : Real.sqrt b * ‖(q : Amb n) - e‖ ≤ R) :
    0 < inner ℝ (e : Amb n) (q : Amb n) ∧
      ‖(spinNoise b)⁻¹ • Bg.spinProj (e : Amb n) (q : Amb n)‖ ≤ R := by
  have hsqrt := Real.sqrt_pos.2 hb
  have hc : ‖(q : Amb n) - e‖ ≤ 1 := by
    calc
      _ ≤ Real.sqrt b / Real.sqrt b := (le_div_iff₀ hsqrt).mpr (by
        simpa [mul_comm] using h.trans hR)
      _ = 1 := div_self hsqrt.ne'
  refine ⟨lt_of_lt_of_le (by norm_num : 0 < (1 / 2 : ℝ))
    (inner_ge_half_of_chord e q hc), ?_⟩
  simpa only [spinNoise, inv_inv, LocScore.chartCoord] using
    (chartCoord_norm_le_chord b e q).trans h

/-- Completion on the good event lies in the common chart, with the scaled parent coordinate
bound in the statement of LiftGluing. -/
theorem completion_geometry (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (Y : X.Grp (i + 1)) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : D.grid.IsLawful) (hc : (X.per i).IsCoarse D.grid (X.per (i + 1)))
    (hb : 0 < D.strength) (hnext : D.strength / 2 ≤ D.nextStrength)
    (hs : 2 ≤ Real.log D.strength)
    (hsize : Real.log D.strength ^ 45 ≤ Real.sqrt D.strength)
    (hgood : X.LiftGood D.grid D.strength D.nextStrength i
      (liftGluingBlocks D X i Y) q V) :
    let S := liftGluingBlocks D X i Y
    let V' := liftCompleteOutput D X i Y S V
    let q' := liftCompleteInput D X i Y S q V
    D.chart.IsCoherent (V Y) V' ∧
      (∀ x, 0 < inner ℝ (V' (D.chart.parent x) : Amb n) (q' x : Amb n)) ∧
      ‖D.chart.coordinates q' V'‖ ≤ Real.log D.strength ^ 2 := by
  classical
  intro S V' q'
  let s := Real.log D.strength
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hp (k m : ℕ) (h : k ≤ m) : s ^ k ≤ s ^ m := pow_le_pow_right₀ hs1 h
  have hnextpos : 0 < D.nextStrength := by linarith
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hsqrt : Real.sqrt D.strength ≤ 2 * Real.sqrt D.nextStrength := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hnextpos.le]
    nlinarith
  have hpow : 4 * s ^ 21 ≤ s ^ 45 := by
    have h : 4 ≤ s ^ 2 := by nlinarith
    calc
      _ ≤ s ^ 2 * s ^ 21 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = s ^ 23 := by rw [← pow_add]
      _ ≤ _ := hp 23 45 (by decide)
  have hout (j : (liftAux L D.strength).Grp 1) :
      Real.sqrt D.strength * ‖(V' j : Amb n) - V Y‖ ≤ s ^ 45 := by
    let Z := (X.per (i + 1)).proj
      ((X.per (i + 1)).lift Y + ((liftAux L D.strength).per 1).lift j)
    change Real.sqrt D.strength * ‖((if Z ∈ S then V Z else V Y : Sph n) : Amb n) -
      V Y‖ ≤ s ^ 45
    split_ifs with hZ
    · have hh := output_chord_bound D X i Y q V hs0 hnextpos hgood Z hZ
      have hL' : s ^ 20 / L ≤ s ^ 20 := div_le_self (by positivity) hL
      calc
        _ ≤ (2 * Real.sqrt D.nextStrength) *
            ((s / Real.sqrt D.nextStrength) * (2 * (s ^ 20 / L))) :=
          mul_le_mul hsqrt hh (norm_nonneg _) (by positivity)
        _ = 4 * s * (s ^ 20 / L) := by field_simp; ring
        _ ≤ 4 * s * s ^ 20 := mul_le_mul_of_nonneg_left hL' (by positivity)
        _ = 4 * s ^ 21 := by ring
        _ ≤ _ := hpow
    · simp only [sub_self, norm_zero, mul_zero]
      positivity
  have hsqrt' : s ≤ Real.sqrt D.strength :=
    (by simpa using hp 1 45 (by decide) : s ≤ s ^ 45).trans hsize
  have hparent (x : (liftAux L D.strength).Grp 0) :=
    positive_chart hb hsqrt'
      (parent_chord_bound D X i Y q V hg hc hs0 hgood x)
  refine ⟨fun j => positive_chart hb hsize (hout j), fun x => (hparent x).1, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖((spinNoise D.strength)⁻¹ • Bg.spinProj (V' (D.chart.parent j.1) : Amb n)
    (q' j.1 : Amb n) : Amb n) j.2‖ ≤ s ^ 2
  exact (PiLp.norm_apply_le _ _).trans ((hparent j.1).2.trans
    (by simpa using hp 1 2 (by decide)))

end SigmaModel.LiftGluingProof
