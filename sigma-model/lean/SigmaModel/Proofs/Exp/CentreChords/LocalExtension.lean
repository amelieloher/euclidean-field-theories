module

public import SigmaModel.Proofs.Exp.CentreChords.AffineLocal
public import SigmaModel.Proofs.Exp.CentreChords.Extension
public import SigmaModel.Statements.Exp.Scales
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# A common comparison region for the two ends of a fine bond (L1378–L1403)

Take a square of output sites inside the given good region and extend their
spins by coordinate clamping. The original and extended means agree throughout
the much smaller finite stencils of the sites in the central block and their neighbours.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.CentreChords

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

noncomputable def radiusBox : ℤ := ⌊(X.M : ℝ) / X.g.side / 4⌋

noncomputable def extendedState (s : StepState n G G') (o : G') : StepState n G G' :=
  ⟨wide X.g X.T' X.M 2 {o}, ∅, extendedOutput X.T' o (radiusBox X) s.V, s.q⟩

theorem box_bounds (hg : X.g.IsLawful) (hM : 1000 * (X.g.side : ℝ) ≤ X.M) :
    0 ≤ radiusBox X ∧ (X.M : ℝ) / X.g.side / 8 ≤ (radiusBox X : ℝ) ∧
      (radiusBox X : ℝ) ≤ (X.M : ℝ) / X.g.side / 4 := by
  have hl : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hR : 1000 ≤ (X.M : ℝ) / X.g.side := (le_div_iff₀ hl).2 hM
  unfold radiusBox
  have hf := Int.lt_floor_add_one ((X.M : ℝ) / X.g.side / 4)
  refine ⟨?_, by linarith, Int.floor_le _⟩
  exact Int.floor_nonneg.mpr (by positivity)

private theorem box_norm (a : ℤ) (z : Lattice) (h : ∀ j, |z j| ≤ a) :
    euclNorm z ≤ 2 * (a : ℝ) := by
  refine (ObsLoads.euclNorm_le_stepNorm _).trans ?_
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  have h0 : (|(z 0 : ℤ)| : ℝ) ≤ a := by exact_mod_cast h 0
  have h1 : (|(z 1 : ℤ)| : ℝ) ≤ a := by exact_mod_cast h 1
  linarith

theorem box_steps (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) (s : StepState n G G') (o : G')
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) :
    ∀ z i, (∀ j, |z j| ≤ radiusBox X) → (∀ j, |(z + unitStep i) j| ≤ radiusBox X) →
      ‖X.T'.diff s.V (o + X.T'.proj z, i)‖ < 4 * X.u' := by
  intro z i hz hz'
  let e : EdgeOf G' := (o + X.T'.proj z, i)
  have hl : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hR := (box_bounds X hg hM).2.2
  have hR' : 2 * (radiusBox X : ℝ) ≤ (X.M : ℝ) / X.g.side := by
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hl.le]
  have hd₀ : X.T'.dist o e.1 ≤ 2 * (radiusBox X : ℝ) :=
    (ObsTorus.dist_le X.T' (z := z) (by dsimp [e]; abel)).trans (box_norm _ _ hz)
  have hd₁ : X.T'.dist o (X.T'.tip e) ≤ 2 * (radiusBox X : ℝ) :=
    (ObsTorus.dist_le X.T' (z := z + unitStep i) (by
      simp [e, Periods.tip, Periods.step]; abel)).trans (box_norm _ _ hz')
  have hB₀ := (mem_wide_singleton X.g X.T' X.M 1 o e.1).mpr (by simp; linarith)
  have hB₁ := (mem_wide_singleton X.g X.T' X.M 1 o (X.T'.tip e)).mpr (by simp; linarith)
  have hb : e ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 {o}) := by
    classical
    simp [Periods.bondsIn, hB₀, hB₁]
  have hd : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (coarseLoc X (0, e)) ≤ X.M := by
    have ht := place_triangle X.T (X.g.blockPlace (X.T'.lift o))
      (X.g.blockPlace (X.T'.lift e.1)) (coarseLoc X (0, e))
    rw [block_place_dist hg X.T X.T' hc] at ht
    have hm : (X.g.side : ℝ) * (2 * (radiusBox X : ℝ)) ≤ (X.M : ℝ) / 2 := by
      have hh := mul_le_mul_of_nonneg_left hR hl.le
      have he : (X.g.side : ℝ) * ((X.M : ℝ) / X.g.side / 4) = X.M / 4 := by
        field_simp
      rw [he] at hh
      linarith
    have hh := mul_le_mul_of_nonneg_left hd₀ hl.le
    linarith [(coarse_end_place X hc hg e).1]
  have hn : Sum.inr (Sum.inr e) ∉ s.m := by
    intro he
    apply hfar
    refine ⟨_, he, ?_⟩
    change X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (coarseLoc X (0, e)) ≤ 4 * X.M
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  exact hgood e hb hn

theorem extended_agreement (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) (s : StepState n G G') (o : G')
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) :
    LocalAgreement X s (extendedState X s o) (X.g.blockPlace (X.T'.lift o)) (X.M / 8) := by
  have hl : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  refine ⟨?_, ?_⟩
  · intro Y hY
    rw [block_place_dist hg X.T X.T' hc, ObsEnergy.dist_symm X.T' Y o] at hY
    have hy : X.T'.dist o Y ≤ (X.M : ℝ) / X.g.side / 8 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hb := (mem_wide_singleton X.g X.T' X.M 1 o Y).mpr (by
      simp; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hl.le])
    have hb' := (mem_wide_singleton X.g X.T' X.M 2 o Y).mpr (by
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hl.le,
        show (2 : ℝ) * X.M / X.g.side = 2 * ((X.M : ℝ) / X.g.side) by ring])
    exact ⟨hB hb, hb', (extended_agrees X.T' o s.V Y
      (hy.trans (box_bounds X hg hM).2.1)).symm⟩
  · intro b hb
    constructor
    · rintro ⟨k, hk, hdist⟩
      apply hfar
      refine ⟨k, hk, ?_⟩
      rw [place_symm] at hb
      linarith [place_triangle X.T (X.g.blockPlace (X.T'.lift o)) b
        (markPlace X.g X.T X.T' k), Nat.cast_nonneg (α := ℝ) X.M]
    · simp [StepOn.Near, IsNear, extendedState]

theorem extended_good (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) (hu : 0 < X.u')
    (hT : X.T'.Long (2 * (2 * (X.M : ℝ) / X.g.side + 5)))
    (s : StepState n G G') (o : G')
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) :
    X.IsGood (extendedState X s o) (extendedState X s o).B := by
  classical
  intro e he _
  change e ∈ X.T'.bondsIn (wide X.g X.T' X.M 2 {o}) at he
  have hb := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have hd := (mem_wide_singleton X.g X.T' X.M 2 o e.1).mp hb
  exact extended_good_step X.T' o (box_bounds X hg hM).1 s.V (by positivity) hT
    (box_steps X hg hc hM s o hgood hfar) e (by linarith)

theorem extended_window_subset (hg : X.g.IsLawful) (hM : 1000 * (X.g.side : ℝ) ≤ X.M)
    (s : StepState n G G') (o Y : G') (hY : X.T'.dist o Y ≤ 1) :
    wide X.g X.T' X.M 1 {Y} ⊆ (extendedState X s o).B := by
  intro Z hZ
  have hl : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hR : 1000 ≤ (X.M : ℝ) / X.g.side := (le_div_iff₀ hl).2 hM
  have hZ' := (mem_wide_singleton X.g X.T' X.M 1 Y Z).mp hZ
  apply (mem_wide_singleton X.g X.T' X.M 2 o Z).mpr
  simp only [one_mul] at hZ'
  rw [mul_div_assoc]
  linarith [ObsEnergy.dist_triangle X.T' o Y Z]

theorem tip_parent_distance (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (x : G) (i : Fin 2) :
    X.T'.dist (X.T.blockOf X.g X.T' x) (X.T.blockOf X.g X.T' (X.T.tip (x, i))) ≤ 1 := by
  have he : X.T.tip (x, i) = X.T.proj (X.T.lift x + unitStep i) := by
    simp [Periods.tip, Periods.step, X.T.proj_lift]
  rw [he, DriftHighPrediction.blockOf_project hg hc]
  change X.T'.dist (X.T'.proj (X.g.index (X.T.lift x)))
    (X.T'.proj (X.g.index (X.T.lift x + unitStep i))) ≤ 1
  have h := ObsTorus.dist_sub_le X.T' (X.g.index (X.T.lift x + unitStep i))
    (X.g.index (X.T.lift x))
  rw [ObsEnergy.dist_symm] at h
  exact h.trans ((ObsLoads.euclNorm_le_stepNorm _).trans (by
    exact_mod_cast hg.neighbour (X.T.lift x) i))

end SigmaModel.CentreChords
