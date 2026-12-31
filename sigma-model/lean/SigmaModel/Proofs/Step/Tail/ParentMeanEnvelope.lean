module

public import SigmaModel.Proofs.Step.Tail.SampleChart
public import SigmaModel.Proofs.Step.Tail.ParentMeanScalars

/-! Uniform polynomial bounds for parent spins and the unmarked mean,
in the common region (L1818–L1823). -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore OrbitDomination
open scoped Matrix

/-- Derivatives of the parent and unmarked mean have polynomial bounds
in the window scale and old load. -/
theorem parent_mean_envelope (n : ℕ) : ∃ P : ℝ → ℝ, (∀ K ≥ 1, 1 ≤ P K) ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (m : ℕ) (K : ℝ),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 1 ≤ X.M → (X.g.side : ℝ) ≤ X.M →
      1 ≤ X.big → (X.M : ℝ) ≤ X.big → 0 < X.u → X.u ≤ 1 →
      0 ≤ X.u' → X.u' ≤ 1 → 1 ≤ K → x ∈ Q →
      (∀ (s : StepState n G G') (o : G'),
        wide X.g X.T' X.M 1 {o} ⊆ s.B →
        X.IsGood s (wide X.g X.T' X.M 1 {o}) →
        ∀ y ∈ X.free s.B s.m, X.T.blockOf X.g X.T' y = o →
          SigmaModel.JetAt 8 X.u' (fun U => X.mu {s with V := U} y) s.V (K * X.big ^ m * X.u)) →
      ∀ (V : Config G' n),
      (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
      ∀ (j : ℕ) (A : Fin j → G' → Skew n), j ≤ 8 →
      (∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * (1 + (X.T'.graphDist Y (X.T.blockOf X.g X.T' x) : ℝ)) ^ 8 * ‖v‖) →
      let H := 1 + (X.T.load X.M Q : ℝ)
      let R := P K * X.big ^ (m + 64) * H ^ 64
      ∀ y : angleSites X x Q,
        LiftFlatScore.JetAt 8 (fun z => (X.parent (rotateSpins A z V) y : Amb n)) 0 R ∧
        LiftFlatScore.JetAt 8 (fun z =>
          let U := rotateSpins A z V
          X.mu ⟨X.regionOf x Q, ∅, U, X.parent U⟩ y) 0 R := by
  obtain ⟨Cgeom, hCgeom, hdiam⟩ := region_radius
  obtain ⟨Cparent, hCparent, hparent⟩ := parent_path_budget n
  let P₀ := parentMeanCoeff Cgeom Cparent
  refine ⟨P₀, fun K hK => parentMeanCoeff_one hCgeom hCparent hK, ?_⟩
  intro 𝕜 G G' _ _ _ X x Q m K hg hc hM hside hbig hMbig hu hu₁ hu' hu'₁
    hK hx hcmean V hV j A hj hA H R y
  classical
  let B := X.regionOf x Q
  let Y := X.T.blockOf X.g X.T' y
  let O := X.T.blockOf X.g X.T' x
  let D := (Cgeom + 1) * X.big * H
  let R₀ := P₀ K * X.big ^ (m + 64) * H ^ 64
  have hH : 1 ≤ H := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨hD, hparentBound, hmeanBound⟩ :=
    parent_mean_scalar_bounds m hCgeom hCparent hK hbig hH hu₁
  have hd (U : G') (hU : U ∈ B) : 1 + (X.T'.graphDist U O : ℝ) ≤ D := by
    have h := hdiam X x Q hg hc hM hx U hU
    rw [ObsLoads.graphDist_symm X.T'] at h
    change (X.T'.graphDist U O : ℝ) ≤ Cgeom * (X.M : ℝ) * H at h
    exact region_scale_bound hCgeom hbig hH hMbig h
  have hy : (y : G) ∈ X.sites B := (Finset.mem_filter.mp (angleSites_free X x Q y)).1
  have hY : Y ∈ B := (Tools.step_mem_sites_iff X hg hc _ _).mp hy
  have hdY := hd Y hY
  have hA' (i v) :
      ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * D ^ 8 * ‖v‖ :=
    (hA i Y v).trans (by gcongr)
  have hparent' : LiftFlatScore.JetAt 8
      (fun z => (X.parent (rotateSpins A z V) y : Amb n)) 0 R₀ :=
    (hparent A V Y D X.u' hj hD hu' hu'₁ hA').mono hparentBound
  let s : StepState n G G' := ⟨B, ∅, V, X.parent V⟩
  have hwin := angle_window X x Q hg hc hside y
  have hgood : X.IsGood s (wide X.g X.T' X.M 1 {Y}) := by
    intro e he _
    apply hV
    simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at he ⊢
    exact ⟨hwin he.1, hwin he.2⟩
  have hM := hcmean s Y hwin hgood y (angleSites_free X x Q y) rfl
  have hmean' : LiftFlatScore.JetAt 8 (fun z =>
      let U := rotateSpins A z V
      X.mu ⟨B, ∅, U, X.parent U⟩ y) 0 R₀ := by
    refine (mean_path_jet X hg hc B V O y j A D (K * X.big ^ m * X.u)
      hj hu' hD (by positivity) hd hA hM).mono hmeanBound
  exact ⟨hparent', hmean'⟩

end SigmaModel.StepTail

