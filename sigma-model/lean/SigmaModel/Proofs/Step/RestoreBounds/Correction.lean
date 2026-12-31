module

public import SigmaModel.Proofs.Step.RestoreBounds.AxisJets
public import SigmaModel.Proofs.Step.RestoreBounds.Tests
public import SigmaModel.Proofs.Step.NominalFold.FamilyBounds

/-! Estimates of the aligned and affine subtractions, L2116–L2126. -/

public section

namespace SigmaModel.RestoreBoundsAux

open Classical Tools

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

/-- The raw and nominal terms retain the unit-bond test at each nonzero key. -/
structure StarLocal (r : ℕ) (F : TermFamily 𝕜 n Lattice) : Prop where
  local_term : F.IsLocal Periods.plane r R.u
  star : ∀ Y P E, F Y P E ≠ 0 → R.star Y ⊆ E

theorem StarLocal.sub {r : ℕ} {F H : TermFamily 𝕜 n Lattice}
    (hf : StarLocal R r F) (hh : StarLocal R r H) :
    StarLocal R r (F - H) := by
  refine ⟨hf.local_term.sub hh.local_term, ?_⟩
  intro Y P E h
  by_cases hz : F Y P E = 0
  · apply hh.star Y P E
    intro hH
    apply h
    simp [Pi.sub_apply, hz, hH]
  · exact hf.star Y P E hz

theorem StarLocal.gather {r : ℕ} {F : TermFamily 𝕜 n Lattice}
    (hf : StarLocal R r F) (hM : 0 < R.M) :
    StarLocal R r (F.gather Periods.plane R.M) := by
  refine ⟨hf.local_term.gather hM, ?_⟩
  intro Y P E h
  by_cases hin : P ⊆ Periods.plane.ball R.M Y ∧
      E ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)
  · by_cases he : P = Periods.plane.ball R.M Y ∧
        E = Periods.plane.bondsIn (Periods.plane.ball R.M Y)
    · by_contra hn
      apply h
      funext q
      simp only [TermFamily.gather, ite_eq_left hin, ite_eq_left he, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro Q hQ
      apply Finset.sum_eq_zero
      intro Z hZ
      have hz : F Y Q Z = 0 := by
        by_contra hn'
        apply hn
        apply (hf.star Y Q Z hn').trans
        rw [he.2]
        exact Finset.mem_powerset.mp hZ
      simp [hz]
    · exact (h (by funext q; simp [TermFamily.gather, hin, he])).elim
  · apply hf.star Y P E
    intro hz
    apply h
    funext q
    simp [TermFamily.gather, hin, hz]

/-- The affine subtractions at one key, with the same anchor and graph as the term. -/
@[expose] noncomputable def affineTerms (F : TermFamily 𝕜 n Lattice) : TermFamily 𝕜 n Lattice :=
  fun Y P E q => R.testValue (F Y P E) +
    ∑ μ, R.testSlope μ Y (F Y P E) * (axisSquare μ Y q : 𝕜)

private theorem affine_zero {F : TermFamily 𝕜 n Lattice} {Y P E}
    (h : F Y P E = 0) : affineTerms R F Y P E = 0 := by
  funext q
  simp [affineTerms, h, Restoration.testValue, Restoration.testSlope]

private theorem star_incident {Y : Lattice} {E : Finset (EdgeOf Lattice)}
    (h : R.star Y ⊆ E) (μ : Fin 2) :
    (Y, μ) ∈ E ∧ (Y - unitStep μ, μ) ∈ E := by
  rw [ChangeBoundsProof.star_eq] at h
  exact ⟨h (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by simp⟩),
    h (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by simp⟩)⟩

private theorem axis_invariant (μ : Fin 2) (Y : Lattice) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config Lattice n) :
    axisSquare μ Y (rotConfig g q) = axisSquare μ Y q := by
  simp only [axis_formula, tangent_sq_chord]
  simp only [rotConfig, rotSpin, Subtype.coe_mk, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Affine extraction preserves the locality conditions of a starred family. -/
theorem affine_local {r : ℕ} {F : TermFamily 𝕜 n Lattice} (hf : StarLocal R r F) :
    (affineTerms R F).IsLocal Periods.plane r R.u := by
  constructor
  · intro Y P E hn
    exact hf.local_term.supp Y P E (fun h => hn (affine_zero R h))
  · intro Y P E q q' hq
    by_cases hz : F Y P E = 0
    · rw [affine_zero R hz]
      rfl
    · unfold affineTerms
      congr 1
      apply Finset.sum_congr rfl
      intro μ hμ
      have haxis := axis_local (𝕜 := 𝕜) (n := n) μ Y E
        (star_incident R (hf.star Y P E hz) μ).1 (star_incident R (hf.star Y P E hz) μ).2
      exact congrArg (R.testSlope μ Y (F Y P E) * ·) (haxis hq)
  · intro Y P E g q
    simp only [affineTerms, axis_invariant]
  · intro Y P E q hq m A
    unfold affineTerms
    apply ContDiffAt.add contDiffAt_const
    exact ContDiffAt.sum fun μ _ => contDiffAt_const.mul (axis_smooth μ Y q r m A)

variable {C : ℝ}

/-- The coefficient extraction followed by compensation on the four unit bonds is bounded
in the anchored norm by a constant independent of the block size. -/
theorem affine_budget {r : ℕ} {s N : ℝ} {F : TermFamily 𝕜 n Lattice}
    (hC : 1 ≤ C) (hAxis : ∀ (𝕜 : Type) [RCLike 𝕜] (μ : Fin 2) (Y : Lattice)
      (E : Finset (EdgeOf Lattice)) (u : ℝ), 0 ≤ u → 256*u ≤ 1 →
      (Y, μ) ∈ E → (Y - unitStep μ, μ) ∈ E →
      Periods.plane.JetLe 8 u Y E (fun q : Config Lattice n => (axisSquare μ Y q : 𝕜))
        (C * u ^ 2))
    (hr : 2 ≤ r) (hr8 : r ≤ 8) (hu : 0 < R.u) (hu1 : 256*R.u ≤ 1)
    (hf : StarLocal R r F) (hN : F.NormLe Periods.plane r R.M R.u s N) :
    (affineTerms R F).NormLe Periods.plane r R.M R.u s ((1 + 2*C) * N) := by
  obtain ⟨B, hB, hsum⟩ := hN
  refine ⟨fun Y P E => (1 + 2*C) * B Y P E, ?_, ?_⟩
  · intro Y P E
    obtain ⟨hv, ha⟩ := ChangeBudget.term_tests R hr hu F hf.local_term B hB Y P E
    have hb0 := (norm_nonneg _).trans hv
    by_cases hz : F Y P E = 0
    · rw [affine_zero R hz]
      exact jetLe_mono jetLe_zero (by positivity)
    · have hsquare (μ : Fin 2) :=
        jetLe_mono_order (hAxis 𝕜 μ Y E R.u hu.le hu1
          (star_incident R (hf.star Y P E hz) μ).1
          (star_incident R (hf.star Y P E hz) μ).2) hr8 hu.le
      have hterm (μ : Fin 2) : Periods.plane.JetLe r R.u Y E
          (fun q : Config Lattice n => R.testSlope μ Y (F Y P E) * (axisSquare μ Y q : 𝕜))
          (C * B Y P E) := by
        apply jetLe_mono (jetLe_const_mul _ (hsquare μ) fun q _ m A =>
          axis_smooth μ Y q r m A)
        calc
          _ ≤ (B Y P E / R.u ^ 2) * (C * R.u ^ 2) :=
            mul_le_mul_of_nonneg_right (ha μ) (by positivity)
          _ = _ := by field_simp [hu.ne']
      have hj := jetLe_sum Finset.univ (fun μ _ => hterm μ)
        (fun μ _ q _ m A => contDiffAt_const.mul (axis_smooth μ Y q r m A))
      have hconst := jetLe_mono (jetLe_const (T := Periods.plane) (o := Y)
        (r := r) (u := R.u) (E := E) (n := n) (R.testValue (F Y P E))) hv
      have hj' := jetLe_add hconst hj (fun _ _ _ _ => contDiffAt_const)
        (fun q _ m A => ContDiffAt.sum fun μ _ => contDiffAt_const.mul (axis_smooth μ Y q r m A))
      have hb : B Y P E + ∑ _ : Fin 2, C * B Y P E = (1 + 2*C) * B Y P E := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hb] at hj'
      exact hj'
  · intro Y S
    calc
      _ = (1 + 2*C) * ∑ p ∈ S, Real.exp (s * Periods.plane.load R.M p.1) * B Y p.1 p.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum Y S) (by positivity)

/-- Gathering and aligned/affine subtraction commute, since the anchor is retained. -/
theorem affine_gather {r : ℕ} {F : TermFamily 𝕜 n Lattice}
    (hf : F.IsLocal Periods.plane r R.u) (hr : 2 ≤ r) (hu : 0 < R.u) :
    (affineTerms R F).gather Periods.plane R.M =
      affineTerms R (F.gather Periods.plane R.M) := by
  funext Y P E q
  by_cases hin : P ⊆ Periods.plane.ball R.M Y ∧
      E ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y)
  · by_cases he : P = Periods.plane.ball R.M Y ∧
        E = Periods.plane.bondsIn (Periods.plane.ball R.M Y)
    · let S := (Periods.plane.ball R.M Y).powerset ×ˢ
        (Periods.plane.bondsIn (Periods.plane.ball R.M Y)).powerset
      have hg : F.gather Periods.plane R.M Y P E = fun V => ∑ p ∈ S, F Y p.1 p.2 V := by
        funext V
        simp [TermFamily.gather, he, S, Finset.sum_product]
      change (affineTerms R F).gather Periods.plane R.M Y P E q =
        R.testValue (F.gather Periods.plane R.M Y P E) +
          ∑ μ, R.testSlope μ Y (F.gather Periods.plane R.M Y P E) * (axisSquare μ Y q : 𝕜)
      rw [hg]
      have htest (μ : Fin 2) := testSlope_sum R S μ Y
        (fun p => F Y p.1 p.2) (fun p _ => affine_smooth R hf hu hr μ Y p.1 p.2)
      simp_rw [htest]
      simp only [TermFamily.gather, ite_eq_left hin, ite_eq_left he]
      have hsum : (∑ p ∈ S, affineTerms R F Y p.1 p.2 q) =
          ∑ Q ∈ (Periods.plane.ball R.M Y).powerset,
            ∑ Z ∈ (Periods.plane.bondsIn (Periods.plane.ball R.M Y)).powerset,
              affineTerms R F Y Q Z q := by simp [S, Finset.sum_product]
      rw [← hsum]
      simp only [affineTerms, Restoration.testValue, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    · have hg : F.gather Periods.plane R.M Y P E = 0 := by
        funext V
        simp [TermFamily.gather, hin, he]
      simp [TermFamily.gather, hin, he, affine_zero R hg]
  · have hg : F.gather Periods.plane R.M Y P E = F Y P E := by
      funext V
      simp [TermFamily.gather, hin]
    simp [TermFamily.gather, hin, affineTerms, hg]

end SigmaModel.RestoreBoundsAux
