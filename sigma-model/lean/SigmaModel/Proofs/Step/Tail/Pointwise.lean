module

public import SigmaModel.Proofs.Step.Tail.PointwiseGerms

/-! Uniform polynomial derivative envelope of the moved integrand, L1818–L1823. -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore OrbitDomination Filter
open scoped Topology

/-- Polynomial derivatives of a masked term along a sample-coordinate family.
The inverse threshold cost will be absorbed by the Gaussian tail. -/
theorem pointwise_budget (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {r : ℕ}
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (V : D → Config G' n) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
      (a : D) (f : Config G n → 𝕜) (N R : ℝ),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 0 < X.u → X.u ≤ 1 / 4 →
      1 ≤ X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 → r ≤ 8 → 1 ≤ R →
      X.T.IsTermAt r X.u x Q E f N →
      (∀ y : angleSites X x Q,
        LiftFlatScore.JetAt 8 (fun z => (X.parent (V z) y : Amb n)) a R ∧
        LiftFlatScore.JetAt 8 (fun z => movedCoord X x Q (V z) Z y) a R) →
      let S := 1 + ((angleSites X x Q).card : ℝ) + E.card
      LiftFlatScore.JetAt r (fun z => X.movedIntegrand x Q E f (V z) Z) a
        (C * S ^ 24 * X.u⁻¹ ^ 392 * R ^ 3136 * N) := by
  obtain ⟨C₁, hC₁, hchart⟩ := chart_path_budget n
  obtain ⟨C₂, hC₂, hmask⟩ := masks_budget
  obtain ⟨C₃, hC₃, hterm⟩ := product_budget
  let C := 2 ^ 8 * C₂ * C₃ * 4 ^ 192 * (C₁ + 1) ^ 392
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro 𝕜 G G' D _ _ _ _ _ r X x Q E V Z a f N R hg hc hu hu₁ hKc hcap hr hR hf hpath S
  classical
  let w := fun z => movedCoord X x Q (V z) Z
  let q := fun z => chartConfig X x Q (V z) (w z)
  let mask := fun z => radialMask X x Q (w z) *
    X.att ⟨X.regionOf x Q, ∅, V z, q z⟩ (X.placeOf x Q) *
    X.graphMask ⟨X.regionOf x Q, ∅, V z, q z⟩ E
  have hE := hf.supp.2.1
  have hread := graph_angle_sites X x Q hg hc hE
  have hK : 0 < X.Kc * X.u := mul_pos (zero_lt_one.trans_le hKc) hu
  have hN : 0 ≤ N := (norm_nonneg _).trans
    (Tools.jetLe_value hf.bound.2 hu (fun _ => X.parent (V a) x) (by
      intro e _; simp [Periods.diff, hu]))
  let B := (C₁ + 1) * R ^ 8
  let t := X.u ^ 2 / 4
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR)
  have hRB : R ≤ B := (le_self_pow₀ hR (by norm_num)).trans (le_mul_of_one_le_left
    (by positivity) (by linarith))
  obtain ⟨ht, hcap', hta, htg⟩ := cutoff_widths hu hu₁ hKc
  have hzero (hz : (fun z => X.movedIntegrand x Q E f (V z) Z) =ᶠ[𝓝 a] fun _ => 0) :
      LiftFlatScore.JetAt r (fun z => X.movedIntegrand x Q E f (V z) Z) a
        (C * S ^ 24 * X.u⁻¹ ^ 392 * R ^ 3136 * N) := by
    refine ((LiftFlatScore.JetAt.const r (0 : 𝕜) a).congr hz).mono ?_
    rw [norm_zero]
    dsimp [S]
    positivity
  by_cases hsmall : ∀ y : angleSites X x Q, ‖w a y‖ ≤ 1 / 3
  · have hgerm := moved_chart_germ X x Q E V Z a f hK hcap hE hf.isLocal
      (fun y => (hpath y).2.smooth.continuousAt) hsmall
    have hq (y : angleSites X x Q) :
        LiftFlatScore.JetAt 8 (fun z => (q z y : Amb n)) a B := by
      have h := hchart (fun z => X.parent (V z) y) (fun z => w z y) a R hR
        (hsmall y) (hpath y).1 (hpath y).2
      have h' : LiftFlatScore.JetAt 8 (fun z => (q z y : Amb n)) a (C₁ * R ^ 8) := by
        simpa only [q, chartConfig, y.property, dite_true] using h
      exact h'.mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hm := hmask X x Q E V w q a B t hread hB ht hcap' hta htg
      (fun y => ⟨(hpath y).2.mono hRB, (hpath y).1.mono hRB, hq y⟩)
    have hmaskr : LiftFlatScore.JetAt r mask a (C₂ * S ^ 24 * t⁻¹ ^ 192 * B ^ 384) :=
      ⟨hm.smooth.of_le (by exact_mod_cast hr), fun j hj => hm.norm_le j (hj.trans hr)⟩
    have hprod := hterm X.T X.u x Q E f N B
      (C₂ * S ^ 24 * t⁻¹ ^ 192 * B ^ 384) q mask a hu (by linarith) hB hN hr hf hmaskr
      (fun y hy => ⟨(hq ⟨y, hread hy⟩).smooth.of_le (by exact_mod_cast hr),
        fun j hj => (hq ⟨y, hread hy⟩).norm_le j (hj.trans hr)⟩) (by
          intro hbad
          have h := graph_mask_zero_germ X x Q E V a hu q
            (fun y hy => (hq ⟨y, hread hy⟩).smooth.continuousAt) hbad
          filter_upwards [h] with z hz
          simp [mask, hz])
    exact (hprod.congr hgerm).mono (budget_arithmetic (C₁ := C₁) (C₂ := C₂)
      (C₃ := C₃) (S := S) (N := N) (u := X.u) (R := R)).le
  · push Not at hsmall
    obtain ⟨y, hy⟩ := hsmall
    exact hzero (moved_radial_zero X x Q E V Z a f hK hcap hE hf.isLocal y hy
      (hpath y).2.smooth.continuousAt)

end SigmaModel.StepTail


