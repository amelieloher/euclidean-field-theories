module

public import SigmaModel.Proofs.Step.Orbit.HighSample
public import SigmaModel.Proofs.Step.Orbit.GoodGerm

/-! High derivatives of a short-orbit integrand on the margin event (L1866–L1868). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter OrbitDomination MovedLongAux
open scoped Topology

theorem high_integrand_budget (n r : ℕ) :
    ∃ δ C K : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧
      ∀ {D G G' 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
        [AddCommGroup G] [AddCommGroup G'] [RCLike 𝕜]
        (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
        (f : Config G n → 𝕜) (N a A : ℝ) (V : D → Config G' n) (e₀ : Sph n)
        (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
        {A₀ : ℕ → ℝ},
      X.g.IsRegular A₀ → X.T.IsCoarse X.g X.T' →
      0 < X.u → X.u ≤ 1 → 0 < X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      0 < a → a ≤ 1 → A ≤ δ → K * A ^ 2 ≤ X.u * a ^ r / 4 →
      X.T.IsTermAt r X.u x Q E f N →
      (∀ y, ContDiff ℝ 8 (fun t => (V t y : Amb n))) →
      (∀ y : angleSites X x Q, ‖X.mu (meanState X x Q (V 0)) y‖ < 1) →
      (∀ y : angleSites X x Q,
        LiftFlatScore.JetAt r (fun t => (X.predicted (meanState X x Q (V t)) y : Amb n) - e₀) 0 A ∧
        LiftFlatScore.JetAt r (fun t => (X.parent (V t) y : Amb n) - e₀) 0 A ∧
        ‖X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)‖ ≤ A) →
      (∀ y ∈ X.T.sites E, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun t => (X.predicted (meanState X x Q (V t)) y : Amb n) -
          X.predicted (meanState X x Q (V t)) x) 0‖ ≤
          min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8) * a ^ j / 4) →
      (∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
        (∀ e : EdgeOf G, endWeight X.g X.T X.T' e Y ≠ 0 →
          ‖X.T.diff (movedSample X x Q (V 0) Z) e‖ < X.u / 8) ∧
        ∀ y ∈ X.sites {Y}, X.turnSq (V 0) (movedSample X x Q (V 0) Z) y <
          (X.Kc * X.u / 2) ^ 2) →
      ContDiffAt ℝ r (fun t => X.movedIntegrand x Q E f (V t) Z) 0 ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun t => X.movedIntegrand x Q E f (V t) Z) 0‖ ≤
          C * N * a ^ j := by
  classical
  obtain ⟨δ, C, K, hδ, hC, hK, hsample⟩ := high_sample_budget n r
  obtain ⟨δ', J, hδ', _, hlin⟩ := sample_linearization r
  refine ⟨min δ δ', C, K, lt_min hδ hδ', hC, hK, ?_⟩
  intro D G G' 𝕜 _ _ _ _ _ X x Q E f N a A V e₀ Z A₀ hg hc hu hu1 hKc hcap
    ha ha1 hA hsmall hf hV hμ hfields hpred hmargin
  let q := fun t => movedSample X x Q (V t) Z
  let e := fun t => X.parent (V t)
  let p := fun t y => X.predicted (meanState X x Q (V t)) y
  let z (y : angleSites X x Q) :=
    X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)
  have hchart (y : angleSites X x Q) :
      (fun t => (q t y : Amb n)) =ᶠ[𝓝 0] fun t =>
        (chartSpin (e t y) (tang (e t y : Amb n) ((p t y : Amb n) + z y)) : Amb n) := by
    filter_upwards [coord_germ X x Q hg hc V hV 0 y Z (hμ y)] with t ht
    rw [show q t y = chartConfig X x Q (V t) (movedCoord X x Q (V t) Z) y from
      sample_angle_eq X x Q (V t) Z y]
    simp only [chartConfig, y.property, dite_true, ht, e, p, z]
  have hqc (y : angleSites X x Q) : ContinuousAt (fun t => (q t y : Amb n)) 0 := by
    let err := fun t => (q t y : Amb n) - p t y - tang (e₀ : Amb n) (z y)
    have hj : LiftFlatScore.JetAt r err 0 (J * A ^ 2) :=
      (hlin (fun t => e t y) (fun t => p t y) e₀ (z y) 0 A
        (hA.trans (min_le_right _ _)) (hfields y).2.1 (hfields y).1 (hfields y).2.2).congr
        (by filter_upwards [hchart y] with t ht; dsimp [err]; rw [ht])
    have hpc := (hfields y).1.smooth.continuousAt.add
      (show ContinuousAt (fun _ : D => (e₀ : Amb n)) 0 from continuousAt_const)
    have hsum := (hj.smooth.continuousAt.add hpc).add
      (show ContinuousAt (fun _ : D => tang (e₀ : Amb n) (z y)) 0 from continuousAt_const)
    have heq : (fun t => err t + (((p t y : Amb n) - e₀) + e₀) +
        tang (e₀ : Amb n) (z y)) = fun t => (q t y : Amb n) := by
      funext t
      dsimp [err]
      abel
    change ContinuousAt (fun t => err t + (((p t y : Amb n) - e₀) + e₀) +
      tang (e₀ : Amb n) (z y)) 0 at hsum
    rwa [heq] at hsum
  have hec (y : angleSites X x Q) : ContinuousAt (fun t => (e t y : Amb n)) 0 :=
    (hV _).continuous.continuousAt
  have hgerm := good_integrand_germ X x Q E V 0 Z f hg.lawful hc hf.supp.2.1
    hu hKc hcap hec hqc hmargin
  obtain ⟨_, _, hedges⟩ := good_noise_tests X x Q E (V 0) Z hg.lawful hc
    hf.supp.2.1 hu hKc hcap hmargin
  let noise (y : G) : Amb n :=
    if hy : y ∈ angleSites X x Q then z ⟨y, hy⟩ else 0
  have hq (b : EdgeOf G) (hb : b ∈ E) : ‖X.T.diff (q 0) b‖ < 4 * X.u := by
    let y : angleSites X x Q := ⟨b.1, site_mem_angle X x Q hg.lawful hc
      (hf.supp.2.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hb)))⟩
    let y' : angleSites X x Q := ⟨X.T.tip b, site_mem_angle X x Q hg.lawful hc
      (hf.supp.2.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip hb)))⟩
    unfold Periods.diff at hedges ⊢
    change ‖(q 0 y' : Amb n) - q 0 y‖ < _
    rw [show q 0 y' = _ from sample_angle_eq X x Q (V 0) Z y',
      show q 0 y = _ from sample_angle_eq X x Q (V 0) Z y]
    exact (hedges b hb).trans (by linarith)
  have h := hsample X.T x Q E f q p e e₀ noise X.u N a A hu hu1 ha ha1
    (hA.trans (min_le_left _ _)) hsmall hf hq (fun y hy => by
      let y' : angleSites X x Q := ⟨y, site_mem_angle X x Q hg.lawful hc (hf.supp.2.1 hy)⟩
      have hn : noise y = z y' := dite_eq_left y'.property
      rw [hn]
      exact ⟨(hfields y').1, (hfields y').2.1, (hfields y').2.2, hchart y'⟩) hpred
  refine ⟨h.1.congr_of_eventuallyEq hgerm, fun j hj => ?_⟩
  rw [(hgerm.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h.2 j hj

end SigmaModel.Orbit

