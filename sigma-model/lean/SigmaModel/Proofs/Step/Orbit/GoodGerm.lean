module

public import SigmaModel.Proofs.Step.Long.GoodNoise

/-! The integrand has the germ of the old term on the small-noise event (L1820,
L1842 and L1866). -/

public section

namespace SigmaModel.Orbit

open Filter OrbitDomination MovedLongAux
open scoped Topology

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] {n : ℕ} (X : StepOn 𝕜 n G G')
  (x : G) (Q : Finset G) (E : Finset (EdgeOf G))

/-- When the angle and graph margins are strict, both cutoffs are locally constant one. -/
theorem good_integrand_germ (V : D → Config G' n) (a : D)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) (f : Config G n → 𝕜)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hE : X.T.sites E ⊆ Q)
    (hu : 0 < X.u) (hK : 0 < X.Kc) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hV : ∀ y : angleSites X x Q, ContinuousAt (fun z => (X.parent (V z) y : Amb n)) a)
    (hq : ∀ y : angleSites X x Q,
      ContinuousAt (fun z => (movedSample X x Q (V z) Z y : Amb n)) a)
    (hmargin : ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
      (∀ e : EdgeOf G, endWeight X.g X.T X.T' e Y ≠ 0 →
        ‖X.T.diff (movedSample X x Q (V a) Z) e‖ < X.u / 8) ∧
      ∀ y ∈ X.sites {Y}, X.turnSq (V a) (movedSample X x Q (V a) Z) y <
        (X.Kc * X.u / 2) ^ 2) :
    (fun z => X.movedIntegrand x Q E f (V z) Z) =ᶠ[𝓝 a]
      fun z => f (movedSample X x Q (V z) Z) := by
  classical
  obtain ⟨_, hangle, hgraph⟩ := good_noise_tests X x Q E (V a) Z hg hc hE
    hu hK hcap hmargin
  have ha (y : angleSites X x Q) :
      ‖(movedSample X x Q (V a) Z y : Amb n) - X.parent (V a) y‖ <
        2 * X.Kc * X.u := by
    rw [sample_angle_eq X x Q (V a) Z y]
    exact hangle y
  have he (e : EdgeOf G) (he : e ∈ E) :
      ‖X.T.diff (movedSample X x Q (V a) Z) e‖ < X.u / 2 := by
    let y : angleSites X x Q :=
      ⟨e.1, site_mem_angle X x Q hg hc
        (hE (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)))⟩
    let y' : angleSites X x Q :=
      ⟨X.T.tip e, site_mem_angle X x Q hg hc
        (hE (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he)))⟩
    unfold Periods.diff at hgraph ⊢
    change ‖(movedSample X x Q (V a) Z y' : Amb n) -
      movedSample X x Q (V a) Z y‖ < _
    rw [sample_angle_eq X x Q (V a) Z y, sample_angle_eq X x Q (V a) Z y']
    exact hgraph e he
  have ht (y : angleSites X x Q) :=
    ((hq y).sub (hV y)).norm.eventually_lt continuousAt_const (ha y)
  have hb : ∀ᶠ z in 𝓝 a, ∀ e ∈ E,
      ‖X.T.diff (movedSample X x Q (V z) Z) e‖ < X.u / 2 := by
    apply (eventually_all_finset E).mpr
    intro e hmem
    let y : angleSites X x Q :=
      ⟨e.1, site_mem_angle X x Q hg hc
        (hE (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hmem)))⟩
    let y' : angleSites X x Q :=
      ⟨X.T.tip e, site_mem_angle X x Q hg hc
        (hE (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip hmem)))⟩
    exact ((hq y').sub (hq y)).norm.eventually_lt continuousAt_const (he e hmem)
  filter_upwards [eventually_all.mpr ht, hb] with z hza hzb
  let s : StepState n G G' := ⟨X.regionOf x Q, ∅, V z, movedSample X x Q (V z) Z⟩
  have hatt : X.att s (X.placeOf x Q) = 1 := by
    change (∏ y ∈ angleSites X x Q, X.cutB (X.turnSq (V z) s.q y)) = _
    apply Finset.prod_eq_one
    intro y hy
    unfold StepOn.cutB StepOn.turnSq
    exact cutoff_one (by nlinarith [sq_pos_of_pos (mul_pos hK hu)])
      (pow_le_pow_left₀ (norm_nonneg _) (hza ⟨y, hy⟩).le _)
  have hgmask : X.graphMask s E = 1 := by
    rw [graphMask_empty]
    apply Finset.prod_eq_one
    intro e he
    exact cutoff_one (by nlinarith [sq_pos_of_pos hu])
      (pow_le_pow_left₀ (norm_nonneg _) (hzb e he).le _)
  change ((X.att s (X.placeOf x Q) * X.graphMask s E : ℝ) : 𝕜) * f s.q = _
  simp [hatt, hgmask, s]

end SigmaModel.Orbit
