module

public import SigmaModel.Proofs.Step.Orbit.NoiseGood
public import SigmaModel.Proofs.Step.Orbit.NoiseIntegral
public import SigmaModel.Proofs.Step.OrbitSupport.Rotation
public import SigmaModel.Defs.Step.OrbitAtZero
public import SigmaModel.Proofs.Step.FormalContraction.Adapted

/-! Integrate the removed-noise estimate for a single short key at any of the low
jet orders (L1853–L1857). -/

public section

namespace SigmaModel.Orbit

open MeasureTheory LiftFlatScore MovedLongAux OrbitDomination
open scoped Matrix

theorem noise_key_budget (n r : ℕ) (hr : 4 ≤ r) (hr₈ : r ≤ 8) :
    ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧
      ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
        (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
        (f : Config G n → 𝕜) (N S a K ε Cb Hload Hmax Mmoment : ℝ) (m : ℕ)
        (A : Fin m → G' → Skew n) (V : Config G' n) (e₀ : Sph n) {A₀ : ℕ → ℝ},
      X.g.IsRegular A₀ → X.T.IsCoarse X.g X.T' →
      0 < X.u → X.u ≤ 1 → 0 < X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      0 < X.eps → 0 ≤ X.p → X.eps * X.p ≤ 2 * X.u → 1 ≤ K →
      2 * X.u ≤ S → S ≤ δ → 0 ≤ ε → ε ≤ 1 → R * S ^ 2 / X.u ≤ ε →
      0 ≤ a → a ≤ 1 → X.T.IsTermAt r X.u x Q E f N → m ≤ r → m ≤ 3 →
      0 ≤ N → 0 ≤ Cb → 0 ≤ X.big → 0 ≤ X.b → 1 ≤ Hload → Hload ≤ Hmax →
      (∀ y, ContDiff ℝ 8 (fun t => (rotateSpins A t V y : Amb n))) →
      (∀ y : angleSites X x Q, ‖X.mu (meanState X x Q V) y‖ < 1) →
      (∀ y : angleSites X x Q,
        LiftFlatScore.JetAt r (fun t =>
          (X.predicted (meanState X x Q (rotateSpins A t V)) y : Amb n) - e₀) 0 S ∧
        LiftFlatScore.JetAt r (fun t => (X.parent (rotateSpins A t V) y : Amb n) - e₀) 0 S) →
      (∀ y ∈ X.T.sites E, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun t =>
          (X.predicted (meanState X x Q (rotateSpins A t V)) y : Amb n) -
            X.predicted (meanState X x Q (rotateSpins A t V)) x) 0‖ ≤
          min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8) * a ^ j / 4) →
      (∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ,
        ‖Z‖ ≤ X.p / (K * (n + 1 : ℕ)) →
        ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
          (∀ e : EdgeOf G, endWeight X.g X.T X.T' e Y ≠ 0 →
            ‖X.T.diff (movedSample X x Q V Z) e‖ < X.u / 8) ∧
          ∀ y ∈ X.sites {Y}, X.turnSq V (movedSample X x Q V Z) y <
            (X.Kc * X.u / 2) ^ 2) →
      let I := X.free (X.regionOf x Q) ∅ × Fin n
      let μ := X.noise n (X.regionOf x Q) ∅
      let W := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
      (∀ Z : I → ℝ, ‖iteratedFDeriv ℝ m (fun z => W z Z) 0‖ ≤
        Cb * X.big ^ 96 * X.b ^ 192 * Hload ^ 2032176 * (1 + ‖Z‖) ^ 3528 * N) →
      (∀ v : (I → ℝ) → ℝ, Integrable v μ →
        (∀ Z, v Z ≤ (2 * Cb * Hmax ^ 2032176) * X.big ^ 96 * X.b ^ 192 *
          (1 + ‖Z‖) ^ 3528 * N) →
        (∫ Z in {Z : I → ℝ | X.p / (K * (n + 1 : ℕ)) < ‖Z‖}, v Z ∂μ) ≤ ε * N) →
      (∫ Z : I → ℝ, 1 + ‖Z‖ ∂μ) ≤ Mmoment →
      X.eps * (n + 1 : ℕ) / X.u * Mmoment ≤ ε →
      let F := fun z => X.moved x Q E f Set.univ (rotateSpins A z V) - W z 0
      ContDiffAt ℝ r F 0 ∧
      ‖iteratedFDeriv ℝ m F 0 (fun i => Pi.single i 1)‖ ≤ (2 * C + 1) * N * ε := by
  classical
  obtain ⟨δ, C, R, hδ, hC, hR, hnoise⟩ := short_noise_budget n r hr
  refine ⟨δ, C, R, hδ, hC, hR, ?_⟩
  intro 𝕜 G G' _ _ _ X x Q E f N S a K ε Cb Hload Hmax Mmoment m A V e₀ A₀ hg hc
    hu hu1 hKc hcap heps hp hwindow hK h2u hS hε hε1 hsmall ha ha1 hf hm hm3
    hN hCb hbig hstrength hHload hHmax hV hμ hfields hpred hmarg I μ W henv htail hmoment hcoef F
  let B₀ := Cb * X.big ^ 96 * X.b ^ 192 * Hmax ^ 2032176 * N
  have henv₀ (Z : I → ℝ) :
      ‖iteratedFDeriv ℝ m (fun t => W t Z) 0‖ ≤ B₀ * (1 + ‖Z‖) ^ 3528 := by
    refine (henv Z).trans ?_
    calc
      _ ≤ Cb * X.big ^ 96 * X.b ^ 192 * Hmax ^ 2032176 * (1 + ‖Z‖) ^ 3528 * N := by
        gcongr
      _ = B₀ * (1 + ‖Z‖) ^ 3528 := mul_right_comm _ _ _
  have htail₀ (v : (I → ℝ) → ℝ) (hv : Integrable v μ)
      (hv' : ∀ Z, v Z ≤ 2 * B₀ * (1 + ‖Z‖) ^ 3528) :
      (∫ Z in {Z : I → ℝ | X.p / (K * (n + 1 : ℕ)) < ‖Z‖}, v Z ∂μ) ≤ ε * N := by
    apply htail v hv
    intro Z
    refine (hv' Z).trans_eq ?_
    change 2 * (Cb * X.big ^ 96 * X.b ^ 192 * Hmax ^ 2032176 * N) * (1 + ‖Z‖) ^ 3528 =
      2 * Cb * Hmax ^ 2032176 * X.big ^ 96 * X.b ^ 192 * (1 + ‖Z‖) ^ 3528 * N
    generalize X.big ^ 96 = u₁, X.b ^ 192 = u₂, Hmax ^ 2032176 = u₃, (1 + ‖Z‖) ^ 3528 = u₄
    ring
  have hgood (Z : I → ℝ) (hZ : ‖Z‖ ≤ X.p / (K * (n + 1 : ℕ))) :
      ‖iteratedFDeriv ℝ m (fun t => W t Z - W t 0) 0‖ ≤
        C * N * ε + C * N * (X.eps * (n + 1 : ℕ) / X.u) * (1 + ‖Z‖) :=
    hnoise X x Q E f N S a K ε m A V e₀ hg hc hu hu1 hKc hcap heps hp hwindow hK
      h2u hS hε hε1 hsmall ha ha1 hf hV hμ hfields hpred hmarg Z hZ m hm3
  have h := integrated_noise_key X x Q E f N V A hg hc hu (mul_pos hKc hu) hcap hf hm
    (fun y => (hV y).of_le (by exact_mod_cast hr₈)) 3528 B₀ (X.p / (K * (n + 1 : ℕ)))
    (C * N * ε) (C * N * (X.eps * (n + 1 : ℕ) / X.u)) Mmoment (ε * N)
    (by dsimp [B₀]; positivity) (by positivity) (by positivity) henv₀ hgood htail₀ hmoment
  refine ⟨h.1, h.2.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hcoef (show 0 ≤ C * N by positivity)]


theorem noise_orbit_eq_sum {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
    (X : StepOn 𝕜 n Lattice Lattice) (x : Lattice) (Q : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (f : Config Lattice n → 𝕜)
    (V : Config Lattice n) (A : Fin m → Lattice → Skew n) :
    (fun z => X.movedOrbit x Q E f (rotateSpins A z V) -
      X.orbitAtZero x Q E f (rotateSpins A z V)) =
      ∑ γ ∈ X.sym, fun z =>
        X.moved x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
          (fun q => f fun y => q (turnAt γ x y)) Set.univ (rotateSpins A z V) -
        X.movedIntegrand x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
          (fun q => f fun y => q (turnAt γ x y)) (rotateSpins A z V) 0 := by
  classical
  funext z
  simp [StepOn.movedOrbit, StepOn.orbitAtZero, Finset.sum_sub_distrib, Finset.sum_apply]

theorem noise_orbit_smooth {𝕜 : Type} [RCLike 𝕜] {n r m : ℕ}
    (X₀ : StepData) (x : Lattice) (Q : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (f : Config Lattice n → 𝕜)
    (N : ℝ) (V : Config Lattice n) (A : Fin m → Lattice → Skew n)
    {A₀ : ℕ → ℝ} (hg : X₀.g.IsRegular A₀) (hu : 0 < X₀.u) (hK : 0 < X₀.Kc * X₀.u)
    (hcap : 3 * X₀.Kc * X₀.u ≤ 1 / 8) (hf : Periods.plane.IsTermAt r X₀.u x Q E f N)
    (hV : ∀ Y, ContDiff ℝ r (fun z => (rotateSpins A z V Y : Amb n))) :
    let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
    ContDiffAt ℝ r (fun z => X.movedOrbit x Q E f (rotateSpins A z V) -
      X.orbitAtZero x Q E f (rotateSpins A z V)) 0 := by
  classical
  intro X
  let G (γ : Bool × Bool × Bool) := fun z =>
    X.moved x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
      (fun q => f fun y => q (turnAt γ x y)) Set.univ (rotateSpins A z V) -
    X.movedIntegrand x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
      (fun q => f fun y => q (turnAt γ x y)) (rotateSpins A z V) 0
  have he : (fun z => X.movedOrbit x Q E f (rotateSpins A z V) -
      X.orbitAtZero x Q E f (rotateSpins A z V)) = fun z => ∑ γ ∈ X.sym, G γ z := by
    rw [noise_orbit_eq_sum]
    funext z
    simp [G, Finset.sum_apply]
  rw [he]
  apply ContDiffAt.sum
  intro γ _
  exact (noise_difference_derivatives X x _ _ _ N V A hg
    (FormalContraction.plane_coarse X₀.g) hu hK hcap (OrbitSupport.turn_term hf γ) hV).1

theorem noise_first_moment_absorb (eps u p k M L : ℝ)
    (hu : 0 < u) (hp : 0 < p) (hk : 0 ≤ k) (hM : 0 ≤ M) (hL : 0 < L)
    (hwin : eps * p ≤ 2 * u) (hcost : 2 * k * M * L ^ 4 ≤ p) :
    eps * k / u * M ≤ L⁻¹ ^ 4 := by
  have he : eps / u ≤ 2 / p := (div_le_div_iff₀ hu hp).mpr hwin
  calc
    _ = eps / u * k * M := by ring
    _ ≤ 2 / p * k * M := by gcongr
    _ ≤ L⁻¹ ^ 4 := by
      rw [inv_pow, ← one_div]
      apply (le_div_iff₀ (pow_pos hL 4)).mpr
      have hh : 2 * k * M * L ^ 4 / p ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hcost)
      convert hh using 1
      ring

end SigmaModel.Orbit
