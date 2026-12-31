module

public import SigmaModel.Statements.Del.BallsSquare
import all SigmaModel.Proofs.Del.SliceBalls.Proof
import SigmaModel.Proofs.Del.SliceReduction.Proof

/-!
# `DelSquareBalls.proof` (l.del.balls, P2:L3915–3944)

The proof of `DelSliceBalls` uses the shape of the square only through its number of sites. So the estimate on
a fibre holds for every finite set `P`, with a constant depending on a bound for its number of sites. The private
lemmas of that proof are used through `import all`; its last part, the choice of the constants, is repeated in
`fibre_bound` with `P` in place of the square about a site (about 70 lines). The passage from the fibres to the
whole law is that of `DelProductBalls`.
-/

public section

namespace SigmaModel.DelSquareBalls

open Compact Del Grad Hist MeasureTheory Metric Set DelSliceBalls
open scoped ENNReal ContDiff

noncomputable section

/-- The estimate on one fibre for a set with at most `size` sites. -/
private theorem fibre_bound (t : Tests) (ht : t.Valid) (C rate : ℝ) (hC : 0 < C) (ψ : ℝ → ℝ)
    (hψ : InsertionCutoff ψ) (D s : ℝ) (hD : 1 ≤ D) (hs : 1 ≤ s) (frame : Sph 3 → Sph 3)
    (hf : Del.IsFrame frame) (eps δ length : ℝ) (N size : ℕ) (heps : 0 < eps) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], 100000 * (D * s + 1) < R →
    ∀ (b : ℝ) (U : Spins R 3 → ℝ), 1 ≤ b → IsRegularEnergy t.τ C rate U →
      0 < compactZ t b U → IsProbabilityMeasure (compactLaw t b U) →
    ∀ P : Finset (Site R R), P.card ≤ size → ∀ faces : Finset (Site R R),
      (∀ p ∈ faces, testSquare D s p ⊆ P) →
    ∀ (e : Spins R 3) (ν : Measure (Spins R 3 × Spins R 3)),
      ν.map Prod.fst ≤ sliceLaw t b U P e → ν.map Prod.snd ≤ sliceLaw t b U P e →
      (∀ᵐ z ∂ν, agreesOff P e z.1 ∧ agreesOff P e z.2) →
      (∀ᵐ z ∂ν, BallPath t P faces U ψ D s frame eps δ length N z.1 z.2) →
      ∀ f : Spins R 3 → ℂ, Measurable f → boundedTest f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)) →
        pairCost f ν ≤ ENNReal.ofReal (B * Real.exp (7 * eps * b)) *
          ((∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂sliceLaw t b U P e) +
            ENNReal.ofReal (Real.exp (-4 * Real.pi * b)) *
              insertionCostOn ψ D s frame (baseSite D s) (sliceLaw t b U P e) f faces) := by
  obtain ⟨r, hr, hr₁, hrδ, hosc⟩ := exists_energy_radius t ht hC heps hδ size
  obtain ⟨c, hc₀, hc₁, hcap⟩ := product_ball_mass size (r := r / 2) (by positivity) (by linarith)
  obtain ⟨Cp, hCp, hp⟩ := local_variance size hr hr₁
  obtain ⟨k, hk₀, hk₁, hj⟩ := uniform_jump_average hψ hD hs hr size
  obtain ⟨M, _, hcover⟩ := fibre_cover size (r := r / 3) (by positivity)
  let K := Nat.ceil (length / (r / 2)) + 1
  have hK : 0 < K := by dsimp [K]; omega
  have hKl : length ≤ (K : ℝ) * (r / 2) :=
    (div_le_iff₀ (by positivity : 0 < r / 2)).mp
      ((Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith))
  let a := ENNReal.ofReal (2 * Cp)
  let C₀ := coverConstant N K M a c k
  have hfin : 1 + C₀ ≠ ⊤ := by
    unfold C₀ coverConstant pathConstant a
    have hc := ENNReal.inv_ne_top.mpr hc₀
    have hk := ENNReal.inv_ne_top.mpr hk₀
    finiteness
  have hpos : 0 < (1 + C₀ : ℝ≥0∞) := one_pos.trans_le le_self_add
  let B := (1 + C₀).toReal
  have hB : 0 < B := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨B, hB, ?_⟩
  intro R _ _ hside b U hb hU hZ _ P hP faces hfaces e ν hfst hsnd hext hpaths f hfm hfb hfs
  let F : FibreBounds R :=
    { tests := t
      b := b
      U := U
      patch := P
      exterior := e
      f := f
      eps := eps
      δ := δ
      r := r
      cap := c
      poincare := a
      b_nonneg := by linarith
      eps_pos := heps
      r_pos := hr
      r_small := by linarith
      Z_pos := hZ
      cap_ne_zero := hc₀
      cap_ne_top := hc₁
      f_meas := hfm
      oscillation := fun q v => hosc R U rate hU P q v hP
      ball_mass := fun q hq => by
        rw [area_ball_eq hq]
        exact hcap P (by simpa) _
      ball_variance := fun q hq hm => by
        exact hp R P hP e q t.τ hq (fun v _ hv =>
          (hm v ((dist_comm _ _).trans_lt (hv.trans_lt (by linarith)))).1) f hfm hfb hfs }
  obtain ⟨S, hS, hcS⟩ := hcover R P hP e
  have hjF := hj R hside F rfl hP frame hf faces hfaces
  have hbound := fibre_final F (K := K) S hS hcS ν hfst hsnd hext hpaths
    (fun q v hq hqv => fibre_path_bound F hK hKl hjF hq hqv)
  refine hbound.trans ?_
  have hBof : ENNReal.ofReal B = 1 + C₀ := ENNReal.ofReal_toReal hfin
  rw [ENNReal.ofReal_mul hB.le, hBof, mul_assoc]
  have heq : F.expFactor (-4 * Real.pi) = ENNReal.ofReal (Real.exp (-4 * Real.pi * b)) := by
    unfold FibreBounds.expFactor
    congr 2
    change b * (-4 * Real.pi) = _
    ring
  rw [← heq]
  change C₀ * (F.expFactor (7 * eps) * _) ≤ (1 + C₀) *
    (ENNReal.ofReal (Real.exp (7 * eps * b)) * _)
  rw [show (7 * eps * b) = b * (7 * eps) by ring]
  exact mul_le_mul_left le_add_self _


/-- l.del.balls for every finite set `P` with at most `size` sites. -/
theorem of_card (t : Tests) (ht : t.Valid) (C rate : ℝ) (hC : 0 < C) (hr : 0 < rate) (ψ : ℝ → ℝ)
    (hψ : InsertionCutoff ψ) (D s : ℝ) (hD : 1 ≤ D) (hs : 1 ≤ s) (frame : Sph 3 → Sph 3)
    (hf : Del.IsFrame frame) (eps δ length : ℝ) (N size : ℕ) (heps : 0 < eps) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], 100000 * (D * s + 1) < R →
    ∀ (b : ℝ) (U : Spins R 3 → ℝ), 1 ≤ b → IsRegularEnergy t.τ C rate U →
      0 < compactZ t b U → IsProbabilityMeasure (compactLaw t b U) →
    ∀ P : Finset (Site R R), P.card ≤ size → ∀ faces : Finset (Site R R),
      (∀ p ∈ faces, testSquare D s p ⊆ P) →
    ∀ pair : Measure (Spins R 3 × Spins R 3),
      pair.map Prod.fst ≤ compactLaw t b U → pair.map Prod.snd ≤ compactLaw t b U →
      (∀ᵐ z ∂pair, BallPath t P faces U ψ D s frame eps δ length N z.1 z.2) →
      ∀ f : Spins R 3 → ℂ, Measurable f → boundedTest f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)) →
        pairCost f pair ≤ ENNReal.ofReal (B * Real.exp (7 * eps * b)) *
          ((∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂compactLaw t b U) +
            ENNReal.ofReal (Real.exp (-4 * Real.pi * b)) *
              insertionCostOn ψ D s frame (baseSite D s) (compactLaw t b U) f faces) := by
  obtain ⟨B, hB, est⟩ := fibre_bound t ht C rate hC ψ hψ D s hD hs frame hf eps δ length N size heps hδ
  refine ⟨B, hB, ?_⟩
  intro R hR _ hside b U hb hU hZ hprob P hP faces hfaces pair h₁ h₂ hpath f hfm hfb hfs
  obtain ⟨S, hSae, hSm, hSpath⟩ := hpath.exists_measurable_mem
  have hag : ∀ᵐ z ∂pair, agreesOff P z.1 z.2 := by
    filter_upwards [hSae] with z hz
    obtain ⟨m, _, v, len, _, hlast, _, _, hv, _⟩ := hSpath z hz
    have h := (hv (Fin.last m)).1
    rwa [hlast] at h
  have key := DelSliceReduction.proof t ht C rate hC hr ψ hψ D s hD hs frame hf R hR hside b U hb hU hZ
    hprob P faces hfaces pair h₁ h₂ hag S hSm hSae f hfm hfb hfs
    (ENNReal.ofReal (B * Real.exp (7 * eps * b)))
    (ENNReal.ofReal (B * Real.exp (7 * eps * b)) * ENNReal.ofReal (Real.exp (-4 * Real.pi * b))) ?_
  · rw [mul_add, ← mul_assoc]
    exact key
  intro e ν hν₁ hν₂ hν
  have h := est R hR hside b U hb hU hZ hprob P hP faces hfaces e ν hν₁ hν₂
    (hν.mono fun _ h => h.2) (hν.mono fun z h => hSpath z h.1) f hfm hfb hfs
  rwa [mul_add, ← mul_assoc] at h

/-- A square has at most `side²` sites. -/
theorem card_square_le {t w : ℕ} (a : Site t w) (side : ℕ) : (square a side).card ≤ side ^ 2 := by
  unfold square
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_product, Finset.card_range, pow_two]

end

end SigmaModel.DelSquareBalls

namespace SigmaModel

theorem DelSquareBalls.proof : DelSquareBalls.Stmt := by
  intro t ht C rate hC hr ψ hψ D s hD hs frame hf eps δ length N side heps hδ _
  obtain ⟨B, hB, h⟩ :=
    of_card t ht C rate hC hr ψ hψ D s hD hs frame hf eps δ length N (side ^ 2) heps hδ
  exact ⟨B, hB, fun R hR _ hside b U hb hU hZ hprob corner faces hfaces =>
    h R hR hside b U hb hU hZ hprob _ (card_square_le corner side) faces hfaces⟩

end SigmaModel
