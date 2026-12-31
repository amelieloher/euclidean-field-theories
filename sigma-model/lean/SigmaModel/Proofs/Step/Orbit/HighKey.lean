module

public import SigmaModel.Proofs.Step.Orbit.HighIntegrand
public import SigmaModel.Proofs.Step.Orbit.RelativePrediction
public import SigmaModel.Proofs.Step.Orbit.AbsolutePrediction
public import SigmaModel.Proofs.Step.Orbit.AngleField
public import SigmaModel.Proofs.Step.Orbit.PlaneRegular

/-! The short moved term's good-noise bound with relative predictor estimates
(L1831–L1840, L1866–L1868). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore MovedLongAux OrbitDomination OrbitSupport ObsLoads
open scoped Matrix

theorem good_key (n r : ℕ) (hr : r ≤ 8) (c B B' : ℝ)
    (hc : 0 < c) (hB : 0 < B) (hB' : 0 ≤ B') :
    ∃ C Caxis Cclose Crel δ K : ℝ,
      0 < C ∧ 0 < Caxis ∧ 1 ≤ Cclose ∧ 1 ≤ Crel ∧ 0 < δ ∧ 0 < K ∧
      ∀ {𝕜 : Type} [RCLike 𝕜] (X₀ : StepData) (x : Lattice) (Q : Finset Lattice)
        (E : Finset (EdgeOf Lattice)) (f : Config Lattice n → 𝕜)
        (N ρ : ℝ) (m : ℕ) (A : Fin m → Lattice → Skew n) (V : Config Lattice n)
        {A₀ : ℕ → ℝ},
      let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
      let d := 3 * X₀.big
      let a := Caxis / X₀.g.side
      let S := (Cclose + X₀.Kc) * X₀.big ^ 8 * X₀.u
      X₀.g.IsRegular A₀ → 1 ≤ X₀.big → (X₀.M' : ℝ) ≤ X₀.big →
      0 < X₀.u → X₀.u ≤ X₀.u' → X₀.u' ≤ 2 * X₀.u → 0 < X₀.Kc →
      3 * X₀.Kc * X₀.u ≤ 1 / 8 → 0 ≤ ρ → Caxis ≤ X₀.g.side →
      X₀.u' * d ^ 8 ≤ 1 → ρ * d ^ 64 ≤ X₀.u →
      S ≤ δ → K * S ^ 2 ≤ X₀.u * a ^ r / 4 →
      Crel * d ^ 64 * (X₀.u' ^ 2 + ρ) ≤ X₀.u * a ^ r / 8 →
      4 ≤ m → m ≤ r → Periods.plane.IsTermAt r X₀.u x Q E f N →
      (∀ b ∈ Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X₀.g.index x)),
        ‖Periods.plane.diff V b‖ < 4 * X₀.u') →
      (∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X₀.u' * (1 + (Periods.plane.graphDist Y (X₀.g.index x) : ℝ)) ^ 8 * ‖v‖) →
      (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ (x : Lattice) (T : Finset Lattice),
        ∑ Y ∈ T, Real.exp (c * (X₀.g.centreDist x Y / X₀.g.side)) *
          |latticeDiff ds (fun x => X₀.O.pred x Y) x| ≤ B / (X₀.g.side : ℝ) ^ ds.length) →
      (∀ y k, Summable fun Y => |X₀.O.pred y Y| *
        (1 + (Periods.plane.graphDist Y (X₀.g.index y) : ℝ)) ^ k) →
      (∀ y k, k ≤ 64 → (∑' Y, |X₀.O.pred y Y| *
        (1 + (Periods.plane.graphDist Y (X₀.g.index y) : ℝ)) ^ k) ≤ B') →
      (∀ y : angleSites X x Q, PolynomialJetAt Periods.plane (X₀.g.index y) 8 X₀.u'
        (fun U => (X.predicted (meanState X x Q U) y : Amb n) -
          ∑' Y, X₀.O.pred y Y • (U Y : Amb n)) V ρ) →
      (∀ y : angleSites X x Q,
        euclNorm (X₀.g.index y - X₀.g.index x) ≤ (X₀.M' : ℝ) - 1) →
      (∀ y ∈ Periods.plane.sites E, X₀.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 ≤ 1) →
      (∀ y : angleSites X x Q, X.turnSq V (movedSample X x Q V 0) y <
        (X₀.Kc * X₀.u / 2) ^ 2) →
      ∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ,
      (∀ y : angleSites X x Q,
        ‖X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)‖ ≤
          2 * X₀.u) →
      (∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
        (∀ e : EdgeOf Lattice, endWeight X.g X.T X.T' e Y ≠ 0 →
          ‖X.T.diff (movedSample X x Q V Z) e‖ < X₀.u / 8) ∧
        ∀ y ∈ X.sites {Y}, X.turnSq V (movedSample X x Q V Z) y <
          (X₀.Kc * X₀.u / 2) ^ 2) →
      ‖iteratedFDeriv ℝ m
        (fun t => X.movedIntegrand x Q E f (rotateSpins A t V) Z) 0‖ ≤
          C / (X₀.g.side : ℝ) ^ 4 * N := by
  classical
  obtain ⟨δ, Cg, K, hδ, hCg, hK, hsample⟩ := high_integrand_budget n r
  obtain ⟨Cr, hCr, hrel⟩ := relative_prediction_orders n c B B' hc hB hB'
  obtain ⟨Cp, hCp, hp⟩ := prediction_absolute n B' hB'
  obtain ⟨Ct, hCt, hspin⟩ := FarPrediction.rotated_spin_bound n 8
  let D := 16 * Cr
  let Cclose := 20 + 2 * 3 ^ 8 * (Cp + (8 * Ct) ^ 8)
  have hD : 0 < D := by dsimp [D]; positivity
  have hterm : 0 ≤ (2 : ℝ) * 3 ^ 8 * (Cp + (8 * Ct) ^ 8) := by positivity
  have hclose : 1 ≤ Cclose := by dsimp [Cclose]; linarith
  refine ⟨Cg * D ^ 4, D, Cclose, Cr, δ, K, by positivity, hD, hclose, hCr, hδ, hK, ?_⟩
  intro 𝕜 _ X₀ x Q E f N ρ m A V A₀ X d a S hg hbig hM hu huu' hu'u hKc hcap hρ
    hside hd8 hρd hS hsmall hrerr hm₄ hm hf hV hA hrow hs hb hfar hregion hfine hzero
    Z hnoise hmargin
  let U := fun t => rotateSpins A t V
  let p := fun t y => X.predicted (meanState X x Q (U t)) y
  let t : ℝ := X₀.u'
  have ht : 0 < t := hu.trans_le huu'
  have hdd : 1 ≤ d := by dsimp [d]; linarith
  have ha : 0 < a := div_pos hD (by exact_mod_cast hg.lawful.side_pos)
  have ha1 : a ≤ 1 := (div_le_one (by exact_mod_cast hg.lawful.side_pos)).mpr hside
  have hu1 : X₀.u ≤ 1 := huu'.trans ((le_mul_of_one_le_right ht.le (one_le_pow₀ hdd)).trans hd8)
  have hV₀ : U 0 = V := ExpLogTuples.rotate_zero A V
  have hco := FormalContraction.plane_coarse X₀.g
  have hU (y : Lattice) := (hspin A V y).1
  have hd (y : angleSites X x Q) :
      1 + (Periods.plane.graphDist (X₀.g.index y) (X₀.g.index x) : ℝ) ≤ d := by
    rw [graphDist_symm, plane_graphDist]
    have hd' := ExpLocalTerms.stepNorm_le_two (X₀.g.index y - X₀.g.index x)
    dsimp [d]
    linarith [hregion y]
  have hμ (y : angleSites X x Q) : ‖X.mu (meanState X x Q (U 0)) y‖ < 1 := by
    rw [hV₀]
    exact mean_small_of_margin X x Q V y hu hKc hcap (hzero y)
  have hP (y : angleSites X x Q) :=
    hp Periods.plane (X₀.O.pred y) (X₀.g.index x) (X₀.g.index y) t ρ d m A V
      (fun U => (X.predicted (meanState X x Q U) y : Amb n)) ht.le hρ (hm.trans hr)
      hdd (hd y) hd8 (hρd.trans huu') (hs y) (hb y) hA (hfar y)
  have hS0 : 2 * X₀.u ≤ S := by
    dsimp [S]
    have hC : 2 ≤ Cclose := by
      dsimp [Cclose]
      linarith [hterm]
    calc
      _ ≤ (Cclose + X₀.Kc) * 1 * X₀.u := by gcongr; linarith
      _ ≤ _ := by gcongr; exact one_le_pow₀ hbig
  have hfield (y : angleSites X x Q) := angle_field_jets (𝕜 := 𝕜) X₀ x Q V A S hu hKc
    hV y (hregion y) ?_ (hzero y) ((hU _).contDiffAt.of_le (by exact_mod_cast hr))
    ((hP y).1.of_le (by exact_mod_cast hr)) (fun j hj hjp => ?_) (fun j hj hjp => ?_)
  · have hx := hf.supp.1
    let x' : angleSites X x Q := ⟨x, site_mem_angle X x Q hg.lawful hco (hf.supp.2.1 hx)⟩
    have hrel' (y : Lattice) (hy : y ∈ Periods.plane.sites E) :=
      hrel X₀.g hg.lawful X₀.O.pred hrow x y m (hm.trans hr) t d ρ ht.le hdd hρ hd8
        (hd ⟨y, site_mem_angle X x Q hg.lawful hco (hf.supp.2.1 hy)⟩) A V
        (fun U z => (X.predicted (meanState X x Q U) z : Amb n)) hA
        (fun z _ => hs z) (fun z _ => hb z) (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz
          · subst z
            exact hfar x'
          · subst z
            exact hfar ⟨y, site_mem_angle X x Q hg.lawful hco (hf.supp.2.1 hy)⟩)
    have hrelative (y : Lattice) (hy : y ∈ Periods.plane.sites E) (j : ℕ) (hj : j ≤ r)
        (hjp : 0 < j) :
        ‖iteratedFDeriv ℝ j (fun t => (p t y : Amb n) - p t x) 0‖ ≤
          min 1 (X₀.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8) * a ^ j / 4 := by
      rw [min_eq_right (hfine y hy)]
      have hw : X₀.u ≤ X₀.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 :=
        le_mul_of_one_le_right hu.le (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      have hscale : X₀.u * a ^ r / 8 ≤
          X₀.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 * a ^ j / 8 := by
        exact div_le_div_of_nonneg_right (mul_le_mul hw
          (pow_le_pow_of_le_one ha.le ha1 hj) (by positivity) (hu.le.trans hw)) (by norm_num)
      by_cases h1 : j = 1
      · subst j
        have he := (hrel' y hy).2.1
        have herr : Cr * d ^ 64 * ρ ≤ X₀.u * a ^ r / 8 := by
          refine le_trans ?_ hrerr
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
        have hlead : Cr * t * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 / X₀.g.side ≤
            X₀.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 * a / 8 := by
          dsimp [a, D, t]
          calc
            _ ≤ Cr * (2 * X₀.u) * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 /
                X₀.g.side := by gcongr
            _ = _ := by ring
        exact he.trans (by rw [pow_one] at hscale ⊢; linarith [hlead, herr.trans hscale])
      · refine ((hrel' y hy).2.2 j (hj.trans hr) (by omega)).trans ?_
        change Cr * d ^ 64 * (X₀.u' ^ 2 + ρ) ≤ _
        linarith only [hrerr.trans hscale, show 0 ≤ X₀.u *
          (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 * a ^ j by positivity]
    have hgood := hsample X x Q E f N a S U (V (X₀.g.index x)) Z hg hco
      hu hu1 hKc hcap ha ha1 hS hsmall hf hU hμ
      (fun y => ⟨(hfield y).2, (hfield y).1, (hnoise y).trans hS0⟩) hrelative
      (by rw [hV₀]; exact hmargin)
    have hN : 0 ≤ N := (norm_nonneg _).trans
      (Tools.jetLe_value hf.bound.2 hu (fun _ => V (X₀.g.index x))
        (by intro b _; simp [Periods.diff, hu]))
    refine (hgood.2 m hm).trans ?_
    calc
      _ ≤ Cg * N * a ^ 4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ha.le ha1 hm₄) (by positivity)
      _ = _ := by dsimp [a]; ring
  · have hnorm := ExpLocalTerms.stepNorm_le_two (X₀.g.index y - X₀.g.index x)
    have hstep : (stepNorm (X₀.g.index y - X₀.g.index x) : ℝ) ≤ 2 * X₀.big := by
      linarith [hregion y]
    have hpower : X₀.big ≤ X₀.big ^ 8 := le_self_pow₀ hbig (by norm_num)
    dsimp [S]
    have hh : 4 * X₀.u' * stepNorm (X₀.g.index y - X₀.g.index x) ≤
        16 * X₀.big ^ 8 * X₀.u := by
      calc
        _ ≤ 4 * (2 * X₀.u) * (2 * X₀.big) := by gcongr
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hpower hu.le]
    dsimp [Cclose]
    linarith only [hh, mul_nonneg (show 0 ≤ X₀.Kc * X₀.u by positivity)
      (sub_nonneg.mpr (one_le_pow₀ hbig : 1 ≤ X₀.big ^ 8)),
      mul_nonneg (show 0 ≤ 2 * 3 ^ 8 * (Cp + (8 * Ct) ^ 8) by positivity)
        (show 0 ≤ X₀.big ^ 8 * X₀.u by positivity),
      show 0 ≤ X₀.big ^ 8 * X₀.u by positivity, show 0 ≤ X₀.Kc * X₀.u by positivity]
  · have hw : 0 ≤ t * d ^ 8 := by positivity
    have h := (hspin A V (X₀.g.index y)).2 (t * d ^ 8) hw
      (fun i v => (hA i _ v).trans (by gcongr; exact hd y)) 0 j (hj.trans hr)
    have hc : (Ct * (m : ℝ)) ^ j ≤ (8 * Ct) ^ 8 := by
      have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm.trans hr
      have hh : Ct * (m : ℝ) ≤ 8 * Ct := by
        rw [mul_comm 8]
        exact mul_le_mul_of_nonneg_left hm' (by positivity)
      exact (pow_le_pow_left₀ (by positivity) hh j).trans
        (pow_le_pow_right₀ (by linarith) (hj.trans hr))
    have hh : (t * d ^ 8) ^ j ≤ t * d ^ 8 := by
      simpa using pow_le_pow_of_le_one hw hd8 hjp
    refine h.trans ?_
    rw [mul_pow]
    refine (mul_le_mul hc hh (by positivity) (by positivity)).trans ?_
    dsimp [t, d, S, Cclose]
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hu'u
      (show 0 ≤ (8 * Ct) ^ 8 * 3 ^ 8 * X₀.big ^ 8 by positivity),
      show 0 ≤ Cp * 3 ^ 8 * X₀.big ^ 8 * X₀.u by positivity,
      show 0 ≤ 20 * X₀.big ^ 8 * X₀.u by positivity,
      show 0 ≤ X₀.Kc * X₀.big ^ 8 * X₀.u by positivity]
  · refine ((hP y).2 j (hj.trans hr) hjp).trans ?_
    dsimp [S, Cclose, t, d]
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hu'u
      (show 0 ≤ Cp * 3 ^ 8 * X₀.big ^ 8 by positivity),
      show 0 ≤ (8 * Ct) ^ 8 * 3 ^ 8 * X₀.big ^ 8 * X₀.u by positivity,
      show 0 ≤ 20 * X₀.big ^ 8 * X₀.u by positivity,
      show 0 ≤ X₀.Kc * X₀.big ^ 8 * X₀.u by positivity]

end SigmaModel.Orbit


