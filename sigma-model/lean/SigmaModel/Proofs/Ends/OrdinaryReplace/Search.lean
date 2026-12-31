module

public import SigmaModel.Defs.Ends.Selection
public import SigmaModel.Proofs.Replace.Compare.Geometry

/-!
# u.cpt.ordinary-replace: the doubled-chord search (P2:L1671)

Starting at a bond, one passes to a chord of more than twice the size inside the
square of radius `50 u^(-5/4)` until none exists. The chords are bounded, so the
search ends, and the geometric series bounds the travel by `200 u^(-5/4)`.
-/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.Replace.Compare
open SigmaModel.Bg.PathGeometry

namespace SigmaModel.CompactOrdinaryReplace

variable {R : ℕ} [NeZero R]

/-- A bound of the weighted sums bounds every chord. -/
theorem chord_le_of_weighted {rate T : ℝ} (hT : 0 < T) {q : Config (Site R R) 3}
    (hq : Ecut rate q ≤ 6 * T) (e : Bond R) : chord q e ≤ (8 * T) ^ (1 / p) := by
  have hp0 : (0:ℝ) < p := by norm_num [p]
  have hdist : bondDistance e.1 e = 0 := by simp [bondDistance, siteDist]
  have h1 : chord q e ^ p ≤ weightedEnergy rate q e.1 := by
    unfold weightedEnergy
    have h := Finset.single_le_sum
      (f := fun f : Bond R => Real.exp (-rate * bondDistance e.1 f) * chord q f ^ p)
      (fun f _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ e)
    simpa [hdist] using h
  have h2 : weightedEnergy rate q e.1 ≤ Ecut rate q :=
    le_ciSup (Finite.bddAbove_range _) e.1
  have h0 : 0 ≤ chord q e := norm_nonneg _
  calc chord q e = (chord q e ^ p) ^ (1 / p) := by
        rw [one_div, Real.rpow_rpow_inv h0 hp0.ne']
    _ ≤ (8 * T) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h0 _) (by linarith) (by positivity)

/-- The doubled-chord search, P2:L1671. The bond `g` has no chord larger than twice
its own in the square of radius `50 u^(-5/4)` about its end `z`. -/
theorem search_aux {q : Config (Site R R) 3} {B : ℝ} (hB : ∀ e, chord q e ≤ B) (n : ℕ) :
    ∀ (y : Site R R) (f : Bond R), f.1 = y ∨ f.tip = y → 0 < chord q f →
      B < 2 ^ n * chord q f →
      ∃ z : Site R R, ∃ g : Bond R, (g.1 = z ∨ g.tip = z) ∧ chord q f ≤ chord q g ∧
        (siteDist y z : ℝ) ≤ 200 * chord q f ^ (-5 / 4 : ℝ) ∧
        ∀ h ∈ insideBonds (ball z (radius (50 * chord q g ^ (-5 / 4 : ℝ)))),
          chord q h ≤ 2 * chord q g := by
  induction n with
  | zero =>
    intro y f _ _ hlt
    rw [pow_zero, one_mul] at hlt
    exact absurd (hB f) (not_le.mpr hlt)
  | succ n ih =>
    intro y f hf hu hlt
    set u := chord q f with hudef
    have hpow : 0 ≤ u ^ (-5 / 4 : ℝ) := Real.rpow_nonneg hu.le _
    by_cases hloc : ∀ h ∈ insideBonds (ball y (radius (50 * u ^ (-5 / 4 : ℝ)))),
        chord q h ≤ 2 * u
    · refine ⟨y, f, hf, le_rfl, ?_, hloc⟩
      rw [(dist_zero_iff y y).mpr rfl, Nat.cast_zero]
      positivity
    push Not at hloc
    obtain ⟨h, hh, hbig⟩ := hloc
    have hh1 : h.1 ∈ ball y (radius (50 * u ^ (-5 / 4 : ℝ))) := by
      simp only [insideBonds, Finset.mem_filter, Finset.mem_product] at hh
      exact hh.1.1
    have hstep : (siteDist y h.1 : ℝ) ≤ 100 * u ^ (-5 / 4 : ℝ) := by
      have h1 : (siteDist y h.1 : ℝ) ≤ 2 * (radius (50 * u ^ (-5 / 4 : ℝ)) : ℝ) := by
        exact_mod_cast siteDist_of_mem_ball hh1
      have h2 : (radius (50 * u ^ (-5 / 4 : ℝ)) : ℝ) ≤ 50 * u ^ (-5 / 4 : ℝ) :=
        Nat.floor_le (by positivity)
      linarith
    have hv : 0 < chord q h := by linarith
    have hlt' : B < 2 ^ n * chord q h := by
      refine hlt.trans_le ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbig.le (by positivity)
    obtain ⟨z, g, hg, hle, hdist, hgloc⟩ := ih h.1 h (Or.inl rfl) hv hlt'
    have hhalf : chord q h ^ (-5 / 4 : ℝ) ≤ u ^ (-5 / 4 : ℝ) / 2 := by
      have h1 : chord q h ^ (-5 / 4 : ℝ) ≤ (2 * u) ^ (-5 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbig.le (by norm_num)
      have h2 : (2 : ℝ) ^ (-5 / 4 : ℝ) ≤ 1 / 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (x := 2) (y := -5 / 4) (z := -1)
          (by norm_num) (by norm_num)
        rwa [Real.rpow_neg_one, ← one_div] at h
      rw [Real.mul_rpow (by norm_num) hu.le] at h1
      have h3 := mul_le_mul_of_nonneg_right h2 hpow
      linarith
    refine ⟨z, g, hg, by linarith, ?_, hgloc⟩
    have htri : (siteDist y z : ℝ) ≤ siteDist y h.1 + siteDist h.1 z := by
      exact_mod_cast dist_triangle y h.1 z
    linarith

/-- The search from a bond with positive chord, when all chords are bounded. -/
theorem search {q : Config (Site R R) 3} {B : ℝ} (hB : ∀ e, chord q e ≤ B)
    {y : Site R R} {f : Bond R} (hf : f.1 = y ∨ f.tip = y) (hu : 0 < chord q f) :
    ∃ z : Site R R, ∃ g : Bond R, (g.1 = z ∨ g.tip = z) ∧ chord q f ≤ chord q g ∧
      (siteDist y z : ℝ) ≤ 200 * chord q f ^ (-5 / 4 : ℝ) ∧
      ∀ h ∈ insideBonds (ball z (radius (50 * chord q g ^ (-5 / 4 : ℝ)))),
        chord q h ≤ 2 * chord q g := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / chord q f) (one_lt_two (α := ℝ))
  exact search_aux hB n y f hf hu ((div_lt_iff₀ hu).mp hn)

end SigmaModel.CompactOrdinaryReplace
