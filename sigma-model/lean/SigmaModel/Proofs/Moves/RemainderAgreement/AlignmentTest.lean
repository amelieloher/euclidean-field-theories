module

public import SigmaModel.Proofs.Compact.MinimumMatch.RemainderIncrement

/-!
# Hessian tests near alignment, P2:L1186.

Adapted from this repository's `Compact/MinimumMatch/AlignmentIncrement.lean`.
The unrelated quadratic-increment import currently fails to build.
-/

public section

namespace SigmaModel.CompactRemainder

open Compact CompactMinimumComparison

/-- A displaced spin on the common tangent line. -/
@[expose] noncomputable def tiltedSpin {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e)
    (h : ℝ) (hv : ‖h • v‖ ≤ 1) : Sph n :=
  ⟨Bg.spinGraphChart e (h • v), by
    rw [Metric.mem_sphere, dist_zero_right]
    exact SpinOutput.norm_graph e (h • v) hv⟩

theorem tilted_chord {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e) {h : ℝ}
    (hh : 0 ≤ h) (hv : ‖v‖ = 1) (hs : ‖h • v‖ ≤ 1) :
    h ≤ ‖(tiltedSpin e v h hs : Amb n) - e‖ ∧
      ‖(tiltedSpin e v h hs : Amb n) - e‖ ≤ 2 * h := by
  have hn : ‖h • v‖ = h := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, hv, mul_one]
  have hproj : SpinOutput.project e (tiltedSpin e v h hs) = h • v := project_graph e (h • v)
  refine ⟨?_, ?_⟩
  · have h := project_le_chord e (tiltedSpin e v h hs)
    rwa [hproj, hn] at h
  · have h := graph_chord e (h • v) hs
    rwa [hn] at h

/-- Changing one spin along the tangent line costs a quartic remainder. -/
theorem remainder_alignment_increment {R n : ℕ} [NeZero R]
    (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    {τ h D : ℝ} (hh : 0 < h) (hτ : 4 * h < τ) (hh1 : h < 1 / 4) (hD : 0 ≤ D)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    (e : Sph n) (v : Bg.SpinTangent e) (hv : ‖v‖ = 1)
    (q₀ : Config (Site R R) n) (x : Site R R) (hx : q₀ x = e)
    (hq₀ : ∀ y, ‖(q₀ y : Amb n) - e‖ ≤ 2 * h)
    (hjet : ∀ q ∈ chart τ, (∀ bond, chord q bond ≤ 4 * h) →
      ∀ w : Amb n, ‖w‖ ≤ 1 → |jet (remainder K U) q ![x] ![w]| ≤ D * (4 * h) ^ 3) :
    |remainder K U (Function.update q₀ x (tiltedSpin e v h (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le, hv, mul_one]; linarith))) -
      remainder K U q₀| ≤ 192 * D * h ^ 4 := by
  classical
  have hnorm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖(t * h) • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hh.le), hv, mul_one]
    nlinarith [mul_le_mul_of_nonneg_right ht.2 hh.le]
  let spin (t : ℝ) : Sph n :=
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then tiltedSpin e v (t * h) (hnorm t ht) else e
  let q (t : ℝ) := Function.update q₀ x (spin t)
  let p (t : ℝ) := Bg.spinGraphChart e (0 + t • (h • v))
  let d (t : ℝ) := fderiv ℝ (Bg.spinGraphChart e) (0 + t • (h • v)) (h • v)
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt p (d t) t ∧ ‖d t‖ ≤ 3 * h := by
    have hnorm' : ‖0 + t • (h • v)‖ < 1 / 2 := by
      rw [zero_add, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ht.1 hh.le), hv, mul_one]
      nlinarith [mul_le_mul_of_nonneg_right ht.2 hh.le]
    obtain ⟨hd, hn⟩ := graph_line_velocity e 0 (h • v) t hnorm'
    refine ⟨hd, hn.trans ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le, hv, mul_one]
  have hspin (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      spin t = tiltedSpin e v (t * h) (hnorm t ht) := by
    dsimp only [spin]
    rw [dite_eq_left ht]
  have hqclose (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Site R R) :
      ‖(q t y : Amb n) - e‖ ≤ 2 * h := by
    by_cases hy : y = x
    · subst y
      simp only [q, Function.update_self, hspin t ht]
      exact ((tilted_chord e v (mul_nonneg ht.1 hh.le) hv (hnorm t ht)).2).trans
        (by nlinarith [mul_le_mul_of_nonneg_right ht.2 hh.le])
    · simp only [q, Function.update_of_ne hy]
      exact hq₀ y
  have hchord (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (bond : Bond R) :
      chord (q t) bond ≤ 4 * h := by
    unfold chord
    refine (norm_sub_le_norm_sub_add_norm_sub _ (e : Amb n) _).trans ?_
    rw [norm_sub_rev (e : Amb n)]
    linarith [hqclose t ht bond.1, hqclose t ht bond.tip]
  have hqchart (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : q t ∈ chart τ :=
    fun bond => (hchord t ht bond).trans_lt hτ
  have hq0 : q 0 = q₀ := by
    have he : spin 0 = e := by
      rw [hspin 0 (by simp)]
      apply Subtype.ext
      simp [tiltedSpin, Bg.spinGraphChart, zero_smul]
    simp [q, he, ← hx]
  have hq1 : q 1 = Function.update q₀ x (tiltedSpin e v h (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le, hv, mul_one]; linarith)) := by
    simp [q, hspin 1 (by simp)]
  have hpx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (q t x : Amb n) = p t := by
    simp [q, hspin t ht, p, tiltedSpin, smul_smul]
  have h := first_jet_increment (remainder K U) x p d q
    (show 0 ≤ D * (4 * h) ^ 3 by positivity)
    (fun t ht => (remainder_smooth U K hU (q t) (hqchart t ht)).differentiableAt (by norm_num))
    (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2) hpx
    (fun t ht y hy => by simp [q, Function.update_of_ne hy])
    (fun t ht => hjet (q t) (hqchart t ht) (hchord t ht))
  rw [hq0, hq1] at h
  exact h.trans_eq (by ring)

end SigmaModel.CompactRemainder

