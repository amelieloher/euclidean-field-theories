module

public import SigmaModel.Defs.Del.Insertion

/-!
# Face lifts for DelMicroscopicProfileEnergy
P2:L3960–3976. A bond touching the profile has the same lift as a plane bond.
-/

public section

namespace SigmaModel.DelMicroscopicProfileEnergy

open Del

variable {R : ℕ}

@[expose] def liftFace (p x : Site R R) : ℤ × ℤ :=
  ((x.1 - p.1).valMinAbs, (x.2 - p.2).valMinAbs)

theorem liftFace_injective (p : Site R R) : Function.Injective (liftFace p) := by
  intro x y h
  have h₀ := ZMod.injective_valMinAbs (congrArg Prod.fst h)
  have h₁ := ZMod.injective_valMinAbs (congrArg Prod.snd h)
  exact Prod.ext (sub_left_injective h₀) (sub_left_injective h₁)

def advance (z : ℤ × ℤ) (i : Fin 2) : ℤ × ℤ :=
  if i = 0 then (z.1 + 1, z.2) else (z.1, z.2 + 1)

private theorem valMinAbs_eq [NeZero R] {x : ZMod R} {z : ℤ}
    (hx : x = (z : ZMod R)) (hz : 2 * |(z : ℝ)| < R) : x.valMinAbs = z := by
  have h₀ : -(R : ℝ) < (z : ℝ) * 2 := by linarith [neg_le_abs (z : ℝ)]
  have h₁ : (z : ℝ) * 2 ≤ R := by linarith [le_abs_self (z : ℝ)]
  exact (ZMod.valMinAbs_spec x z).2 ⟨hx, ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩⟩

private theorem valMinAbs_step [NeZero R] {r : ℝ} (hR : 4*r + 4 < R)
    (x : ZMod R)
    (h : |(x.valMinAbs : ℝ) + 1/2| ≤ 2*r ∨ |((x + 1).valMinAbs : ℝ) + 1/2| ≤ 2*r) :
    (x + 1).valMinAbs = x.valMinAbs + 1 := by
  rcases h with h | h
  · apply valMinAbs_eq
    · simp
    · push_cast
      have hh := abs_le.mp h
      rw [show (2 : ℝ) * |(x.valMinAbs : ℝ) + 1| = |2 * ((x.valMinAbs : ℝ) + 1)| by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
      exact abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · have hx : x.valMinAbs = (x + 1).valMinAbs - 1 := by
      apply valMinAbs_eq
      · simp
      · push_cast
        have hh := abs_le.mp h
        rw [show (2 : ℝ) * |((x + 1).valMinAbs : ℝ) - 1| =
            |2 * (((x + 1).valMinAbs : ℝ) - 1)| by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
        exact abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
    omega

/-- A positive coordinate bond lifts without a period shift near either endpoint. -/
theorem liftFace_step [NeZero R] {r : ℝ} (hR : 4*r + 4 < R) (p x : Site R R) (i : Fin 2)
    (h : ‖faceOffset p x‖ ≤ 2*r ∨ ‖faceOffset p (x + step R R i)‖ ≤ 2*r) :
    liftFace p (x + step R R i) = advance (liftFace p x) i := by
  have hc (y : Site R R) (j : Fin 2) (hy : ‖faceOffset p y‖ ≤ 2*r) :
      |faceOffset p y j| ≤ 2*r :=
    (PiLp.norm_apply_le (faceOffset p y) j).trans hy
  fin_cases i
  · change ‖faceOffset p x‖ ≤ 2*r ∨ ‖faceOffset p (x + (1, 0))‖ ≤ 2*r at h
    have hs := valMinAbs_step hR (x.1 - p.1)
      (h.imp (hc x 0) (fun hy => by
        simpa [faceOffset, faceSite, add_sub_right_comm] using hc (x + (1, 0)) 0 hy))
    apply Prod.ext
    · simpa [liftFace, advance, step, add_sub_right_comm] using hs
    · simp [liftFace, advance, step]
  · change ‖faceOffset p x‖ ≤ 2*r ∨ ‖faceOffset p (x + (0, 1))‖ ≤ 2*r at h
    have hs := valMinAbs_step hR (x.2 - p.2)
      (h.imp (hc x 1) (fun hy => by
        simpa [faceOffset, faceSite, add_sub_right_comm] using hc (x + (0, 1)) 1 hy))
    apply Prod.ext
    · simp [liftFace, advance, step]
    · simpa [liftFace, advance, step, add_sub_right_comm] using hs

/-- Half the sum of squared forward chords at one lattice site. -/
@[expose] noncomputable def latticeRowEnergy {n : ℕ} (q : ℤ × ℤ → Amb n) (z : ℤ × ℤ) : ℝ :=
  (‖q z - q (z.1 + 1, z.2)‖ ^ 2 + ‖q z - q (z.1, z.2 + 1)‖ ^ 2) / 2

private theorem torusBond_le_lifted [NeZero R] {n : ℕ} {r : ℝ} (hR : 4*r + 4 < R)
    (p : Site R R) {q : ℤ × ℤ → Amb n} {pole : Amb n}
    (hout : ∀ z, 2*r ≤ ‖faceSite z‖ → q z = pole)
    (u : Config (Site R R) n) (hu : ∀ x, (u x : Amb n) = q (liftFace p x))
    (x : Site R R) (i : Fin 2) :
    bondEnergy 1 u x i ≤ ‖q (liftFace p x) - q (advance (liftFace p x) i)‖ ^ 2 / 2 := by
  unfold bondEnergy
  rw [hu, hu]
  by_cases h : ‖faceOffset p x‖ ≤ 2*r ∨ ‖faceOffset p (x + step R R i)‖ ≤ 2*r
  · rw [liftFace_step hR p x i h]
    ring_nf
    rfl
  · push Not at h
    rw [hout (liftFace p x) h.1.le, hout (liftFace p (x + step R R i)) h.2.le,
      sub_self, norm_zero]
    simpa using (show 0 ≤ ‖pole - q (advance (liftFace p x) i)‖ ^ 2 / 2 by positivity)

/-- A lattice profile with constant exterior bounds the energy of its projection to a torus. -/
theorem torusEnergy_le_lattice [NeZero R] {n : ℕ} {r : ℝ} (hR : 4*r + 4 < R)
    (p : Site R R) {q : ℤ × ℤ → Amb n} {pole : Amb n}
    (hout : ∀ z, 2*r ≤ ‖faceSite z‖ → q z = pole)
    (u : Config (Site R R) n) (hu : ∀ x, (u x : Amb n) = q (liftFace p x))
    (hq : Summable (latticeRowEnergy q)) :
    torusEnergy 1 u ≤ ∑' z, latticeRowEnergy q z := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ x : Site R R, latticeRowEnergy q (liftFace p x) := by
      apply Finset.sum_le_sum
      intro x _
      rw [Fin.sum_univ_two]
      have h₀ := torusBond_le_lifted hR p hout u hu x 0
      have h₁ := torusBond_le_lifted hR p hout u hu x 1
      norm_num [advance] at h₀ h₁
      unfold latticeRowEnergy
      linarith only [h₀, h₁]
    _ = ∑ z ∈ Finset.univ.map ⟨liftFace p, liftFace_injective p⟩, latticeRowEnergy q z := by
      rw [Finset.sum_map]
      rfl
    _ ≤ _ := hq.sum_le_tsum _ (fun z _ => by unfold latticeRowEnergy; positivity)

end SigmaModel.DelMicroscopicProfileEnergy
