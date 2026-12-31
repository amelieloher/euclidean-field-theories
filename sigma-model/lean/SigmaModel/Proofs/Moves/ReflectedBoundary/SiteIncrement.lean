module

public import SigmaModel.Proofs.Compact.MinimumMatch.IncrementLocality
public import SigmaModel.Proofs.Compact.MinimumMatch.RemainderIncrement

/-!
# Small one-site increments (P2:L1226–1239)

A short spin replacement in a guarded chart has a uniform energy cost.
-/

public section

namespace SigmaModel.Compact

open CompactMinimumComparison

/-- Uniform one-site energy cost from the first site jets. -/
theorem small_site_increment {R n : ℕ} [NeZero R] {τ C c : ℝ}
    {G : Config (Site R R) n → ℝ} (hG : IsRegularEnergy τ C c G)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hC : 0 ≤ C) (q : Config (Site R R) n)
    (hq : q ∈ chart (τ / 2)) (x : Site R R) (b : Sph n)
    (hb : ‖(b : Amb n) - q x‖ ≤ τ / 8) :
    |G (Function.update q x b) - G q| ≤ C := by
  let e := q x
  let v := SpinOutput.project e b
  have hv : ‖v‖ ≤ τ / 8 := (project_le_chord e b).trans hb
  let p (t : ℝ) := Bg.spinGraphChart e (t • v)
  let d (t : ℝ) := fderiv ℝ (Bg.spinGraphChart e) (t • v) v
  have hsmall (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖t • v‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    have hm := mul_le_of_le_one_left (norm_nonneg v) ht.2
    linarith
  let spin (t : ℝ) : Sph n := if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨p t, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact graph_norm e _ ((hsmall t ht).trans (by norm_num))⟩ else e
  have hspin (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (spin t : Amb n) = p t := by
    dsimp only [spin]
    rw [dite_eq_left ht]
  have hzero : spin 0 = e := by
    apply Subtype.ext
    rw [hspin 0 (by simp)]
    simp [p, Bg.spinGraphChart]
  have hone : spin 1 = b := by
    apply Subtype.ext
    rw [hspin 1 (by simp)]
    simpa [p, v] using (copy_spin e b (r := τ / 8) (by linarith) hb).2
  let Q (t : ℝ) := Function.update q x (spin t)
  have hQzero : Q 0 = q := by simp [Q, hzero, e]
  have hQone : Q 1 = Function.update q x b := by simp [Q, hone]
  have hclose (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Site R R) :
      ‖(Q t y : Amb n) - q y‖ ≤ τ / 4 := by
    by_cases hy : y = x
    · subst y
      rw [show Q t x = spin t by simp [Q], hspin t ht]
      refine (graph_chord e (t • v) (by linarith [hsmall t ht])).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      have hm := mul_le_of_le_one_left (norm_nonneg v) ht.2
      linarith
    · simp [Q, Function.update_of_ne hy]
      positivity
  have hchart (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Q t ∈ chart τ := by
    intro f
    have h := hq f
    change ‖(q f.1 : Amb n) - q f.tip‖ < τ / 2 at h
    change ‖(Q t f.1 : Amb n) - Q t f.tip‖ < τ
    calc
      _ ≤ ‖(Q t f.1 : Amb n) - q f.1‖ +
          (‖(q f.1 : Amb n) - q f.tip‖ + ‖(q f.tip : Amb n) - Q t f.tip‖) := by
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
      _ < τ := by
        rw [norm_sub_rev (q f.tip : Amb n)]
        linarith [hclose t ht f.1, hclose t ht f.tip]
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt p (d t) t ∧ ‖d t‖ ≤ 1 := by
    have h := graph_line_velocity e 0 v t (by simpa using hsmall t ht)
    exact ⟨by simpa [p, d] using h.1, by
      have hh : ‖d t‖ ≤ 3 * ‖v‖ := by simpa [d] using h.2
      linarith⟩
  have hjet (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (u : Amb n) (hu : ‖u‖ ≤ 1) :
      |jet G (Q t) ![x] ![u]| ≤ C := by
    have h := hG.2.2.1 (Q t) (hchart t ht) 1 (by decide) (by decide)
      ![x] ![u] (fun j => by fin_cases j; simpa using hu)
    have hdiam : diameter (![x] : Fin 1 → Site R R) = 0 := by
      simp [diameter, siteDist]
    simpa [hdiam] using h
  have h := first_jet_increment G x p d Q hC
    (fun t ht => (smooth_at_spin hG.1 (hchart t ht)).differentiableAt (by simp))
    (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2)
    (fun t ht => by simpa [Q] using hspin t ht)
    (fun t _ y hy => by simp [Q, Function.update_of_ne hy]) hjet
  simpa [hQone, hQzero] using h

end SigmaModel.Compact
