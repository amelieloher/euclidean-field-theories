module

public import Phi44.Defs.S8a.Coords
public import Mathlib.Topology.Instances.Real.Lemmas
import Phi44.Proofs.S9.Flow.FittedRoots

/-!
# Passing to the limit in the fitted coordinates

The lower slope bound and pointwise limits determine the stiffness.
Along the fitted sequence the quartic equation then determines the
coupling, because the limiting profile total is one.
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs

/-- Step 3 of Proposition 9.5 once the limits of the fitting
expressions along convergent trial sequences have been supplied. -/
public theorem criticalFlow_fittedCoords_limit {b : ℕ} [NeZero b] (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] {θ : ℝ} (t : ℕ → ℝ)
    (H : ∀ n, TorusField (N n) → ℝ) (ν r g : ℕ → ℝ)
    (hCoords : ∀ n, IsCoords b m (N n) θ (t n) (H n) (ν n) (r n) (g n))
    (hSlope : ∀ n, ∀ x ∈ Icc (1 / 2 : ℝ) 2, ∀ y ∈ Icc (1 / 2 : ℝ) 2, x ≤ y →
      (1 / 2 : ℝ) * (y - x) ≤ coordPsi b m (N n) (t n) (H n) y - coordPsi b m (N n) (t n) (H n) x)
    (hTrial : ∀ (v : ℕ → ℝ) (w : ℝ), (∀ n, v n ∈ Icc (1 / 2 : ℝ) 2) → Tendsto v atTop (𝓝 w) →
      (∃ l : ℝ, Tendsto (fun n => coordPsi b m (N n) (t n) (H n) (v n)) atTop (𝓝 l)) ∧
      (∃ l : ℝ, Tendsto (fun n => tensorTotal (refAvgDeriv b m (N n) (v n) (t n) 4 (H n)))
        atTop (𝓝 l)) ∧
      Tendsto (fun n => tensorTotal (quarticProfile b m (N n) (v n) (t n))) atTop (𝓝 1)) :
    (∃ l : ℝ, Tendsto ν atTop (𝓝 l)) ∧ ∃ l : ℝ, Tendsto g atTop (𝓝 l) := by
  let F (n : ℕ) := coordPsi b m (N n) (t n) (H n)
  have hν (n : ℕ) := (hCoords n).2.1
  obtain ⟨v, hv, hlim⟩ := criticalFlow_tendsto_fittedRoots (show (0 : ℝ) < 1 / 2 by norm_num)
    (F := F) (.of_forall hν) (.of_forall fun n => (hCoords n).2.2.2.2.1) (.of_forall hSlope)
    (fun x hx => (hTrial (fun _ => x) x (fun _ => hx) tendsto_const_nhds).1)
  obtain ⟨_, ⟨l, hl⟩, hP⟩ := hTrial ν v hν hlim
  have hd := ((hlim.pow 2).const_mul 6).mul hP
  rw [mul_one] at hd
  have hv₀ : 0 < 6 * v ^ 2 := by
    have hh := hv.1
    positivity
  have hdn := hd.eventually_const_lt hv₀
  refine ⟨⟨v, hlim⟩, ⟨_, (hl.div hd hv₀.ne').congr' ?_⟩⟩
  filter_upwards [hdn] with n hn
  change tensorTotal (refAvgDeriv b m (N n) (ν n) (t n) 4 (H n)) /
    (6 * ν n ^ 2 * tensorTotal (quarticProfile b m (N n) (ν n) (t n))) = g n
  rw [div_eq_iff (ne_of_gt hn), ← (hCoords n).2.2.2.2.2.2]
  ring

end Phi44.Proofs
