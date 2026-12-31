module

public import Phi44.Defs.S8b.BareDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Extending unique coordinate families by one level, as required in
Step 2 of shooting. -/

namespace Phi44.Proofs

open Set

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- Pointwise uniqueness at the next level extends uniqueness of the
whole coordinate family on the same mass interval. -/
public theorem shooting_extend_unique {θ g : ℝ} {t : ℕ → ℝ} {j : ℕ} {S : Set ℝ}
    (hprev : UniqueFlowCoords b Q M θ g t j S)
    (hnext : ∀ l ∈ S, ∃! c : ℝ × ℝ × ℝ,
      IsCoords b (j + 1) (levelSide Q b M (j + 1)) θ (t (j + 1))
        (flowEnergy b Q M l g (j + 1)) c.1 c.2.1 c.2.2) :
    UniqueFlowCoords b Q M θ g t (j + 1) S := by
  intro m hm l hl
  rcases Nat.lt_or_eq_of_le hm with hm' | rfl
  · exact hprev m (Nat.le_of_lt_succ hm') l hl
  · exact hnext l hl

/-- After adjoining the next coordinates, any other coordinate family
agrees there and at all of the earlier levels on the mass interval. -/
public theorem shooting_extend_family {θ g : ℝ} {t : ℕ → ℝ} {j : ℕ} {S : Set ℝ}
    {ν r gm : ℕ → ℝ → ℝ} {ν' r' g' : ℝ → ℝ}
    (hprev : IsFlowCoords b Q M θ g t j S ν r gm)
    (hnext : ∀ l ∈ S, IsCoords b (j + 1) (levelSide Q b M (j + 1)) θ (t (j + 1))
        (flowEnergy b Q M l g (j + 1)) (ν' l) (r' l) (g' l)) :
    IsFlowCoords b Q M θ g t (j + 1) S (Function.update ν (j + 1) ν')
      (Function.update r (j + 1) r') (Function.update gm (j + 1) g') := by
  intro m hm l hl
  rcases Nat.lt_or_eq_of_le hm with hm' | rfl
  · simp only [Function.update_of_ne hm'.ne]
    exact hprev m (Nat.le_of_lt_succ hm') l hl
  · simp only [Function.update_self]
    exact hnext l hl

/-- On an open mass interval coordinate derivatives are determined by
the unique family, independently of its values outside the interval. -/
public theorem shooting_coordinate_derivs_congr {θ g : ℝ} {t : ℕ → ℝ}
    {j m : ℕ} {S : Set ℝ} {ν r gm ν' r' gm' : ℕ → ℝ → ℝ}
    (hS : IsOpen S) (hu : UniqueFlowCoords b Q M θ g t j S)
    (h₁ : IsFlowCoords b Q M θ g t j S ν r gm)
    (h₂ : IsFlowCoords b Q M θ g t j S ν' r' gm')
    (hm : m ≤ j) {l : ℝ} (hl : l ∈ S) :
    deriv (r m) l = deriv (r' m) l ∧
    zCoord b m (ν m) (r m) l = zCoord b m (ν' m) (r' m) l := by
  have he (s : ℝ) (hs : s ∈ S) : (ν m s, r m s, gm m s) = (ν' m s, r' m s, gm' m s) :=
    h₁.eq_of_unique b Q M hu h₂ hm hs
  have hr : r m =ᶠ[nhds l] r' m := by
    filter_upwards [hS.mem_nhds hl] with s hs
    exact congrArg (fun c : ℝ × ℝ × ℝ => c.2.1) (he s hs)
  have hν : ν m =ᶠ[nhds l] ν' m := by
    filter_upwards [hS.mem_nhds hl] with s hs
    exact congrArg (fun c : ℝ × ℝ × ℝ => c.1) (he s hs)
  have hp : (fun s => ν m s * r m s) =ᶠ[nhds l] fun s => ν' m s * r' m s := by
    filter_upwards [hν, hr] with s hνs hrs
    rw [hνs, hrs]
  refine ⟨hr.deriv_eq, ?_⟩
  rw [zCoord, zCoord, hp.deriv_eq]

end Phi44.Proofs
