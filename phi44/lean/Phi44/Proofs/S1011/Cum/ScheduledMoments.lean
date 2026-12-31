module

public import Phi44.Proofs.S1011.Cum.ScheduledWick
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S1011.Chains.Wick

/-!
# Uniform star weights for the reference Wick observables

These weights are used in the rough bound at the terminal level
and in the second-moment subtraction, paper lines 3742 and 3754.
-/

public section

namespace Phi44.Proofs.Cum

theorem reference_wick_star_bound (hRef : GaussianReference.Stmt) :
    ∃ B > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N → ∀ i : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 →
    let C := refCov b i N ν t
    (∀ x y, |C x y| ≤ B) ∧ ∀ d ≤ 4, ∀ y : Fin d → TorusSite N,
      ∃ f, IsStarBound (wickProduct C d y) f ∧ starSum f ≤ K := by
  obtain ⟨_, _, B, hB, hCov⟩ := hRef
  obtain ⟨K, hK, hStar⟩ := Phi44.Proofs.chains_wick_star_bound B hB.le
  refine ⟨B, hB, K, hK, fun b N _ _ hb ho hN i ν hν t ht hsize => ?_⟩
  let C := refCov b i N ν t
  have hh (x y : TorusSite N) : |C x y| ≤ B :=
    ((hCov b hb ho).1 N hN i ν hν t ht).2.2.2.2.2.2.2.1 hsize x y |>.trans
      (div_le_self hB.le (one_le_pow₀ (by linarith only [show 0 ≤ torusDist x y from Real.sqrt_nonneg _])))
  exact ⟨hh, hStar (TorusSite N) C hh⟩

theorem level_mass_bounds {b Q M : ℕ} [NeZero b] [NeZero Q] {θ : ℝ}
    (hM : 1 ≤ M) (hb : 3 ≤ b) (ho : Odd b) (hQ : IsDepthRatio b θ Q) (hθ : θ ≤ 1) :
    ∀ i ≤ M, schedAt b M θ i ∈ Set.Ioc (0 : ℝ) 1 ∧
      1 ≤ schedAt b M θ i * (levelSide Q b M i : ℝ) ^ 2 := by
  let s := Stop.last b θ M hM hb ho hQ.1
  intro i hi
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hu : schedAt b M θ i ≤ θ := by
    change θ * (b : ℝ) ^ (2 * ((i : ℤ) - M)) ≤ θ
    exact mul_le_of_le_one_right hQ.1.le (zpow_le_one_of_nonpos₀ hb₁ (by omega))
  exact ⟨⟨s.sched_pos i, hu.trans hθ⟩, s.one_le_sched_mul_sq hQ hi⟩

end Phi44.Proofs.Cum
