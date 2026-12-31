module

public import Phi44.Statements.Foundations.S7.ReferenceCompose
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S1011.Cum.ProfileRow
import Mathlib.Tactic.Ring

/-!
# Reference means on the scheduled torus

The composition and row estimates on the actual level sides used
in Lemma 11.7, paper lines 3740–3748.
-/

public section

open scoped Matrix BigOperators

namespace Phi44.Proofs.Cum

theorem level_side_split (b Q M i j : ℕ) (hij : i ≤ j) (hj : j ≤ M) :
    b ^ (j - i) * levelSide Q b M j = levelSide Q b M i := by
  unfold levelSide
  rw [← Nat.mul_assoc, Nat.mul_comm (b ^ (j - i)) Q, Nat.mul_assoc, ← pow_add,
    show j - i + (M - j) = M - i by omega]

theorem scheduled_mass_div {b : ℕ} [NeZero b] (M k m : ℕ) (hkm : k ≤ m) (θ : ℝ) :
    schedAt b M θ m / ((b : ℝ) ^ (m - k)) ^ 2 = schedAt b M θ k := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  rw [schedAt, schedAt, mul_div_assoc, ← pow_mul, ← zpow_natCast, ← zpow_sub₀ hb]
  congr 2
  push_cast [Nat.cast_sub hkm]
  ring

/-- The multilevel conditional mean on the actual scheduled level sides. -/
@[expose] noncomputable def scheduledMean (b Q M i j : ℕ) [NeZero b] [NeZero Q]
    (hij : i ≤ j) (hj : j ≤ M) (ν θ : ℝ) :
    Matrix (TorusSite (levelSide Q b M i)) (TorusSite (levelSide Q b M j)) ℝ :=
  fun x y => condMean b i j (levelSide Q b M j) ν (schedAt b M θ j)
    (siteCast (level_side_split b Q M i j hij hj).symm x) y

private theorem siteCast_symm_eq {N P : ℕ} (e : N = P) : (siteCast e).symm = siteCast e.symm := by
  subst P
  rfl

theorem scheduledMean_compose (h : ReferenceChain.compose.Stmt)
    (b Q M i j k : ℕ) [NeZero b] [NeZero Q] (ho : Odd b)
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ M) {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) :
    scheduledMean b Q M i k (hij.trans hjk) hk ν θ =
      scheduledMean b Q M i j hij (hjk.trans hk) ν θ * scheduledMean b Q M j k hjk hk ν θ := by
  let N := levelSide Q b M k
  let t := schedAt b M θ k
  have ht : 0 < t := mul_pos hθ (zpow_pos (by exact_mod_cast NeZero.pos b) _)
  let e := level_side_split b Q M j k hjk hk
  let e₀ := level_side_split b Q M i k (hij.trans hjk) hk
  ext x y
  change condMean b i k N ν t (siteCast e₀.symm x) y = _
  rw [(h b ho N ν t hν ht).1 i j k hij hjk]
  rw [Matrix.mul_apply, ← (siteCast e).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hleft {D D' : ℕ} [NeZero D] [NeZero D'] (e' : D = D')
      (p : TorusSite (b ^ (j - i) * D)) (w : TorusSite D) (u : ℝ) :
      condMean b i j D ν u p w =
        condMean b i j D' ν u (siteCast (congrArg (fun l => b ^ (j - i) * l) e') p) (siteCast e' w) := by
    subst D'
    rfl
  change condMean b i j (b ^ (k - j) * N) ν (t / ((b : ℝ) ^ (k - j)) ^ 2) _ z *
      condMean b j k N ν t z y = _
  rw [hleft e, scheduled_mass_div M j k hjk θ]
  simp only [scheduledMean]
  have hcast {L R T : ℕ} (e₂ : L = R) (e₃ : R = T) (v : TorusSite L) :
      siteCast e₃ (siteCast e₂ v) = siteCast (e₂.trans e₃) v := by
    subst R T
    rfl
  simp only [siteCast_symm_eq, hcast]
  rfl

theorem scheduledMean_self (h : ReferenceChain.compose.Stmt)
    (b Q M i : ℕ) [NeZero b] [NeZero Q] (ho : Odd b) (hi : i ≤ M)
    {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) :
    scheduledMean b Q M i i le_rfl hi ν θ = 1 := by
  have ht : 0 < schedAt b M θ i := mul_pos hθ (zpow_pos (by exact_mod_cast NeZero.pos b) _)
  have he := (h b ho (levelSide Q b M i) ν (schedAt b M θ i) hν ht).2.1 i
  apply Matrix.ext
  intro x y
  rw [Matrix.one_apply]
  exact he x y

theorem scheduledMean_link (h : ReferenceChain.compose.Stmt)
    (b Q M i : ℕ) [NeZero b] [NeZero Q] (ho : Odd b) (hi : i < M)
    {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ)
    (x : TorusSite (levelSide Q b M i)) (y : TorusSite (levelSide Q b M (i + 1))) :
    scheduledMean b Q M i (i + 1) (Nat.le_succ _) hi ν θ x y =
      refJ b i (levelSide Q b M (i + 1)) ν (schedAt b M θ i)
        (siteCast (levelSide_succ Q b M i hi) x) y := by
  have ht : 0 < schedAt b M θ i := mul_pos hθ (zpow_pos (by exact_mod_cast NeZero.pos b) _)
  have he : schedAt b M θ (i + 1) = (b : ℝ) ^ 2 * schedAt b M θ i := by
    have hh := scheduled_mass_div (b := b) M i (i + 1) (Nat.le_succ i) θ
    rw [show i + 1 - i = 1 by omega, pow_one, div_eq_iff (pow_ne_zero 2 (by exact_mod_cast NeZero.ne b))] at hh
    rw [hh, mul_comm]
  unfold scheduledMean
  rw [he, (h b ho _ ν (schedAt b M θ i) hν ht).2.2 i]
  have hcast {L R T : ℕ} (e₂ : L = R) (e₃ : R = T) (v : TorusSite L) :
      siteCast e₃ (siteCast e₂ v) = siteCast (e₂.trans e₃) v := by
    subst R T
    rfl
  rw [hcast]

end Phi44.Proofs.Cum
