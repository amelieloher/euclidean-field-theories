module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.SignedDilations
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.ZonalDilationError

/-!
# Dilation scales for SpinActionSmoothing

The interpolation weights are fixed at each accuracy, and Taylor cancellation at
radius b⁻⁴ leaves an arbitrarily high inverse power (L3275–L3285).
-/

public section

namespace SigmaModel.SpinSmoothing

open Bg

theorem signed_nodes (m : ℕ) :
    ∃ t c : Fin (m + 1) → ℝ, (∀ a, 0 < t a ∧ t a ≤ 1) ∧
      ∀ k ≤ m, (∑ a, c a * t a ^ k) = if k = 0 then 1 else 0 := by
  let t (a : Fin (m + 1)) : ℝ := (a.val + 1) / (m + 1)
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have ht : Function.Injective t := by
    intro a b h
    apply Fin.ext
    have h' : (a.val : ℝ) + 1 = b.val + 1 := (div_left_inj' hm.ne').mp h
    exact_mod_cast (add_right_cancel h' : (a.val : ℝ) = b.val)
  obtain ⟨c, hc⟩ := SignedDilations.proof m t ht
  refine ⟨t, c, fun a => ⟨div_pos (by positivity) hm, (div_le_one hm).mpr ?_⟩, hc⟩
  have ha : (a.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  linarith

theorem dilation_taylor (n m : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (b J : ℝ)
        (t c : Fin (m + 1) → ℝ) (F : (ι → Amb n) → ℝ) (q : Config ι n),
        2 ≤ b → (Fintype.card ι : ℝ) ≤ b → 0 ≤ J →
        (∀ a, 0 < t a ∧ t a ≤ 1) →
        (∀ k ≤ m, (∑ a, c a * t a ^ k) = if k = 0 then 1 else 0) →
        ContDiff ℝ (⊤ : ENat) F →
        (∀ v : Config ι n, (∀ x, dist (q x) (v x) ≤ 2 * (b ^ 4)⁻¹) →
          ∀ w : LocWord ι n, w.length ≤ m + 1 → w.IsUnit →
            ‖rotWord w F (ambientConfig v)‖ ≤ J * b ^ (m + 2)) →
        ‖(∑ a, c a • zonalAverage ((b ^ 4)⁻¹ * t a) (F ∘ ambientConfig) q) -
          F (ambientConfig q)‖ ≤ C * (∑ a, |c a|) * J / b ^ (2 * m + 1) := by
  obtain ⟨C, hC, htaylor⟩ := ZonalDilationError.proof n m hn
  refine ⟨C * (2 : ℝ) ^ (m + 1), by positivity, ?_⟩
  intro ι _ _ b J t c F q hb hcard hJ ht hc hF hjet
  have hb₀ : 0 < b := by linarith
  have hpow : 2 ≤ b ^ 4 := hb.trans (le_self_pow₀ (by linarith) (by decide))
  have hε : (b ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpow
  refine (htaylor t c (b ^ 4)⁻¹ (J * b ^ (m + 2)) F q ht hc (by positivity)
    hε (by positivity) hF hjet).trans ?_
  have hsize : 1 + (Fintype.card ι : ℝ) ≤ 2 * b := by linarith
  calc
    _ ≤ C * (∑ a, |c a|) * (2 * b) ^ (m + 1) * (J * b ^ (m + 2)) * ((b ^ 4)⁻¹) ^ (m + 1) := by
      gcongr
    _ = _ := by
      rw [mul_pow, inv_pow, ← pow_mul]
      have hexp : 4 * (m + 1) = (m + 1) + (m + 2) + (2 * m + 1) := by omega
      rw [hexp, pow_add, pow_add]
      field_simp [hb₀.ne']
      ring

end SigmaModel.SpinSmoothing
