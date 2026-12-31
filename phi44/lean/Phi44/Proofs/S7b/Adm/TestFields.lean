module

public import Phi44.Proofs.S7b.Adm.Kernels
import Phi44.Proofs.S7b.Adm.Polarization
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Localized tests for the cubic entries

For Step 7, paper lines 1528–1530, we take an exponential profile centered
at the first index. Each single-site perturbation has size proportional
to the profile at that site. The profile then has bounded mass, and undoing
the perturbation sizes costs an exponential in the index separation.
-/

open Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- A separation parameter for three sites, between their diameter and twice their diameter. -/
@[expose] public noncomputable def admSeparation (ys : Fin 3 → TorusSite N) : ℝ :=
  torusDist (ys 0) (ys 1) + torusDist (ys 0) (ys 2)

public theorem adm_separation_le {ys : Fin 3 → TorusSite N} (x : TorusSite N) :
    admSeparation ys ≤ 2 * ∑ i, torusDist x (ys i) := by
  have h₁ := convex_dist_triangle (ys 0) x (ys 1)
  have h₂ := convex_dist_triangle (ys 0) x (ys 2)
  rw [torusDist_comm (ys 0) x] at h₁ h₂
  rw [admSeparation, Fin.sum_univ_three]
  linarith only [h₁, h₂, coercive_dist_nonneg x (ys 1), coercive_dist_nonneg x (ys 2)]

omit [NeZero N] in
private theorem adm_distance_one {x y : TorusSite N} (h : x ≠ y) : 1 ≤ torusDist x y := by
  classical
  have hj : ∃ j, x j ≠ y j := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨j, hj⟩ := hj
  have hcd : 1 ≤ cdist (x j) (y j) := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hzero
    have he : cdist (x j) (y j) = 0 ↔ x j = y j := by
      simp only [cdist, min_eq_zero, ZMod.val_eq_zero, sub_eq_zero, eq_comm (a := y j), or_self]
    exact hj (he.mp hzero)
  have hc : (1 : ℝ) ≤ cdist (x j) (y j) := by exact_mod_cast hcd
  unfold torusDist
  apply (Real.le_sqrt zero_le_one (by positivity)).mpr
  exact (by nlinarith only [hc, sq_nonneg ((cdist (x j) (y j) : ℝ) - 1)] :
    (1 : ℝ) ^ 2 ≤ (cdist (x j) (y j) : ℝ) ^ 2).trans
      (Finset.single_le_sum (fun k _ => sq_nonneg (cdist (x k) (y k) : ℝ)) (Finset.mem_univ j))

private theorem adm_slow_of_profile {a : ℝ} (ha : 0 < a) (y₀ : TorusSite N)
    {f : TorusField N} (hl : ∀ z, Real.exp (-a * torusDist z y₀) ≤ f z)
    (hu : ∀ z, f z ≤ (1 + a) * Real.exp (-a * torusDist z y₀)) :
    AdmSlow (2 * a) f := by
  refine ⟨fun z => (Real.exp_pos _).trans_le (hl z), fun x y => ?_⟩
  by_cases h : x = y
  · subst y
    rw [coercive_dist_self, mul_zero, Real.exp_zero, one_mul]
  have hdist := adm_distance_one h
  have htri := convex_dist_triangle x y y₀
  calc
    _ ≤ (1 + a) * Real.exp (-a * torusDist y y₀) := hu y
    _ ≤ Real.exp a * Real.exp (-a * torusDist y y₀) :=
      mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp a) (Real.exp_nonneg _)
    _ = Real.exp (a - a * torusDist y y₀) := by rw [← Real.exp_add, sub_eq_add_neg, neg_mul]
    _ ≤ Real.exp (2 * a * torusDist x y + -a * torusDist x y₀) := by
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_left hdist ha.le
      have h₂ := mul_le_mul_of_nonneg_left htri ha.le
      linarith only [h₁, h₂]
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (hl x) (Real.exp_nonneg _)

private theorem adm_profile_weight {a r : ℝ} (ha : 3 * r ≤ a) (hr : 0 ≤ r)
    (ys : Fin 3 → TorusSite N) (z : TorusSite N) :
    Real.exp (-a * torusDist z (ys 0)) ≤
      Real.exp (r * admSeparation ys) * Real.exp (-r * ∑ i, torusDist z (ys i)) := by
  have h (i : Fin 3) := convex_dist_triangle z (ys 0) (ys i)
  rw [← Real.exp_add, admSeparation, Fin.sum_univ_three]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (h 1) hr
  have h₂ := mul_le_mul_of_nonneg_left (h 2) hr
  have h₃ := mul_le_mul_of_nonneg_right ha (coercive_dist_nonneg z (ys 0))
  linarith only [h₁, h₂, h₃]

private theorem adm_weighted_sqrt_le {w f : TorusField N} (hw : IsWeight w)
    (hf : ∀ y, 0 ≤ f y) :
    √(∑ y, w y * f y ^ 2) ≤ ∑ y, √(w y) * f y := by
  have hh (y : TorusSite N) : 0 ≤ √(w y) * f y := mul_nonneg (Real.sqrt_nonneg _) (hf y)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Finset.sum_nonneg fun y _ => hh y, ?_⟩
  have he (y : TorusSite N) : (√(w y) * f y) ^ 2 = w y * f y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hw y).1]
  simpa only [he] using Finset.sum_sq_le_sq_sum_of_nonneg (fun y _ => hh y)

@[expose] public noncomputable def admProbeConstant (a : ℝ) : ℝ :=
  (8 / 6) * ((a / 3) ^ 3)⁻¹ * ((1 + a) * convexExpMass a) ^ 2 * (1 + a)

public theorem adm_probeConstant_pos {a : ℝ} (ha : 0 < a) : 0 < admProbeConstant a := by
  have hm := convexExpMass_pos ha
  unfold admProbeConstant
  positivity

public theorem adm_entry_of_diagonal {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    {a r B : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (har : 3 * r ≤ a) (hB : 0 ≤ B)
    {x w : TorusField N} (hw : IsWeight w)
    (hdiag : ∀ f : TorusField N, AdmSlow (2 * a) f →
      |iteratedFDeriv ℝ 3 H x (fun _ => f)| ≤ B * (∑ y, f y) ^ 2 * √(∑ y, w y * f y ^ 2))
    (ys : Fin 3 → TorusSite N) :
    |derivEntry 3 H x ys| ≤
      (admProbeConstant a * B) * Real.exp ((a + r) * admSeparation ys) *
        env r (fun z => √(w z)) ys := by
  let d := admSeparation ys
  let g (z : TorusSite N) := Real.exp (-a * torusDist z (ys 0))
  let t (i : Fin 3) := (a / 3) * g (ys i)
  let u (i : Fin 3) : TorusField N := t i • Pi.single (ys i) 1
  let L := (1 + a) * convexExpMass a
  let W := (1 + a) * Real.exp (r * d) * env r (fun z => √(w z)) ys
  have ht (i : Fin 3) : 0 < t i := mul_pos (by positivity) (Real.exp_pos _)
  have hu (i : Fin 3) (z : TorusSite N) : 0 ≤ u i z ∧ u i z ≤ (a / 3) * g z := by
    by_cases hz : z = ys i
    · subst z
      simp only [u, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, t]
      exact ⟨(ht i).le, le_rfl⟩
    · simp only [u, Pi.smul_apply, Pi.single_eq_of_ne hz, smul_eq_mul, mul_zero]
      exact ⟨le_rfl, mul_nonneg (by positivity) (Real.exp_nonneg _)⟩
  have hpol (α β χ : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
      (hχ : χ ∈ Set.Icc (0 : ℝ) 1) :
      |iteratedFDeriv ℝ 3 H x (fun _ => g + α • u 0 + β • u 1 + χ • u 2)| ≤ B * L ^ 2 * W := by
    let f : TorusField N := g + α • u 0 + β • u 1 + χ • u 2
    have hl (z : TorusSite N) : g z ≤ f z := by
      have h₀ := mul_nonneg hα.1 (hu 0 z).1
      have h₁ := mul_nonneg hβ.1 (hu 1 z).1
      have h₂ := mul_nonneg hχ.1 (hu 2 z).1
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith only [h₀, h₁, h₂]
    have hupper (z : TorusSite N) : f z ≤ (1 + a) * g z := by
      have hp (i : Fin 3) (c : ℝ) (hc : c ≤ 1) := (mul_le_of_le_one_left (hu i z).1 hc).trans (hu i z).2
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith only [hp 0 α hα.2, hp 1 β hβ.2, hp 2 χ hχ.2]
    have hf := adm_slow_of_profile ha (ys 0) hl hupper
    have hsum : ∑ z, f z ≤ L := by
      unfold L
      calc
        _ ≤ ∑ z, (1 + a) * g z := Finset.sum_le_sum fun z _ => hupper z
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          unfold g
          simp_rw [torusDist_comm _ (ys 0)]
          exact mul_le_mul_of_nonneg_left (convex_sum_exp _ ha _) (by positivity)
    have hweight : √(∑ z, w z * f z ^ 2) ≤ W := by
      refine (adm_weighted_sqrt_le hw fun z => (hf.1 z).le).trans ?_
      unfold W env
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      calc
        _ ≤ √(w z) * ((1 + a) * g z) := mul_le_mul_of_nonneg_left (hupper z) (Real.sqrt_nonneg _)
        _ ≤ √(w z) * ((1 + a) * (Real.exp (r * d) * Real.exp (-r * ∑ i, torusDist z (ys i)))) := by
          gcongr
          exact adm_profile_weight har hr ys z
        _ = _ := by ring
    exact (hdiag f hf).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => (hf.1 z).le) hsum 2) hB)
      hweight (Real.sqrt_nonneg _)
      (by have := convexExpMass_pos ha; dsimp [L]; positivity))
  have h := adm_polarize hH x g (u 0) (u 1) (u 2) hpol
  let A := iteratedFDeriv ℝ 3 H x
  have he : ![u 0, u 1, u 2] = fun i => t i • Pi.single (ys i) 1 := by
    funext j
    fin_cases j <;> rfl
  change |A ![u 0, u 1, u 2]| ≤ _ at h
  rw [he, A.map_smul_univ, smul_eq_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => (ht i).le)] at h
  change (∏ i, t i) * |derivEntry 3 H x ys| ≤ _ at h
  have hprod : ∏ i, t i = (a / 3) ^ 3 * Real.exp (-a * d) := by
    rw [Fin.prod_univ_three]
    simp only [t, g, coercive_dist_self, mul_zero, Real.exp_zero, mul_one, d, admSeparation, torusDist_comm (ys 0)]
    rw [show -a * (torusDist (ys 1) (ys 0) + torusDist (ys 2) (ys 0)) =
      -a * torusDist (ys 1) (ys 0) + -a * torusDist (ys 2) (ys 0) by ring, Real.exp_add]
    ring
  rw [hprod, mul_comm _ |derivEntry 3 H x ys|, ← le_div_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  unfold W L admProbeConstant
  change _ = _ * Real.exp ((a + r) * d) * _
  rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, show -(-a * d) = a * d by ring,
    show (a + r) * d = a * d + r * d by ring, Real.exp_add]
  ring

end Phi44.Proofs
