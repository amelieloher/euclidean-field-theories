module

public import Phi44.Proofs.S7.Capacity.TrialLocalization
public import Phi44.Proofs.S7.Capacity.ComparisonCutoff
import Phi44.Proofs.S7.Capacity.OscillationGeometry
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacity lower bound for an extension

Paper lines 1117–1126. Localize a trial at each capacity cutoff and
compare with the block value using the cutoff minimizers. The coefficient
of the block value is absorbed using the small constant-mode error.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem capacity_value_envelope {a : ℝ} (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (w h : TorusField N), (∀ x, 0 ≤ w x) →
      ∑ y, env (2 * a) w ![y] * h y ^ 2 ≤
        C * ((∑ x, w x * h x ^ 2) + ∑ x, w x * capacityOscillation a h x ^ 2) := by
  obtain ⟨K, hK, hm⟩ := capacity_exp_mass (show 0 < 2 * a by positivity)
  let C := 2 * K + 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N _ w h hw
  simp only [env, Fin.sum_univ_one, Matrix.cons_val_zero, sum_mul]
  rw [sum_comm, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hterm (y : TorusSite N) :
      w x * Real.exp (-(2 * a) * torusDist x y) * h y ^ 2 ≤
        (2 * (w x * h x ^ 2)) * Real.exp (-(2 * a) * torusDist x y) +
           (2 * w x) * (Real.exp (-a * torusDist x y) * (h y - h x) ^ 2) := by
    have hh : h y ^ 2 ≤ 2 * h x ^ 2 + 2 * (h y - h x) ^ 2 := by
      nlinarith only [sq_nonneg (2 * h x - h y)]
    have he : Real.exp (-(2 * a) * torusDist x y) ≤ Real.exp (-a * torusDist x y) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha.le (coercive_dist_nonneg x y)])
    have he' := mul_le_mul_of_nonneg_right he (sq_nonneg (h y - h x))
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (hw x) (Real.exp_pos (-(2 * a) * torusDist x y)).le),
      mul_le_mul_of_nonneg_left he' (hw x)]
  refine (sum_le_sum fun y _ => hterm y).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← capacity_oscillation_sq]
  have hmass := mul_le_mul_of_nonneg_left (hm N x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (mul_nonneg (hw x) (sq_nonneg (h x))))
  dsimp only [C]
  nlinarith only [hmass, mul_nonneg (hw x) (sq_nonneg (h x)), mul_nonneg hK.le
    (mul_nonneg (hw x) (sq_nonneg (capacityOscillation a h x)))]

/-- Energy comparison after choosing the small constant-mode error.
The small bounds in the hypotheses are the two finite-scale absorption
conditions on the IMS errors. -/
public theorem capacity_energy_lower_of (hSq : CompletingSquare.Stmt) {a K : ℝ}
    (ha : 0 < a) (hK : 0 < K) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 / 2 ∧
    ∀ r > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ B₂ > (0 : ℝ),
    ∀ (b N : ℕ) [NeZero b] [NeZero N]
      (P : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N)),
      (∀ x, 0 ≤ w x) → P.IsSymm → FormLE 0 P →
      ∀ A ≥ (0 : ℝ), (∀ x y, |P x y| ≤ A * env r w ![x, y]) →
      let Q := -laplacian (b * N) + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
      Q.PosDef →
      ∀ (W h : TorusField N) (f : TorusField (b * N)), (∀ y, 0 ≤ W y) →
      (∀ y x, torusDist x (scaleSite b y) ≤ 3 * b + 1 →
        |h y - (b : ℝ) * f x| ≤ K * (capacityOscillation a h y + η * |h y|)) →
      (∀ y x k, torusDist x (scaleSite b y) ≤ 3 * b + 1 →
        |(b : ℝ) * f (x + unitSite k) - (b : ℝ) * f x| ≤
          K * (capacityOscillation a h y + η * |h y|) / b) →
      (∀ y, capacityMinEnergy Q P (blockCutoff b y) =
        (b : ℝ) ^ 2 / capacityConst * W y) →
      (∃ U : TorusSite N → TorusField (b * N), ∀ y,
        capacityTrialEnergy Q P (blockCutoff b y) (U y) = (b : ℝ) ^ 2 / capacityConst * W y ∧
        A * B₂ * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w (U y) ≤
          (b : ℝ) ^ 2 * env (2 * a) W ![y]) →
      ∀ u : TorusField (b * N),
      B₁ * A * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u ≤
        capacityTrialEnergy Q P f u + ∑ y, W y * capacityOscillation a h y ^ 2 →
      ∑ y, W y * h y ^ 2 ≤
        C * (capacityTrialEnergy Q P f u + ∑ y, W y * capacityOscillation a h y ^ 2) := by
  obtain ⟨C₀, hC₀, hcount⟩ := capacity_cutoff_overlap
  obtain ⟨C₁, hC₁, hosc⟩ := capacity_oscillation_envelope ha
  obtain ⟨C₂, hC₂, hvalue⟩ := capacity_value_envelope ha
  let L : ℝ := 4 / 3
  let D := C₀ + 2 + C₀ * (3 + 16 * L ^ 2)
  have hc : 0 < capacityConst := by norm_num [capacityConst]
  let F := 32 * K ^ 2 * (9 / capacityConst + C₁ + C₂ + 1)
  have hF : 0 < F := by dsimp [F]; positivity
  let η := min (1 / 2 : ℝ) (Real.sqrt (1 / (4 * capacityConst * F)))
  have hη : 0 < η := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  let C := 4 * capacityConst * (D + 1 + 2 * F)
  have hD : 1 ≤ D := by dsimp only [D]; nlinarith only [hC₀, mul_nonneg hC₀.le (sq_nonneg L)]
  refine ⟨C, η, by dsimp [C]; positivity, hη, min_le_left _ _, ?_⟩
  intro r hr
  obtain ⟨B₁, hB₁, hLoc⟩ := capacity_trial_localization hr
  obtain ⟨B₂, hB₂, hMul⟩ := capacity_trial_mul hr
  refine ⟨(C₀ + 2 * C₀ ^ 2) * L ^ 2 * B₁, by positivity, B₂, hB₂, ?_⟩
  intro b N _ _ P w hw hPs hP A hA hPe Q hQ W h f hW hv hg hcap hU u hu
  obtain ⟨U, hU⟩ := hU
  let O := ∑ y, W y * capacityOscillation a h y ^ 2
  let T := ∑ y, W y * h y ^ 2
  let E := capacityTrialEnergy Q P f u
  let χ := blockCutoff b (N' := N)
  have hO : 0 ≤ O := sum_nonneg fun y _ => mul_nonneg (hW y) (sq_nonneg _)
  have hT : 0 ≤ T := sum_nonneg fun y _ => mul_nonneg (hW y) (sq_nonneg _)
  have hE : 0 ≤ E := by
    have hP₀ : 0 ≤ u ⬝ᵥ (P *ᵥ u) := by simpa only [zero_mulVec, dotProduct_zero] using hP u
    exact add_nonneg hP₀ (coercive_energy_nonneg b (u - f))
  have hlocal :
      ∑ y, capacityMinEnergy Q P (fun z => χ y z * f z) ≤ D * E + O := by
    have hlip (i : TorusSite N) (x y : TorusSite (b * N)) :
        |χ i x - χ i y| ≤ (L / b) * torusDist x y := by
      refine (capacity_cutoff_lipschitz i x y).trans_eq ?_
      dsimp only [L]
      ring
    have h := hLoc (b * N) b u f w hw χ C₀ L A hC₀.le (by norm_num [L]) hA
      (fun y x => capacity_cutoff_bounds (b := b) y x) (hcount b N) hlip P hP hPe
    refine (sum_le_sum fun y _ => capacity_minEnergy_le_trial_of hSq Q P hQ hPs hP
      (fun z => χ y z * f z) (fun z => χ y z * u z)).trans (h.trans ?_)
    change _ ≤ D * E + O
    change (C₀ + 2 * C₀ ^ 2) * L ^ 2 * B₁ * A * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u ≤ E + O at hu
    calc
      _ = (C₀ + 1 + C₀ * (3 + 16 * L ^ 2)) * E +
          ((C₀ + 2 * C₀ ^ 2) * L ^ 2 * B₁ * A * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u) := by ring
      _ ≤ _ := by dsimp only [D]; linarith only [hu]
  let s (y : TorusSite N) := K * (capacityOscillation a h y + η * |h y|)
  let g (y : TorusSite N) (z : TorusSite (b * N)) := χ y z * (h y / b - f z)
  have hs (y : TorusSite N) : 0 ≤ s y :=
    mul_nonneg hK.le (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hη.le (abs_nonneg _)))
  have hcomp (y : TorusSite N) : capacityMinEnergy Q P (g y) ≤
      (4 * s y) ^ 2 * ((9 / capacityConst) * W y + env (2 * a) W ![y]) := by
    let m (z : TorusSite (b * N)) := capacityOuterCutoff b y z * (h y - (b : ℝ) * f z)
    obtain ⟨hm, hm', hcut⟩ := capacity_comparison_cutoff y f (h y) (hs y) (hv y) (hg y)
    have hgt : g y = (b : ℝ)⁻¹ • (fun z => m z * χ y z) := by
      funext z
      change χ y z * (h y / b - f z) = (b : ℝ)⁻¹ * (m z * χ y z)
      have hh : m z * χ y z = (h y - (b : ℝ) * f z) * χ y z := hcut z
      rw [hh]
      have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      field_simp [hb₀]
    have ht := hMul (b * N) b (U y) (χ y) w m hw A (4 * s y) hA (mul_nonneg (by norm_num) (hs y)) hm hm' P hP hPe
    rw [hgt, capacity_minEnergy_homogeneous_of hSq Q P hQ hPs hP]
    have htrial := capacity_minEnergy_le_trial_of hSq Q P hQ hPs hP
      (fun z => m z * χ y z) (fun z => m z * U y z)
    have hU₀ := hU y
    have hh := ht.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hU₀.1.le (by norm_num)) hU₀.2) (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left (htrial.trans hh) (sq_nonneg ((b : ℝ)⁻¹))).trans_eq ?_
    have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    field_simp [hc.ne', hb₀]
  have hη₁ : η ≤ 1 := (min_le_left _ _ : η ≤ 1 / 2).trans (by norm_num)
  have hη₂ : η ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hη.le hη₁ 2
  have hηsmall : 2 * capacityConst * F * η ^ 2 ≤ 1 / 2 := by
    have hh := pow_le_pow_left₀ hη.le (min_le_right (1 / 2 : ℝ) (Real.sqrt (1 / (4 * capacityConst * F)))) 2
    rw [Real.sq_sqrt (by positivity)] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    field_simp [hc.ne', hF.ne']
    norm_num
  have hcompsum : ∑ y, capacityMinEnergy Q P (g y) ≤ F * (O + η ^ 2 * T) := by
    have hAmp (y : TorusSite N) :
        (4 * s y) ^ 2 ≤ 32 * K ^ 2 * (capacityOscillation a h y ^ 2 + η ^ 2 * h y ^ 2) := by
      have hh := sq_nonneg (capacityOscillation a h y - η * |h y|)
      dsimp only [s]
      have hsum : (capacityOscillation a h y + η * |h y|) ^ 2 ≤
          2 * (capacityOscillation a h y ^ 2 + η ^ 2 * h y ^ 2) := by
        nlinarith only [hh, show (η * |h y|) ^ 2 = η ^ 2 * h y ^ 2 by rw [mul_pow, sq_abs]]
      nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 16 * K ^ 2 by positivity)]
    have hen (y : TorusSite N) : 0 ≤ env (2 * a) W ![y] :=
      sum_nonneg fun z _ => mul_nonneg (hW z) (Real.exp_pos _).le
    have hbound (y : TorusSite N) :
        capacityMinEnergy Q P (g y) ≤ 32 * K ^ 2 *
          ((9 / capacityConst) * (W y * capacityOscillation a h y ^ 2) +
           (9 / capacityConst) * η ^ 2 * (W y * h y ^ 2) +
           env (2 * a) W ![y] * capacityOscillation a h y ^ 2 +
           η ^ 2 * (env (2 * a) W ![y] * h y ^ 2)) := by
      exact (hcomp y).trans ((mul_le_mul_of_nonneg_right (hAmp y)
        (add_nonneg (mul_nonneg (by positivity) (hW y)) (hen y))).trans_eq (by ring))
    refine (sum_le_sum fun y _ => hbound y).trans ?_
    simp only [← mul_sum, sum_add_distrib]
    let U₁ := ∑ y, env (2 * a) W ![y] * capacityOscillation a h y ^ 2
    let U₂ := ∑ y, env (2 * a) W ![y] * h y ^ 2
    change 32 * K ^ 2 * ((9 / capacityConst) * O + (9 / capacityConst) * η ^ 2 * T +
        U₁ + η ^ 2 * U₂) ≤ F * (O + η ^ 2 * T)
    dsimp only [F]
    rw [mul_assoc (32 * K ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (sq_nonneg K))
    have h₁ : ∑ y, env (2 * a) W ![y] * capacityOscillation a h y ^ 2 ≤ C₁ * O := hosc N h W hW
    have h₂ : η ^ 2 * ∑ y, env (2 * a) W ![y] * h y ^ 2 ≤ η ^ 2 * (C₂ * (T + O)) :=
      mul_le_mul_of_nonneg_left (hvalue N W h hW) (sq_nonneg η)
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_right hη₂ (mul_nonneg hC₂.le hO),
      hO, mul_nonneg (sq_nonneg η) hT, mul_nonneg hC₁.le (mul_nonneg (sq_nonneg η) hT)]
  have hWsum : T / capacityConst ≤
      2 * ∑ y, capacityMinEnergy Q P (fun z => χ y z * f z) + 2 * ∑ y, capacityMinEnergy Q P (g y) := by
    rw [div_eq_mul_inv, mul_comm, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have he : (h y / b) • χ y = (fun z => χ y z * f z) + g y := by
      funext z
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hh := capacity_minEnergy_add_le_of hSq Q P hQ hPs hP
      (fun z => χ y z * f z) (g y)
    rw [← he, capacity_minEnergy_homogeneous_of hSq Q P hQ hPs hP, hcap y] at hh
    convert hh using 1
    have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    field_simp [hc.ne', hb₀]
  have hmain : T / capacityConst ≤ 2 * (D * E + O) + 2 * (F * (O + η ^ 2 * T)) :=
    hWsum.trans (add_le_add (mul_le_mul_of_nonneg_left hlocal (by norm_num))
      (mul_le_mul_of_nonneg_left hcompsum (by norm_num)))
  have hh := mul_le_mul_of_nonneg_left hmain hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at hh
  have hsmall := mul_le_mul_of_nonneg_right hηsmall hT
  have hT' : T ≤ 4 * capacityConst * (D * E + (1 + F) * O) := by
    linarith only [hh, hsmall]
  change T ≤ (4 * capacityConst * (D + 1 + 2 * F)) * (E + O)
  rw [mul_assoc]
  refine hT'.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hc.le))
  calc
    _ ≤ (D + 1 + 2 * F) * E + (D + 1 + 2 * F) * O :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hF]) hE)
        (mul_le_mul_of_nonneg_right (by linarith only [hD, hF]) hO)
    _ = _ := by ring

end Phi44.Proofs
