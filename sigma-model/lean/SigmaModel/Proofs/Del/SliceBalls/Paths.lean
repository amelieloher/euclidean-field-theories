module

public import SigmaModel.Proofs.Del.SliceBalls.Comparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Triangle

/-! Path summation for `DelSliceBalls`, P2:L3933–3944. -/

public section

namespace SigmaModel.DelSliceBalls

open Compact Del Set InnerProductGeometry
open scoped ENNReal

private theorem sphere_dist_le_angle {n : ℕ} (a b : Sph n) :
    dist a b ≤ angle (a : Amb n) (b : Amb n) := by
  let t := angle (a : Amb n) (b : Amb n)
  have ht : 0 ≤ t := angle_nonneg _ _
  have hcos := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle
    (a : Amb n) (b : Amb n)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at hcos
  change dist a b * dist a b = _ at hcos
  have hsin := Real.abs_sin_half t
  have hsin2 := congrArg (fun y : ℝ => y ^ 2) hsin
  rw [sq_abs, Real.sq_sqrt (by linarith [Real.cos_le_one t])] at hsin2
  have hb : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := Real.sin_sq_le_sq
  have hs : dist a b ^ 2 ≤ t ^ 2 := by
    change dist a b * dist a b = 1 * 1 + 1 * 1 - 2 * 1 * 1 * Real.cos t at hcos
    linarith [sq (dist a b)]
  exact le_of_pow_le_pow_left₀ two_ne_zero ht hs

private theorem time_grid {l r : ℝ} (hl : 0 ≤ l) (K : ℕ)
    (hK : 0 < K) (hKl : l ≤ K * (r / 2)) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ a K = l ∧ (∀ j ≤ K, a j ∈ Icc 0 l) ∧
      ∀ j < K, |a j - a (j + 1)| ≤ r / 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨fun j => j * (l / K), by simp, ?_, ?_, ?_⟩
  · field_simp
  · intro j hj
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (K : ℝ) * (l / K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _ = l := by field_simp
  · intro j _
    dsimp only
    rw [Nat.cast_add, Nat.cast_one,
      show (j : ℝ) * (l / K) - ((j : ℝ) + 1) * (l / K) = -(l / K) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hK').2
    simpa [mul_comm] using hKl

variable {R : ℕ} [NeZero R]

private theorem arc_sqDist {t : Tests} {P : Finset (Site R R)} {E : Spins R 3 → ℝ}
    {H δ l r : ℝ} {u v : Spins R 3} (hp : compactArc t P E H δ l u v)
    {e : Spins R 3} (he : agreesOff P e u) {K : ℕ} (hK : 0 < K) (hKl : l ≤ K * (r / 2))
    (hr : 0 < r) (a : Spins R 3 → ℂ) {m G : ℝ≥0∞}
    (hnear : ∀ q q', agreesOff P e q → agreesOff P e q' →
      marginAt t P δ q → marginAt t P δ q' → E q ≤ H → E q' ≤ H →
      dist q q' ≤ r / 2 → m * sqDist (a q) (a q') ≤ G) :
    m * sqDist (a u) (a v) ≤ 6 ^ K * G := by
  obtain ⟨hl, p, hp₀, hp₁, hpath, hspeed⟩ := hp
  obtain ⟨s, hs₀, hs₁, hs, hstep⟩ := time_grid hl K hK hKl
  have h := chain_sqDist (fun j => a (p (s j))) (w := m) (M := G) (L := K) ?_
  · simpa only [hs₀, hs₁, hp₀, hp₁] using h
  · intro j hj
    have hj' := hs j hj.le
    have hnext := hs (j + 1) (Nat.succ_le_of_lt hj)
    obtain ⟨h₁, hm₁, hE₁⟩ := hpath _ hj'
    obtain ⟨h₂, hm₂, hE₂⟩ := hpath _ hnext
    apply hnear _ _ (fun x hx => (he x hx).trans (h₁ x hx))
      (fun x hx => (he x hx).trans (h₂ x hx)) hm₁ hm₂ hE₁ hE₂
    refine (dist_pi_le_iff (by positivity)).2 fun x => ?_
    exact (sphere_dist_le_angle _ _).trans ((hspeed _ hj' _ hnext x).trans (hstep j hj))

/-- Cost of the entire path from the cost of one short arc step and one prescribed jump. -/
theorem path_sqDist {t : Tests} {P faces : Finset (Site R R)} {U : Spins R 3 → ℝ}
    {ψ : ℝ → ℝ} {D s eps δ length r : ℝ} {frame : Sph 3 → Sph 3} {N : ℕ}
    {q q' e : Spins R 3} (hq : agreesOff P e q)
    (hp : BallPath t P faces U ψ D s frame eps δ length N q q')
    {K : ℕ} (hK : 0 < K) (hKl : length ≤ K * (r / 2)) (hr : 0 < r)
    (a : Spins R 3 → ℂ) {m G J : ℝ≥0∞}
    (hnear : ∀ u v, agreesOff P e u → agreesOff P e v →
      marginAt t P δ u → marginAt t P δ v →
      spinEnergy t U u ≤ max (spinEnergy t U q) (spinEnergy t U q') + 4 * eps →
      spinEnergy t U v ≤ max (spinEnergy t U q) (spinEnergy t U q') + 4 * eps →
      dist u v ≤ r / 2 → m * sqDist (a u) (a v) ≤ G)
    (hjump : ∀ u v, agreesOff P e u → agreesOff P e v →
      marginAt t P δ u → marginAt t P δ v →
      spinEnergy t U u ≤ max (spinEnergy t U q) (spinEnergy t U q') + 4 * eps →
      spinEnergy t U v ≤ max (spinEnergy t U q) (spinEnergy t U q') + 4 * eps →
      profileJump ψ D s frame faces (spinEnergy t U)
        (max (spinEnergy t U q) (spinEnergy t U q')) eps δ u v →
      m * sqDist (a u) (a v) ≤ J) :
    m * sqDist (a q) (a q') ≤ 6 ^ N * (6 ^ K * G + J) := by
  obtain ⟨k, hk, v, len, hv₀, hv₁, hl, hlen, hv, hs⟩ := hp
  let j' (j : ℕ) : Fin (k + 1) := ⟨min j k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have h0 : j' 0 = 0 := by ext; simp [j']
  have h1 : j' k = Fin.last k := by ext; simp [j']
  have he (i : Fin (k + 1)) : agreesOff P e (v i) :=
    fun x hx => (hq x hx).trans ((hv i).1 x hx)
  have hh : ∀ j < k, m * sqDist (a (v (j' j))) (a (v (j' (j+1)))) ≤ 6 ^ K * G + J := by
    intro j hj
    let i : Fin k := ⟨j, hj⟩
    have hi₁ : j' j = i.castSucc := by ext; exact min_eq_left hj.le
    have hi₂ : j' (j + 1) = i.succ := by ext; exact min_eq_left (Nat.succ_le_of_lt hj)
    rw [hi₁, hi₂]
    rcases hs i with harc | hjmp
    · have hi : len i ≤ length :=
        (Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i)).trans hlen
      exact (arc_sqDist harc (he _) hK (hi.trans hKl) hr a hnear).trans le_self_add
    · exact (hjump _ _ (he _) (he _) (hv _).2.1 (hv _).2.1 (hv _).2.2 (hv _).2.2 hjmp).trans
        le_add_self
  have h := chain_sqDist (fun j => a (v (j' j))) hh
  rw [h0, h1, hv₀, hv₁] at h
  exact h.trans (mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hk) _)

end SigmaModel.DelSliceBalls
