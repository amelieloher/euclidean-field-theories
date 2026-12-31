module

public import SigmaModel.Proofs.Tools.SpinJet.Relative

/-! Longitudinal energy expansion for ModelTaylor (L2081–L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Tools

/-- The longitudinal error after retaining the quadratic tangential term is quartic.
This identity holds globally on the sphere. -/
theorem normal_tang_remainder {n : ℕ} (e v : Sph n) :
    inner ℝ (e : Amb n) (v : Amb n) - 1 +
        inner ℝ (tang (e : Amb n) v) (tang (e : Amb n) v) / 2 =
      -(inner ℝ (e : Amb n) (v : Amb n) - 1) ^ 2 / 2 := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  have hv : inner ℝ (v : Amb n) (v : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  unfold tang
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, he, hv, real_inner_comm (v : Amb n) (e : Amb n)]
  ring

/-- Orthogonal splitting of the inner product of two chords, in a common pole. -/
theorem chord_inner_split {n : ℕ} (e a b c d : Sph n) :
    inner ℝ ((b : Amb n) - a) ((d : Amb n) - c) =
      inner ℝ (tang (e : Amb n) b - tang (e : Amb n) a)
        (tang (e : Amb n) d - tang (e : Amb n) c) +
      (inner ℝ (e : Amb n) b - inner ℝ (e : Amb n) a) *
        (inner ℝ (e : Amb n) d - inner ℝ (e : Amb n) c) := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  unfold tang
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, he, real_inner_comm (a : Amb n) (e : Amb n),
    real_inner_comm (b : Amb n) (e : Amb n)]
  ring

/-- A moving pole also has the quadratic normal bound, because both vectors have unit norm. -/
theorem moving_normal_jet {G : Type} {n r : ℕ} {u B : ℝ} {V : Config G n}
    (e f : Config G n → Sph n)
    (h : JetAt r u (fun v => (f v : Amb n) - e v) V B) :
    JetAt r u (fun v => inner ℝ (e v : Amb n) (f v : Amb n) - 1) V
      (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B ^ 2 / 2) := by
  have he (v : Config G n) : inner ℝ (e v : Amb n) (e v : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  have hf : (fun v => inner ℝ (e v : Amb n) (f v : Amb n) - 1) =
      (fun v => (-1 / 2 : ℝ) • inner ℝ ((f v : Amb n) - e v)
        ((f v : Amb n) - e v)) := by
    funext v
    rw [smul_eq_mul, ← unit_normal_identity, inner_sub_right, he]
  rw [hf]
  convert jetAt_smul (jetAt_inner h h) (-1 / 2) using 1
  rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
  ring

/-- The normal error of the quadratic approximation has four small chord factors. -/
theorem moving_normal_remainder_jet {G : Type} {n r : ℕ} {u B : ℝ}
    {V : Config G n} (e f : Config G n → Sph n)
    (h : JetAt r u (fun v => (f v : Amb n) - e v) V B) :
    JetAt r u (fun v => inner ℝ (e v : Amb n) (f v : Amb n) - 1 +
      inner ℝ (tang (e v : Amb n) (f v : Amb n))
        (tang (e v : Amb n) (f v : Amb n)) / 2) V
      ((2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2) ^ 3 * B ^ 4 / 8) := by
  have hn := moving_normal_jet e f h
  have hh := jetAt_smul (jetAt_mul hn hn) (-1 / 2)
  have he : (fun v => inner ℝ (e v : Amb n) (f v : Amb n) - 1 +
      inner ℝ (tang (e v : Amb n) (f v : Amb n))
        (tang (e v : Amb n) (f v : Amb n)) / 2) =
      (fun v => (-1 / 2 : ℝ) • ((inner ℝ (e v : Amb n) (f v : Amb n) - 1) *
        (inner ℝ (e v : Amb n) (f v : Amb n) - 1))) := by
    funext v
    rw [normal_tang_remainder]
    simp only [smul_eq_mul]
    ring
  rw [he]
  convert hh using 1
  rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
  ring

end SigmaModel.ModelTaylorAux
