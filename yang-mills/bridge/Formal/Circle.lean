import SpecialUnitary
import Native

/-!
Quantization of periodic SU(n+2) Cartan fields. A discrete intermediate
value argument chooses a power of the elementary m-th root in two colors.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.SU

open Matrix Lattice
open scoped Matrix.Norms.Frobenius

private def vector (n : ℕ) (t : ℝ) : Idx n → ℂ :=
  Fin.cons (α:=fun _ => ℂ) (Complex.exp (t * Complex.I))
    (Fin.cons (α:=fun _ => ℂ) (Complex.exp ((↑(-t):ℂ) * Complex.I)) (fun _ : Fin n => 1))

private lemma unit (n : ℕ) (t : ℝ) :
    diagonal (vector n t) ∈ unitaryGroup (Idx n) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  have pair (x : ℝ) : Complex.exp (x * Complex.I) * star (Complex.exp (x * Complex.I)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  change vector n t i * star (vector n t i) = 1
  refine Fin.cases ?_ (fun j => ?_) i
  · exact pair t
  refine Fin.cases ?_ (fun k => ?_) j
  · exact pair (-t)
  simp [vector]

def phase (n : ℕ) (t : ℝ) : (group n).El :=
  ⟨⟨diagonal (vector n t),unit n t⟩, by
    change (diagonal (vector n t)).det = 1
    rw [det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp [vector,Complex.exp_neg,Complex.exp_ne_zero]⟩

private lemma mat_phase (n : ℕ) (t : ℝ) :
    (group n).mat (phase n t) = diagonal (vector n t) := rfl

theorem phase_add (n : ℕ) (s t : ℝ) :
    phase n (s+t) = phase n s * phase n t := by
  apply (group n).mat_injective
  rw [Gauge.mat_mul]
  change diagonal (vector n (s+t)) = diagonal (vector n s) * diagonal (vector n t)
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [vector,add_mul,Complex.exp_add]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [vector,mul_add,Complex.exp_add,mul_comm]
  simp [vector]

theorem phase_zero (n : ℕ) : phase n 0 = 1 := by
  have e := phase_add n 0 0
  apply mul_left_cancel (a:=phase n 0)
  simpa only [add_zero,mul_one] using e.symm

theorem phase_two_pi (n : ℕ) : phase n (2*Real.pi) = 1 := by
  apply (group n).mat_injective
  rw [mat_phase,Gauge.mat_one,← diagonal_one]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [vector,Complex.exp_two_pi_mul_I]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [vector,Complex.exp_neg,Complex.exp_two_pi_mul_I]
  simp [vector]

theorem phase_pow (n k : ℕ) (t : ℝ) : phase n t ^ k = phase n (k*t) := by
  induction k with
  | zero => simp [phase_zero]
  | succ k ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,phase_add]

theorem phase_chord (n : ℕ) (t : ℝ) :
    (group n).chord (phase n t) ^ 2 = 4*(1-Real.cos t)/(n+2) := by
  rw [Gauge.chord_price,Gauge.price]
  change 2 * (1 - (diagonal (vector n t)).trace.re / (((n+2:ℕ):ℝ))) = _
  rw [trace_diagonal,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [vector,Complex.exp_re]
  field_simp
  ring

theorem phase_small (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (group n).chord (phase n t) ≤ t := by
  refine (sq_le_sq₀ ((group n).chord_nonneg _) ht).mp ?_
  rw [phase_chord,div_le_iff₀ (by positivity)]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=t),mul_nonneg (sq_nonneg t) (Nat.cast_nonneg (α:=ℝ) n)]

theorem phase_far (n : ℕ) : 0 < (group n).chord (phase n Real.pi) := by
  have h : 0 < (group n).chord (phase n Real.pi) ^ 2 := by
    rw [phase_chord,Real.cos_pi]; positivity
  exact lt_of_le_of_ne ((group n).chord_nonneg _) (fun e => by rw [← e] at h; norm_num at h)

private lemma discrete {G : Gauge} {x : G.El} {a : ℝ} (ha : 0 < a) (hx : G.chord x ≤ a)
    (exists_far : ∃ k : ℕ, a ≤ G.chord (x^k)) :
    ∃ k : ℕ, a ≤ G.chord (x^k) ∧ G.chord (x^k) ≤ 2*a := by
  classical
  have he := Nat.find_spec exists_far
  refine ⟨Nat.find exists_far,he,?_⟩
  generalize e : Nat.find exists_far = k at he ⊢
  cases k with
  | zero => rw [pow_zero,Gauge.chord_one] at he; linarith
  | succ k =>
    have h : G.chord (x^k) < a := lt_of_not_ge <|
      Nat.find_min exists_far (show k < Nat.find exists_far by omega)
    rw [pow_succ]
    exact (G.chord_triangle _ _).trans (by linarith)

/-- There is a rotator at any requested size above one grid step and
below the half-turn. The rule has no dependence on the density. -/
theorem quantize (n : ℕ) (m : Side) (hm : Even m.val)
    {a : ℝ} (ha : 0 < a) (lower : 2*Real.pi/m.val ≤ a)
    (upper : a ≤ (group n).chord (phase n Real.pi)) :
    ∃ u : (group n).El, u^m.val=1 ∧ a ≤ (group n).chord u ∧ (group n).chord u ≤ 2*a := by
  let t := 2*Real.pi/m.val
  let x := phase n t
  have h : (0:ℝ) < m.val := by exact_mod_cast m.property
  have hor : x^m.val = 1 := by
    rw [phase_pow,show (m.val:ℝ)*t=2*Real.pi by unfold t; field_simp,phase_two_pi]
  have far : ∃ k : ℕ, a ≤ (group n).chord (x ^ k) := by
    refine ⟨m.val/2,?_⟩
    rw [phase_pow,Nat.cast_div (even_iff_two_dvd.mp hm) (by norm_num : (↑(2:ℕ):ℝ) ≠ 0),
      show (m.val:ℝ)/(↑(2:ℕ):ℝ)*t=Real.pi by unfold t; push_cast; field_simp]
    exact upper
  obtain ⟨k,hk⟩ := discrete ha ((phase_small n (show 0 ≤ t by unfold t; positivity)).trans lower) far
  exact ⟨x^k,by rw [← pow_mul,mul_comm,pow_mul,hor,one_pow],hk⟩

#print axioms quantize

end YM.HS.SU
