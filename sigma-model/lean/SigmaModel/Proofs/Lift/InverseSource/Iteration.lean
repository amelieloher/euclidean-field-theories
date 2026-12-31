module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Local and global budgets for finite score contractions

L3939–L3946, L3967–L3981 and L4036–L4039. A fixed spatial window loss per
angle integral gives the finite series estimate. The first positive-order
term pays one power of the score, and the geometric factor controls the rest.
-/

public section

namespace SigmaModel.LiftInverseSource

open LiftFlatScore Finset

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

abbrev Joint (E I : Type*) := E × (I → ℝ)

private theorem contract_jet {r : ℕ} {x : Joint E I} {A B : ℝ}
    {w g : Joint E I → I → ℝ}
    (hw : ∀ i, JetAt r (fun y => w y i) x A)
    (hg : ∀ i, JetAt r (fun y => g y i) x B) :
    JetAt r (fun y => -(∑ i, w y i * g y i)) x
      ((Fintype.card I : ℝ) * (2 ^ r * A * B)) := by
  have h := (JetAt.sum univ (fun i _ => (hw i).mul (hg i))).smul (-1)
  simpa [smul_eq_mul] using h

/-- Local and global jet bounds of an angle operator and its score.
The local bound loses one window increment. -/
structure AngleIterationBounds (r d : ℕ) (S : Set E)
    (G : (Joint E I → ℝ) → Joint E I → I → ℝ)
    (score : Joint E I → I → ℝ) (L H ε step radius : ℝ) : Prop where
  nonneg : 0 ≤ L ∧ 0 ≤ H ∧ 0 ≤ ε
  score_le : ∀ p : Joint E I, p.1 ∈ S → ∀ i, JetAt r (fun y => score y i) p H
  global_le : ∀ (f : Joint E I → ℝ) (B : ℝ), 0 ≤ B →
    (∀ p : Joint E I, p.1 ∈ S → JetAt r f p (B * (1 + ‖p.2‖) ^ d)) →
    ∀ p : Joint E I, p.1 ∈ S → ∀ i,
      JetAt r (fun y => G f y i) p (L * B * (1 + ‖p.2‖) ^ d)
  local_le : ∀ (f : Joint E I → ℝ) (B V R : ℝ), 0 ≤ B → 0 ≤ V → R ≤ radius →
    (∀ p : Joint E I, p.1 ∈ S → JetAt r f p (B * (1 + ‖p.2‖) ^ d)) →
    (∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R + step → JetAt r f p V) →
    ∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R → ∀ i,
      JetAt r (fun y => G f y i) p (L * (V + B * ε))

/-- Each score contraction pays the same global factor. The local error
retains its factor from every previous contraction, with one tail per step. -/
theorem contraction_iterates {r d : ℕ} {S : Set E}
    {G : (Joint E I → ℝ) → Joint E I → I → ℝ}
    {score : Joint E I → I → ℝ} {L H ε step Q R₀ : ℝ}
    (h : AngleIterationBounds r d S G score L H ε step R₀) (hstep : 0 ≤ step)
    (hQ : (Fintype.card I : ℝ) * (2 ^ r * H * L) ≤ Q)
    {f : Joint E I → ℝ} {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hf : ∀ p : Joint E I, p.1 ∈ S → JetAt r f p (B * (1 + ‖p.2‖) ^ d))
    (hf' : ∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R₀ → JetAt r f p V) :
    let T := fun g p => -(∑ i, score p i * G g p i)
    ∀ k : ℕ,
      (∀ p : Joint E I, p.1 ∈ S →
        JetAt r (T^[k] f) p (B * Q ^ k * (1 + ‖p.2‖) ^ d)) ∧
      ∀ R : ℝ, R + k * step ≤ R₀ → ∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R →
        JetAt r (T^[k] f) p (Q ^ k * (V + k * B * ε)) := by
  intro T k
  obtain ⟨hL, hH, hε⟩ := h.nonneg
  have hQ₀ : 0 ≤ Q := (by positivity : 0 ≤ (Fintype.card I : ℝ) *
    (2 ^ r * H * L)).trans hQ
  induction k with
  | zero =>
    refine ⟨fun p hp => ?_, fun R hR p hp hz => ?_⟩
    · simpa using hf p hp
    · simp only [Nat.cast_zero, zero_mul, add_zero] at hR
      simpa using hf' p hp (hz.trans hR)
  | succ k ih =>
    obtain ⟨hg, hl⟩ := ih
    have hBQ : 0 ≤ B * Q ^ k := by positivity
    have hVQ : 0 ≤ Q ^ k * (V + k * B * ε) := by positivity
    refine ⟨fun p hp => ?_, fun R hR p hp hz => ?_⟩
    · have hi := h.global_le (T^[k] f) (B * Q ^ k) hBQ hg p hp
      rw [Function.iterate_succ_apply']
      refine (contract_jet (h.score_le p hp) hi).mono ?_
      calc
        _ = ((Fintype.card I : ℝ) * (2 ^ r * H * L)) *
            (B * Q ^ k * (1 + ‖p.2‖) ^ d) := by ring
        _ ≤ Q * (B * Q ^ k * (1 + ‖p.2‖) ^ d) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · have hR' : R + step + k * step ≤ R₀ := by
        push_cast at hR ⊢
        linarith
      have hi := h.local_le (T^[k] f) (B * Q ^ k) (Q ^ k * (V + k * B * ε))
        R hBQ hVQ (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) hstep])
        hg (hl (R + step) hR') p hp hz
      rw [Function.iterate_succ_apply']
      refine (contract_jet (h.score_le p hp) hi).mono ?_
      calc
        _ = ((Fintype.card I : ℝ) * (2 ^ r * H * L)) *
            (Q ^ k * (V + k * B * ε) + B * Q ^ k * ε) := by ring
        _ ≤ Q * (Q ^ k * (V + k * B * ε) + B * Q ^ k * ε) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = _ := by push_cast; rw [pow_succ]; ring

/-- The positive-order terms of the finite inverse pay one score factor,
uniformly in the truncation order in the exponent of the scale. -/
theorem positive_inverse_terms {r d : ℕ} {S : Set E}
    {G : (Joint E I → ℝ) → Joint E I → I → ℝ}
    {score : Joint E I → I → ℝ} {L H ε step Q R₀ : ℝ}
    (h : AngleIterationBounds r d S G score L H ε step R₀) (hstep : 0 ≤ step)
    (hQ : (Fintype.card I : ℝ) * (2 ^ r * H * L) ≤ Q) (hQ₁ : Q ≤ 1)
    {f : Joint E I → ℝ} {B V R : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hf : ∀ p : Joint E I, p.1 ∈ S → JetAt r f p (B * (1 + ‖p.2‖) ^ d))
    (hf' : ∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R₀ → JetAt r f p V)
    (J : ℕ) (hR : R + (J + 1) * step ≤ R₀) (p : Joint E I) (hp : p.1 ∈ S)
    (hz : ‖p.2‖ ≤ R) (i : I) :
    let T := fun g p => -(∑ i, score p i * G g p i)
    JetAt r (fun y => ∑ k ∈ Finset.Icc 1 J, G (T^[k] f) y i) p
      (J * L * Q * (V + (J + 1) * B * ε)) := by
  intro T
  obtain ⟨hL, hH, hε⟩ := h.nonneg
  have hQ₀ : 0 ≤ Q := (by positivity : 0 ≤ (Fintype.card I : ℝ) *
    (2 ^ r * H * L)).trans hQ
  have hb (k : ℕ) (hk : k ∈ Finset.Icc 1 J) :
      JetAt r (fun y => G (T^[k] f) y i) p
        (L * Q * (V + (J + 1) * B * ε)) := by
    obtain ⟨hk₁, hkJ⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hg, hl⟩ := contraction_iterates h hstep hQ hB hV hf hf' k
    have hr : R + step + k * step ≤ R₀ := by
      linarith [mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ J by exact_mod_cast hkJ) hstep]
    have hi := h.local_le (T^[k] f) (B * Q ^ k) (Q ^ k * (V + k * B * ε)) R
      (by positivity) (by positivity)
      (by linarith [mul_nonneg (show 0 ≤ (J + 1 : ℝ) by positivity) hstep])
      hg (hl (R + step) hr) p hp hz i
    refine hi.mono ?_
    have hpow : Q ^ k ≤ Q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hQ₀ hQ₁ hk₁
    calc
      _ = L * Q ^ k * (V + (k + 1) * B * ε) := by ring
      _ ≤ _ := by gcongr
  refine (JetAt.sum (Finset.Icc 1 J) hb).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  ring_nf
  exact le_rfl

end SigmaModel.LiftInverseSource
