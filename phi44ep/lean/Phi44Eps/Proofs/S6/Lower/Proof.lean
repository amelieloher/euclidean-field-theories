module

public import Phi44Eps.Statements.S6.SignStatements
import Phi44Eps.Proofs.S6.Lower.Averages
import Phi44Eps.Proofs.S6.Lower.Symmetry
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The first inequality of Lemma 6.3 (paper, `l.bubble.signs`, line 1172; proof lines 1331–1359)

The inequality `2aℓ ≤ a²n_* + ℳ₁ + ℳ₂` at a fixed current is summed over the current and over the four sites. With the averages of `Averages.lean` it becomes
`2a|𝒱|χ⁴ ≤ ½a²|𝒱|∑V₂ + 8χ⁴|𝒱|B`. The value `a = 8B` gives `χ⁴ ≤ 4B∑V₂`. This replaces the Cauchy–Schwarz inequality for the sum over `k` in line 1348.
-/

public section

open Finset

namespace Phi44Eps.Proofs

namespace SignsLower

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

omit [DecidableEq V] in
private theorem twoPoint_comm (J : Matrix V V ℝ) (u v : V) : signTwoPoint J u v = signTwoPoint J v u := by
  simp only [signTwoPoint, ferroTwoPoint, mul_comm]

private theorem signTwoPoint_self (hJ : IsFerromagnetic J) (u : V) : signTwoPoint J u u = 1 := by
  rw [TwoCurrents.signTwoPoint_eq hJ.1, oddSites_pair_self, ← TwoCurrents.currentPartition_eq, div_self (partition_pos hJ).ne']

/-- The averaged inequality. -/
private theorem averaged (hJ : IsFerromagnetic J) (a : ℝ) :
    2 * a * ∑ p, ∑ q, ∑ r, ∑ s, ∑ w, signTwoPoint J p w * signTwoPoint J q w * (signTwoPoint J r w * signTwoPoint J s w) ≤
      a ^ 2 * ((∑ p, ∑ q, ∑ r, ∑ s, signedCumulant (signLaw J) ![p, q, r, s]) / 2) +
        2 * ∑ p, ∑ q, ∑ r, ∑ s, ∑ w, ∑ w', meetBracket J p q w w' * meetBracket J r s w w' := by
  have four {f : (Fin 4 → V) → Current V → ℝ} {g : (Fin 4 → V) → ℝ} (h : ∀ x, HasSum (f x) (g x)) :
      HasSum (fun k => ∑ p, ∑ q, ∑ r, ∑ s, f ![p, q, r, s] k) (∑ p, ∑ q, ∑ r, ∑ s, g ![p, q, r, s]) :=
    hasSum_sum fun _ _ => hasSum_sum fun _ _ => hasSum_sum fun _ _ => hasSum_sum fun _ _ => h _
  have h₁ := (four fun x => hasSum_ell hJ x).mul_left (2 * a)
  have h₂ := (four fun x => hasSum_star hJ x).mul_left (a ^ 2)
  have h₃ := four fun x => hasSum_moment hJ x
  have h₄ := four fun x => hasSum_moment hJ (flip x)
  have h := hasSum_le (fun k => ?_) h₁ (h₂.add (h₃.add h₄))
  · have hZ : 0 < currentPartition J ^ 4 := pow_pos (partition_pos hJ) 4
    have hflip : ∑ p, ∑ q, ∑ r, ∑ s, currentPartition J ^ 4 * ∑ w, ∑ w',
        meetBracket J (flip ![p, q, r, s] 0) (flip ![p, q, r, s] 1) w w' * meetBracket J (flip ![p, q, r, s] 2) (flip ![p, q, r, s] 3) w w' =
        ∑ p, ∑ q, ∑ r, ∑ s, currentPartition J ^ 4 * ∑ w, ∑ w', meetBracket J p q w w' * meetBracket J r s w w' :=
      sum_congr rfl fun p _ => sum_comm
    rw [hflip] at h
    simp only [Matrix.cons_val, ← mul_sum, ← sum_div] at h
    refine le_of_mul_le_mul_left ?_ hZ
    linarith only [h]
  · simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (two_mul_ell_le k ![p, q, r, s] a) (TwoCurrents.weight_nonneg hJ k)
    linarith only [this]

omit [DecidableEq V] in
/-- The last of five sums moves to the front. -/
private theorem sum_last (f : V → V → V → V → V → ℝ) : ∑ p, ∑ q, ∑ r, ∑ s, ∑ w, f p q r s w = ∑ w, ∑ p, ∑ q, ∑ r, ∑ s, f p q r s w :=
  (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans sum_comm).trans sum_comm

omit [DecidableEq V] in
private theorem sum_products (f g : V → V → ℝ) :
    ∑ p, ∑ q, ∑ r, ∑ s, f p q * g r s = (∑ p, ∑ q, f p q) * ∑ r, ∑ s, g r s := by
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun q _ => by simp only [mul_sum]

omit [DecidableEq V] in
/-- `∑_w ∑_{v₁,…,v₄} ∏ G(vᵢ,w) = |𝒱|χ⁴` (line 1338). -/
private theorem sum_ell (hT : HasTransitiveSymmetry J) (u : V) :
    ∑ p, ∑ q, ∑ r, ∑ s, ∑ w, signTwoPoint J p w * signTwoPoint J q w * (signTwoPoint J r w * signTwoPoint J s w) =
      Fintype.card V * (∑ v, signTwoPoint J u v) ^ 4 := by
  have hχ (w : V) : ∑ p, signTwoPoint J p w = ∑ v, signTwoPoint J u v :=
    (sum_congr rfl fun p _ => twoPoint_comm J p w).trans (sum_signTwoPoint_eq hT (fun t => t) u w)
  have h (w : V) : ∑ p, ∑ q, ∑ r, ∑ s, signTwoPoint J p w * signTwoPoint J q w * (signTwoPoint J r w * signTwoPoint J s w) =
      (∑ v, signTwoPoint J u v) ^ 4 := by
    rw [sum_products (fun p q => signTwoPoint J p w * signTwoPoint J q w) fun r s => signTwoPoint J r w * signTwoPoint J s w, ← sum_mul_sum, hχ]
    ring
  rw [sum_last, sum_congr rfl fun w _ => h w, sum_const, card_univ, nsmul_eq_mul]

/-- `⟨⟨ℳ₁⟩⟩ ≤ 4χ⁴|𝒱|B` (line 1353). -/
private theorem sum_moment (hJ : IsFerromagnetic J) (hT : HasTransitiveSymmetry J) (u : V) :
    ∑ p, ∑ q, ∑ r, ∑ s, ∑ w, ∑ w', meetBracket J p q w w' * meetBracket J r s w w' ≤
      4 * (∑ v, signTwoPoint J u v) ^ 4 * (Fintype.card V * ∑ v, signTwoPoint J u v ^ 2) := by
  have hχ' (w : V) : ∑ v, signTwoPoint J w v = ∑ v, signTwoPoint J u v := sum_signTwoPoint_eq hT (fun t => t) u w
  have hχ (w : V) : ∑ p, signTwoPoint J p w = ∑ v, signTwoPoint J u v := (sum_congr rfl fun p _ => twoPoint_comm J p w).trans (hχ' w)
  have hbr (w w' : V) : ∑ p, ∑ q, meetBracket J p q w w' ≤ signTwoPoint J w w' * (2 * (∑ v, signTwoPoint J u v) ^ 2) := by
    refine (sum_le_sum fun p _ => sum_le_sum fun q _ => meetBracket_le hJ p q w w').trans (le_of_eq ?_)
    simp only [← mul_sum, sum_add_distrib, ← sum_mul, hχ, hχ']
    ring
  have hterm (w w' : V) : ∑ p, ∑ q, ∑ r, ∑ s, meetBracket J p q w w' * meetBracket J r s w w' ≤
      4 * (∑ v, signTwoPoint J u v) ^ 4 * signTwoPoint J w w' ^ 2 := by
    have h0 : 0 ≤ ∑ p, ∑ q, meetBracket J p q w w' := sum_nonneg fun p _ => sum_nonneg fun q _ => meetBracket_nonneg hJ p q w w'
    rw [sum_products (fun p q => meetBracket J p q w w') fun r s => meetBracket J r s w w']
    refine (mul_le_mul (hbr w w') (hbr w w') h0 (h0.trans (hbr w w'))).trans (le_of_eq ?_)
    ring
  calc ∑ p, ∑ q, ∑ r, ∑ s, ∑ w, ∑ w', meetBracket J p q w w' * meetBracket J r s w w'
      = ∑ w, ∑ w', ∑ p, ∑ q, ∑ r, ∑ s, meetBracket J p q w w' * meetBracket J r s w w' := by
        rw [sum_last]
        exact sum_congr rfl fun w _ => sum_last _
    _ ≤ ∑ w, ∑ w', 4 * (∑ v, signTwoPoint J u v) ^ 4 * signTwoPoint J w w' ^ 2 := sum_le_sum fun w _ => sum_le_sum fun w' _ => hterm w w'
    _ = _ := by
        simp only [← mul_sum]
        rw [sum_congr rfl fun w _ => sum_signTwoPoint_eq hT (fun t => t ^ 2) u w, sum_const, card_univ, nsmul_eq_mul]

end SignsLower

open SignsLower

/-- **Lemma 6.3, the first inequality** (`l.bubble.signs`, line 1172): `χ⁴/(4B) ≤ ∑ V₂(u,v₂,v₃,v₄)`, and `χ` and `B` do not depend on `u`. -/
theorem signBoundsLower : Phi44Eps.SignBounds.partLower.Stmt := by
  intro V _ J hJ hT u
  classical
  refine ⟨fun u' => ⟨sum_signTwoPoint_eq hT (fun t => t) u u', sum_signTwoPoint_eq hT (fun t => t ^ 2) u u'⟩, ?_⟩
  have h := averaged hJ (8 * ∑ v, signTwoPoint J u v ^ 2)
  rw [sum_ell hT u, sum_congr rfl fun p _ => sum_signedCumulant_eq hT u p, sum_const, card_univ, nsmul_eq_mul] at h
  have hM := sum_moment hJ hT u
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨u⟩)
  have hB : 0 < ∑ v, signTwoPoint J u v ^ 2 := by
    refine sum_pos' (fun v _ => sq_nonneg _) ⟨u, mem_univ u, ?_⟩
    rw [signTwoPoint_self hJ]
    norm_num
  generalize ∑ v, signTwoPoint J u v ^ 2 = B at h hM hB ⊢
  generalize (∑ v, signTwoPoint J u v) ^ 4 = X at h hM ⊢
  generalize ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw J) ![u, v₂, v₃, v₄] = S at h ⊢
  generalize (Fintype.card V : ℝ) = N at h hM hN
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (mul_pos hN hB)
  linarith only [h, hM]

end Phi44Eps.Proofs
