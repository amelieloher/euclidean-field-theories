module

public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.Linarith

/-!
# Exponential site weight for Lemma 14.2(i)

The graph distance supplies the Lipschitz bound in line 5156 and
dominates the Euclidean set separation in line 5145.
-/

noncomputable section

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L]

private def graphDist (V : Finset (TorusSite L)) (x : TorusSite L) : ℕ :=
  if h : V.Nonempty then V.inf' h (torusDist1 x) else 0

omit [NeZero L] in
private theorem graphDist_of_mem {V : Finset (TorusSite L)} {x : TorusSite L} (hx : x ∈ V) :
    graphDist V x = 0 := by
  rw [graphDist, dite_eq_left ⟨x, hx⟩]
  have h := Finset.inf'_le (torusDist1 x) hx
  simpa only [torusDist1, cdist, sub_self, ZMod.val_zero, min_self, Finset.sum_const_zero,
    Nat.le_zero] using h

private theorem graphDist_le_add (V : Finset (TorusSite L)) (x y : TorusSite L) :
    graphDist V x ≤ graphDist V y + torusDist1 x y := by
  by_cases h : V.Nonempty
  · rw [graphDist, dite_eq_left h, graphDist, dite_eq_left h]
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' h (torusDist1 y)
    rw [he, add_comm]
    exact (Finset.inf'_le _ hz).trans (torusDist1_triangle x y z)
  · simp [graphDist, h]

omit [NeZero L] in
private theorem neighbor_dist (x : TorusSite L) (k : Fin 4) :
    torusDist1 x (x + unitSite k) ≤ 1 := by
  classical
  unfold torusDist1
  rw [Finset.sum_eq_single k]
  · simp only [Pi.add_apply, unitSite, Pi.single_eq_same, cdist, add_sub_cancel_left]
    exact (min_le_right _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
  · intro j _ hj
    simp [Pi.add_apply, unitSite, Pi.single_eq_of_ne hj, cdist]
  · simp

private theorem graphDist_jump (V : Finset (TorusSite L)) (x : TorusSite L) (k : Fin 4) :
    |(graphDist V (x + unitSite k) : ℝ) - graphDist V x| ≤ 1 := by
  have h := graphDist_le_add V x (x + unitSite k)
  have h' := graphDist_le_add V (x + unitSite k) x
  rw [torusDist1_symm (x + unitSite k) x] at h'
  have h₁ : (graphDist V x : ℝ) ≤ graphDist V (x + unitSite k) + 1 := by
    exact_mod_cast h.trans (Nat.add_le_add_left (neighbor_dist x k) _)
  have h₂ : (graphDist V (x + unitSite k) : ℝ) ≤ graphDist V x + 1 := by
    exact_mod_cast h'.trans (Nat.add_le_add_left (neighbor_dist x k) _)
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

omit [NeZero L] in
private theorem setDist_le_graphDist {U V : Finset (TorusSite L)} {x : TorusSite L}
    (hx : x ∈ U) : siteSetDist U V ≤ graphDist V x := by
  by_cases h : V.Nonempty
  · obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' h (torusDist1 x)
    have hUV : (U ×ˢ V).Nonempty := ⟨(x, z), Finset.mem_product.mpr ⟨hx, hz⟩⟩
    rw [siteSetDist, dite_eq_left hUV, graphDist, dite_eq_left h, he]
    have hm : (x, z) ∈ U ×ˢ V := Finset.mem_product.mpr ⟨hx, hz⟩
    have hh := Finset.inf'_le (fun xy : TorusSite L × TorusSite L => torusDist xy.1 xy.2) hm
    exact hh.trans (torusDist_le_dist1 x z)
  · have hUV : ¬ (U ×ˢ V).Nonempty := fun ⟨⟨_, z⟩, hz⟩ =>
      h ⟨z, (Finset.mem_product.mp hz).2⟩
    simp [siteSetDist, graphDist, hUV, h]

private theorem exp_increment {t R : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) (htR : t ≤ 1 / (8 * R)) :
    Real.exp t - 1 ≤ 1 / (7 * R) := by
  have hRp : 0 < R := by linarith
  have htr : t * (8 * R) ≤ 1 := (le_div_iff₀ (by positivity)).mp htR
  have hlt : t < 1 := by nlinarith
  have he := (le_div_iff₀ (show 0 < 1 - t by linarith)).mp
    (Real.exp_bound_div_one_sub_of_interval ht hlt)
  apply (le_div_iff₀ (by positivity : 0 < 7 * R)).mpr
  have hmul := mul_le_mul_of_nonneg_right he (show 0 ≤ 7 * R by positivity)
  have hden : 0 ≤ (1 - t) * (1 - (Real.exp t - 1) * (7 * R)) := by
    have hh : t * (7 * R) ≤ 1 - t := by
      have hh' : t ≤ t * R := by nlinarith
      linarith only [htr, hh']
    nlinarith only [hmul, hh]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hden (by linarith : 0 < 1 - t))

/-- The weight is unity on the datum's support, dominates the desired
separation on the output set, and has bounded relative bond increments. -/
public theorem exists_site_weight (U V : Finset (TorusSite L)) (R : ℝ) (hR : 1 ≤ R) :
    ∃ w : TorusSite L → ℝ, (∀ x, 0 < w x) ∧ (∀ x ∈ V, w x = 1) ∧
      (∀ x ∈ U, Real.exp (siteSetDist U V / (8 * R)) ≤ w x) ∧
      ∀ x (k : Fin 4),
        (w (x + unitSite k) - w x) ^ 2 ≤ (1 / (7 * R)) ^ 2 * (w x * w (x + unitSite k)) := by
  let e (x : TorusSite L) := (graphDist V x : ℝ) / (8 * R)
  have hRp : 0 < R := by linarith
  have hden : 0 < 8 * R := by positivity
  refine ⟨fun x => Real.exp (e x), fun _ => Real.exp_pos _, ?_, ?_, ?_⟩
  · intro x hx
    simp [e, graphDist_of_mem hx]
  · intro x hx
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (setDist_le_graphDist hx) hden.le)
  · intro x k
    let y := x + unitSite k
    have hj : |e y - e x| ≤ 1 / (8 * R) := by
      dsimp only [e]
      rw [← sub_div, abs_div, abs_of_pos hden]
      exact div_le_div_of_nonneg_right (graphDist_jump V x k) hden.le
    have hh {a b : ℝ} (hab : a ≤ b) (hb : b - a ≤ 1 / (8 * R)) :
        (Real.exp b - Real.exp a) ^ 2 ≤ (1 / (7 * R)) ^ 2 * (Real.exp a * Real.exp b) := by
      have hd : Real.exp b - Real.exp a =
          (Real.exp (b - a) - 1) * Real.exp a := by
        rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel]
      have hinc := exp_increment hR (sub_nonneg.mpr hab) hb
      have hnon : 0 ≤ Real.exp (b - a) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hab))
      have hsq := pow_le_pow_left₀ hnon hinc 2
      rw [hd, mul_pow]
      exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by rw [sq]; gcongr) (sq_nonneg _))
    rcases le_total (e x) (e y) with h | h
    · exact hh h (le_trans (le_abs_self _) hj)
    · change (Real.exp (e y) - Real.exp (e x)) ^ 2 ≤
        (1 / (7 * R)) ^ 2 * (Real.exp (e x) * Real.exp (e y))
      rw [show (Real.exp (e y) - Real.exp (e x)) ^ 2 =
        (Real.exp (e x) - Real.exp (e y)) ^ 2 by ring, mul_comm (Real.exp (e x))]
      apply hh h
      simpa only [neg_sub] using (neg_le_abs (e y - e x)).trans hj

end Phi44.Proofs.Columns
