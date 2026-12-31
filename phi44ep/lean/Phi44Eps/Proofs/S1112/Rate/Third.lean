module

public import Phi44Eps.Statements.S9.Forms
public import Phi44Eps.Defs.P1a.Critical
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-!
# The third cumulant in a signed source direction

For the source change at paper lines 4083–4098 one can use Lemma 5.6
directly. Splitting each of the three directions into its positive and
negative parts gives a linear bound in the absolute source difference.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

private theorem abs_le_of_signed_parts (T : (Fin 3 → Field) → ℝ)
    (p : Fin 3 → Field) (hp : ∀ i, (p i).support.Finite)
    (hlin : ∀ q : Fin 3 → Field, (∀ i, (q i).support.Finite) → ∀ i u v,
      u.support.Finite → v.support.Finite →
      T (Function.update q i ((1 : ℝ) • u + (-1 : ℝ) • v)) =
        T (Function.update q i u) - T (Function.update q i v))
    {B : ℝ} (hpos : ∀ q : Fin 3 → Field, (∀ i x, 0 ≤ q i x) →
      (∀ i x, |q i x| ≤ |p i x|) → |T q| ≤ B) :
    |T p| ≤ 8 * B := by
  classical
  have fin_of_le (q : Fin 3 → Field) (hq : ∀ i x, |q i x| ≤ |p i x|) (i : Fin 3) : (q i).support.Finite :=
    (hp i).subset fun x hx => by
      by_contra hn
      have h := hq i x
      simp only [Function.mem_support, not_ne_iff] at hn
      rw [hn, abs_zero, abs_nonpos_iff] at h
      exact hx h
  have step (i : Fin 3) (q : Fin 3 → Field) (hq : ∀ j x, |q j x| ≤ |p j x|) (b : ℝ)
      (H : ∀ q' : Fin 3 → Field, (∀ j x, |q' j x| ≤ |p j x|) → (∀ j, j ≠ i → q' j = q j) →
        (∀ x, 0 ≤ q' i x) → |T q'| ≤ b) : |T q| ≤ 2 * b := by
    let u : Field := fun x => max (q i x) 0
    let v : Field := fun x => max (-(q i x)) 0
    have hu0 (x : Site) : 0 ≤ u x := le_max_right _ _
    have hv0 (x : Site) : 0 ≤ v x := le_max_right _ _
    have hu (x : Site) : |u x| ≤ |q i x| := by
      rw [abs_of_nonneg (hu0 x)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hv (x : Site) : |v x| ≤ |q i x| := by
      rw [abs_of_nonneg (hv0 x)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    have huf : u.support.Finite := by
      have h := fin_of_le (Function.update q i u) (fun j x => by
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using (hu x).trans (hq i x)
        · simpa only [Function.update_of_ne hj] using hq j x) i
      simpa only [Function.update_self] using h
    have hvf : v.support.Finite := by
      have h := fin_of_le (Function.update q i v) (fun j x => by
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using (hv x).trans (hq i x)
        · simpa only [Function.update_of_ne hj] using hq j x) i
      simpa only [Function.update_self] using h
    have huv : (1 : ℝ) • u + (-1 : ℝ) • v = q i := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul, u, v]
      rcases le_total 0 (q i x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), neg_zero, add_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), neg_neg, zero_add]
    have hsplit := hlin q (fin_of_le q hq) i u v huf hvf
    rw [huv, Function.update_eq_self] at hsplit
    have H' (w : Field) (hw : ∀ x, |w x| ≤ |q i x|) (hw0 : ∀ x, 0 ≤ w x) :
        |T (Function.update q i w)| ≤ b := by
      refine H _ (fun j x => ?_) (fun j hj => Function.update_of_ne hj _ _) (fun x => by simpa only [Function.update_self] using hw0 x)
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using (hw x).trans (hq i x)
      · simpa only [Function.update_of_ne hj] using hq j x
    rw [hsplit]
    exact (abs_sub _ _).trans ((add_le_add (H' u hu hu0) (H' v hv hv0)).trans_eq (by ring))
  refine (step 0 p (fun _ _ => le_rfl) (4 * B) ?_).trans_eq (by ring)
  intro q hq _ hq0
  refine (step 1 q hq (2 * B) ?_).trans_eq (by ring)
  intro r hr hrq hr1
  refine step 2 r hr B (fun s hs hsr hs2 => ?_)
  apply hpos s (fun i x => ?_) hs
  fin_cases i
  · change 0 ≤ s 0 x
    rw [hsr 0 (by decide), hrq 0 (by decide)]
    exact hq0 x
  · change 0 ≤ s 1 x
    rw [hsr 1 (by decide)]
    exact hr1 x
  · exact hs2 x

/-- The signed version of Lemma 5.6, with a factor eight from splitting the
three directions. The positive majorants of the directions are enough. -/
theorem signed_third_le {ε R : ℝ} {g : ℝ≥0∞}
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-criticalMass ε g))
    (hR : 0 < R) (hw : CriticalObjectsWellDefined ε g)
    {h : Field} (hh : IsSource h) (s : Finset Site) {p q v : Field}
    (hp : ∀ x, x ∉ s → p x = 0) (hq : ∀ x, x ∉ s → q x = 0) (hv : ∀ x, x ∉ s → v x = 0) :
    |logZDeriv (criticalCutLaw ε g R h) ![p, q, v]| ≤
      16 * Real.exp ((∑ x ∈ s, ∑ y ∈ s, (|p x| + |q x|) * pairMoment (criticalCutLaw ε g R 0) x y * (|p y| + |q y|)) / 2) *
        ∑ x ∈ s, ∑ y ∈ s, |v x| * pairMoment (criticalCutLaw ε g R 0) x y * (|p y| + |q y|) := by
  let lam := criticalMass ε g
  let μ := criticalCutLaw ε g R h
  let μ₀ := criticalCutLaw ε g R 0
  let T : (Fin 3 → Field) → ℝ := logZDeriv μ
  let P : Fin 3 → Field := ![p, q, v]
  have hPf (i : Fin 3) (x : Site) (hx : x ∉ s) : P i x = 0 := by
    fin_cases i
    · exact hp x hx
    · exact hq x hx
    · exact hv x hx
  have hfin (i : Fin 3) : (P i).support.Finite := s.finite_toSet.subset fun x hx => by
    by_contra hn
    exact hx (hPf i x hn)
  have hl := (logZIsLocalJet ε hε g lam R hgb hR (hw.cutSusceptibility_lt_top R hR)).2.1
  have hL (k : Fin 3 → Field) (hk : ∀ i, (k i).support.Finite) (i : Fin 3) (u v : Field) (hu : u.support.Finite) (hv : v.support.Finite) :
      T (Function.update k i ((1 : ℝ) • u + (-1 : ℝ) • v)) =
      T (Function.update k i u) - T (Function.update k i v) := by
    have h := hl.linear 3 (by norm_num) h hh k hk i u v 1 (-1) hu hv
    simpa only [logZJet, one_mul, neg_one_mul, sub_eq_add_neg, T] using h
  have hJ := LatticeChain.isInteractionKernel_cut hε lam hR
  have hG (x y : Site) : 0 ≤ pairMoment μ₀ x y := Sources.pairMoment_freeState_nonneg hgb hJ x y
  have hthird := (arbitraryFieldLattice ε hε g lam (ENNReal.ofReal R) h hgb
    (ENNReal.ofReal_pos.2 hR) (LogZ.admissible_of_isSource hh (hw.cutSusceptibility_lt_top R hR) hR)).2.2.2.2.2.2.2
  rw [cutLawTop_ofReal ε g lam hR, cutLawTop_ofReal ε g lam hR] at hthird
  let B := 2 * Real.exp ((∑ x ∈ s, ∑ y ∈ s, (|p x| + |q x|) * pairMoment μ₀ x y * (|p y| + |q y|)) / 2) *
      ∑ x ∈ s, ∑ y ∈ s, |v x| * pairMoment μ₀ x y * (|p y| + |q y|)
  have hB (k : Fin 3 → Field) (hk : ∀ i x, 0 ≤ k i x) (hkp : ∀ i x, |k i x| ≤ |P i x|) : |T k| ≤ B := by
    have hsupport (i : Fin 3) (x : Site) (hx : x ∉ s) : k i x = 0 := by
      have h := hkp i x
      rw [hPf i x hx, abs_zero, abs_nonpos_iff] at h
      exact h
    have he : T k = jointCumulant μ ![linearSum s (k 0), linearSum s (k 1), linearSum s (k 2)] := by
      unfold T logZDeriv
      congr 1
      funext i φ
      fin_cases i <;> exact LogZ.fieldPairing_eq_linearSum (hsupport _ ) φ
    rw [he]
    have hle (i : Fin 3) (x : Site) : k i x ≤ |P i x| := (le_abs_self _).trans (hkp i x)
    refine (hthird s (k 0) (k 1) (k 2) (hk 0) (hk 1) (hk 2)).trans ?_
    have hsum : ∀ x, k 0 x + k 1 x ≤ |p x| + |q x| := fun x => add_le_add (hle 0 x) (hle 1 x)
    have hQ : ∑ x ∈ s, ∑ y ∈ s, (k 0 x + k 1 x) * pairMoment μ₀ x y * (k 0 y + k 1 y) ≤
        ∑ x ∈ s, ∑ y ∈ s, (|p x| + |q x|) * pairMoment μ₀ x y * (|p y| + |q y|) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul (mul_le_mul_of_nonneg_right (hsum x) (hG x y)) (hsum y) (add_nonneg (hk 0 y) (hk 1 y)) (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hG x y))
    have hL : ∑ x ∈ s, ∑ y ∈ s, k 2 x * pairMoment μ₀ x y * (k 0 y + k 1 y) ≤
        ∑ x ∈ s, ∑ y ∈ s, |v x| * pairMoment μ₀ x y * (|p y| + |q y|) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul (mul_le_mul_of_nonneg_right (hle 2 x) (hG x y)) (hsum y) (add_nonneg (hk 0 y) (hk 1 y)) (mul_nonneg (abs_nonneg _) (hG x y))
    have hL0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, k 2 x * pairMoment μ₀ x y * (k 0 y + k 1 y) :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hk 2 x) (hG x y)) (add_nonneg (hk 0 y) (hk 1 y))
    change _ ≤ B
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hQ zero_le_two)) zero_le_two) hL hL0 (by positivity)
  have h := abs_le_of_signed_parts T P hfin hL hB
  refine h.trans_eq ?_
  dsimp only [B, μ₀]
  rw [← mul_assoc, ← mul_assoc]
  norm_num

end Phi44Eps.Proofs.AverageRates
