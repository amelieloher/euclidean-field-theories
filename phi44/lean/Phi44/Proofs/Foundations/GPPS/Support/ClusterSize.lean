module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.Connection
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Phi44.Proofs.Foundations.GPPS.Support.Scale
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The expected size of a marked component

The counting argument of GPPS Proposition 4.3, p. 41, with fixed quartic
parameters and weights before normalization.
-/

open Filter
open scoped ENNReal NNReal symmDiff Topology

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def connectionWeight (g lam : ℝ) (N : ℕ) (S : Finset (Fin N))
    (x y : Fin N) : ℝ≥0∞ := by
  classical
  exact ∑' (n : Current (Fin N)) (m : Current (Fin N)),
    if IsingConnected Finset.univ (n + m) x y then
      isingWeight Finset.univ S (blockCoupling g lam N) n *
        isingWeight Finset.univ ∅ (blockCoupling g lam N) m
    else 0

private theorem connectionWeight_le {g lam : ℝ} {N : ℕ} (S : Finset (Fin N)) (x y : Fin N) :
    connectionWeight g lam N S x y ≤ blockMass g lam N S * blockMass g lam N ∅ := by
  classical
  unfold connectionWeight blockMass
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  apply ENNReal.tsum_le_tsum
  intro m
  split
  · exact le_rfl
  · exact zero_le

theorem connectionWeight_outside (h : GPPSIsingSwitching.Stmt)
    {g lam : ℝ} {N : ℕ} {S : Finset (Fin N)} {x y : Fin N} (hx : x ∈ S) (hy : y ∉ S) :
    connectionWeight g lam N S x y =
      blockMass g lam N S * blockMass g lam N (blockMarks N 0 2) := by
  classical
  let : DecidableEq (Fin N) := Classical.decEq _
  have hn : x ≠ y := fun he => hy (he ▸ hx)
  have he : S ∆ ({x, y} : Finset (Fin N)) = insert y (S.erase x) := by
    ext z
    by_cases hzx : z = x
    · subst z
      simp [Finset.mem_symmDiff, hx, hn]
    by_cases hzy : z = y
    · subst z
      simp [Finset.mem_symmDiff, hy]
    simp [Finset.mem_symmDiff, hzx, hzy]
  have hc : (insert y (S.erase x)).card = S.card := by
    rw [Finset.card_insert_of_notMem (fun hh => hy (Finset.mem_of_mem_erase hh)),
      Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  calc
    connectionWeight g lam N S x y =
        blockMass g lam N (S ∆ {x, y}) * blockMass g lam N {x, y} :=
      connectionWeight_eq h S hn
    _ = _ := by
      rw [he, blockMass_eq_of_card_eq _ S hc,
        blockMass_eq_marks_card ({x, y} : Finset (Fin N)), Finset.card_pair hn]

/-- Summing the connection numerators gives the unnormalized first moment
of the marked component size. -/
theorem sum_connectionWeight_le (h : GPPSIsingSwitching.Stmt)
    {g lam : ℝ} {N : ℕ} {S : Finset (Fin N)} {x : Fin N} (hx : x ∈ S) :
    ∑ y : Fin N, connectionWeight g lam N S x y ≤
      (S.card : ℝ≥0∞) * (blockMass g lam N S * blockMass g lam N ∅) +
        (N : ℝ≥0∞) * (blockMass g lam N S * blockMass g lam N (blockMarks N 0 2)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  apply add_le_add
  · rw [show (Finset.univ : Finset (Fin N)).filter (· ∈ S) = S by simp]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := S) (fun y _ => connectionWeight_le (g := g) (lam := lam) S x y)
  · let T := (Finset.univ : Finset (Fin N)).filter (· ∉ S)
    have hcard : T.card ≤ N := by simpa only [Fintype.card_fin] using T.card_le_univ
    have eq (y : Fin N) (hy : y ∈ T) := connectionWeight_outside (g := g) (lam := lam)
      h hx (Finset.mem_filter.mp hy).2
    rw [show (Finset.univ : Finset (Fin N)).filter (fun y => y ∉ S) = T from rfl,
      Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr hcard) _

/-- Fixed-parameter Proposition 4.3 for all sufficiently large blocks. -/
theorem sum_connectionWeight_normalized_le (h : GPPSIsingSwitching.Stmt)
    (hMom : GPPSBlockMoments.Stmt) {g lam : ℝ} (hg : 0 < g) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ (S : Finset (Fin N)) (x : Fin N),
      S.card ≤ k → x ∈ S →
      ((∑ y : Fin N, connectionWeight g lam N S x y) /
        (blockMass g lam N S * blockMass g lam N ∅)).toReal / Real.sqrt N ≤ C := by
  let L := singleMoment g lam 2 / ((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2
  let B := max L 0 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right L 0]
  have hLB : L < B := by dsimp [B]; linarith [le_max_left L 0]
  refine ⟨k + B, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hB, ?_⟩
  have hf : ∀ᶠ N in atTop, ∀ j ≤ k, blockMass g lam N (blockMarks N 0 j) < ⊤ := by
    induction k with
    | zero =>
      filter_upwards [(hMom g hg lam 0).2.2.1] with N hN j hj
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      exact hN.2.2.2.2
    | succ k ih =>
      filter_upwards [ih, (hMom g hg lam (k + 1)).2.2.1] with N hk hN j hj
      exact (Nat.eq_or_lt_of_le hj).elim (fun e => e ▸ hN.2.2.2.2)
        (fun e => hk j (Nat.le_of_lt_succ e))
  filter_upwards [hf, (hMom g hg lam 2).2.2.1,
    (twoMarkRatio (lam := lam) hMom hg).eventually (Iio_mem_nhds hLB)] with N hfinite hN hlim S x hk hx
  let Z := blockMass g lam N ∅
  let W := blockMass g lam N (blockMarks N 0 2)
  let A := blockMass g lam N S
  let q := ∑ y : Fin N, connectionWeight g lam N S x y
  have hA : A ≠ ⊤ := by
    unfold A
    rw [blockMass_eq_marks_card]
    exact (hfinite _ hk).ne
  have hZ : Z ≠ ⊤ := hN.2.2.2.1.ne
  have hW : W ≠ ⊤ := hN.2.2.2.2.ne
  have hq : q ≤ (S.card : ℝ≥0∞) * (A * Z) + (N : ℝ≥0∞) * (A * W) :=
    sum_connectionWeight_le h hx
  have htop : (S.card : ℝ≥0∞) * (A * Z) + (N : ℝ≥0∞) * (A * W) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hA hZ),
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hA hW)⟩
  have hz : 0 < Z.toReal := ENNReal.toReal_pos hN.2.2.1.ne' hZ
  change (q / (A * Z)).toReal / Real.sqrt N ≤ _
  by_cases ha : A = 0
  · have hq0 : q = 0 := by simpa [ha] using hq
    simpa [hq0] using (add_nonneg (Nat.cast_nonneg k) hB.le)
  have hapos : 0 < A.toReal := ENNReal.toReal_pos ha hA
  have hr := ENNReal.toReal_mono htop hq
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hA hZ))
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hA hW))] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div] at hr ⊢
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  have h1s : 1 ≤ Real.sqrt N := by
    have hh : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hb : (S.card : ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (((S.card : ℝ) * (A.toReal * Z.toReal) + N * (A.toReal * W.toReal)) /
        (A.toReal * Z.toReal)) / Real.sqrt N :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hr (by positivity)) hs.le
    _ = (S.card : ℝ) / Real.sqrt N + Real.sqrt N * (W / Z).toReal := by
      rw [ENNReal.toReal_div]
      field_simp [hapos.ne', hz.ne', hs.ne']
      rw [Real.sq_sqrt hNr.le]
      ring
    _ ≤ k + B := by
      apply add_le_add _ hlim.le
      exact (div_le_self (Nat.cast_nonneg _) h1s).trans hb

end Phi44.Proofs.GPPSSupport
