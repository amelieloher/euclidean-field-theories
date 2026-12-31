module

public import YMFlow.M2.Proofs.Omission.Orders
public import YMFlow.M1.Statements.Basics
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# x.omission, part `Omitted` (04:28-30)

The terms omitted in `S̄_m` have `diam X ≥ k (log β_m)⁵` (by M1 Side, `L/ℓ_m ≥ exp((β_m/2 - β_* - κ_b)/κ)`),
so `Orders` with `r = k (log β_m)⁵` bounds them by every power of `β_m^{-1}`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Omission

open YMFlow YMFlow.M2
open scoped ENNReal NNReal

variable {N : ℕ}

/-- A set which is not retained has diameter at least `k (log β_m)⁵`. -/
theorem r_le_of_not_retained {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) {k : ℝ}
    (hk1 : k ≤ 1) (hL0 : 0 ≤ Real.log (F.βs m))
    (hside : 10 * k * Real.log (F.βs m) ^ 5 ≤ ((F.side m : ℕ) : ℝ))
    (X : Finset (Link (Torus (F.side m)))) (hX : ¬ F.Retained m X) :
    k * Real.log (F.βs m) ^ 5 ≤ (sdiam X : ℝ) := by
  unfold Flow.Retained at hX
  have hL5 : 0 ≤ Real.log (F.βs m) ^ 5 := pow_nonneg hL0 5
  by_cases h1 : (sdiam X : ℝ) ≤ Real.log (F.βs m) ^ 5
  · have h2 : ¬ 10 * sdiam X ≤ (F.side m : ℕ) := fun h => hX ⟨h1, h⟩
    have h3 : ((F.side m : ℕ) : ℝ) < 10 * (sdiam X : ℝ) := by exact_mod_cast (not_le.1 h2)
    linarith
  · push Not at h1
    nlinarith

theorem omitted {ε : ℝ} (K : Construction N ε) (hSide : _root_.YMFlow.Side.Stmt N ε K) :
    Omission.Omitted N ε K := by
  intro D hD u hu
  obtain ⟨C0, hC0⟩ := orders K D hD
  have hN : (0 : ℝ) < N := by
    have := K.two_le_N
    exact_mod_cast (by omega : 0 < N)
  have hκ : 0 < kappa N := by unfold kappa; positivity
  have hc := K.c_pos
  set s0 := K.βstar + kappa N * Real.log K.b
  set k := min 1 (Real.exp (-s0 / kappa N) / (1200 * (2 * kappa N) ^ 5)) with hk
  have hk0 : 0 < k := lt_min one_pos (by positivity)
  have hk1 : k ≤ 1 := min_le_left _ _
  set c' := K.c / 2 * k
  have hc' : 0 < c' := by positivity
  set n := ⌈2 * D + 40⌉₊
  refine ⟨max C0 0 * ((n.factorial : ℝ) * Real.exp ((3 + u) * max 1 ((3 + u) / c'))),
    fun F m hm U e j' hj' => ?_⟩
  have hα3 : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hα0 : 0 < F.βs m := by linarith
  have hL1 : 1 ≤ Real.log (F.βs m) := Lib.Gaussian.one_le_log hα3
  have hL0 : 0 ≤ Real.log (F.βs m) := by linarith
  have hside : 10 * k * Real.log (F.βs m) ^ 5 ≤ ((F.side m : ℕ) : ℝ) := by
    obtain ⟨_, h2, h3⟩ := hSide F m hm
    refine side_real hκ hα3 (le_trans (le_of_eq ?_) (h3.trans h2))
    congr 1; ring
  set r := k * Real.log (F.βs m) ^ 5
  have hr0 : 0 ≤ r := by positivity
  have h1 : eTermSum F m hm (fun X => ¬ F.Retained m X) U e D j' ≤
      eTermSum F m hm (fun X => r ≤ (sdiam X : ℝ)) U e D j' := by
    unfold eTermSum
    refine Finset.sum_le_sum_of_subset fun X hX => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    exact ⟨hX.1, r_le_of_not_retained F m hk1 hL0 hside X hX.2⟩
  refine (h1.trans (hC0 F m hm U e r hr0 j' hj')).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : K.c / 2 * r / Real.log (F.βs m) ^ 2 = c' * Real.log (F.βs m) ^ 3 := by
    have : Real.log (F.βs m) ≠ 0 := by linarith
    field_simp
    ring
  rw [hexp]
  have hj5 : (j' : ℝ) ≤ 5 := by exact_mod_cast (by omega : j' ≤ 5)
  have ha : ((j' : ℝ) + 1) / 2 - 1 - K.c ≤ 2 := by linarith
  have hq : 2 * D + 8 * (j' : ℝ) ≤ n := by
    have := Nat.le_ceil (2 * D + 40)
    linarith
  have hR := omit_real hc' hu n ha hq hα3
  have hpos : 0 ≤ F.βs m ^ (((j' : ℝ) + 1) / 2 - 1 - K.c) * Real.log (F.βs m) ^ (2 * D + 8 * (j' : ℝ)) *
      Real.exp (-(c' * Real.log (F.βs m) ^ 3)) := by
    have := Real.rpow_nonneg hL0 (2 * D + 8 * (j' : ℝ))
    positivity
  calc C0 * F.βs m ^ (((j' : ℝ) + 1) / 2 - 1 - K.c) * Real.log (F.βs m) ^ (2 * D + 8 * (j' : ℝ)) *
        Real.exp (-(c' * Real.log (F.βs m) ^ 3))
      = C0 * (F.βs m ^ (((j' : ℝ) + 1) / 2 - 1 - K.c) * Real.log (F.βs m) ^ (2 * D + 8 * (j' : ℝ)) *
        Real.exp (-(c' * Real.log (F.βs m) ^ 3))) := by ring
    _ ≤ max C0 0 * (F.βs m ^ (((j' : ℝ) + 1) / 2 - 1 - K.c) * Real.log (F.βs m) ^ (2 * D + 8 * (j' : ℝ)) *
        Real.exp (-(c' * Real.log (F.βs m) ^ 3))) := by gcongr; exact le_max_left _ _
    _ ≤ max C0 0 * ((n.factorial : ℝ) * Real.exp ((3 + u) * max 1 ((3 + u) / c')) * F.βs m ^ (-u)) := by
        gcongr
    _ = _ := by ring

end YMFlow.M2.Proofs.Omission
