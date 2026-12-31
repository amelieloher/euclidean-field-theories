module

public import YMFlow.M1.Proofs.Fe.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp

public section

namespace YMFlow.M1.Fe

open MvPolynomial

variable {ρ : Type}

theorem totalDegree_pderiv_le (p : ρ) (P : MvPolynomial ρ ℝ) {d : ℕ} (h : P.totalDegree ≤ d) :
    (pderiv p P).totalDegree ≤ d := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ ((le_totalDegree hs).trans h)
  have hsub : (s - Finsupp.single p 1).support ⊆ s.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro h0; apply hi; rw [Finsupp.tsub_apply, h0]; exact Nat.zero_sub _
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl)]
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => by rw [Finsupp.tsub_apply]; exact Nat.sub_le _ _

section Locality

variable (dist : ρ → ℕ) (ν : ℝ) (P : MvPolynomial ρ ℝ)

/-- Locality: `Σ_s e^{ν r(s)} |c_s| ≤ 1`, `r(s)` the largest distance of a variable of `s`. -/
@[expose] def LocalSum : Prop :=
  ∑ s ∈ P.support, Real.exp (ν * ((s.support.sup dist : ℕ) : ℝ)) * |P.coeff s| ≤ 1

variable {dist ν P}

theorem LocalSum.sum_le (hν : 0 ≤ ν) (h : LocalSum dist ν P) : ∑ s ∈ P.support, |P.coeff s| ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun s _ => ?_) h
  refine le_mul_of_one_le_left (abs_nonneg _) ?_
  exact Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _))

theorem LocalSum.sum_mem_le (hν : 0 ≤ ν) (h : LocalSum dist ν P) (p : ρ) (f : (ρ →₀ ℕ) → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hf : ∀ s ∈ P.support, 0 ≤ f s ∧ f s ≤ K ∧ (f s ≠ 0 → p ∈ s.support)) :
    ∑ s ∈ P.support, |P.coeff s| * f s ≤ K * Real.exp (-(ν * dist p)) := by
  have hterm : ∀ s ∈ P.support, |P.coeff s| * f s ≤
      K * Real.exp (-(ν * dist p)) * (Real.exp (ν * ((s.support.sup dist : ℕ) : ℝ)) * |P.coeff s|) :=
    fun s hs => by
    obtain ⟨h0, hK', hp⟩ := hf s hs
    by_cases hz : f s = 0
    · rw [hz, mul_zero]; positivity
    · have hle : dist p ≤ s.support.sup dist := Finset.le_sup (hp hz)
      have h1 : 1 ≤ Real.exp (-(ν * dist p)) * Real.exp (ν * ((s.support.sup dist : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by
          have : (dist p : ℝ) ≤ (s.support.sup dist : ℕ) := by exact_mod_cast hle
          nlinarith)
      calc |P.coeff s| * f s ≤ |P.coeff s| * K := mul_le_mul_of_nonneg_left hK' (abs_nonneg _)
        _ ≤ |P.coeff s| * K * (Real.exp (-(ν * dist p)) * Real.exp (ν * ((s.support.sup dist : ℕ) : ℝ))) :=
          le_mul_of_one_le_right (by positivity) h1
        _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) h

theorem coord_le_totalDegree {s : ρ →₀ ℕ} (hs : s ∈ P.support) {d : ℕ} (hd : P.totalDegree ≤ d)
    (p : ρ) : s p ≤ d := by
  by_cases hp : p ∈ s.support
  · refine le_trans ?_ ((le_totalDegree hs).trans hd)
    exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) hp
  · rw [Finsupp.notMem_support_iff] at hp; rw [hp]; exact Nat.zero_le _

theorem LocalSum.l1_pderiv_le (hν : 0 ≤ ν) (h : LocalSum dist ν P) {d : ℕ}
    (hd : P.totalDegree ≤ d) (p : ρ) : l1 (pderiv p P) ≤ d * Real.exp (-(ν * dist p)) := by
  refine (Fe.l1_pderiv_le p P).trans (h.sum_mem_le hν p (fun s => (s p : ℝ)) d (Nat.cast_nonneg _)
    fun s hs => ⟨Nat.cast_nonneg _, by exact_mod_cast coord_le_totalDegree hs hd p, fun hne => ?_⟩)
  rw [Finsupp.mem_support_iff]; exact_mod_cast hne

theorem LocalSum.l1_pderiv2_le (hν : 0 ≤ ν) (h : LocalSum dist ν P) {d : ℕ}
    (hd : P.totalDegree ≤ d) (p q : ρ) :
    l1 (pderiv q (pderiv p P)) ≤ (d : ℝ) ^ 2 * Real.exp (-(ν * dist p)) := by
  refine (Fe.l1_pderiv2_le p q P).trans (le_trans (h.sum_mem_le hν p (fun s => (s p : ℝ) * (s q : ℝ))
    ((d : ℝ) ^ 2) (by positivity) fun s hs => ⟨by positivity, ?_, fun hne => ?_⟩) (le_of_eq rfl))
  · rw [sq]
    exact mul_le_mul (by exact_mod_cast coord_le_totalDegree hs hd p)
      (by exact_mod_cast coord_le_totalDegree hs hd q) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [Finsupp.mem_support_iff]
    intro h0
    apply hne
    simp [h0]

end Locality

end YMFlow.M1.Fe
