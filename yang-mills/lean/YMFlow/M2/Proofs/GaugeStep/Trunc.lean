module

public import YMFlow.M2.Proofs.GaugeStep.Claim1
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Taylor.Taylor11

/-!
# Step 1 of l.gauge: truncation of the fields

`cutA β e A` is `A` on `Y_m(e) = nearLinks β e` and `0` off it; `cutP β e φ` is `φ` at the points at
distance at most `(log β)⁴ + 1` from the initial point of `e` and `0` elsewhere. On `Y_m(e)` the fields
`A`, `∇φ` do not change. The pairing of `D³𝓡(A)` with a direction which vanishes on `Y_m(e)` only sees
the far terms (`pair_far`). The pdist lemmas are copied from M2 Localisation/Sums.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-! ## Distances (copied from M2 Localisation/Sums) -/

theorem pdist_tgt_le (f : Link ℤ) : pdist f.1 f.tgt ≤ 1 := by
  rw [Lib.LatticeSym.pdist_le_iff]
  intro k
  simp only [Link.tgt, unit, Pi.add_apply, sub_add_cancel_left, Int.natAbs_neg]
  by_cases hk : k = f.2
  · subst hk; simp
  · simp [hk]

theorem pdist_tgt (x : Pt ℤ) (f : Link ℤ) : (pdist x f.tgt : ℝ) ≤ pdist x f.1 + 1 := by
  have := (Lib.LatticeSym.pdist_triangle x f.1 f.tgt).trans (Nat.add_le_add_left (pdist_tgt_le f) _)
  exact_mod_cast this

/-! ## Pointwise bounds -/

theorem one_add_tgt_le (x : Pt ℤ) (f : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    (1 + (pdist x f.tgt : ℝ)) ^ D ≤ 2 ^ D * (1 + (pdist x f.1 : ℝ)) ^ D := by
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  have := pdist_tgt x f
  have : (0 : ℝ) ≤ pdist x f.1 := Nat.cast_nonneg _
  exact Real.rpow_le_rpow (by positivity) (by linarith) hD

/-- `|∇ψ_f| ≤ 2·2^D K (1 + |e - f|)^D`. -/
theorem norm_grad_le {ψ : Pt ℤ → Lie N} {e : Link ℤ} {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hψ : ∀ y, ‖ψ y‖ ≤ K * (1 + (pdist e.1 y : ℝ)) ^ D) (f : Link ℤ) :
    ‖grad ψ f‖ ≤ (2 * 2 ^ D * K) * (1 + (ldist e f : ℝ)) ^ D := by
  have h2 : (1 : ℝ) ≤ 2 ^ D := Real.one_le_rpow (by norm_num) hD
  have hw : 0 ≤ (1 + (ldist e f : ℝ)) ^ D := by positivity
  have ht := one_add_tgt_le e.1 f hD
  have e1 : (pdist e.1 f.1 : ℝ) = ldist e f := rfl
  rw [e1] at ht
  calc ‖grad ψ f‖ ≤ ‖ψ f.tgt‖ + ‖ψ f.1‖ := norm_sub_le _ _
    _ ≤ K * (1 + (pdist e.1 f.tgt : ℝ)) ^ D + K * (1 + (ldist e f : ℝ)) ^ D := add_le_add (hψ _) (hψ _)
    _ ≤ K * (2 ^ D * (1 + (ldist e f : ℝ)) ^ D) + K * (2 ^ D * (1 + (ldist e f : ℝ)) ^ D) := by
        gcongr
        nlinarith
    _ = _ := by ring

/-! ## The truncations -/

/-- `A` on `Y_m(e)`, `0` off it. -/
@[expose] def cutA (β : ℝ) (e : Link ℤ) (A : Field ℤ (Lie N)) : Field ℤ (Lie N) :=
  fun f => if (ldist e f : ℝ) ≤ Real.log β ^ 4 then A f else 0

/-- `φ` at distance at most `(log β)⁴ + 1` from `e.1`, `0` elsewhere. -/
@[expose] def cutP (β : ℝ) (e : Link ℤ) (φ : Pt ℤ → Lie N) : Pt ℤ → Lie N :=
  fun y => if (pdist e.1 y : ℝ) ≤ Real.log β ^ 4 + 1 then φ y else 0

theorem cutA_near {e f : Link ℤ} (A : Field ℤ (Lie N)) (hf : f ∈ nearLinks β e) :
    cutA β e A f = A f :=
  if_pos hf

theorem grad_cutP_near {e f : Link ℤ} (φ : Pt ℤ → Lie N) (hf : f ∈ nearLinks β e) :
    grad (cutP β e φ) f = grad φ f := by
  have hf' : (ldist e f : ℝ) ≤ Real.log β ^ 4 := hf
  have e1 : (pdist e.1 f.1 : ℝ) = ldist e f := rfl
  have h1 : (pdist e.1 f.1 : ℝ) ≤ Real.log β ^ 4 + 1 := by linarith
  have h2 : (pdist e.1 f.tgt : ℝ) ≤ Real.log β ^ 4 + 1 := by linarith [pdist_tgt e.1 f]
  simp only [grad, cutP, if_pos h1, if_pos h2]

theorem norm_cutA_le {A : Field ℤ (Lie N)} {e : Link ℤ} {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hA : ∀ f, ‖A f‖ ≤ K * (1 + (ldist e f : ℝ)) ^ D) (f : Link ℤ) :
    ‖cutA β e A f‖ ≤ K * (2 + Real.log β ^ 4) ^ D := by
  unfold cutA
  split_ifs with h
  · refine (hA f).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hD) hK)
    linarith
  · rw [norm_zero]
    have : (0 : ℝ) ≤ Real.log β ^ 4 := by positivity
    positivity

theorem norm_cutP_le {φ : Pt ℤ → Lie N} {e : Link ℤ} {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hφ : ∀ y, ‖φ y‖ ≤ K * (1 + (pdist e.1 y : ℝ)) ^ D) (y : Pt ℤ) :
    ‖cutP β e φ y‖ ≤ K * (2 + Real.log β ^ 4) ^ D := by
  unfold cutP
  split_ifs with h
  · refine (hφ y).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hD) hK)
    linarith
  · rw [norm_zero]
    have : (0 : ℝ) ≤ Real.log β ^ 4 := by positivity
    positivity

theorem norm_sub_cutP_le {φ : Pt ℤ → Lie N} {e : Link ℤ} (y : Pt ℤ) :
    ‖(φ - cutP β e φ) y‖ ≤ ‖φ y‖ := by
  simp only [Pi.sub_apply, cutP]
  split_ifs <;> simp

theorem grad_sub (φ ψ : Pt ℤ → Lie N) : grad (φ - ψ) = grad φ - grad ψ := by
  funext f
  simp only [grad, Pi.sub_apply]
  abel

/-! ## The pairing with a direction which vanishes on `Y_m(e)` -/

/-- **Only the far terms see a direction which vanishes on `Y_m(e)`.** -/
theorem pair_far {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
    (A : Field ℤ (Lie N)) (e : Link ℤ) (X : Lie N) (Y Z : Field ℤ (Lie N)) {KY KZ a b : ℝ}
    (hKY : 0 ≤ KY) (hKZ : 0 ≤ KZ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : ∀ f, ‖Y f‖ ≤ KY * (1 + (ldist e f : ℝ)) ^ a) (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b)
    (hZ0 : ∀ f ∈ nearLinks β e, Z f = 0)
    (hfin : termRowSum R (farTerms β e) 2 A e (a + b) ≠ ⊤) :
    Summable (fun p : Link ℤ × Link ℤ => R.deriv A ![e, p.1, p.2] ![X, Y p.1, Z p.2]) ∧
      |∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, Z p.2]| ≤
        ‖X‖ * KY * KZ * (termRowSum R (farTerms β e) 2 A e (a + b)).toReal := by
  have hT : ∀ q (p : Link ℤ × Link ℤ), q ∉ farTerms β e →
      Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2] = 0 := by
    intro q p hq
    have hs : (Lib.Misc.supp q : Set (Link ℤ)) ⊆ nearLinks β e := by
      simpa [farTerms] using hq
    by_cases hp : p.2 ∈ nearLinks β e
    · rw [hZ0 p.2 hp]
      exact (Mq R q A ![e, p.1, p.2]).map_coord_zero (2 : Fin 3) rfl
    · have hp' : p.2 ∉ Lib.Misc.supp q := fun h => hp (hs h)
      simp only [Mq, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine (iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0).map_coord_zero (2 : Fin 3) ?_
      exact atL_eq_zero (Lib.Misc.supp q) hp' _
  have hb' := tsum_enorm_Mq3_le hc hN R (farTerms β e) A e X Y Z hKY hKZ ha hb hY hZ hT
  have hB : ENNReal.ofReal (‖X‖ * KY * KZ) * termRowSum R (farTerms β e) 2 A e (a + b) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have h := real_of_enorm_tsum hB
    (f := fun p : Link ℤ × Link ℤ => R.deriv A ![e, p.1, p.2] ![X, Y p.1, Z p.2]) (by
      refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) hb'
      rw [deriv_eq_tsum hc hN R A (by norm_num)]
      exact enorm_tsum_le_tsum_enorm)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-! ## The splitting of the first claim -/

theorem split3 {d₁ d₂ : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ} (hd₂ : IsCml d₂) (e : Link ℤ)
    (X : Lie N) (Y Z Z' : Field ℤ (Lie N))
    (s1 : Summable fun p : Link ℤ × Link ℤ =>
      d₁ ![e, p.1, p.2] ![X, Y p.1, Z p.2] - d₂ ![e, p.1, p.2] ![X, Y p.1, Z p.2])
    (s2 : Summable fun p : Link ℤ × Link ℤ => d₂ ![e, p.1, p.2] ![X, Y p.1, (Z - Z') p.2])
    (s3 : Summable fun p : Link ℤ × Link ℤ => d₂ ![e, p.1, p.2] ![X, Y p.1, Z' p.2]) :
    Summable (fun p : Link ℤ × Link ℤ => d₁ ![e, p.1, p.2] ![X, Y p.1, Z p.2]) ∧
      |∑' p : Link ℤ × Link ℤ, d₁ ![e, p.1, p.2] ![X, Y p.1, Z p.2]| ≤
        |∑' p : Link ℤ × Link ℤ,
            (d₁ ![e, p.1, p.2] ![X, Y p.1, Z p.2] - d₂ ![e, p.1, p.2] ![X, Y p.1, Z p.2])| +
          |∑' p : Link ℤ × Link ℤ, d₂ ![e, p.1, p.2] ![X, Y p.1, (Z - Z') p.2]| +
          |∑' p : Link ℤ × Link ℤ, d₂ ![e, p.1, p.2] ![X, Y p.1, Z' p.2]| := by
  have hpt : ∀ p : Link ℤ × Link ℤ, d₁ ![e, p.1, p.2] ![X, Y p.1, Z p.2] =
      (d₁ ![e, p.1, p.2] ![X, Y p.1, Z p.2] - d₂ ![e, p.1, p.2] ![X, Y p.1, Z p.2]) +
        d₂ ![e, p.1, p.2] ![X, Y p.1, (Z - Z') p.2] + d₂ ![e, p.1, p.2] ![X, Y p.1, Z' p.2] := by
    intro p
    have h := coef3_slot2 hd₂ ![e, p.1, p.2] X (Y p.1) (Z' p.2) (Z p.2)
    simp only [Pi.sub_apply]
    linarith
  have hs : Summable (fun p : Link ℤ × Link ℤ => d₁ ![e, p.1, p.2] ![X, Y p.1, Z p.2]) :=
    ((s1.add s2).add s3).congr fun p => (hpt p).symm
  refine ⟨hs, ?_⟩
  rw [tsum_congr hpt, (s1.add s2).tsum_add s3, s1.tsum_add s2]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end YMFlow.M2.Proofs.GaugeStep
