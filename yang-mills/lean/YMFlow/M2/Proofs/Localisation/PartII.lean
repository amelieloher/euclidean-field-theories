module

public import YMFlow.M2.Proofs.Localisation.PartI
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc05

/-!
# l.localisation, part (ii) (10:87, proof 10:100)

`A'` is `A` on `Y_m(e)` and `0` elsewhere; `|A'| ≤ (log β)^{45D}` (the paper's `(log β)^{6D}` needs
`1 + (log β)⁴ ≤ (log β)⁵`, false for `β` near `3`), so the hypothesis at `45D` bounds `A'`, and `Local`
bounds the difference.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Localisation

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ} (R : WeaklyLocal N β)

/-- Row norms increase with `D`. -/
theorem wlRowNorm_mono {l' : ℕ} (A : Field ℤ (Lie N)) (e : Link ℤ) {D D' : ℝ} (h : D ≤ D') :
    wlRowNorm R l' A e D ≤ wlRowNorm R l' A e D' := by
  unfold wlRowNorm coefRowNorm
  refine ENNReal.tsum_le_tsum fun es => ?_
  gcongr ENNReal.ofReal ?_ * _
  exact Real.rpow_le_rpow_of_exponent_le (by
    have := Nat.cast_nonneg (α := ℝ) (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ))
    linarith) h

/-- The triangle inequality of the row norm. -/
theorem wlRowNorm_le_add {l' : ℕ} (A A' : Field ℤ (Lie N)) (e : Link ℤ) (D : ℝ) :
    wlRowNorm R l' A e D ≤ wlRowNorm R l' A' e D +
      coefRowNorm (l' := l') (fun es Xs => R.deriv A es Xs - R.deriv A' es Xs) e D := by
  unfold wlRowNorm coefRowNorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [← mul_add]
  gcongr
  refine iSup_le fun as => ?_
  have h := enorm_add_le (R.deriv A' (Fin.cons e es : Fin (l' + 1) → Link ℤ) fun i => lieBasis N (as i))
    (R.deriv A (Fin.cons e es : Fin (l' + 1) → Link ℤ) (fun i => lieBasis N (as i)) -
      R.deriv A' (Fin.cons e es : Fin (l' + 1) → Link ℤ) fun i => lieBasis N (as i))
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add (le_iSup (fun as : Fin (l' + 1) → LieIdx N =>
    (‖R.deriv A' (Fin.cons e es : Fin (l' + 1) → Link ℤ) fun i => lieBasis N (as i)‖₊ : ℝ≥0∞)) as)
    (le_iSup (fun as : Fin (l' + 1) → LieIdx N =>
    (‖R.deriv A (Fin.cons e es : Fin (l' + 1) → Link ℤ) (fun i => lieBasis N (as i)) -
      R.deriv A' (Fin.cons e es : Fin (l' + 1) → Link ℤ) fun i => lieBasis N (as i)‖₊ : ℝ≥0∞)) as))

/-- `1 + (log β)⁴ ≤ (log β)^44`. -/
theorem one_add_log_pow_le {β : ℝ} (hβ : 3 ≤ β) : 1 + Real.log β ^ 4 ≤ Real.log β ^ 44 := by
  set L := Real.log β
  have hL := log_ge hβ
  have h2 : 2 ≤ L ^ 40 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ L - 1 by linarith) 40
    have e : 1 + (L - 1) = L := by ring
    rw [e] at this
    push_cast at this
    linarith
  have h4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith)
  calc 1 + L ^ 4 ≤ 2 * L ^ 4 := by linarith
    _ ≤ L ^ 40 * L ^ 4 := by gcongr
    _ = L ^ 44 := by ring

/-- The field `A'` of the proof is bounded by `(log β)^{45D}`. -/
theorem norm_indicator_le {A : Field ℤ (Lie N)} {e : Link ℤ} {D : ℝ} (hβ : 3 ≤ β) (hD : 0 ≤ D)
    (hA : weightedSup A e D ≤ ENNReal.ofReal (Real.log β ^ D)) (f : Link ℤ) :
    ‖(nearLinks β e).indicator A f‖ ≤ Real.log β ^ (45 * D) := by
  set L := Real.log β
  have hL : 1 ≤ L := Lib.Gaussian.one_le_log hβ
  have hL0 : 0 ≤ L := by linarith
  by_cases hf : f ∈ nearLinks β e
  · rw [Set.indicator_of_mem hf]
    refine (Lib.Misc.norm_le_of_weightedSup (Real.rpow_nonneg hL0 D) hA f).trans ?_
    have h1 : 1 + (ldist e f : ℝ) ≤ L ^ 44 := by
      have : (ldist e f : ℝ) ≤ L ^ 4 := hf
      linarith [one_add_log_pow_le hβ]
    have h2 : (1 + (ldist e f : ℝ)) ^ D ≤ L ^ (44 * D) := by
      rw [show (44 : ℝ) * D = ((44 : ℕ) : ℝ) * D by norm_num, Real.rpow_mul hL0, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) h1 hD
    calc L ^ D * (1 + (ldist e f : ℝ)) ^ D ≤ L ^ D * L ^ (44 * D) := by gcongr
      _ = L ^ (45 * D) := by rw [← Real.rpow_add (by linarith)]; ring_nf
  · rw [Set.indicator_of_notMem hf, norm_zero]
    exact Real.rpow_nonneg hL0 _

/-- **Part (ii)** for one weakly local action, with the constant of the hypothesis `Cw'`. -/
theorem weighted_core {c C₀ : ℝ} (hc : 0 < c) (hC : 0 < C₀) (hdec : HasDecayOf R.a β c C₀)
    (hβ : 3 ≤ β) {l' : ℕ} (hl : l' < 3) {D : ℝ} (hD : 1 ≤ D) {w ε₁ : ℝ} (Cw' : ℝ)
    (H : ∀ (e : Link ℤ) (A : Field ℤ (Lie N)), (∀ f, ‖A f‖ ≤ Real.log β ^ (45 * D)) →
      wlRowNorm R l' A e (45 * D) ≤ ENNReal.ofReal (Cw' * β ^ (-w + ε₁)))
    (e : Link ℤ) (A : Field ℤ (Lie N)) (hA : weightedSup A e D ≤ ENNReal.ofReal (Real.log β ^ D)) :
    wlRowNorm R l' A e D ≤
      ENNReal.ofReal ((max Cw' 0 + 2 * CF c C₀ D (max 0 (w - ε₁))) * β ^ (-w + ε₁)) := by
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  set A' := (nearLinks β e).indicator A
  have hagree : ∀ f ∈ nearLinks β e, A f = A' f := fun f hf => (Set.indicator_of_mem hf A).symm
  have h1 : wlRowNorm R l' A' e D ≤ ENNReal.ofReal (Cw' * β ^ (-w + ε₁)) :=
    (wlRowNorm_mono R A' e (by linarith : D ≤ 45 * D)).trans
      (H e A' (norm_indicator_le hβ (by linarith) hA))
  have h2 := coefRowNorm_sub_le R hc hC hdec hβ hl e hagree (by linarith : (0 : ℝ) ≤ D)
    (max 0 (w - ε₁))
  have hW : β ^ (-max 0 (w - ε₁)) ≤ β ^ (-w + ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith [le_max_right 0 (w - ε₁)])
  have hCF := CF_nonneg hc hC D (max 0 (w - ε₁))
  have hp : 0 ≤ β ^ (-w + ε₁) := Real.rpow_nonneg hβ0.le _
  refine (wlRowNorm_le_add R A A' e D).trans ((add_le_add h1 h2).trans ?_)
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hW (by positivity)))

/-! ## The clauses of part (ii) -/

variable {ε : ℝ} {K : Construction N ε}

theorem weighted : Localisation.Weighted N ε K := by
  intro u cdec Cdec C2 C3 l' hl w Cw D hD ε₁ hε₁
  refine ⟨max (Cw (45 * D) ε₁) 0 + 2 * CF cdec Cdec D (max 0 (w - ε₁)),
    fun Dt m hm H e A hA => ?_⟩
  exact weighted_core (Dt.R m) Dt.hyp.cdec_pos Dt.hyp.Cdec_pos (Dt.hyp.decay m hm)
    (Dt.hyp.three_le m hm) hl hD (Cw (45 * D) ε₁)
    (fun e A hA => H (45 * D) (by linarith) ε₁ hε₁ e A hA) e A hA

/-- The row norm at a bounded field is at most the norm `‖𝓡‖_D`. -/
theorem wlRowNorm_le_normD {l' : ℕ} (hl : l' < 3) (A : Field ℤ (Lie N)) (e : Link ℤ) {D : ℝ}
    (hA : ∀ f, ‖A f‖ ≤ Real.log β ^ D) : wlRowNorm R l' A e D ≤ R.normD D := by
  unfold WeaklyLocal.normD normDOf
  refine le_trans ?_ (le_iSup₂ (f := fun j (_ : j ∈ Finset.range 3) => ⨆ (A : Field ℤ (Lie N))
    (_ : ∀ e, ‖A e‖ ≤ Real.log β ^ D), ⨆ e₁ : Link ℤ, ∑' es : Fin j → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax fun Xs => R.deriv A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs)
    l' (Finset.mem_range.2 hl))
  refine le_trans ?_ (le_iSup₂ (f := fun (A : Field ℤ (Lie N)) (_ : ∀ e, ‖A e‖ ≤ Real.log β ^ D) =>
    ⨆ e₁ : Link ℤ, ∑' es : Fin l' → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax fun Xs => R.deriv A (Fin.cons e₁ es : Fin (l' + 1) → Link ℤ) Xs) A hA)
  exact le_iSup (fun e₁ : Link ℤ => ∑' es : Fin l' → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax fun Xs => R.deriv A (Fin.cons e₁ es : Fin (l' + 1) → Link ℤ) Xs) e

/-- The constant of `WeightedU`. -/
def CU (c C₀ u : ℝ) (C2 : ℝ → ℝ → ℝ) (D ε₁ : ℝ) : ℝ :=
  max (C2 (45 * D) ε₁) 0 + 2 * CF c C₀ D (max 0 (u - ε₁))

theorem weightedU_core {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ} (Dt : ContractionData K u cdec Cdec C2 C3)
    {m : ℕ} (hm : m ≤ Dt.M) {l' : ℕ} (hl : l' < 3) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (e : Link ℤ) (A : Field ℤ (Lie N))
    (hA : weightedSup A e D ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ D)) :
    wlRowNorm (Dt.R m) l' A e D ≤ ENNReal.ofReal (CU cdec Cdec u C2 D ε₁ * Dt.βs m ^ (-u + ε₁)) :=
  weighted_core (Dt.R m) Dt.hyp.cdec_pos Dt.hyp.Cdec_pos (Dt.hyp.decay m hm)
    (Dt.hyp.three_le m hm) hl hD (C2 (45 * D) ε₁)
    (fun e A hA => (wlRowNorm_le_normD (Dt.R m) hl A e hA).trans
      (Dt.hyp.norm (45 * D) (by linarith) ε₁ hε₁ m hm)) e A hA

theorem weightedU : Localisation.WeightedU N ε K := by
  intro u cdec Cdec C2 C3 D hD ε₁ hε₁
  exact ⟨CU cdec Cdec u C2 D ε₁, fun Dt m hm l' hl e A hA =>
    weightedU_core Dt hm hl hD hε₁ e A hA⟩

end YMFlow.M2.Proofs.Localisation
