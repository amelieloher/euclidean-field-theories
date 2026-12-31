module

public import YMFlow.M2.Proofs.GaugeStep.Rlevel
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Taylor.Taylor11

/-!
# Pairings of the derivatives with fields of polynomial growth (l.gauge, helper)

* `pair3`, `pair2`, `pair1`: `|Σ_{p} d(e,p_1,p_2)[X, Y_{p_1}, Z_{p_2}]| ≤ dim³|X| K_Y K_Z ‖d‖_{e,a+b}` for
  coefficient functions `d` with multilinear coefficients (`IsCml`), `|Y_f| ≤ K_Y(1+|e-f|)^a`,
  `|Z_f| ≤ K_Z(1+|e-f|)^b`; similarly with one field and with none.
* `hasSum_Mq3`, `hasSum_Mq2`: for one term the sum over the links is the derivative of its chart at the
  restricted fields.
* `hasSum_terms3`, `hasSum_terms2`: the sum over the terms of these is the sum over the links of the
  derivative of `R` (Fubini; absolute convergence from the termwise row sums).
* `tsum_enorm_Mq3_le`, `tsum_enorm_Mq2_le`: the bound by the termwise row sum over a set of terms.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-! ## Weights and reindexing -/

theorem weight_le3 (e p₁ p₂ : Link ℤ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + (ldist e p₁ : ℝ)) ^ a * (1 + (ldist e p₂ : ℝ)) ^ b ≤
      (1 + (tupleDiam (![e, p₁, p₂] : Fin 3 → Link ℤ) : ℝ)) ^ (a + b) := by
  have h1 : (ldist e p₁ : ℝ) ≤ tupleDiam (![e, p₁, p₂] : Fin 3 → Link ℤ) := by
    exact_mod_cast Lib.Misc.ldist_le_diam (![e, p₁, p₂] : Fin 3 → Link ℤ) 0 1
  have h2 : (ldist e p₂ : ℝ) ≤ tupleDiam (![e, p₁, p₂] : Fin 3 → Link ℤ) := by
    exact_mod_cast Lib.Misc.ldist_le_diam (![e, p₁, p₂] : Fin 3 → Link ℤ) 0 2
  rw [Real.rpow_add (by positivity)]
  gcongr

theorem weight_le2 (e p : Link ℤ) {a : ℝ} (ha : 0 ≤ a) :
    (1 + (ldist e p : ℝ)) ^ a ≤ (1 + (tupleDiam (![e, p] : Fin 2 → Link ℤ) : ℝ)) ^ a := by
  have h1 : (ldist e p : ℝ) ≤ tupleDiam (![e, p] : Fin 2 → Link ℤ) := by
    exact_mod_cast Lib.Misc.ldist_le_diam (![e, p] : Fin 2 → Link ℤ) 0 1
  gcongr

/-- A row sum of order three as a sum over pairs of links. -/
theorem tsum_fin2 (F : (Fin 3 → Link ℤ) → ℝ≥0∞) (e : Link ℤ) :
    ∑' es : Fin 2 → Link ℤ, F (Fin.cons e es) = ∑' p : Link ℤ × Link ℤ, F ![e, p.1, p.2] := by
  rw [← (finTwoArrowEquiv (Link ℤ)).symm.tsum_eq]
  rfl

theorem cons_fin1 (e p : Link ℤ) : (Fin.cons e (fun _ : Fin 1 => p) : Fin 2 → Link ℤ) = ![e, p] := by
  funext i
  fin_cases i <;> rfl

/-- A row sum of order two as a sum over links. -/
theorem tsum_fin1 (F : (Fin 2 → Link ℤ) → ℝ≥0∞) (e : Link ℤ) :
    ∑' es : Fin 1 → Link ℤ, F (Fin.cons e es) = ∑' p : Link ℤ, F ![e, p] := by
  rw [← (Equiv.funUnique (Fin 1) (Link ℤ)).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.funUnique_symm_apply]
  rw [← cons_fin1 e p]
  rfl

theorem cons_fin0 (e : Link ℤ) (es : Fin 0 → Link ℤ) : (Fin.cons e es : Fin 1 → Link ℤ) = ![e] := by
  funext i
  fin_cases i
  rfl

/-! ## Coefficient functions with multilinear coefficients -/

/-- The coefficients `d es` are continuous multilinear maps. -/
@[expose] def IsCml {k : ℕ} (d : (Fin k → Link ℤ) → (Fin k → Lie N) → ℝ) : Prop :=
  ∀ es, ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Lie N) ℝ, ∀ Xs, d es Xs = M Xs

theorem IsCml.sub {k : ℕ} {d d' : (Fin k → Link ℤ) → (Fin k → Lie N) → ℝ} (h : IsCml d)
    (h' : IsCml d') : IsCml (fun es Xs => d es Xs - d' es Xs) := by
  intro es
  obtain ⟨M, hM⟩ := h es
  obtain ⟨M', hM'⟩ := h' es
  exact ⟨M - M', fun Xs => by
    show d es Xs - d' es Xs = _
    rw [hM, hM']
    rfl⟩

theorem enorm_coef_le {k : ℕ} {d : (Fin k → Link ℤ) → (Fin k → Lie N) → ℝ} (hd : IsCml d)
    (es : Fin k → Link ℤ) (v : Fin k → Lie N) :
    ‖d es v‖ₑ ≤ ENNReal.ofReal (dimL N ^ k) * coordDerivMax (d es) * ∏ i, ‖v i‖ₑ := by
  obtain ⟨M, hM⟩ := hd es
  have e1 : d es = fun Xs => M Xs := funext hM
  rw [e1]
  exact enorm_cml_le M v

theorem prod_enorm3 (X Y Z : Lie N) :
    ∏ i, ‖(![X, Y, Z] : Fin 3 → Lie N) i‖ₑ = ENNReal.ofReal (‖X‖ * ‖Y‖ * ‖Z‖) := by
  rw [Fin.prod_univ_three, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp only [ofReal_norm, Matrix.cons_val]

theorem prod_enorm2 (X Y : Lie N) :
    ∏ i, ‖(![X, Y] : Fin 2 → Lie N) i‖ₑ = ENNReal.ofReal (‖X‖ * ‖Y‖) := by
  rw [Fin.prod_univ_two, ENNReal.ofReal_mul (by positivity)]
  simp only [ofReal_norm, Matrix.cons_val]

/-- The product of the sizes of the directions against the weight of order three. -/
theorem prod_weight3 (e p₁ p₂ : Link ℤ) (X : Lie N) (Y Z : Field ℤ (Lie N)) {KY KZ a b : ℝ}
    (hKY : 0 ≤ KY) (hKZ : 0 ≤ KZ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : ∀ f, ‖Y f‖ ≤ KY * (1 + (ldist e f : ℝ)) ^ a) (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b) :
    ∏ i, ‖(![X, Y p₁, Z p₂] : Fin 3 → Lie N) i‖ₑ ≤
      ENNReal.ofReal (‖X‖ * KY * KZ) *
        ENNReal.ofReal ((1 + (tupleDiam (![e, p₁, p₂] : Fin 3 → Link ℤ) : ℝ)) ^ (a + b)) := by
  rw [prod_enorm3, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw := weight_le3 e p₁ p₂ ha hb
  calc ‖X‖ * ‖Y p₁‖ * ‖Z p₂‖ ≤ ‖X‖ * (KY * (1 + (ldist e p₁ : ℝ)) ^ a) *
        (KZ * (1 + (ldist e p₂ : ℝ)) ^ b) := by gcongr; exacts [hY p₁, hZ p₂]
    _ = ‖X‖ * KY * KZ * ((1 + (ldist e p₁ : ℝ)) ^ a * (1 + (ldist e p₂ : ℝ)) ^ b) := by ring
    _ ≤ _ := by gcongr

theorem prod_weight2 (e p : Link ℤ) (X : Lie N) (Z : Field ℤ (Lie N)) {KZ b : ℝ}
    (hKZ : 0 ≤ KZ) (hb : 0 ≤ b) (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b) :
    ∏ i, ‖(![X, Z p] : Fin 2 → Lie N) i‖ₑ ≤
      ENNReal.ofReal (‖X‖ * KZ) *
        ENNReal.ofReal ((1 + (tupleDiam (![e, p] : Fin 2 → Link ℤ) : ℝ)) ^ b) := by
  rw [prod_enorm2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw := weight_le2 e p hb
  calc ‖X‖ * ‖Z p‖ ≤ ‖X‖ * (KZ * (1 + (ldist e p : ℝ)) ^ b) := by gcongr; exact hZ p
    _ = ‖X‖ * KZ * (1 + (ldist e p : ℝ)) ^ b := by ring
    _ ≤ _ := by gcongr

/-- **Pairing of order three.** -/
theorem pair3 {d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ} (hd : IsCml d) (e : Link ℤ) (X : Lie N)
    (Y Z : Field ℤ (Lie N)) {KY KZ a b : ℝ} (hKY : 0 ≤ KY) (hKZ : 0 ≤ KZ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : ∀ f, ‖Y f‖ ≤ KY * (1 + (ldist e f : ℝ)) ^ a) (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b)
    (hfin : coefRowNorm (l' := 2) d e (a + b) ≠ ⊤) :
    Summable (fun p : Link ℤ × Link ℤ => d ![e, p.1, p.2] ![X, Y p.1, Z p.2]) ∧
      |∑' p : Link ℤ × Link ℤ, d ![e, p.1, p.2] ![X, Y p.1, Z p.2]| ≤
        dimL N ^ 3 * (‖X‖ * KY * KZ) * (coefRowNorm (l' := 2) d e (a + b)).toReal := by
  have hrow : coefRowNorm (l' := 2) d e (a + b) = ∑' p : Link ℤ × Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (![e, p.1, p.2] : Fin 3 → Link ℤ) : ℝ)) ^ (a + b)) *
        coordDerivMax (d ![e, p.1, p.2]) := by
    unfold coefRowNorm
    exact tsum_fin2 (fun es => ENNReal.ofReal ((1 + (tupleDiam es : ℝ)) ^ (a + b)) *
      coordDerivMax (d es)) e
  have hB : ENNReal.ofReal (dimL N ^ 3) * ENNReal.ofReal (‖X‖ * KY * KZ) *
      coefRowNorm (l' := 2) d e (a + b) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hfin
  have h := real_of_enorm_tsum hB (f := fun p : Link ℤ × Link ℤ => d ![e, p.1, p.2] ![X, Y p.1, Z p.2]) (by
    rw [hrow, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    refine (enorm_coef_le hd _ _).trans ?_
    calc ENNReal.ofReal (dimL N ^ 3) * coordDerivMax (d ![e, p.1, p.2]) *
          ∏ i, ‖(![X, Y p.1, Z p.2] : Fin 3 → Lie N) i‖ₑ
        ≤ ENNReal.ofReal (dimL N ^ 3) * coordDerivMax (d ![e, p.1, p.2]) *
          (ENNReal.ofReal (‖X‖ * KY * KZ) *
            ENNReal.ofReal ((1 + (tupleDiam (![e, p.1, p.2] : Fin 3 → Link ℤ) : ℝ)) ^ (a + b))) := by
          gcongr
          exact prod_weight3 e p.1 p.2 X Y Z hKY hKZ ha hb hY hZ
      _ = _ := by ring)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by have := hKY; have := hKZ; positivity)]

/-- **Pairing of order two.** -/
theorem pair2 {d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ} (hd : IsCml d) (e : Link ℤ) (X : Lie N)
    (Z : Field ℤ (Lie N)) {KZ b : ℝ} (hKZ : 0 ≤ KZ) (hb : 0 ≤ b)
    (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b)
    (hfin : coefRowNorm (l' := 1) d e b ≠ ⊤) :
    Summable (fun p : Link ℤ => d ![e, p] ![X, Z p]) ∧
      |∑' p : Link ℤ, d ![e, p] ![X, Z p]| ≤
        dimL N ^ 2 * (‖X‖ * KZ) * (coefRowNorm (l' := 1) d e b).toReal := by
  have hrow : coefRowNorm (l' := 1) d e b = ∑' p : Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (![e, p] : Fin 2 → Link ℤ) : ℝ)) ^ b) *
        coordDerivMax (d ![e, p]) := by
    unfold coefRowNorm
    exact tsum_fin1 (fun es => ENNReal.ofReal ((1 + (tupleDiam es : ℝ)) ^ b) *
      coordDerivMax (d es)) e
  have hB : ENNReal.ofReal (dimL N ^ 2) * ENNReal.ofReal (‖X‖ * KZ) *
      coefRowNorm (l' := 1) d e b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hfin
  have h := real_of_enorm_tsum hB (f := fun p : Link ℤ => d ![e, p] ![X, Z p]) (by
    rw [hrow, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    refine (enorm_coef_le hd _ _).trans ?_
    calc ENNReal.ofReal (dimL N ^ 2) * coordDerivMax (d ![e, p]) *
          ∏ i, ‖(![X, Z p] : Fin 2 → Lie N) i‖ₑ
        ≤ ENNReal.ofReal (dimL N ^ 2) * coordDerivMax (d ![e, p]) *
          (ENNReal.ofReal (‖X‖ * KZ) *
            ENNReal.ofReal ((1 + (tupleDiam (![e, p] : Fin 2 → Link ℤ) : ℝ)) ^ b)) := by
          gcongr
          exact prod_weight2 e p X Z hKZ hb hZ
      _ = _ := by ring)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by have := hKZ; positivity)]

/-- **Pairing of order one.** -/
theorem pair1 {d : (Fin 1 → Link ℤ) → (Fin 1 → Lie N) → ℝ} (hd : IsCml d) (e : Link ℤ) (X : Lie N)
    {D : ℝ} (hD : 0 ≤ D) (hfin : coefRowNorm (l' := 0) d e D ≠ ⊤) :
    |d ![e] ![X]| ≤ dimL N * ‖X‖ * (coefRowNorm (l' := 0) d e D).toReal := by
  have h1 : ‖d ![e] ![X]‖ₑ ≤ ENNReal.ofReal (dimL N * ‖X‖) * coefRowNorm (l' := 0) d e D := by
    refine (enorm_coef_le hd _ _).trans ?_
    have hc : coordDerivMax (d ![e]) ≤ coefRowNorm (l' := 0) d e D := by
      unfold coefRowNorm
      refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → Link ℤ))
      rw [cons_fin0]
      calc coordDerivMax (d ![e]) = 1 * coordDerivMax (d ![e]) := (one_mul _).symm
        _ ≤ _ := by
          gcongr
          have := one_le_weight (![e] : Fin 1 → Link ℤ) hD
          exact this
    rw [Fin.prod_univ_one, pow_one, ENNReal.ofReal_mul (by positivity), ofReal_norm]
    simp only [Matrix.cons_val_fin_one]
    calc ENNReal.ofReal (dimL N) * coordDerivMax (d ![e]) * ‖X‖ₑ
        ≤ ENNReal.ofReal (dimL N) * coefRowNorm (l' := 0) d e D * ‖X‖ₑ := by gcongr
      _ = _ := by ring
  have hB : ENNReal.ofReal (dimL N * ‖X‖) * coefRowNorm (l' := 0) d e D ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  rw [Real.enorm_eq_ofReal_abs] at h1
  refine ((ENNReal.ofReal_le_iff_le_toReal hB).1 h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-! ## The sums over the links for one term -/

theorem atL_eq_zero (S : Finset (Link ℤ)) {f : Link ℤ} (hf : f ∉ S) (X : Lie N) : atL S f X = 0 := by
  rw [atL_apply]
  funext g
  have hg : (g : Link ℤ) ≠ f := fun h => hf (by rw [← h]; exact g.2)
  simp [Lib.Misc.rT, atLink, hg]

theorem sum_atL (S : Finset (Link ℤ)) (Y : Field ℤ (Lie N)) : ∑ f ∈ S, atL S f (Y f) = Lib.Misc.rT S Y := by
  funext g
  simp only [atL_apply, Finset.sum_apply, Lib.Misc.rT, atLink]
  rw [Finset.sum_eq_single (g : Link ℤ)]
  · exact Pi.single_eq_same _ _
  · intro f _ hf
    exact Pi.single_eq_of_ne (fun h => hf h.symm) _
  · intro h
    exact absurd g.2 h

theorem Mq_apply3 (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (e p₁ p₂ : Link ℤ) (X Y Z : Lie N) :
    Mq R q A ![e, p₁, p₂] ![X, Y, Z] = iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
      ![atL (Lib.Misc.supp q) e X, atL (Lib.Misc.supp q) p₁ Y, atL (Lib.Misc.supp q) p₂ Z] := by
  simp only [Mq, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem Mq_apply2 (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (e p : Link ℤ) (X Y : Lie N) :
    Mq R q A ![e, p] ![X, Y] = iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
      ![atL (Lib.Misc.supp q) e X, atL (Lib.Misc.supp q) p Y] := by
  simp only [Mq, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem Mq_apply1 (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (e : Link ℤ) (X : Lie N) :
    Mq R q A ![e] ![X] = iteratedFDeriv ℝ 1 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X] := by
  simp only [Mq, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i
  rfl

section Sums

variable {S : Finset (Link ℤ)} {k : ℕ}

private theorem upd3_2 (a u w w' : S → Lie N) :
    Function.update (![a, u, w'] : Fin 3 → S → Lie N) 2 w = ![a, u, w] := by
  funext i
  fin_cases i <;> simp

private theorem upd3_1 (a u u' w : S → Lie N) :
    Function.update (![a, u', w] : Fin 3 → S → Lie N) 1 u = ![a, u, w] := by
  funext i
  fin_cases i <;> simp

private theorem upd2_1 (a u u' : S → Lie N) :
    Function.update (![a, u'] : Fin 2 → S → Lie N) 1 u = ![a, u] := by
  funext i
  fin_cases i <;> simp

theorem sum3_slot2 (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => S → Lie N) ℝ) (a u : S → Lie N)
    (v : Link ℤ → S → Lie N) : ∑ f ∈ S, M ![a, u, v f] = M ![a, u, ∑ f ∈ S, v f] := by
  have h := M.toMultilinearMap.map_update_sum S 2 v ![a, u, 0]
  simp only [ContinuousMultilinearMap.coe_coe, upd3_2] at h
  exact h.symm

theorem sum3_slot1 (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => S → Lie N) ℝ) (a w : S → Lie N)
    (v : Link ℤ → S → Lie N) : ∑ f ∈ S, M ![a, v f, w] = M ![a, ∑ f ∈ S, v f, w] := by
  have h := M.toMultilinearMap.map_update_sum S 1 v ![a, 0, w]
  simp only [ContinuousMultilinearMap.coe_coe, upd3_1] at h
  exact h.symm

theorem sum2_slot1 (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => S → Lie N) ℝ) (a : S → Lie N)
    (v : Link ℤ → S → Lie N) : ∑ f ∈ S, M ![a, v f] = M ![a, ∑ f ∈ S, v f] := by
  have h := M.toMultilinearMap.map_update_sum S 1 v ![a, 0]
  simp only [ContinuousMultilinearMap.coe_coe, upd2_1] at h
  exact h.symm

end Sums

/-- For one term the sum over the links of order three. -/
theorem hasSum_Mq3 (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (e : Link ℤ) (X : Lie N) (Y Z : Field ℤ (Lie N)) :
    HasSum (fun p : Link ℤ × Link ℤ => Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2])
      (iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Y, Lib.Misc.rT (Lib.Misc.supp q) Z]) := by
  have hz : ∀ p ∉ Lib.Misc.supp q ×ˢ Lib.Misc.supp q, Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2] = 0 := by
    intro p hp
    rw [Mq_apply3]
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with h | h
    · exact ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 3) (atL_eq_zero (Lib.Misc.supp q) h _)
    · exact ContinuousMultilinearMap.map_coord_zero _ (2 : Fin 3) (atL_eq_zero (Lib.Misc.supp q) h _)
  have hv : ∑ p ∈ Lib.Misc.supp q ×ˢ Lib.Misc.supp q, Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2] =
      iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Y, Lib.Misc.rT (Lib.Misc.supp q) Z] := by
    simp only [Mq_apply3]
    rw [Finset.sum_product]
    simp_rw [sum3_slot2]
    rw [sum_atL, sum3_slot1, sum_atL]
  rw [← hv]
  exact hasSum_sum_of_ne_finset_zero hz

/-- For one term the sum over the links of order two. -/
theorem hasSum_Mq2 (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (e : Link ℤ) (X : Lie N) (Z : Field ℤ (Lie N)) :
    HasSum (fun p : Link ℤ => Mq R q A ![e, p] ![X, Z p])
      (iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Z]) := by
  have hz : ∀ p ∉ Lib.Misc.supp q, Mq R q A ![e, p] ![X, Z p] = 0 := by
    intro p hp
    rw [Mq_apply2]
    exact ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) (atL_eq_zero (Lib.Misc.supp q) hp _)
  have hv : ∑ p ∈ Lib.Misc.supp q, Mq R q A ![e, p] ![X, Z p] =
      iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Z] := by
    simp only [Mq_apply2]
    rw [sum2_slot1, sum_atL]
  rw [← hv]
  exact hasSum_sum_of_ne_finset_zero hz

end YMFlow.M2.Proofs.GaugeStep
