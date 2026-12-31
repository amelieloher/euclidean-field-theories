module

public import YMFlow.M2.Proofs.Halving.Sym
public import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc16
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.halving: the pairing `D³𝓡(Y)[a₀X₀, a₁X₁, a₂X₂]` as a sum over triples of links

For scalar fields `a, b, c` and directions `X₀, X₁, X₂`,
`trip R Y X₀ X₁ X₂ a b c = Σ_{(f₀,f₁,f₂)} a(f₀) b(f₁) c(f₂) D³𝓡(Y)(f₀,f₁,f₂)[X₀,X₁,X₂]`: the slot
fields of (e.telescope) are of this form (`pairing3_trip`). Symmetry under the transpositions of the
slots, linearity in each slot, the bound by the sizes `τ` of the derivatives of the terms, and the
row sums of `τ` by the termwise row norms of l.localisation. `dirDeriv_term_smul`,
`enorm_dirDeriv_term_le`, `enorm_deriv_le_tsum`, `deriv_smul`, `measurable_deriv`, `qform`,
`act_atLink`, `pairing3_slot` are copied (not imported) from M2 `Proofs/ThirdGauge/{Expect,Pair}.lean`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## The terms in arbitrary directions (copied) -/

section Term

variable {β : ℝ} (R : WeaklyLocal N β)

end Term

/-! ## Triples -/

/-- `(Fin 3 → α) ≃ α × α × α`. -/
@[expose] def fin3Equiv (α : Type) : α × α × α ≃ (Fin 3 → α) where
  toFun q := ![q.1, q.2.1, q.2.2]
  invFun fs := (fs 0, fs 1, fs 2)
  left_inv _ := rfl
  right_inv fs := (Lib.LatticeSym.iter3_fin3 fs).symm

/-- `(Fin 2 → α) ≃ α × α`. -/
@[expose] def fin2Equiv (α : Type) : α × α ≃ (Fin 2 → α) where
  toFun q := ![q.1, q.2]
  invFun fs := (fs 0, fs 1)
  left_inv q := rfl
  right_inv fs := by funext i; fin_cases i <;> rfl

section Trip

variable {β : ℝ} (R : WeaklyLocal N β) (Y : Field ℤ (Lie N))

/-- `τ(f₀,f₁,f₂) = Σ_t |∂³𝔯_t(Y)/∂A_{f₀}∂A_{f₁}∂A_{f₂}|`. -/
@[expose] def tau (f0 f1 f2 : Link ℤ) : ℝ≥0∞ := ∑' t, dirDerivSup (R.term t) Y ![f0, f1, f2]

/-- The part of `τ` from the terms whose support is not in `Y(f₀)`. -/
@[expose] def tauFar (f0 f1 f2 : Link ℤ) : ℝ≥0∞ :=
  ∑' t : farTerms β f0, dirDerivSup (R.term t) Y ![f0, f1, f2]

/-- The summand of the pairing. -/
@[expose] def tripS (X0 X1 X2 : Lie N) (a b c : Link ℤ → ℝ) (q : Link ℤ × Link ℤ × Link ℤ) : ℝ :=
  a q.1 * b q.2.1 * c q.2.2 * R.deriv Y ![q.1, q.2.1, q.2.2] ![X0, X1, X2]

/-- `D³𝓡(Y)[aX₀, bX₁, cX₂]`. -/
@[expose] def trip (X0 X1 X2 : Lie N) (a b c : Link ℤ → ℝ) : ℝ :=
  ∑' q, tripS R Y X0 X1 X2 a b c q

theorem enorm_le_one_of {X : Lie N} (h : ‖X‖ ≤ 1) : ‖X‖ₑ ≤ 1 := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 h

theorem enorm_deriv_le_tau {X0 X1 X2 : Lie N} (h0 : ‖X0‖ ≤ 1) (h1 : ‖X1‖ ≤ 1) (h2 : ‖X2‖ ≤ 1)
    (f0 f1 f2 : Link ℤ) : ‖R.deriv Y ![f0, f1, f2] ![X0, X1, X2]‖ₑ ≤ tau R Y f0 f1 f2 := by
  refine (Lib.Taylor.enorm_deriv_le_tsum R le_rfl Y _ _).trans ?_
  have hp : (∏ i, ‖(![X0, X1, X2] : Fin 3 → Lie N) i‖ₑ) ≤ 1 := by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    calc ‖X0‖ₑ * ‖X1‖ₑ * ‖X2‖ₑ ≤ 1 * 1 * 1 := by
          gcongr <;> exact enorm_le_one_of (by assumption)
      _ = 1 := by ring
  calc (∏ i, ‖(![X0, X1, X2] : Fin 3 → Lie N) i‖ₑ) * tau R Y f0 f1 f2 ≤ 1 * tau R Y f0 f1 f2 := by
        gcongr
    _ = _ := one_mul _

theorem enorm_tripS_le {X0 X1 X2 : Lie N} (h0 : ‖X0‖ ≤ 1) (h1 : ‖X1‖ ≤ 1) (h2 : ‖X2‖ ≤ 1)
    (a b c : Link ℤ → ℝ) (q : Link ℤ × Link ℤ × Link ℤ) :
    ‖tripS R Y X0 X1 X2 a b c q‖ₑ ≤
      ENNReal.ofReal |a q.1| * ENNReal.ofReal |b q.2.1| * ENNReal.ofReal |c q.2.2| *
        tau R Y q.1 q.2.1 q.2.2 := by
  unfold tripS
  rw [enorm_mul, enorm_mul, enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
    Real.enorm_eq_ofReal_abs]
  gcongr
  exact enorm_deriv_le_tau R Y h0 h1 h2 _ _ _

/-- **The bound of the pairing** with the summable argument in the first slot. -/
theorem tsum_enorm_tripS_le {X0 X1 X2 : Lie N} (h0 : ‖X0‖ ≤ 1) (h1 : ‖X1‖ ≤ 1) (h2 : ‖X2‖ ≤ 1)
    {a b c : Link ℤ → ℝ} {S W1 W2 KR : ℝ≥0∞} (ha : ∑' f, ENNReal.ofReal |a f| ≤ S)
    (hb : ∀ f, ENNReal.ofReal |b f| ≤ W1) (hc : ∀ f, ENNReal.ofReal |c f| ≤ W2)
    (hR : ∀ f0, ∑' p : Link ℤ × Link ℤ, tau R Y f0 p.1 p.2 ≤ KR) :
    ∑' q, ‖tripS R Y X0 X1 X2 a b c q‖ₑ ≤ S * W1 * W2 * KR := by
  refine (ENNReal.tsum_le_tsum fun q => (enorm_tripS_le R Y h0 h1 h2 a b c q).trans
    (show _ ≤ ENNReal.ofReal |a q.1| * (W1 * W2 * tau R Y q.1 q.2.1 q.2.2) by
      rw [mul_assoc, mul_assoc, mul_assoc]
      gcongr
      · exact hb _
      · exact hc _)).trans ?_
  rw [ENNReal.tsum_prod']
  calc ∑' f0, ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal |a (f0, p).1| *
        (W1 * W2 * tau R Y (f0, p).1 (f0, p).2.1 (f0, p).2.2)
      = ∑' f0, ENNReal.ofReal |a f0| * (W1 * W2 * ∑' p : Link ℤ × Link ℤ, tau R Y f0 p.1 p.2) := by
        refine tsum_congr fun f0 => ?_
        dsimp only
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ∑' f0, ENNReal.ofReal |a f0| * (W1 * W2 * KR) :=
        ENNReal.tsum_le_tsum fun f0 => by gcongr; exact hR f0
    _ = (∑' f0, ENNReal.ofReal |a f0|) * (W1 * W2 * KR) := ENNReal.tsum_mul_right
    _ ≤ S * (W1 * W2 * KR) := by gcongr
    _ = _ := by ring

theorem summable_tripS {X0 X1 X2 : Lie N} (h0 : ‖X0‖ ≤ 1) (h1 : ‖X1‖ ≤ 1) (h2 : ‖X2‖ ≤ 1)
    {a b c : Link ℤ → ℝ} {S W1 W2 KR : ℝ≥0∞} (hfin : S * W1 * W2 * KR ≠ ⊤)
    (ha : ∑' f, ENNReal.ofReal |a f| ≤ S)
    (hb : ∀ f, ENNReal.ofReal |b f| ≤ W1) (hc : ∀ f, ENNReal.ofReal |c f| ≤ W2)
    (hR : ∀ f0, ∑' p : Link ℤ × Link ℤ, tau R Y f0 p.1 p.2 ≤ KR) :
    Summable (tripS R Y X0 X1 X2 a b c) :=
  Summable.of_enorm (ne_top_of_le_ne_top hfin (tsum_enorm_tripS_le R Y h0 h1 h2 ha hb hc hR))

theorem enorm_trip_le {X0 X1 X2 : Lie N} (h0 : ‖X0‖ ≤ 1) (h1 : ‖X1‖ ≤ 1) (h2 : ‖X2‖ ≤ 1)
    {a b c : Link ℤ → ℝ} {S W1 W2 KR : ℝ≥0∞} (ha : ∑' f, ENNReal.ofReal |a f| ≤ S)
    (hb : ∀ f, ENNReal.ofReal |b f| ≤ W1) (hc : ∀ f, ENNReal.ofReal |c f| ≤ W2)
    (hR : ∀ f0, ∑' p : Link ℤ × Link ℤ, tau R Y f0 p.1 p.2 ≤ KR) :
    ‖trip R Y X0 X1 X2 a b c‖ₑ ≤ S * W1 * W2 * KR :=
  enorm_tsum_le_tsum_enorm.trans (tsum_enorm_tripS_le R Y h0 h1 h2 ha hb hc hR)

/-! ## Symmetry -/

/-- The transposition of the first two entries of a triple. -/
@[expose] def sw01 : (Link ℤ × Link ℤ × Link ℤ) ≃ (Link ℤ × Link ℤ × Link ℤ) where
  toFun q := (q.2.1, q.1, q.2.2)
  invFun q := (q.2.1, q.1, q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The transposition of the last two entries of a triple. -/
@[expose] def sw12 : (Link ℤ × Link ℤ × Link ℤ) ≃ (Link ℤ × Link ℤ × Link ℤ) where
  toFun q := (q.1, q.2.2, q.2.1)
  invFun q := (q.1, q.2.2, q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem tripS_sw01 (X0 X1 X2 : Lie N) (a b c : Link ℤ → ℝ) (q : Link ℤ × Link ℤ × Link ℤ) :
    tripS R Y X1 X0 X2 b a c (sw01 q) = tripS R Y X0 X1 X2 a b c q := by
  unfold tripS sw01
  simp only [Equiv.coe_fn_mk]
  rw [deriv_swap01]; ring

theorem tripS_sw12 (X0 X1 X2 : Lie N) (a b c : Link ℤ → ℝ) (q : Link ℤ × Link ℤ × Link ℤ) :
    tripS R Y X0 X2 X1 a c b (sw12 q) = tripS R Y X0 X1 X2 a b c q := by
  unfold tripS sw12
  simp only [Equiv.coe_fn_mk]
  rw [deriv_swap12]; ring

theorem trip_swap01 (X0 X1 X2 : Lie N) (a b c : Link ℤ → ℝ) :
    trip R Y X0 X1 X2 a b c = trip R Y X1 X0 X2 b a c := by
  unfold trip
  conv_rhs => rw [← sw01.tsum_eq]
  exact tsum_congr fun q => (tripS_sw01 R Y X0 X1 X2 a b c q).symm

theorem trip_swap12 (X0 X1 X2 : Lie N) (a b c : Link ℤ → ℝ) :
    trip R Y X0 X1 X2 a b c = trip R Y X0 X2 X1 a c b := by
  unfold trip
  conv_rhs => rw [← sw12.tsum_eq]
  exact tsum_congr fun q => (tripS_sw12 R Y X0 X1 X2 a b c q).symm

theorem summable_tripS_swap01 {X0 X1 X2 : Lie N} {a b c : Link ℤ → ℝ}
    (h : Summable (tripS R Y X1 X0 X2 b a c)) : Summable (tripS R Y X0 X1 X2 a b c) := by
  have := (sw01.summable_iff (f := tripS R Y X1 X0 X2 b a c)).2 h
  exact this.congr fun q => tripS_sw01 R Y X0 X1 X2 a b c q

/-! ## Linearity -/

theorem trip_add_left {X0 X1 X2 : Lie N} {a a1 a2 b c : Link ℤ → ℝ} (h : ∀ f, a f = a1 f + a2 f)
    (h1 : Summable (tripS R Y X0 X1 X2 a1 b c)) (h2 : Summable (tripS R Y X0 X1 X2 a2 b c)) :
    trip R Y X0 X1 X2 a b c = trip R Y X0 X1 X2 a1 b c + trip R Y X0 X1 X2 a2 b c := by
  unfold trip
  rw [← h1.tsum_add h2]
  exact tsum_congr fun q => by simp only [tripS, h]; ring

theorem trip_add_mid {X0 X1 X2 : Lie N} {a b b1 b2 c : Link ℤ → ℝ} (h : ∀ f, b f = b1 f + b2 f)
    (h1 : Summable (tripS R Y X0 X1 X2 a b1 c)) (h2 : Summable (tripS R Y X0 X1 X2 a b2 c)) :
    trip R Y X0 X1 X2 a b c = trip R Y X0 X1 X2 a b1 c + trip R Y X0 X1 X2 a b2 c := by
  unfold trip
  rw [← h1.tsum_add h2]
  exact tsum_congr fun q => by simp only [tripS, h]; ring

theorem trip_add_right {X0 X1 X2 : Lie N} {a b c c1 c2 : Link ℤ → ℝ} (h : ∀ f, c f = c1 f + c2 f)
    (h1 : Summable (tripS R Y X0 X1 X2 a b c1)) (h2 : Summable (tripS R Y X0 X1 X2 a b c2)) :
    trip R Y X0 X1 X2 a b c = trip R Y X0 X1 X2 a b c1 + trip R Y X0 X1 X2 a b c2 := by
  unfold trip
  rw [← h1.tsum_add h2]
  exact tsum_congr fun q => by simp only [tripS, h]; ring

/-! ## The first slot at one link -/

theorem trip_single (X0 X1 X2 : Lie N) (e : Link ℤ) (v : ℝ) (b c : Link ℤ → ℝ) :
    trip R Y X0 X1 X2 (Pi.single e v) b c =
      v * ∑' p : Link ℤ × Link ℤ, b p.1 * c p.2 * R.deriv Y ![e, p.1, p.2] ![X0, X1, X2] := by
  unfold trip
  have hinj : Function.Injective fun p : Link ℤ × Link ℤ => (e, p) := fun _ _ h => (Prod.mk.inj h).2
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun p => ?_
    simp only [tripS, Pi.single_eq_same]; ring
  · intro q hq
    by_cases h : q.1 = e
    · exact ⟨q.2, Prod.ext h.symm rfl⟩
    · exact absurd (by simp [tripS, h]) hq

theorem trip_sum_left {X0 X1 X2 : Lie N} {a b c : Link ℤ → ℝ}
    (h : Summable (tripS R Y X0 X1 X2 a b c)) :
    trip R Y X0 X1 X2 a b c =
      ∑' f, a f * ∑' p : Link ℤ × Link ℤ, b p.1 * c p.2 * R.deriv Y ![f, p.1, p.2] ![X0, X1, X2] := by
  unfold trip
  rw [h.tsum_prod]
  refine tsum_congr fun f => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun p => by simp only [tripS]; ring

/-! ## Row sums -/

theorem tsum_fin2 (F : (Fin 2 → Link ℤ) → ℝ≥0∞) :
    ∑' es, F es = ∑' p : Link ℤ × Link ℤ, F ![p.1, p.2] :=
  ((fin2Equiv (Link ℤ)).tsum_eq F).symm

/-- `Σ_{f₁,f₂} τ(f₀,f₁,f₂)` is at most the termwise row norm. -/
theorem rowTau_le (f0 : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    ∑' p : Link ℤ × Link ℤ, tau R Y f0 p.1 p.2 ≤ termRowSum R Set.univ 2 Y f0 D := by
  unfold termRowSum
  rw [tsum_fin2]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f0 ![p.1, p.2] :
      Fin 3 → Link ℤ) : ℝ)) ^ D) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD)
  rw [tsum_univ (f := fun t => dirDerivSup (R.term t) Y (Fin.cons f0 ![p.1, p.2] : Fin 3 → Link ℤ))]
  calc tau R Y f0 p.1 p.2 = 1 * tau R Y f0 p.1 p.2 := (one_mul _).symm
    _ ≤ _ := by gcongr; exact le_rfl

/-- The weighted row sum of the far part is at most the termwise row norm of the far terms. -/
theorem rowFar_le (f0 : Link ℤ) :
    ∑' p : Link ℤ × Link ℤ, ENNReal.ofReal ((1 + (ldist f0 p.1 : ℝ)) * (1 + (ldist f0 p.2 : ℝ))) *
      tauFar R Y f0 p.1 p.2 ≤ termRowSum R (farTerms β f0) 2 Y f0 2 := by
  unfold termRowSum
  rw [tsum_fin2]
  refine ENNReal.tsum_le_tsum fun p => ?_
  gcongr
  · set d := tupleDiam (Fin.cons f0 ![p.1, p.2] : Fin 3 → Link ℤ)
    have h1 : ldist f0 p.1 ≤ d := Lib.Misc.ldist_le_diam (Fin.cons f0 ![p.1, p.2] : Fin 3 → Link ℤ) 0 1
    have h2 : ldist f0 p.2 ≤ d := Lib.Misc.ldist_le_diam (Fin.cons f0 ![p.1, p.2] : Fin 3 → Link ℤ) 0 2
    have h1' : (ldist f0 p.1 : ℝ) ≤ d := by exact_mod_cast h1
    have h2' : (ldist f0 p.2 : ℝ) ≤ d := by exact_mod_cast h2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · exact le_rfl

/-- `Σ_{f₁,f₂} |D³𝓡(Y)(f₀,f₁,f₂)| = ‖D³𝓡(Y)‖_{f₀,0}`. -/
theorem rowWl_eq (f0 : Link ℤ) :
    ∑' p : Link ℤ × Link ℤ, coordDerivMax (fun Zs => R.deriv Y ![f0, p.1, p.2] Zs) =
      wlRowNorm R 2 Y f0 0 := by
  unfold wlRowNorm coefRowNorm
  rw [tsum_fin2]
  refine tsum_congr fun p => ?_
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rfl

/-- If one of `f₁, f₂` is outside `Y(f₀)`, only the far terms contribute to `τ(f₀,f₁,f₂)`. -/
theorem tau_eq_far {f0 f1 f2 : Link ℤ} (h : f1 ∉ nearLinks β f0 ∨ f2 ∉ nearLinks β f0) :
    tau R Y f0 f1 f2 = tauFar R Y f0 f1 f2 := by
  unfold tau tauFar
  rw [tsum_subtype (farTerms β f0) fun t => dirDerivSup (R.term t) Y ![f0, f1, f2]]
  refine tsum_congr fun t => ?_
  by_cases ht : t ∈ farTerms β f0
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    have hs : (Lib.Misc.supp t : Set (Link ℤ)) ⊆ nearLinks β f0 := by simpa [farTerms] using ht
    rcases h with h | h
    · exact Lib.Taylor.dirDerivSup_term_eq_zero R t Y ![f0, f1, f2] 1 fun hm => h (hs hm)
    · exact Lib.Taylor.dirDerivSup_term_eq_zero R t Y ![f0, f1, f2] 2 fun hm => h (hs hm)

end Trip

/-- **The pairing of (e.telescope) as a sum over triples.** -/
theorem pairing3_trip {β : ℝ} (R : WeaklyLocal N β) (p : BlockParams) (m' n : ℕ) (Y : Field ℤ (Lie N))
    (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    pairing3 R Y (slotFields p m' n es Xs) =
      trip R Y (Xs 0) (Xs 1) (Xs 2) (fun f => Jmulti p m' n f (es 0))
        (fun f => Jmulti p m' n f (es 1)) (fun f => Jmulti p m' n f (es 2)) := by
  rw [Lib.Taylor.pairing3_slot]
  unfold Lib.Taylor.qform trip
  rw [← (fin3Equiv (Link ℤ)).tsum_eq]
  refine tsum_congr fun q => ?_
  simp only [tripS, fin3Equiv, Equiv.coe_fn_mk, Fin.prod_univ_three]
  rw [← Lib.LatticeSym.iter3_fin3 Xs]
  rfl

end YMFlow.M2.Proofs.Halving
