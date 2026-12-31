module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.RingTheory.PowerSeries.Derivative
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# YMFlow.Lib.Series.Series01

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Data.Every`
- `YMFlow.M1.Proofs.Data.Master`
- `YMFlow.M1.Proofs.F2_1`
- `YMFlow.M1.Proofs.Fluctuation.Sums`
- `YMFlow.M1.Proofs.Interpolation.Psd`
- `YMFlow.M1.Proofs.KmStrip.Sum`
- `YMFlow.M1.Proofs.ManySteps.Sums`
- `YMFlow.M1.Proofs.PerRule.Tsum`
- `YMFlow.M1.Proofs.Scaling.Sums`
- `YMFlow.M1.Proofs.Uniform.Decay`
- `YMFlow.M2.Proofs.Covariant.Sum`
- `YMFlow.M2.Proofs.FieldDensity.Series`
- `YMFlow.M2.Proofs.HeatGauss.PowCoeff`
- `YMFlow.M2.Proofs.HeatGauss.Series`
- `YMFlow.M2.Proofs.LaplaceAsymp.CumExp`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- `Σ'` over the subtype of the indices satisfying `P` as a sum with an `if`. -/
theorem tsum_subtype_ite {ι : Type} (P : ι → Prop) [DecidablePred P] (g : ι → ℝ≥0∞) :
    ∑' i : {i // P i}, g i.1 = ∑' i, if P i then g i else 0 := by
  rw [show (∑' i : {i // P i}, g i.1) = ∑' i : ({i | P i} : Set ι), g i.1 from rfl,
    tsum_subtype {i | P i} g]
  refine tsum_congr fun i => ?_
  by_cases hi : P i <;> simp [Set.indicator, hi]

theorem everyFieldSum_eq {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] (d : Decomp R N)
    (A : Field R (Lie N)) (e₁ : Link R) (R' : ℝ) (j : ℕ) (P : d.ι → Prop) [DecidablePred P]
    (hP : ∀ i, P i ↔ (e₁ ∈ d.supp i ∧ ∃ f ∈ d.supp i, R' ≤ (ldist e₁ f : ℝ))) :
    everyFieldSum d A e₁ R' j = ∑' es : Fin j → Link R, ENNReal.ofReal ((1 + (tupleDiam
        (Fin.cons e₁ es : Fin (j + 1) → Link R) : ℝ)) ^ (0 : ℝ)) *
      ∑' i, (if P i then dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0) := by
  unfold everyFieldSum
  have e0 : ∀ g : d.ι → ℝ≥0∞, ∑' i : {i : d.ι // e₁ ∈ d.supp i ∧ ∃ f ∈ d.supp i, R' ≤ (ldist e₁ f : ℝ)}, g i.1 =
      ∑' i : {i : d.ι // P i}, g i.1 := by
    intro g
    exact (Equiv.subtypeEquivRight (fun i => (hP i).symm)).tsum_eq (fun i : {i // P i} => g i.1)
  rw [e0 (fun i => ∑' es : Fin j → Link R,
    dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R))]
  rw [tsum_subtype_ite P (fun i => ∑' es : Fin j → Link R,
    dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R))]
  have : ∀ i : d.ι, (if P i then ∑' es : Fin j → Link R,
      dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0) =
      ∑' es : Fin j → Link R, if P i then dirDerivSup (d.term i) A
        (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0 := by
    intro i; by_cases hi : P i <;> simp [hi]
  simp only [this]
  rw [ENNReal.tsum_comm]
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal
open YMFlow

/-- The sum over the tuples `(e_2, …, e_{j+1})` and the terms `i` of a family which is bounded by `B i`
on the tuples inside the support `S i` of a term containing `e₁`, and vanishes elsewhere, is at most
`Σ_i [e₁ ∈ S i] |S i|^j B i`. -/
theorem tsum_tuple_le {R : Type} [CommRing R] [DecidableEq R] {ι : Type}
    (S : ι → Finset (Link R)) (e₁ : Link R) (j : ℕ) (B : ι → ℝ≥0∞)
    (u : ι → (Fin j → Link R) → ℝ≥0∞)
    (hu : ∀ i es, u i es ≤ if (e₁ ∈ S i ∧ ∀ l, es l ∈ S i) then B i else 0) :
    ∑' es : Fin j → Link R, ∑' i, u i es ≤
      ∑' i, if e₁ ∈ S i then ((S i).card : ℝ≥0∞) ^ j * B i else 0 := by
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases he : e₁ ∈ S i
  · rw [if_pos he]
    calc ∑' es : Fin j → Link R, u i es
        ≤ ∑' es : Fin j → Link R, if (∀ l, es l ∈ S i) then B i else 0 :=
          ENNReal.tsum_le_tsum fun es => by simpa [he] using hu i es
      _ = ∑ es ∈ Fintype.piFinset (fun _ : Fin j => S i), B i := by
          rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin j => S i))]
          · refine Finset.sum_congr rfl fun es hes => ?_
            rw [if_pos (Fintype.mem_piFinset.1 hes)]
          · intro es hes
            rw [if_neg]
            intro h
            exact hes (Fintype.mem_piFinset.2 h)
      _ = ((S i).card : ℝ≥0∞) ^ j * B i := by
          rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
          simp
  · rw [if_neg he]
    refine le_of_eq (ENNReal.tsum_eq_zero.2 fun es => ?_)
    have := hu i es
    rw [if_neg (fun h => he h.1)] at this
    exact le_zero_iff.1 this

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open MeasureTheory Complex

theorem tsum_link {E : Type} [NormedAddCommGroup E] [CompleteSpace E] (F : Link ℤ → E)
    (hF : Summable F) : ∑' e, F e = ∑ j : Dir, ∑' x : Pt ℤ, F (x, j) := by
  rw [← (Equiv.prodComm Dir (Pt ℤ)).tsum_eq]
  have h2 : Summable (F ∘ (Equiv.prodComm Dir (Pt ℤ))) := (Equiv.summable_iff _).2 hF
  rw [show (∑' c : Dir × Pt ℤ, F ((Equiv.prodComm Dir (Pt ℤ)) c)) =
    ∑' c : Dir × Pt ℤ, (F ∘ (Equiv.prodComm Dir (Pt ℤ))) c from rfl, h2.tsum_prod' (fun b => h2.prod_factor b), tsum_fintype]
  rfl

theorem summable_dir {A : Field ℤ ℝ} (hA : Summable fun e => |A e|) (i : Dir) :
    Summable fun x : Pt ℤ => |A (x, i)| :=
  hA.comp_injective (i := fun x : Pt ℤ => ((x, i) : Link ℤ)) fun _ _ h => (Prod.mk.inj h).1

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow

theorem abs_tsum_le {β : Type} {f : β → ℝ} (h : Summable fun j => |f j|) :
    |∑' j, f j| ≤ ∑' j, |f j| := by
  simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using h)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
open scoped Matrix
variable {N : ℕ} {ε : ℝ}

theorem sum_free {L : ℕ+} (b : ℕ) {β : Type} [AddCommMonoid β] (g : Link (Torus L) → β)
    (hg : ∀ e, inTreeT b e → g e = 0) : ∑ e, g e = ∑ f : FreeT b L, g f.1 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun e => ¬ inTreeT b e) (s := Finset.univ)]
  · exact Finset.sum_subtype _ (by simp) g
  · intro e _ hne
    by_contra h
    exact hne (hg e h)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
open scoped ENNReal NNReal

/-- `Σ_{t ∈ ℤ} e^{-(ν/2)|t|}`, in `ℝ≥0∞`. -/
def sgeo (ν : ℝ) : ℝ≥0∞ := ∑' t : ℤ, ENNReal.ofReal (Real.exp (-(ν / 2) * |(t : ℝ)|))

theorem sgeo_lt_top {ν : ℝ} (hν : 0 < ν) : sgeo ν < ⊤ := by
  have hr : Real.exp (-(ν / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hg : Summable fun n : ℕ => Real.exp (-(ν / 2)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr
  have h1 : ∀ t : ℤ, Real.exp (-(ν / 2) * |(t : ℝ)|) = Real.exp (-(ν / 2)) ^ t.natAbs := fun t => by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  have hs : Summable fun t : ℤ => Real.exp (-(ν / 2) * |(t : ℝ)|) := by
    simp only [h1]
    refine Summable.of_nat_of_neg (f := fun t : ℤ => Real.exp (-(ν / 2)) ^ t.natAbs) ?_ ?_
    · simpa using hg
    · simpa using hg
  unfold sgeo
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => (Real.exp_pos _).le) hs]
  exact ENNReal.ofReal_lt_top

theorem tsum_pi_prod_KmStrip (h : ℤ → ℝ≥0∞) : ∀ n : ℕ,
    ∑' z : Fin n → ℤ, ∏ i, h (z i) = (∑' t, h t) ^ n
  | 0 => by
    rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun b hb => absurd (Subsingleton.elim b 0) hb)]
    simp
  | n + 1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq]
    simp only [Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, YMFlow.Lib.Series.tsum_pi_prod_KmStrip h n]
    rw [ENNReal.tsum_mul_right, pow_succ, mul_comm]

/-- The lattice sum. -/
theorem tsum_le_sgeo {ν : ℝ} (hν : 0 < ν) (p : Pt ℤ) (d : Pt ℤ → ℕ)
    (hd : ∀ x, ∑ α, (x α - p α).natAbs ≤ 4 * d x) :
    ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(2 * ν) * (d x : ℝ))) ≤ sgeo ν ^ 4 := by
  rw [← (Equiv.addRight p).tsum_eq]
  have h1 : ∀ z : Pt ℤ, ENNReal.ofReal (Real.exp (-(2 * ν) * (d (z + p) : ℝ))) ≤
      ∏ α : Fin 4, ENNReal.ofReal (Real.exp (-(ν / 2) * |((z α : ℤ) : ℝ)|)) := fun z => by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have h2 := hd (z + p)
    simp only [Pi.add_apply, add_sub_cancel_right] at h2
    have h3 : ∑ α, |((z α : ℤ) : ℝ)| ≤ 4 * (d (z + p) : ℝ) := by
      have : ((∑ α, (z α).natAbs : ℕ) : ℝ) ≤ ((4 * d (z + p) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      rw [← Finset.sum_congr rfl fun α _ => (by rw [Nat.cast_natAbs, Int.cast_abs] :
        ((z α).natAbs : ℝ) = |((z α : ℤ) : ℝ)|)] at *
      exact this
    rw [← Finset.mul_sum]
    nlinarith
  calc _ ≤ ∑' z : Pt ℤ, ∏ α : Fin 4, ENNReal.ofReal (Real.exp (-(ν / 2) * |((z α : ℤ) : ℝ)|)) :=
        ENNReal.tsum_le_tsum h1
    _ = sgeo ν ^ 4 := YMFlow.Lib.Series.tsum_pi_prod_KmStrip (fun t => ENNReal.ofReal (Real.exp (-(ν / 2) * |(t : ℝ)|))) 4

theorem tsum_link_le {ν : ℝ} (hν : 0 < ν) (p : Pt ℤ) (d : Pt ℤ → ℕ)
    (hd : ∀ x, ∑ α, (x α - p α).natAbs ≤ 4 * d x) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(2 * ν) * (d f.1 : ℝ))) ≤ 4 * sgeo ν ^ 4 := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left]
  gcongr
  · norm_num
  · exact tsum_le_sgeo hν p d hd

theorem term_le_KmStrip {ν C : ℝ} (hC : 0 ≤ C) {y : ℝ} {d : ℕ}
    (hy : |y| ≤ C * Real.exp (-(3 * ν * (d : ℝ)))) :
    ENNReal.ofReal (Real.exp (ν * d)) * (‖y‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(2 * ν) * d)) := by
  have e1 : (‖y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖y‖ := (ENNReal.ofReal_eq_coe_nnreal _).symm
  rw [e1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs]
  have h : Real.exp (ν * d) * Real.exp (-(3 * ν * (d : ℝ))) = Real.exp (-(2 * ν) * d) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (ν * d) * |y| ≤ Real.exp (ν * d) * (C * Real.exp (-(3 * ν * (d : ℝ)))) := by
        gcongr
    _ = C * (Real.exp (ν * d) * Real.exp (-(3 * ν * (d : ℝ)))) := by ring
    _ = _ := by rw [h]

theorem natAbs_le_pdist (p x : Pt ℤ) (α : Dir) :
    (x α - p α).natAbs ≤ pdist p x := by
  unfold pdist
  have := Finset.le_sup (f := fun i => CoordAbs.cabs (p i - x i)) (Finset.mem_univ α)
  have h : (x α - p α).natAbs = (p α - x α).natAbs := by omega
  rw [h]
  exact this

theorem natAbs_le_pdist' (p x : Pt ℤ) (α : Dir) :
    (x α - p α).natAbs ≤ pdist x p := by
  unfold pdist
  exact Finset.le_sup (f := fun i => CoordAbs.cabs (x i - p i)) (Finset.mem_univ α)

theorem sum_natAbs_le (f : Dir → ℕ) (m : ℕ) (h : ∀ α, f α ≤ m) : ∑ α, f α ≤ 4 * m := by
  calc ∑ α, f α ≤ ∑ _α : Dir, m := Finset.sum_le_sum fun α _ => h α
    _ = 4 * m := by simp

/-- A kernel with the decay `C e^{-3ν|e-e'|}` has a finite norm `‖Y‖_ν`. -/
theorem wnorm_le_of_decay {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) {Y : Kern}
    (hdec : ∀ e e' : Link ℤ, |Y e e'| ≤ C * Real.exp (-(3 * ν * (ldist e e' : ℝ)))) :
    Y.wnorm ν ≤ ENNReal.ofReal C * (4 * sgeo ν ^ 4) := by
  unfold Kern.wnorm
  refine iSup_le fun e => max_le ?_ ?_
  · calc _ ≤ ∑' e' : Link ℤ, ENNReal.ofReal C *
          ENNReal.ofReal (Real.exp (-(2 * ν) * (ldist e e' : ℝ))) :=
        ENNReal.tsum_le_tsum fun e' => YMFlow.Lib.Series.term_le_KmStrip hC (hdec e e')
      _ = ENNReal.ofReal C * ∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (-(2 * ν) * (ldist e e' : ℝ))) :=
        ENNReal.tsum_mul_left
      _ ≤ _ := by
        gcongr
        exact tsum_link_le hν e.1 (fun x => pdist e.1 x) fun x =>
          sum_natAbs_le _ _ fun α => natAbs_le_pdist e.1 x α
  · calc _ ≤ ∑' e' : Link ℤ, ENNReal.ofReal C *
          ENNReal.ofReal (Real.exp (-(2 * ν) * (ldist e' e : ℝ))) :=
        ENNReal.tsum_le_tsum fun e' => YMFlow.Lib.Series.term_le_KmStrip hC (hdec e' e)
      _ = ENNReal.ofReal C * ∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (-(2 * ν) * (ldist e' e : ℝ))) :=
        ENNReal.tsum_mul_left
      _ ≤ _ := by
        gcongr
        exact tsum_link_le hν e.1 (fun x => pdist x e.1) fun x =>
          sum_natAbs_le _ _ fun α => natAbs_le_pdist' e.1 x α

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal

/-- `(1+t)^q exp(-λ t)` is bounded. -/
theorem pow_mul_exp_le (q : ℕ) (lam : ℝ) (hl : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ q * Real.exp (-(lam * t)) ≤ (q.factorial / lam ^ q) * Real.exp lam := by
  have h := Real.pow_div_factorial_le_exp (lam * (1 + t)) (by positivity) q
  have hq : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  have h' : (lam * (1 + t)) ^ q ≤ q.factorial * Real.exp (lam * (1 + t)) := by
    have := (div_le_iff₀ hq).1 h
    linarith
  have hlq : (0 : ℝ) < lam ^ q := by positivity
  rw [mul_pow] at h'
  have : (1 + t) ^ q ≤ (q.factorial / lam ^ q) * Real.exp (lam * (1 + t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlq]
    linarith
  calc (1 + t) ^ q * Real.exp (-(lam * t))
      ≤ (q.factorial / lam ^ q) * Real.exp (lam * (1 + t)) * Real.exp (-(lam * t)) := by
        gcongr
    _ = (q.factorial / lam ^ q) * Real.exp lam := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFDerivAt_iter_tsum {f : ι → E → ℝ} {r : ℝ} {n : ℕ}
    (hf : ∀ i, ∀ b ∈ Metric.ball (0 : E) r, ContDiffAt ℝ n (f i) b) {v : ℕ → ι → ℝ}
    {k : ℕ} (hk : k < n) (hv : Summable (v (k + 1))) (hv0 : Summable (v k))
    (hb : ∀ i, ∀ b ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ (k + 1) (f i) b‖ ≤ v (k + 1) i)
    (hb0 : ∀ i, ∀ b ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ k (f i) b‖ ≤ v k i)
    (hr : 0 < r) {x : E} (hx : x ∈ Metric.ball (0 : E) r) :
    HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ k (f i) y)
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (f i)) x) x := by
  refine hasFDerivAt_tsum_of_isPreconnected (u := v (k + 1)) hv Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun i y hy => ?_) (fun i y hy => ?_) (Metric.mem_ball_self hr)
    (Summable.of_norm_bounded hv0 fun i => hb0 i 0 (Metric.mem_ball_self hr)) hx
  · have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k (f i)) y :=
      (hf i y hy).iteratedFDeriv_right (m := 1) (i := k) (by exact_mod_cast (by omega : 1 + k ≤ n))
    exact (h1.differentiableAt one_ne_zero).hasFDerivAt
  · rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hb i y hy

theorem iteratedFDeriv_tsum_ball {f : ι → E → ℝ} {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hf : ∀ i, ∀ b ∈ Metric.ball (0 : E) r, ContDiffAt ℝ n (f i) b) {v : ℕ → ι → ℝ}
    (hv : ∀ k ≤ n, Summable (v k))
    (hb : ∀ k ≤ n, ∀ i, ∀ b ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ k (f i) b‖ ≤ v k i) :
    (∀ k ≤ n, ∀ b ∈ Metric.ball (0 : E) r,
      iteratedFDeriv ℝ k (fun x => ∑' i, f i x) b = ∑' i, iteratedFDeriv ℝ k (f i) b) ∧
    ContDiffAt ℝ n (fun x => ∑' i, f i x) 0 := by
  have key : ∀ k ≤ n, ∀ b ∈ Metric.ball (0 : E) r,
      iteratedFDeriv ℝ k (fun x => ∑' i, f i x) b = ∑' i, iteratedFDeriv ℝ k (f i) b := by
    intro k
    induction k with
    | zero =>
      intro _ b _
      simp_rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro hk b hb'
      have hkn : k < n := hk
      have hev : (iteratedFDeriv ℝ k (fun x => ∑' i, f i x)) =ᶠ[nhds b]
          fun y => ∑' i, iteratedFDeriv ℝ k (f i) y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hb'] with y hy using ih hkn.le y hy
      have h1 := hasFDerivAt_iter_tsum hf hkn (hv _ hk) (hv k hkn.le) (hb _ hk) (hb k hkn.le) hr hb'
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, h1.fderiv]
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E)
        ℝ).symm.toContinuousLinearEquiv.map_tsum
  refine ⟨key, ?_⟩
  have hopen := Metric.isOpen_ball (x := (0 : E)) (ε := r)
  have hcd : ContDiffOn ℝ (n : ℕ∞) (fun x => ∑' i, f i x) (Metric.ball (0 : E) r) := by
    refine contDiffOn_of_continuousOn_differentiableOn (fun m hm => ?_) (fun m hm => ?_)
    · have hm' : m ≤ n := by exact_mod_cast hm
      refine ContinuousOn.congr (continuousOn_tsum (f := fun i b => iteratedFDeriv ℝ m (f i) b) (u := v m) (fun i => ?_) (hv m hm') ?_) ?_
      · intro b hb'
        exact ((hf i b hb').continuousAt_iteratedFDeriv (by exact_mod_cast hm')).continuousWithinAt
      · exact fun i b hb' => hb m hm' i b hb'
      · intro b hb'
        show iteratedFDerivWithin ℝ m _ _ b = _
        rw [iteratedFDerivWithin_of_isOpen m hopen hb']
        exact key m hm' b hb'
    · have hm' : m < n := by exact_mod_cast hm
      intro b hb'
      have h1 := hasFDerivAt_iter_tsum hf hm' (hv _ hm') (hv m hm'.le) (hb _ hm') (hb m hm'.le) hr hb'
      refine h1.differentiableAt.differentiableWithinAt.congr (fun y hy => ?_) ?_
      · rw [iteratedFDerivWithin_of_isOpen m hopen hy]; exact key m hm'.le y hy
      · rw [iteratedFDerivWithin_of_isOpen m hopen hb']; exact key m hm'.le b hb'
  exact (hcd.contDiffAt (hopen.mem_nhds (Metric.mem_ball_self hr))).of_le (by exact_mod_cast le_rfl)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal
open YMFlow

theorem coe_nnnorm_real' {N l : ℕ} (G : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    ENNReal.ofReal ‖G‖ = (‖G‖₊ : ENNReal) := by
  exact ENNReal.ofReal_coe_nnreal (p := ‖G‖₊)

/-- The sum of a product over `Fin l → β` is the product of the sums. -/
theorem tsum_pi_prod {β : Type} : ∀ (l : ℕ) (a : Fin l → β → ℝ≥0∞),
    ∑' fs : Fin l → β, ∏ s, a s (fs s) = ∏ s, ∑' f, a s f
  | 0, a => by simp
  | l + 1, a => by
    have h := (Fin.consEquiv fun _ : Fin (l + 1) => β).tsum_eq
      (fun fs : Fin (l + 1) → β => ∏ s, a s (fs s))
    rw [← h, ENNReal.tsum_prod']
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, tsum_pi_prod l (fun s => a s.succ)]
    rw [ENNReal.tsum_mul_right]

/-- `|x|` is the supremum of the coordinate moduli. -/
theorem natAbs_le_pdist_Scaling (x : Pt ℤ) (i : Dir) : (x i).natAbs ≤ pdist x 0 := by
  unfold pdist
  have := Finset.le_sup (f := fun i => CoordAbs.cabs (x i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
  simpa [CoordAbs.cabs] using this

/-- The sum of the coordinate moduli is at most `4 |x|`. -/
theorem sum_natAbs_le_Scaling (x : Pt ℤ) : ∑ i, ((x i).natAbs : ℝ) ≤ 4 * (pdist x 0 : ℝ) := by
  calc ∑ i, ((x i).natAbs : ℝ) ≤ ∑ _i : Dir, (pdist x 0 : ℝ) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast YMFlow.Lib.Series.natAbs_le_pdist_Scaling x i
    _ = 4 * (pdist x 0 : ℝ) := by simp

theorem tsum_int_exp_ne_top {κ : ℝ} (hκ : 0 < κ) :
    ∑' z : ℤ, ENNReal.ofReal (Real.exp (-(κ * (z.natAbs : ℝ)))) ≠ ⊤ := by
  have hg : Summable fun n : ℕ => Real.exp (-κ) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by simpa using hκ)
  have hs : Summable fun z : ℤ => Real.exp (-(κ * (z.natAbs : ℝ))) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hg.congr fun n => ?_
      simp only [Int.natAbs_natCast, ← Real.exp_nat_mul]
      congr 1; ring
    · refine hg.congr fun n => ?_
      simp only [Int.natAbs_neg, Int.natAbs_natCast, ← Real.exp_nat_mul]
      congr 1; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs]
  exact ENNReal.ofReal_ne_top

theorem tsum_pt_exp_ne_top {κ : ℝ} (hκ : 0 < κ) :
    ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))) ≠ ⊤ := by
  have h1 : ∀ x : Pt ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))) ≤
      ∏ i, ENNReal.ofReal (Real.exp (-((κ / 4) * (((x i).natAbs : ℕ) : ℝ)))) := by
    intro x
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := YMFlow.Lib.Series.sum_natAbs_le_Scaling x
    have e : ∑ i : Dir, -((κ / 4) * (((x i).natAbs : ℕ) : ℝ)) =
        -((κ / 4) * ∑ i, (((x i).natAbs : ℕ) : ℝ)) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [e]
    nlinarith
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  have := tsum_pi_prod (β := ℤ) 4 (fun _ z => ENNReal.ofReal (Real.exp (-((κ / 4) * ((z.natAbs : ℕ) : ℝ)))))
  refine ne_of_eq_of_ne this ?_
  exact (ENNReal.prod_ne_top fun _ _ => tsum_int_exp_ne_top (by positivity))

/-- A sum over the links of a function of the base point: four directions. -/
theorem tsum_link_eq (g : Pt ℤ → ℝ≥0∞) : ∑' f : Link ℤ, g f.1 = 4 * ∑' x, g x := by
  rw [ENNReal.tsum_prod' (f := fun f : Link ℤ => g f.1)]
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [nsmul_eq_mul]; norm_num

theorem tsum_link_exp_ne_top {κ : ℝ} (hκ : 0 < κ) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist f.1 0 : ℝ)))) ≠ ⊤ := by
  rw [tsum_link_eq (fun x => ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))))]
  exact ENNReal.mul_ne_top (by norm_num) (tsum_pt_exp_ne_top hκ)

theorem tsum_tuple_exp_ne_top {l : ℕ} (hl : 0 < l) {a : ℝ} (ha : 0 < a) :
    ∑' fs : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (-(a * (tupleRadius fs : ℝ)))) ≠ ⊤ := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : ∀ fs : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (-(a * (tupleRadius fs : ℝ)))) ≤
      ∏ s, ENNReal.ofReal (Real.exp (-((a / l) * (pdist (fs s).1 0 : ℝ)))) := by
    intro fs
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : ∀ s, (pdist (fs s).1 0 : ℝ) ≤ (tupleRadius fs : ℝ) := fun s => by
      exact_mod_cast Finset.le_sup (f := fun i => pdist (fs i).1 0) (Finset.mem_univ s)
    have h3 : ∑ s, (pdist (fs s).1 0 : ℝ) ≤ l * (tupleRadius fs : ℝ) := by
      calc ∑ s, (pdist (fs s).1 0 : ℝ) ≤ ∑ _s : Fin l, (tupleRadius fs : ℝ) :=
            Finset.sum_le_sum fun s _ => h2 s
        _ = l * (tupleRadius fs : ℝ) := by simp
    have e : ∑ s : Fin l, -((a / l) * (pdist (fs s).1 0 : ℝ)) =
        -((a / l) * ∑ s, (pdist (fs s).1 0 : ℝ)) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [e]
    have : (a / l) * ∑ s, (pdist (fs s).1 0 : ℝ) ≤ (a / l) * (l * (tupleRadius fs : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e2 : (a / l) * (l * (tupleRadius fs : ℝ)) = a * (tupleRadius fs : ℝ) := by
      field_simp
    linarith
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  have := tsum_pi_prod (β := Link ℤ) l
    (fun _ f => ENNReal.ofReal (Real.exp (-((a / l) * (pdist f.1 0 : ℝ)))))
  refine ne_of_eq_of_ne this ?_
  exact ENNReal.prod_ne_top fun _ _ => tsum_link_exp_ne_top (by positivity)

/-- `Σ_f e^{-κ|g - bf|}` is bounded uniformly in `g` (`f ↦ g - bf` is injective). -/
theorem tsum_coarse_le_Scaling {b : ℕ} (hb : 1 ≤ b) (κ : ℝ) (g : Pt ℤ) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist g (coarseZ b f.1) : ℝ)))) ≤
      4 * ∑' x : Pt ℤ, ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))) := by
  rw [tsum_link_eq (fun y => ENNReal.ofReal (Real.exp (-(κ * (pdist g (coarseZ b y) : ℝ)))))]
  refine mul_le_mul_right ?_ 4
  have hinj : Function.Injective fun y : Pt ℤ => g - coarseZ b y := by
    intro y y' h
    funext i
    have := congrFun h i
    simp only [coarseZ, Pi.sub_apply, sub_right_inj] at this
    have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    exact mul_left_cancel₀ hb' this
  have := ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun x : Pt ℤ => ENNReal.ofReal (Real.exp (-(κ * (pdist x 0 : ℝ)))))
  refine le_trans (le_of_eq ?_) this
  refine tsum_congr fun y => ?_
  simp [pdist, CoordAbs.cabs]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow

theorem summable_exp_int {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-(a * (n.natAbs : ℝ))) := by
  have hr : Summable fun n : ℕ => Real.exp (-(a * (n : ℝ))) := by
    have := (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.2 (by linarith))).congr (f := fun n : ℕ => Real.exp (-a) ^ n)
      (fun n => rfl)
    refine this.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩
  · simpa using hr
  · simpa using hr

theorem summable_exp_pi (n : ℕ) {g : ℤ → ℝ} (hg : Summable g) (hg0 : ∀ z, 0 ≤ g z) :
    Summable fun x : Fin n → ℤ => ∏ i, g (x i) := by
  induction n with
  | zero => simpa using (Summable.of_finite (f := fun _ : Fin 0 → ℤ => (1 : ℝ)))
  | succ n ih =>
    have h := Summable.mul_of_nonneg hg ih (fun z => hg0 z)
      (fun x => Finset.prod_nonneg fun i _ => hg0 _)
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).summable_iff] at *
    refine h.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_exp_pt {a : ℝ} (ha : 0 < a) :
    Summable fun x : Pt ℤ => Real.exp (-(a * (pdist x 0 : ℝ))) := by
  have h := summable_exp_pi 4 (summable_exp_int (a := a / 4) (by positivity))
    (fun z => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun x => (Real.exp_pos _).le) (fun x => ?_) h
  rw [← Real.exp_sum, Real.exp_le_exp]
  have hk : ∀ k, ((x k).natAbs : ℝ) ≤ (pdist x 0 : ℝ) := fun k => by
    exact_mod_cast (by simpa using YMFlow.Lib.LatticeSym.natAbs_le_pdist x 0 k)
  have hs : ∑ k : Dir, ((x k).natAbs : ℝ) ≤ 4 * (pdist x 0 : ℝ) := by
    calc ∑ k : Dir, ((x k).natAbs : ℝ) ≤ ∑ _k : Dir, (pdist x 0 : ℝ) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = 4 * (pdist x 0 : ℝ) := by simp
  have : ∑ k : Dir, -(a / 4 * ((x k).natAbs : ℝ)) = -(a / 4 * ∑ k : Dir, ((x k).natAbs : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [this]
  have h2 : a / 4 * ∑ k : Dir, ((x k).natAbs : ℝ) ≤ a / 4 * (4 * (pdist x 0 : ℝ)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  linarith

theorem summable_exp_link {a : ℝ} (ha : 0 < a) :
    Summable fun e : Link ℤ => Real.exp (-(a * (pdist e.1 0 : ℝ))) := by
  have h := Summable.mul_of_nonneg (summable_exp_pt ha) (Summable.of_finite (f := fun _ : Dir => (1 : ℝ)))
    (fun x => (Real.exp_pos _).le) (fun _ => zero_le_one)
  simpa using h

theorem pdist_eq_sub (x y : Pt ℤ) : pdist x y = pdist (y - x) 0 := by
  unfold pdist
  congr 1
  funext i
  simp only [CoordAbs.cabs, Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [← Int.natAbs_neg]
  congr 1
  ring

theorem pdist_add_left (a x y : Pt ℤ) : pdist (a + x) (a + y) = pdist x y := by
  rw [pdist_eq_sub, pdist_eq_sub x y]
  congr 1
  abel

theorem pdist_add_right (a x y : Pt ℤ) : pdist (x + a) (y + a) = pdist x y := by
  rw [add_comm x, add_comm y, pdist_add_left]

theorem pdist_neg (z : Pt ℤ) : pdist (-z) 0 = pdist z 0 := by
  unfold pdist
  congr 1
  funext i
  simp only [CoordAbs.cabs, Pi.neg_apply, Pi.zero_apply, sub_zero, Int.natAbs_neg]

theorem pdist_le_add (x y : Pt ℤ) : (pdist x 0 : ℝ) ≤ pdist y 0 + pdist x y := by
  have h := YMFlow.Lib.LatticeSym.pdist_triangle x y 0
  exact_mod_cast (by omega : pdist x 0 ≤ pdist y 0 + pdist x y)

theorem pdist_nonneg' (x y : Pt ℤ) : (0 : ℝ) ≤ pdist x y := Nat.cast_nonneg _

/-- The constant of `(1+x)^q e^{-cx} ≤ A e^{-cx/2}`. -/
def powA (q : ℕ) (c : ℝ) : ℝ := (q.factorial : ℝ) * (2 / c) ^ q * Real.exp (c / 2)

theorem powA_nonneg (q : ℕ) {c : ℝ} (hc : 0 < c) : 0 ≤ powA q c := by
  unfold powA; positivity

theorem pow_exp_le (q : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (1 + x) ^ q * Real.exp (-(c * x)) ≤ powA q c * Real.exp (-(c / 2 * x)) := by
  have h := Real.pow_div_factorial_le_exp (x := c / 2 * (1 + x)) (by positivity) q
  have hf : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  have h1 : (1 + x) ^ q = (c / 2 * (1 + x)) ^ q * (2 / c) ^ q := by
    rw [← mul_pow]; congr 1; field_simp
  have h2 : (c / 2 * (1 + x)) ^ q ≤ q.factorial * Real.exp (c / 2 * (1 + x)) := by
    rw [div_le_iff₀ hf] at h; linarith
  have h3 : Real.exp (c / 2 * (1 + x)) * Real.exp (-(c * x)) = Real.exp (c / 2) * Real.exp (-(c / 2 * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  unfold powA
  rw [h1]
  calc (c / 2 * (1 + x)) ^ q * (2 / c) ^ q * Real.exp (-(c * x))
      ≤ (q.factorial * Real.exp (c / 2 * (1 + x))) * (2 / c) ^ q * Real.exp (-(c * x)) := by
        gcongr
    _ = q.factorial * (2 / c) ^ q * (Real.exp (c / 2 * (1 + x)) * Real.exp (-(c * x))) := by ring
    _ = _ := by rw [h3]; ring

theorem summable_pow_exp {c : ℝ} (hc : 0 < c) (q : ℕ) :
    Summable fun z : Pt ℤ => (1 + (pdist z 0 : ℝ)) ^ q * Real.exp (-(c * pdist z 0)) := by
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => pow_exp_le q hc (pdist_nonneg' _ _))
    ((summable_exp_pt (a := c / 2) (by positivity)).mul_left _)

/-- `S q c = Σ_z (1+|z|)^q e^{-c|z|}`. -/
def sumS (q : ℕ) (c : ℝ) : ℝ := ∑' z : Pt ℤ, (1 + (pdist z 0 : ℝ)) ^ q * Real.exp (-(c * pdist z 0))

theorem sumS_nonneg (q : ℕ) (c : ℝ) : 0 ≤ sumS q c :=
  tsum_nonneg fun z => by positivity

theorem summable_row {c : ℝ} (hc : 0 < c) (q : ℕ) (y : Pt ℤ) :
    Summable fun u : Pt ℤ => (1 + (pdist y u : ℝ)) ^ q * Real.exp (-(c * pdist y u)) := by
  have h := (Equiv.subRight y).summable_iff.2 (summable_pow_exp hc q)
  refine h.congr fun u => ?_
  simp only [Function.comp, Equiv.subRight_apply]
  rw [pdist_eq_sub y u]

theorem tsum_row (q : ℕ) (c : ℝ) (y : Pt ℤ) :
    ∑' u : Pt ℤ, (1 + (pdist y u : ℝ)) ^ q * Real.exp (-(c * pdist y u)) = sumS q c := by
  unfold sumS
  symm
  rw [← (Equiv.subRight y).tsum_eq]
  congr 1
  funext u
  simp only [Equiv.subRight_apply]
  rw [pdist_eq_sub y u]

/-- The pointwise convolution bound. -/
theorem conv_le {c : ℝ} (hc : 0 < c) (y u y'' : Pt ℤ) :
    Real.exp (-(c * pdist y u)) * Real.exp (-(c * pdist u y'')) ≤
      Real.exp (-(c / 2 * pdist y y'')) * Real.exp (-(c / 2 * pdist y u)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h : (pdist y y'' : ℝ) ≤ pdist y u + pdist u y'' := by exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle y u y''
  have h0 : (0 : ℝ) ≤ pdist u y'' := pdist_nonneg' _ _
  nlinarith

theorem one_add_le_mul (y u : Pt ℤ) :
    1 + (pdist u 0 : ℝ) ≤ (1 + pdist y 0) * (1 + pdist y u) := by
  have h := pdist_le_add u y
  rw [YMFlow.Lib.LatticeSym.pdist_comm' u y] at h
  have h1 : (0 : ℝ) ≤ pdist y 0 := pdist_nonneg' _ _
  have h2 : (0 : ℝ) ≤ pdist y u := pdist_nonneg' _ _
  nlinarith

theorem one_add_le_mul' (y u : Pt ℤ) :
    1 + (pdist y 0 : ℝ) + pdist u 0 ≤ 2 * (1 + pdist y 0) * (1 + pdist y u) := by
  have h := one_add_le_mul y u
  have h1 : (0 : ℝ) ≤ pdist y 0 := pdist_nonneg' _ _
  have h2 : (0 : ℝ) ≤ pdist y u := pdist_nonneg' _ _
  nlinarith

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Filter Topology
variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

theorem iteratedFDeriv_tsum_local {f : α → E → F} {s : Set E} (hs : IsOpen s) (hs' : IsPreconnected s)
    {x0 : E} (hx0 : x0 ∈ s) {n : ℕ} (hf : ∀ a, ∀ x ∈ s, ContDiffAt ℝ n (f a) x)
    {u : ℕ → α → ℝ} (hu : ∀ m ≤ n, Summable (u m))
    (hb : ∀ m ≤ n, ∀ a, ∀ x ∈ s, ‖iteratedFDeriv ℝ m (f a) x‖ ≤ u m a) :
    ∀ m ≤ n, ∀ x ∈ s,
      iteratedFDeriv ℝ m (fun y => ∑' a, f a y) x = ∑' a, iteratedFDeriv ℝ m (f a) x := by
  intro m
  induction m with
  | zero =>
    intro _ x _
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
  | succ m IH =>
    intro hm x hx
    have hmn : m < n := hm
    have hev : iteratedFDeriv ℝ m (fun y => ∑' a, f a y) =ᶠ[𝓝 x]
        fun y => ∑' a, iteratedFDeriv ℝ m (f a) y := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact IH hmn.le y hy
    have hA : Summable fun a => iteratedFDeriv ℝ m (f a) x0 :=
      .of_norm_bounded (hu m hmn.le) fun a => hb m hmn.le a x0 hx0
    have hd : ∀ a y, y ∈ s → HasFDerivAt (iteratedFDeriv ℝ m (f a))
        (fderiv ℝ (iteratedFDeriv ℝ m (f a)) y) y := fun a y hy =>
      ((hf a y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast hmn)).hasFDerivAt
    have hd' : ∀ a y, y ∈ s → ‖fderiv ℝ (iteratedFDeriv ℝ m (f a)) y‖ ≤ u (m + 1) a := by
      intro a y hy
      rw [norm_fderiv_iteratedFDeriv]
      exact hb (m + 1) hm a y hy
    have hT := hasFDerivAt_tsum_of_isPreconnected (hu (m + 1) hm) hs hs' hd hd' hx0 hA hx
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, hT.fderiv]
    calc _ = ∑' a, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm
          (fderiv ℝ (iteratedFDeriv ℝ m (f a)) x) :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E)
            F).symm.toContinuousLinearEquiv.map_tsum
      _ = _ := by
          refine tsum_congr fun a => ?_
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]

theorem contDiffOn_tsum_local {f : α → E → F} {s : Set E} (hs : IsOpen s) (hs' : IsPreconnected s)
    {x0 : E} (hx0 : x0 ∈ s) {n : ℕ} (hf : ∀ a, ∀ x ∈ s, ContDiffAt ℝ n (f a) x)
    {u : ℕ → α → ℝ} (hu : ∀ m ≤ n, Summable (u m))
    (hb : ∀ m ≤ n, ∀ a, ∀ x ∈ s, ‖iteratedFDeriv ℝ m (f a) x‖ ≤ u m a) :
    ContDiffOn ℝ n (fun y => ∑' a, f a y) s := by
  have hT := iteratedFDeriv_tsum_local hs hs' hx0 hf hu hb
  have h : ContDiffOn ℝ ((n : ℕ∞) : WithTop ℕ∞) (fun y => ∑' a, f a y) s := by
    refine contDiffOn_of_continuousOn_differentiableOn (fun m hm => ?_) (fun m hm => ?_)
    · have hm' : m ≤ n := by exact_mod_cast hm
      refine (continuousOn_tsum (u := u m) (fun a => ?_) (hu m hm') (fun a x hx => hb m hm' a x hx)).congr
        fun x hx => ?_
      · exact fun x hx => ((hf a x hx).continuousAt_iteratedFDeriv
          (by exact_mod_cast hm')).continuousWithinAt
      · rw [iteratedFDerivWithin_of_isOpen m hs hx]
        exact hT m hm' x hx
    · have hm' : m < n := by exact_mod_cast hm
      intro x hx
      have hev : (fun y => iteratedFDerivWithin ℝ m (fun y => ∑' a, f a y) s y) =ᶠ[𝓝 x]
          fun y => ∑' a, iteratedFDeriv ℝ m (f a) y := by
        filter_upwards [hs.mem_nhds hx] with y hy
        rw [iteratedFDerivWithin_of_isOpen m hs hy]
        exact hT m hm'.le y hy
      have hA : Summable fun a => iteratedFDeriv ℝ m (f a) x0 :=
        .of_norm_bounded (hu m hm'.le) fun a => hb m hm'.le a x0 hx0
      have hd : ∀ a y, y ∈ s → HasFDerivAt (iteratedFDeriv ℝ m (f a))
          (fderiv ℝ (iteratedFDeriv ℝ m (f a)) y) y := fun a y hy =>
        ((hf a y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast hm')).hasFDerivAt
      have hd' : ∀ a y, y ∈ s → ‖fderiv ℝ (iteratedFDeriv ℝ m (f a)) y‖ ≤ u (m + 1) a := by
        intro a y hy
        rw [norm_fderiv_iteratedFDeriv]
        exact hb (m + 1) hm' a y hy
      have hD := hasFDerivAt_tsum_of_isPreconnected (hu (m + 1) hm') hs hs' hd hd' hx0 hA hx
      exact (hD.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  exact h

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset PowerSeries

/-- The sum over the compositions `j_1 + ⋯ + j_v = j` with `j_i ≥ 1` (as `sumCompositions`, any values). -/
def sumCompR {M : Type*} [AddCommMonoid M] (v j : ℕ) (g : (Fin v → ℕ) → M) : M :=
  ∑ js : Fin v → Fin (j + 1), if (∀ i, 1 ≤ (js i : ℕ)) ∧ ∑ i, (js i : ℕ) = j then g fun i => (js i : ℕ) else 0

theorem sumCompR_eq_piFinset {M : Type*} [AddCommMonoid M] (v j : ℕ) (g : (Fin v → ℕ) → M) :
    sumCompR v j g = ∑ js ∈ Fintype.piFinset (fun _ : Fin v => Icc 1 j), if ∑ i, js i = j then g js else 0 := by
  unfold sumCompR
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun js : Fin v → Fin (j + 1) => ∀ i, 1 ≤ (js i : ℕ))]
  rw [Finset.sum_eq_zero (s := univ.filter fun js : Fin v → Fin (j + 1) => ¬ ∀ i, 1 ≤ (js i : ℕ))
    fun js h => by rw [if_neg fun h' => (mem_filter.1 h).2 h'.1], add_zero]
  refine Finset.sum_bij' (fun js _ i => (js i : ℕ))
    (fun js h i => ⟨js i, Nat.lt_succ_of_le (mem_Icc.1 (Fintype.mem_piFinset.1 h i)).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro js h
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_Icc.2 ⟨(mem_filter.1 h).2 i, Nat.lt_succ_iff.1 (js i).2⟩
  · intro js h
    exact mem_filter.2 ⟨mem_univ _, fun i => (mem_Icc.1 (Fintype.mem_piFinset.1 h i)).1⟩
  · intro js _; rfl
  · intro js _; rfl
  · intro js h
    rw [if_congr (and_iff_right ((mem_filter.1 h).2)) rfl rfl]

theorem coeff_pow_eq {S : Type*} [CommRing S] (f : PowerSeries S) (hf : constantCoeff f = 0) (v j : ℕ) :
    coeff j (f ^ v) = sumCompR v j fun js => ∏ i, coeff (js i) f := by
  set g : PowerSeries S := ∑ m ∈ Icc 1 j, C (coeff m f) * X ^ m with hg
  have hfg : coeff j (f ^ v) = coeff j (g ^ v) := by
    have hd : X ^ (j + 1) ∣ f - g := X_pow_dvd_iff.2 fun m hm => by
      rw [map_sub, hg, map_sum]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · exact sub_self _
      · obtain rfl : m = 0 := by simp only [mem_Icc] at h; omega
        rw [coeff_zero_eq_constantCoeff_apply, hf, sub_zero]
    have h := X_pow_dvd_iff.1 (hd.trans (sub_dvd_pow_sub_pow f g v)) j (by omega)
    rwa [map_sub, sub_eq_zero] at h
  rw [hfg, hg, ← Fin.prod_const, Finset.prod_univ_sum, map_sum, sumCompR_eq_piFinset]
  refine Finset.sum_congr rfl fun js _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem map_sumCompR {M M' F : Type*} [AddCommMonoid M] [AddCommMonoid M'] [FunLike F M M']
    [AddMonoidHomClass F M M'] (f : F) (v j : ℕ)
    (g : (Fin v → ℕ) → M) : f (sumCompR v j g) = sumCompR v j fun js => f (g js) := by
  unfold sumCompR
  rw [map_sum]
  refine Finset.sum_congr rfl fun js _ => ?_
  split_ifs
  · rfl
  · exact map_zero f

theorem sumCompR_congr {M : Type*} [AddCommMonoid M] {v j : ℕ} {g g' : (Fin v → ℕ) → M}
    (h : ∀ js : Fin v → ℕ, (∀ i, 1 ≤ js i) → (∀ i, js i ≤ j) → g js = g' js) :
    sumCompR v j g = sumCompR v j g' := by
  unfold sumCompR
  refine Finset.sum_congr rfl fun js _ => ?_
  split_ifs with hc
  · exact h _ hc.1 fun i => Nat.lt_succ_iff.1 (js i).2
  · rfl

theorem sumCompR_eq_zero {M : Type*} [AddCommMonoid M] {v j : ℕ} (h : j < v) (g : (Fin v → ℕ) → M) :
    sumCompR v j g = 0 := by
  unfold sumCompR
  refine Finset.sum_eq_zero fun js _ => if_neg fun hc => ?_
  have : ∑ _i : Fin v, 1 ≤ ∑ i, (js i : ℕ) := Finset.sum_le_sum fun i _ => hc.1 i
  simp at this
  omega

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset
variable {S : Type*} [CommRing S] [Algebra ℝ S]

/-- The coefficientwise map of a derivation, on power series. -/
def liftSf (D : Derivation ℝ S S) (f : PowerSeries S) : PowerSeries S :=
  PowerSeries.mk fun n => D (PowerSeries.coeff n f)

theorem coeff_liftSf (D : Derivation ℝ S S) (f : PowerSeries S) (n : ℕ) :
    PowerSeries.coeff n (liftSf D f) = D (PowerSeries.coeff n f) := by
  simp [liftSf]

/-- The coefficientwise derivation on power series. -/
def liftS (D : Derivation ℝ S S) : Derivation ℝ (PowerSeries S) (PowerSeries S) :=
  Derivation.mk'
    { toFun := liftSf D
      map_add' := fun f g => by ext n; simp [coeff_liftSf]
      map_smul' := fun c f => by
        ext n
        simp only [coeff_liftSf, RingHom.id_apply]
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, D.map_smul, coeff_liftSf] }
    fun f g => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_liftSf, smul_eq_mul, map_add, PowerSeries.coeff_mul,
        map_sum, Derivation.leibniz, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun p _ => by simp only [Prod.fst_swap, Prod.snd_swap]

theorem coeff_liftS (D : Derivation ℝ S S) (f : PowerSeries S) (n : ℕ) :
    PowerSeries.coeff n (liftS D f) = D (PowerSeries.coeff n f) := coeff_liftSf D f n

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset
open scoped Nat

/-- The fibre sizes of `f : α → Fin r`. -/
def fib {α : Type} [Fintype α] {r : ℕ} (f : α → Fin r) : Fin r → ℕ :=
  fun i => #(univ.filter fun a => f a = i)

/-- The right side of the exponential formula, with the parts bounded by `B`. -/
def expRHS (r B v : ℕ) (G : (Fin r → ℕ) → ℝ) : ℝ :=
  ∑ n : Fin r → Fin (B + 1),
    if ∑ i, (n i : ℕ) = v then G (fun i => n i) / ∏ i, ((n i : ℕ)! : ℝ) else 0

theorem expRHS_zero (B v : ℕ) (G : (Fin 0 → ℕ) → ℝ) :
    expRHS 0 B v G = if v = 0 then G (fun i => i.elim0) else 0 := by
  unfold expRHS
  rw [Fintype.sum_unique]
  simp only [univ_eq_empty, sum_empty, prod_empty, div_one]
  by_cases hv : v = 0
  · subst hv; simp only [if_true]; congr 1; funext i; exact i.elim0
  · rw [if_neg (Ne.symm hv), if_neg hv]

/-- Two ways of cutting a sum over `t`. -/
theorem sum_fin_ite_eq (B v : ℕ) (h : ℕ → ℝ) :
    ∑ t : Fin (B + 1), (if (t : ℕ) ≤ v then h t else 0) =
      ∑ t ∈ range (v + 1), (if t ≤ B then h t else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t ≤ v then h t else 0), ← sum_filter, ← sum_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_range]
  omega

end YMFlow.Lib.Series
