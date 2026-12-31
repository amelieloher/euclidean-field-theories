module

public import YMFlow.M2.Proofs.Contraction.Line
public import YMFlow.M1.Defs.Nodes
import YMFlow.Lib.Taylor.Taylor16
import YMFlow.Lib.Taylor.Taylor19

/-!
# t.contraction: the symmetries of the first and second derivatives (10:372-373)

`𝓡` is invariant under the symmetries of `ℤ⁴` and under constant gauge transformations in the sense of
the differences of the formal sum at fields which differ at finitely many links. Two derivatives of this
identity give the invariance of the second derivative. The derivatives are taken through the bound
`|Σ_t (D^j𝔯_t(Q+τV) − D^j𝔯_t(Q)) − τ D^{j+1}𝓡(Q)[V]| ≤ Kτ²` (`quad`), which follows from the line formula.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ} (R : WeaklyLocal N β)

/-- A field concentrated on one link. -/
theorem atLink_off (f : Link ℤ) (X : Lie N) : ∀ g ∉ ({f} : Finset (Link ℤ)), atLink f X g = 0 :=
  fun g hg => by
    have : g ≠ f := fun h => hg (by simp [h])
    simp [atLink, this]

theorem smul_atLink (τ : ℝ) (f : Link ℤ) (X : Lie N) : τ • atLink f X = atLink f (τ • X) := by
  unfold atLink; rw [Pi.single_smul]

section

variable {c C : ℝ} (hdec : HasDecayOf R.a β c C)

include hdec

theorem norm_deriv_le {j' : ℕ} (hj : j' < 3) (A : Field ℤ (Lie N)) (es : Fin (j' + 1) → Link ℤ)
    (Xs : Fin (j' + 1) → Lie N) :
    ‖R.deriv A es Xs‖ ≤ ((∏ i, ‖Xs i‖ₑ) * ENNReal.ofReal (C * β ^ C)).toReal := by
  rw [← toReal_enorm]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lib.Taylor.prod_enorm_ne_top Xs) ENNReal.ofReal_ne_top) ?_
  exact (enorm_tsum_le_tsum_enorm).trans (Lib.Taylor.tsum_enorm_dirDeriv_le R hdec hj A es Xs)

theorem deriv_cons_smul {j' : ℕ} (hj : j' < 3) (A : Field ℤ (Lie N)) (es : Fin (j' + 1) → Link ℤ)
    (r : ℝ) (Y : Lie N) (Xs : Fin j' → Lie N) :
    R.deriv A es (Fin.cons (r • Y) Xs : Fin (j' + 1) → Lie N) =
      r * R.deriv A es (Fin.cons Y Xs : Fin (j' + 1) → Lie N) := by
  have h := (derivML R hdec hj A es).map_update_smul (Fin.cons 0 Xs : Fin (j' + 1) → Lie N) 0 r Y
  rw [Fin.update_cons_zero, Fin.update_cons_zero] at h
  exact h

/-- The derivatives of order one and two are Lipschitz along a link. -/
theorem lip {l' : ℕ} (hl : l' + 1 < 3) (Q : Field ℤ (Lie N)) (f : Link ℤ) (X : Lie N)
    (es : Fin (l' + 1) → Link ℤ) (Xs : Fin (l' + 1) → Lie N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, |R.deriv (Q + τ • atLink f X) es Xs - R.deriv Q es Xs| ≤ K * |τ| := by
  set K := ((∏ i, ‖(Fin.cons X Xs : Fin (l' + 2) → Lie N) i‖ₑ) * ENNReal.ofReal (C * β ^ C)).toReal
  have hK : ∀ A, ‖R.deriv A (Fin.cons f es : Fin (l' + 2) → Link ℤ)
      (Fin.cons X Xs : Fin (l' + 2) → Lie N)‖ ≤ K := fun A => norm_deriv_le R hdec (by omega) _ _ _
  clear_value K
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun τ => ?_⟩
  rw [smul_atLink, deriv_line R hdec hl Q (atLink_off f (τ • X)) es Xs, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * |τ|) fun s _ => ?_).trans_eq
    (by simp)
  rw [Finset.sum_singleton]
  have : atLink f (τ • X) f = τ • X := by simp [atLink]
  rw [this, deriv_cons_smul R hdec (by omega), norm_mul, mul_comm, Real.norm_eq_abs τ]
  exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)

/-- **The second order bound.** -/
theorem quad {j : ℕ} (hj : j + 1 < 3) (Q : Field ℤ (Lie N)) (f : Link ℤ) (X : Lie N)
    (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    ∃ K : ℝ, ∀ τ : ℝ, |τ| ≤ 1 →
      |(∑' t, (dirDeriv (R.term t) (Q + τ • atLink f X) es Xs - dirDeriv (R.term t) Q es Xs)) -
        τ * R.deriv Q (Fin.cons f es : Fin (j + 1) → Link ℤ) (Fin.cons X Xs : Fin (j + 1) → Lie N)| ≤
        K * τ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := lip R hdec hj Q f X (Fin.cons f es : Fin (j + 1) → Link ℤ)
    (Fin.cons X Xs : Fin (j + 1) → Lie N)
  refine ⟨K, fun τ _ => ?_⟩
  set d := R.deriv Q (Fin.cons f es : Fin (j + 1) → Link ℤ) (Fin.cons X Xs : Fin (j + 1) → Lie N)
  set φ : ℝ → ℝ := fun s => R.deriv (Q + s • atLink f X) (Fin.cons f es : Fin (j + 1) → Link ℤ)
    (Fin.cons X Xs : Fin (j + 1) → Lie N)
  have hline := (line R hdec (by omega) Q (atLink_off f (τ • X)) es Xs).1
  have hint : ∀ s : ℝ, (∑ g ∈ ({f} : Finset (Link ℤ)), R.deriv (Q + s • atLink f (τ • X))
      (Fin.cons g es : Fin (j + 1) → Link ℤ) (Fin.cons (atLink f (τ • X) g) Xs : Fin (j + 1) → Lie N)) =
      τ * φ (s * τ) := fun s => by
    rw [Finset.sum_singleton]
    have : atLink f (τ • X) f = τ • X := by simp [atLink]
    rw [this, deriv_cons_smul R hdec (by omega), ← smul_atLink, smul_smul]
  rw [smul_atLink, hline]
  simp_rw [hint]
  have hcont : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun s0 => ?_
    obtain ⟨K1, _, h1⟩ := lip R hdec hj (Q + s0 • atLink f X) f X (Fin.cons f es : Fin (j + 1) → Link ℤ)
      (Fin.cons X Xs : Fin (j + 1) → Lie N)
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    have hb : ∀ s, dist (φ s) (φ s0) ≤ K1 * |s - s0| := fun s => by
      have := h1 (s - s0)
      rw [add_assoc, ← add_smul, add_sub_cancel] at this
      rwa [Real.dist_eq]
    have hc : Filter.Tendsto (fun s : ℝ => K1 * |s - s0|) (nhds s0) (nhds 0) := by
      have : Continuous fun s : ℝ => K1 * |s - s0| := by fun_prop
      simpa using this.tendsto s0
    exact (hc.eventually_lt_const hε).mono fun s hs => (hb s).trans_lt hs
  have hI : IntervalIntegrable (fun s : ℝ => τ * φ (s * τ)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => τ * φ (s * τ)).intervalIntegrable _ _
  have hd : τ * d = ∫ _ in (0 : ℝ)..1, τ * d := by simp
  rw [hd, ← intervalIntegral.integral_sub hI (by simp), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * τ ^ 2) fun s hs => ?_).trans_eq
    (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hs
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs τ]
  have h1 := hK (s * τ)
  rw [abs_mul, abs_of_pos hs.1] at h1
  have h2 : K * (s * |τ|) ≤ K * |τ| :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hs.2) hK0
  calc |τ| * |φ (s * τ) - d| ≤ |τ| * (K * |τ|) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    _ = _ := by ring

end

theorem eq_of_quad {h : ℝ → ℝ} {d1 d2 K1 K2 : ℝ} (h1 : ∀ τ : ℝ, |τ| ≤ 1 → |h τ - τ * d1| ≤ K1 * τ ^ 2)
    (h2 : ∀ τ : ℝ, |τ| ≤ 1 → |h τ - τ * d2| ≤ K2 * τ ^ 2) : d1 = d2 := by
  by_contra hne
  have hpos : 0 < |d1 - d2| := abs_pos.2 (sub_ne_zero.2 hne)
  set K := |K1| + |K2| + 1
  have hK : 0 < K := by positivity
  set τ := min 1 (|d1 - d2| / (2 * K))
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : |τ| ≤ 1 := by rw [abs_of_pos hτ]; exact min_le_left _ _
  have h3 : τ * |d1 - d2| ≤ K * τ ^ 2 := by
    have e : τ * (d1 - d2) = (h τ - τ * d2) - (h τ - τ * d1) := by ring
    calc τ * |d1 - d2| = |τ * (d1 - d2)| := by rw [abs_mul, abs_of_pos hτ]
      _ ≤ |h τ - τ * d2| + |h τ - τ * d1| := by rw [e]; exact abs_sub _ _
      _ ≤ K2 * τ ^ 2 + K1 * τ ^ 2 := add_le_add (h2 τ hτ1) (h1 τ hτ1)
      _ = (K1 + K2) * τ ^ 2 := by ring
      _ ≤ K * τ ^ 2 := mul_le_mul_of_nonneg_right
          (by linarith [le_abs_self K1, le_abs_self K2]) (sq_nonneg _)
  have h4 : |d1 - d2| ≤ K * τ := by
    have : τ * |d1 - d2| ≤ τ * (K * τ) := by linarith [h3, (by ring : K * τ ^ 2 = τ * (K * τ))]
    exact le_of_mul_le_mul_left this hτ
  have h5 : K * τ ≤ |d1 - d2| / 2 := by
    calc K * τ ≤ K * (|d1 - d2| / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = _ := by field_simp
  linarith

/-! ## Invariance under a linear map of the fields -/

/-- The differences of the formal sum are invariant under `Φ`. -/
@[expose] def DiffInv (Φ : Field ℤ (Lie N) →ₗ[ℝ] Field ℤ (Lie N)) : Prop :=
  ∀ (Q A : Field ℤ (Lie N)) (S : Finset (Link ℤ)), (∀ g ∉ S, A g = 0) →
    ∑' t, (R.term t (Φ (Q + A)) - R.term t (Φ Q)) = ∑' t, (R.term t (Q + A) - R.term t Q)

section Phi

variable {c C : ℝ} (hdec : HasDecayOf R.a β c C) {Φ : Field ℤ (Lie N) →ₗ[ℝ] Field ℤ (Lie N)}
  (hΦ : DiffInv R Φ)

include hdec hΦ

theorem deriv1_inv (Q : Field ℤ (Lie N)) {f g : Link ℤ} {X X' : Lie N}
    (h : Φ (atLink f X) = atLink g X') : R.deriv (Φ Q) ![g] ![X'] = R.deriv Q ![f] ![X] := by
  obtain ⟨K1, h1⟩ := quad R hdec (by norm_num : 0 + 1 < 3) (Φ Q) g X' Fin.elim0 Fin.elim0
  obtain ⟨K2, h2⟩ := quad R hdec (by norm_num : 0 + 1 < 3) Q f X Fin.elim0 Fin.elim0
  have e : ∀ τ : ℝ, ∑' t, (dirDeriv (R.term t) (Φ Q + τ • atLink g X') Fin.elim0 Fin.elim0 -
      dirDeriv (R.term t) (Φ Q) Fin.elim0 Fin.elim0) = ∑' t, (dirDeriv (R.term t) (Q + τ • atLink f X)
      Fin.elim0 Fin.elim0 - dirDeriv (R.term t) Q Fin.elim0 Fin.elim0) := fun τ => by
    simp_rw [Lib.Taylor.dirDeriv_zero']
    rw [← h, ← map_smul, ← map_add]
    refine hΦ Q (τ • atLink f X) {f} fun g hg => ?_
    rw [Pi.smul_apply, atLink_off f X g hg, smul_zero]
  simp_rw [e] at h1
  have := eq_of_quad h1 h2
  convert this using 2 <;> (funext i; fin_cases i; rfl)

theorem deriv2_inv (Q : Field ℤ (Lie N)) {f g f' g' : Link ℤ} {X X' Y Y' : Lie N}
    (h : Φ (atLink f X) = atLink g X') (h' : Φ (atLink f' Y) = atLink g' Y') :
    R.deriv (Φ Q) ![g, g'] ![X', Y'] = R.deriv Q ![f, f'] ![X, Y] := by
  obtain ⟨K1, h1⟩ := quad R hdec (by norm_num : 1 + 1 < 3) (Φ Q) g X' ![g'] ![Y']
  obtain ⟨K2, h2⟩ := quad R hdec (by norm_num : 1 + 1 < 3) Q f X ![f'] ![Y]
  have hs : ∀ (A B : Field ℤ (Lie N)) (e : Link ℤ) (Z : Lie N),
      ∑' t, (dirDeriv (R.term t) A ![e] ![Z] - dirDeriv (R.term t) B ![e] ![Z]) =
        R.deriv A ![e] ![Z] - R.deriv B ![e] ![Z] := fun A B e Z =>
    (summable_deriv R hdec (by norm_num) A ![e] ![Z]).tsum_sub (summable_deriv R hdec (by norm_num) B ![e] ![Z])
  simp_rw [hs] at h1 h2
  have e : ∀ τ : ℝ, R.deriv (Φ Q + τ • atLink g X') ![g'] ![Y'] = R.deriv (Q + τ • atLink f X) ![f'] ![Y] :=
    fun τ => by
      rw [← h, ← map_smul, ← map_add]
      exact deriv1_inv R hdec hΦ _ h'
  simp_rw [e, deriv1_inv R hdec hΦ Q h'] at h1
  exact eq_of_quad h1 h2

end Phi

end YMFlow.M2.Proofs.Contraction
