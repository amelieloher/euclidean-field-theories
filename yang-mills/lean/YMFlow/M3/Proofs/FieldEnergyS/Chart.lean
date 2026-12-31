module

public import YMFlow.M3.Proofs.FieldEnergyS.Near
public import YMFlow.M3.Proofs.FieldEnergyS.Ins
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Series.Series02

/-!
# l.fieldenergy, stage A2: the charts of the kernels of a gauge condition

At every field `U` with small plaquettes, the derivatives at `A = 0` of the charts `A ↦ 𝔨_{exp(A)U}`,
`A ↦ (𝔨𝒟(0))⁻¹_{exp(A)U}` on the bounded fields are, by `IsGaugeCondOn`, the sums over the links of the coordinate
derivatives, which decay exponentially in the diameter of all labels. Summed over the links, the operator norm of the
derivative of order `l` is at most `dim^l |C_l| S_l e^{-c' d}`, `c' = c/(l+1)`, `d` the distance of the two labels,
`S_l` a lattice sum which depends on `c'` and `l` only.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-- The lattice sum `S_l(c) = Σ_{e_1, …, e_l} Π_r e^{-c|e_r|}`. -/
def latS (c : ℝ) (l : ℕ) : ℝ := ∑' es : Fin l → Link ℤ, ∏ r, YMFlow.Lib.Critical.wl c (es r)

theorem latS_nonneg (c : ℝ) (l : ℕ) : 0 ≤ latS c l :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

/-- The translate of a link by `-a`. -/
def lshift (a : Pt ℤ) : Link ℤ ≃ Link ℤ := Equiv.prodCongr (Equiv.subRight a) (Equiv.refl Dir)

/-- The tuples summed with the weights centred at `a`. -/
theorem summable_tuple_at {c : ℝ} (hc : 0 < c) (a : Pt ℤ) (l : ℕ) :
    Summable fun es : Fin l → Link ℤ => ∏ r, Real.exp (-(c * (pdist a (es r).1 : ℝ))) := by
  have h := YMFlow.Lib.Series.summable_pi_prod_TaylorRules _ ((lshift a).summable_iff.2 (YMFlow.Lib.Critical.summable_wl hc)) (fun _ => (Real.exp_pos _).le) l
  refine h.congr fun es => Finset.prod_congr rfl fun r _ => ?_
  simp [YMFlow.Lib.Critical.wl, lshift, YMFlow.Lib.Series.pdist_eq_sub a]

theorem tsum_tuple_at {c : ℝ} (a : Pt ℤ) (l : ℕ) :
    ∑' es : Fin l → Link ℤ, ∏ r, Real.exp (-(c * (pdist a (es r).1 : ℝ))) = latS c l := by
  have e := (Equiv.piCongrRight fun _ : Fin l => lshift a).tsum_eq
    (fun es : Fin l → Link ℤ => ∏ r, YMFlow.Lib.Critical.wl c (es r))
  unfold latS
  rw [← e]
  refine tsum_congr fun es => Finset.prod_congr rfl fun r _ => ?_
  simp [YMFlow.Lib.Critical.wl, lshift, YMFlow.Lib.Series.pdist_eq_sub a]

/-- The diameter of `(a, b, e_1, …, e_l)` bounds the distances from `a`. -/
theorem diam_ge (a b : Link ℤ) {l : ℕ} (es : Fin l → Link ℤ) :
    ((ldist a b : ℕ) : ℝ) + ∑ r, ((ldist a (es r) : ℕ) : ℝ) ≤
      (l + 1) * (tupleDiam (Matrix.vecCons a (Matrix.vecCons b es)) : ℝ) := by
  set v : Fin (l + 2) → Link ℤ := Matrix.vecCons a (Matrix.vecCons b es)
  have h1 : ((ldist a b : ℕ) : ℝ) ≤ tupleDiam v := by
    exact_mod_cast YMFlow.Lib.Misc.ldist_le_diam v 0 1
  have h2 : ∀ r, ((ldist a (es r) : ℕ) : ℝ) ≤ tupleDiam v := fun r => by
    exact_mod_cast YMFlow.Lib.Misc.ldist_le_diam v 0 r.succ.succ
  have h3 : ∑ r, ((ldist a (es r) : ℕ) : ℝ) ≤ l * (tupleDiam v : ℝ) := by
    calc ∑ r, ((ldist a (es r) : ℕ) : ℝ) ≤ ∑ _r : Fin l, (tupleDiam v : ℝ) := Finset.sum_le_sum fun r _ => h2 r
      _ = l * (tupleDiam v : ℝ) := by simp
  linarith

/-- The exponential of the diameter splits into the distance of the first two labels and a product. -/
theorem exp_diam_le {c : ℝ} (hc : 0 ≤ c) (a b : Link ℤ) {l : ℕ} (es : Fin l → Link ℤ) :
    Real.exp (-(c * (tupleDiam (Matrix.vecCons a (Matrix.vecCons b es)) : ℝ))) ≤
      Real.exp (-(c / (l + 1) * (pdist a.1 b.1 : ℝ))) *
        ∏ r, Real.exp (-(c / (l + 1) * (pdist a.1 (es r).1 : ℝ))) := by
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  have h := diam_ge a b es
  simp only [ldist] at h
  have hl : (0 : ℝ) < l + 1 := by positivity
  have e : -(c / (l + 1) * (pdist a.1 b.1 : ℝ)) + ∑ r, -(c / (l + 1) * (pdist a.1 (es r).1 : ℝ)) =
      -(c / (l + 1) * ((pdist a.1 b.1 : ℝ) + ∑ r, (pdist a.1 (es r).1 : ℝ))) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [e, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hl]
  nlinarith

/-- An operator norm from a representation as an absolutely dominated sum over the links. -/
theorem norm_le_of_rep {l : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lib.Graphs.AF ℤ N) ℝ)
    (dd : (Fin l → Link ℤ) → (Fin l → Lie N) → ℝ) (B : (Fin l → Link ℤ) → ℝ) (hB : Summable B)
    (hB0 : ∀ es, 0 ≤ B es) (hdd : ∀ es Ys, |dd es Ys| ≤ B es * ∏ r, ‖Ys r‖)
    (hrep : ∀ Ad, T Ad = ∑' es, dd es fun r => Ad r (es r)) : ‖T‖ ≤ ∑' es, B es := by
  refine ContinuousMultilinearMap.opNorm_le_bound (tsum_nonneg hB0) fun Ad => ?_
  have hdom : ∀ es, ‖dd es fun r => Ad r (es r)‖ ≤ B es * ∏ r, ‖Ad r‖ := fun es => by
    rw [Real.norm_eq_abs]
    refine (hdd es _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      fun r _ => ?_) (hB0 es))
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (Ad r) (es r)
  have hs : Summable fun es => B es * ∏ r, ‖Ad r‖ := hB.mul_right _
  rw [hrep, ← tsum_mul_right]
  have hn : Summable fun es => ‖dd es fun r => Ad r (es r)‖ :=
    hs.of_norm_bounded fun es => by rw [norm_norm]; exact hdom es
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hdom hs)

/-- The coefficient `dim^l |C_l| S_l(c/(l+1))` of the bound of order `l`. -/
def kCoef (c : ℝ) (C : ℕ → ℝ) (N l : ℕ) : ℝ :=
  (Fintype.card (LieIdx N) : ℝ) ^ l * |C l| * latS (c / (l + 1)) l

theorem kCoef_nonneg (c : ℝ) (C : ℕ → ℝ) (N l : ℕ) : 0 ≤ kCoef c C N l :=
  mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (latS_nonneg _ _)

/-- **The chart bound**, generic: a function of the fields, smooth along the finite slices at `0`, whose chart on the
bounded fields has the derivatives of `IsGaugeCondOn` (sums over the links) with coordinate derivatives in the basis
directions at most `C_l e^{-c diam(a, b, e_1, …, e_l)}`. -/
theorem chart_bound_gen {g : Field ℤ (Lie N) → ℝ} {c : ℝ} (hc : 0 < c) {C : ℕ → ℝ} (a b : Link ℤ) (l : ℕ)
    (hsm : SmoothSlicesAt l g 0)
    (hrep : ∀ Ad : Fin l → Lib.Graphs.AF ℤ N, iteratedFDeriv ℝ l (fun A : Lib.Graphs.AF ℤ N => g fun e => A e) 0 Ad =
      ∑' es : Fin l → Link ℤ, dirDeriv g 0 es fun r => Ad r (es r))
    (hbas : ∀ (es : Fin l → Link ℤ) (α : Fin l → LieIdx N), |dirDeriv g 0 es fun r => lieBasis N (α r)| ≤
      C l * Real.exp (-(c * (tupleDiam (Matrix.vecCons a (Matrix.vecCons b es)) : ℝ)))) :
    ‖iteratedFDeriv ℝ l (fun A : Lib.Graphs.AF ℤ N => g fun e => A e) 0‖ ≤
      kCoef c C N l * Real.exp (-(c / (l + 1) * (pdist a.1 b.1 : ℝ))) := by
  set c' := c / (l + 1) with hc'
  have hpos : 0 < c' := by positivity
  set B : (Fin l → Link ℤ) → ℝ := fun es => (Fintype.card (LieIdx N) : ℝ) ^ l *
    (|C l| * Real.exp (-(c * (tupleDiam (Matrix.vecCons a (Matrix.vecCons b es)) : ℝ)))) with hBdef
  set Q : (Fin l → Link ℤ) → ℝ := fun es => (Fintype.card (LieIdx N) : ℝ) ^ l * |C l| *
    Real.exp (-(c' * (pdist a.1 b.1 : ℝ))) * ∏ r, Real.exp (-(c' * (pdist a.1 (es r).1 : ℝ))) with hQdef
  have hB0 : ∀ es, 0 ≤ B es := fun es => by positivity
  have hBQ : ∀ es, B es ≤ Q es := fun es => by
    have h := exp_diam_le hc.le a b es
    simp only [hBdef, hQdef]
    rw [mul_assoc ((Fintype.card (LieIdx N) : ℝ) ^ l * |C l|), ← mul_assoc ((Fintype.card (LieIdx N) : ℝ) ^ l)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hQ : Summable Q := (summable_tuple_at hpos a.1 l).mul_left _
  have hB : Summable B := hQ.of_nonneg_of_le hB0 hBQ
  refine (norm_le_of_rep _ (fun es Ys => dirDeriv g 0 es Ys) B hB hB0 (fun es Ys => ?_) hrep).trans ?_
  · refine abs_dirDeriv_le_basis hsm es Ys fun α => (hbas es α).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  · refine (hB.tsum_le_tsum hBQ hQ).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_tuple_at, kCoef, ← hc']
    ring

end YMFlow.M3.Proofs.FieldEnergyS
