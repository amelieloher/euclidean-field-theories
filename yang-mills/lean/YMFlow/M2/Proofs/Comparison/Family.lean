module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.SUChart.SUChart04

/-!
# p.comparison: families of terms with (e.everyfield)

Abstract estimates for a family `r : ι → Field ℤ (Lie N) → ℝ` with `EveryFieldFam c C β r`: the derivative
in a slot whose link a term does not depend on vanishes, the derivatives scale with the directions, and
the sums of the sizes of the derivatives with an exponential weight in the diameter are bounded
(the "layer cake" over the reach of the terms).
-/

public section

noncomputable section

open scoped ENNReal NNReal
open YMFlow

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

/-- A derivative in a slot whose link the function does not depend on vanishes. -/
theorem dirDeriv_eq_zero_of_not_dep {k : ℕ} {f : Field ℤ (Lie N) → ℝ} (A : Field ℤ (Lie N))
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (r : Fin k) (hr : ¬ M2.DependsOnLink f (es r)) :
    dirDeriv f A es Xs = 0 := by
  unfold dirDeriv
  refine YMFlow.Lib.Taylor.iteratedFDeriv_eq_zero_of_invariant_Localisation
    (v := (Pi.single r 1 : Fin k → ℝ)) ?_ k 0 _ r rfl
  intro s t
  rw [YMFlow.Lib.Taylor.slice_add_single]
  by_contra h
  exact hr ⟨_, _, fun e' he' => by simp [atLink, Pi.single_apply, he'], h⟩

/-- The size of a derivative in a slot whose link the function does not depend on vanishes. -/
theorem dirDerivSup_eq_zero_of_not_dep {k : ℕ} {f : Field ℤ (Lie N) → ℝ} (A : Field ℤ (Lie N))
    (es : Fin k → Link ℤ) (r : Fin k) (hr : ¬ M2.DependsOnLink f (es r)) :
    dirDerivSup f A es = 0 := by
  unfold dirDerivSup
  refine le_antisymm (iSup₂_le fun Xs _ => ?_) zero_le
  rw [dirDeriv_eq_zero_of_not_dep A es Xs r hr]
  simp

/-- A derivative with a zero direction vanishes. -/
theorem dirDeriv_eq_zero_of_dir {k : ℕ} (f : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N))
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (r : Fin k) (hr : Xs r = 0) :
    dirDeriv f A es Xs = 0 := by
  unfold dirDeriv
  refine YMFlow.Lib.Taylor.iteratedFDeriv_eq_zero_of_invariant_Localisation
    (v := (Pi.single r 1 : Fin k → ℝ)) ?_ k 0 _ r rfl
  intro s t
  rw [YMFlow.Lib.Taylor.slice_add_single, hr]
  simp [atLink]

/-- The derivatives are multilinear in the directions (along smooth slices). -/
theorem dirDeriv_smul_dirs {k n : ℕ} {f : Field ℤ (Lie N) → ℝ} (hf : SmoothSlices n f) (hk : k ≤ n)
    (A : Field ℤ (Lie N)) (es : Fin k → Link ℤ) (a : Fin k → ℝ) (Ys : Fin k → Lie N) :
    dirDeriv f A es (fun i => a i • Ys i) = (∏ i, a i) * dirDeriv f A es Ys := by
  unfold dirDeriv
  set g := fun t : Fin k → ℝ => f (A + ∑ i, t i • atLink (es i) (Ys i)) with hg
  let L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i
  have hcomp : (fun t : Fin k → ℝ => f (A + ∑ i, t i • atLink (es i) (a i • Ys i))) = g ∘ L := by
    funext t
    simp only [hg, Function.comp, L, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [atLink, ← Pi.single_smul, smul_smul, mul_comm]
  rw [hcomp, L.iteratedFDeriv_comp_right (hf k A es Ys) 0 (by exact_mod_cast hk)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hL : (fun i : Fin k => L (Pi.single i 1)) = fun i => a i • (Pi.single i 1 : Fin k → ℝ) := by
    funext i j
    by_cases h : j = i
    · subst h; simp [L]
    · simp [L, h]
  rw [hL, ContinuousMultilinearMap.map_smul_univ, map_zero, smul_eq_mul]

/-- The size of a derivative is at most the product of the sizes of the directions times its size in
unit directions. -/
theorem enorm_dirDeriv_le_prod {k n : ℕ} {f : Field ℤ (Lie N) → ℝ} (hf : SmoothSlices n f)
    (hk : k ≤ n) (A : Field ℤ (Lie N)) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    ‖dirDeriv f A es Xs‖ₑ ≤ (∏ i, ‖Xs i‖ₑ) * dirDerivSup f A es := by
  classical
  by_cases h0 : ∃ i, Xs i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [dirDeriv_eq_zero_of_dir f A es Xs i hi]
    simp
  · push Not at h0
    set Ys : Fin k → Lie N := fun i => ‖Xs i‖⁻¹ • Xs i with hYs
    have hX : Xs = fun i => ‖Xs i‖ • Ys i := funext fun i => by
      simp [hYs, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h0 i))]
    have hY1 : ∀ i, ‖Ys i‖ ≤ 1 := fun i => by
      simp [hYs, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 i))]
    have e1 : dirDeriv f A es Xs = (∏ i, ‖Xs i‖) * dirDeriv f A es Ys := by
      conv_lhs => rw [hX]
      exact dirDeriv_smul_dirs hf hk A es _ Ys
    rw [e1, enorm_mul]
    gcongr
    · rw [Real.enorm_eq_ofReal (Finset.prod_nonneg fun i _ => norm_nonneg _),
        ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg _]
      exact le_of_eq (Finset.prod_congr rfl fun i _ => ofReal_norm _)
    · exact YMFlow.Lib.OneStep.enorm_le_dirDerivSup f A es Ys hY1

/-! ## The layer cake -/

/-- A tuple whose first link is `e` has a link at distance at least half its diameter from `e`. -/
theorem exists_far_slot {j' : ℕ} (e : Link ℤ) (es : Fin j' → Link ℤ) :
    ∃ a : Fin (j' + 1), tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤
      2 * ldist e ((Fin.cons e es : Fin (j' + 1) → Link ℤ) a) := by
  set x : Fin (j' + 1) → Link ℤ := Fin.cons e es with hx
  obtain ⟨st, -, hst⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (j' + 1) × Fin (j' + 1)))
    Finset.univ_nonempty (fun st => ldist (x st.1) (x st.2))
  have htri : ldist (x st.1) (x st.2) ≤ ldist e (x st.1) + ldist e (x st.2) := by
    have h := YMFlow.Lib.LatticeSym.pdist_triangle (x st.1).1 e.1 (x st.2).1
    have hc := YMFlow.Lib.LatticeSym.pdist_comm' (x st.1).1 e.1
    unfold ldist
    omega
  unfold tupleDiam
  rw [hst]
  by_cases h : ldist e (x st.1) ≤ ldist e (x st.2)
  · exact ⟨st.2, by omega⟩
  · exact ⟨st.1, by omega⟩

/-- `1/(1 - e^{-x}) ≤ 1 + 1/x` for `x > 0`. -/
theorem inv_one_sub_exp_le {x : ℝ} (hx : 0 < x) : (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := by
  have h1 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hpos : 0 < 1 - Real.exp (-x) := by
    have := Real.exp_lt_one_iff.2 (show -x < 0 by linarith); linarith
  have h2 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
    linarith
  calc (1 - Real.exp (-x))⁻¹ ≤ (x / (1 + x))⁻¹ := inv_anti₀ (by positivity) h2
    _ = 1 + 1 / x := by field_simp; ring

/-- The geometric sum `Σ_t C q^t` with `q = e^{-x}`, in `ℝ≥0∞`. -/
theorem tsum_ofReal_geom_le {M x : ℝ} (hM : 0 ≤ M) (hx : 0 < x) :
    ∑' t : ℕ, ENNReal.ofReal (M * Real.exp (-x) ^ t) ≤ ENNReal.ofReal (M * (1 + 1 / x)) := by
  have hq0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs : Summable fun t : ℕ => M * Real.exp (-x) ^ t :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left M
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (inv_one_sub_exp_le hx) hM)

/-- **The layer cake.** For a family with (e.everyfield), the sizes of the derivatives at `e, es`,
weighted by `exp(κ · diam)` with `2κ ≤ c/(2(1 + log²β))`, summed over the terms and the links `es`,
are at most `C β^C e^κ (1 + 2(1 + log²β)/c)`. -/
theorem lc_exp_bound {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    (A : Field ℤ (Lie N)) (e : Link ℤ) {j' : ℕ} (hj : j' < 6) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : 2 * κ ≤ c / (2 * (1 + Real.log β ^ 2))) :
    ∑' es : Fin j' → Link ℤ, ∑' i, ENNReal.ofReal
        (Real.exp (κ * (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ))) *
        dirDerivSup (r i) A (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤
      ENNReal.ofReal (C * β ^ C * Real.exp κ * (1 + 2 * (1 + Real.log β ^ 2) / c)) := by
  classical
  set L2 : ℝ := 1 + Real.log β ^ 2 with hL2
  have hL2p : 0 < L2 := by positivity
  set P : ℕ → ι → Prop := fun t i => M2.DependsOnLink (r i) e ∧
    ∃ f, M2.DependsOnLink (r i) f ∧ (t : ℝ) ≤ (ldist e f : ℝ) with hP
  set s : (Fin j' → Link ℤ) → ι → ℝ≥0∞ := fun es i =>
    dirDerivSup (r i) A (Fin.cons e es : Fin (j' + 1) → Link ℤ) with hs
  -- the pointwise layer cake
  have hpt : ∀ es i, ENNReal.ofReal (Real.exp (κ * (tupleDiam (Fin.cons e es : Fin (j' + 1) →
      Link ℤ) : ℝ))) * s es i ≤ ENNReal.ofReal (Real.exp κ) *
      ∑' t : ℕ, ENNReal.ofReal (Real.exp (2 * κ * t)) * (if P t i then s es i else 0) := by
    intro es i
    by_cases h0 : s es i = 0
    · rw [h0, mul_zero]; exact zero_le
    have hdep : ∀ a : Fin (j' + 1), M2.DependsOnLink (r i) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) a) :=
      fun a => by_contra fun h => h0 (dirDerivSup_eq_zero_of_not_dep A _ a h)
    obtain ⟨a, ha⟩ := exists_far_slot e es
    set d := tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) with hd
    have hPt : P (d / 2) i := by
      refine ⟨by simpa using hdep 0, _, hdep a, ?_⟩
      exact_mod_cast (show d / 2 ≤ ldist e ((Fin.cons e es : Fin (j' + 1) → Link ℤ) a) by omega)
    calc ENNReal.ofReal (Real.exp (κ * d)) * s es i
        ≤ ENNReal.ofReal (Real.exp κ) * (ENNReal.ofReal (Real.exp (2 * κ * ((d / 2 : ℕ) : ℝ))) *
            s es i) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          gcongr
          have : (d : ℝ) ≤ 1 + 2 * ((d / 2 : ℕ) : ℝ) := by
            have h2 : d ≤ 1 + 2 * (d / 2) := by omega
            exact_mod_cast h2
          nlinarith
      _ ≤ _ := by
          gcongr
          refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (d / 2))
          rw [if_pos hPt]
  -- sum the pointwise bounds
  have hsub : ∀ t : ℕ, ∑' es, ∑' i, (if P t i then s es i else 0) =
      M2.everyFieldSumFam r A e (t : ℝ) j' := by
    intro t
    show _ = ∑' i : {i // P t i}, ∑' es, s es i.1
    rw [ENNReal.tsum_comm]
    refine Eq.trans ?_ (tsum_subtype {i | P t i} fun i => ∑' es, s es i).symm
    refine tsum_congr fun i => ?_
    by_cases hi : P t i
    · rw [Set.indicator_of_mem (show i ∈ {i | P t i} from hi)]
      exact tsum_congr fun es => by rw [if_pos hi]
    · rw [Set.indicator_of_notMem (show i ∉ {i | P t i} from hi)]
      simp [hi]
  have hswap : ∀ F : ℕ → (Fin j' → Link ℤ) → ι → ℝ≥0∞,
      ∑' es, ∑' i, ∑' t, F t es i = ∑' t, ∑' es, ∑' i, F t es i := by
    intro F
    calc ∑' es, ∑' i, ∑' t, F t es i = ∑' es, ∑' t, ∑' i, F t es i :=
          tsum_congr fun es => ENNReal.tsum_comm
      _ = _ := ENNReal.tsum_comm
  have hx : 0 < c / (2 * L2) := by positivity
  calc ∑' es, ∑' i, ENNReal.ofReal (Real.exp (κ * (tupleDiam (Fin.cons e es : Fin (j' + 1) →
        Link ℤ) : ℝ))) * s es i
      ≤ ∑' es, ∑' i, ENNReal.ofReal (Real.exp κ) *
          ∑' t : ℕ, ENNReal.ofReal (Real.exp (2 * κ * t)) * (if P t i then s es i else 0) :=
        ENNReal.tsum_le_tsum fun es => ENNReal.tsum_le_tsum fun i => hpt es i
    _ = ENNReal.ofReal (Real.exp κ) * ∑' t : ℕ, ENNReal.ofReal (Real.exp (2 * κ * t)) *
          ∑' es, ∑' i, (if P t i then s es i else 0) := by
        simp_rw [ENNReal.tsum_mul_left]
        rw [hswap]
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (Real.exp κ) * ∑' t : ℕ,
          ENNReal.ofReal (C * β ^ C * Real.exp (-(c / (2 * L2))) ^ t) := by
        gcongr with t
        rw [hsub t]
        refine (mul_le_mul_right (hF.2 A e t (Nat.cast_nonneg t) j' hj) _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_nat_mul]
        have hCb : 0 ≤ C * β ^ C := by positivity
        have e1 : Real.exp (2 * κ * t) * (C * β ^ C * Real.exp (-(c * t) / (1 + Real.log β ^ 2))) =
            C * β ^ C * Real.exp (2 * κ * t + -(c * t) / L2) := by
          rw [Real.exp_add]; ring
        rw [e1]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCb
        have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have h1 : 2 * κ * t ≤ c / (2 * L2) * t := mul_le_mul_of_nonneg_right hκ ht
        have h2 : -(c * t) / L2 = -(2 * (c / (2 * L2) * t)) := by field_simp
        rw [h2]
        nlinarith [mul_nonneg hx.le ht]
    _ ≤ ENNReal.ofReal (Real.exp κ) * ENNReal.ofReal (C * β ^ C * (1 + 1 / (c / (2 * L2)))) :=
        mul_le_mul_right (tsum_ofReal_geom_le (by positivity) hx) _
    _ = ENNReal.ofReal (C * β ^ C * Real.exp κ * (1 + 2 * (1 + Real.log β ^ 2) / c)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [← hL2]
        field_simp

end YMFlow.M2.Proofs.Comparison
