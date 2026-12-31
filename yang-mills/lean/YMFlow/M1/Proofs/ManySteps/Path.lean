module

public import YMFlow.M1.Proofs.ManySteps.Growth
public import YMFlow.Defs.Field
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Torus.Torus01

/-!
# The potential of a gradient along a lattice path (note:1844 (2))

`pathPot D x` sums the values of the link field `D` along the path from `0` to `x` which moves in
the directions `0, 1, 2, 3` in turn.  If `D = ∇ψ` it is `ψ(x) - ψ(0)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

/-- The point `u + t e_j`. -/
def stepPt (u : Pt ℤ) (j : Dir) (t : ℤ) : Pt ℤ := Function.update u j (u j + t)

/-- The `t`-th link of the straight path from `u` to `u + n e_j`. -/
def lineLink (j : Dir) (u : Pt ℤ) (n : ℤ) (t : ℕ) : Link ℤ :=
  if 0 ≤ n then (stepPt u j t, j) else (stepPt u j (-((t : ℤ) + 1)), j)

/-- The signed sum of `D` along the straight path from `u` to `u + n e_j`. -/
def lineS {M : Type} [AddCommGroup M] (D : Field ℤ M) (j : Dir) (u : Pt ℤ) (n : ℤ) : M :=
  (if 0 ≤ n then (1 : ℤ) else -1) • ∑ t ∈ Finset.range n.natAbs, D (lineLink j u n t)

theorem stepPt_add_unit (u : Pt ℤ) (j : Dir) (t : ℤ) :
    stepPt u j t + unit j = stepPt u j (t + 1) := by
  funext i
  by_cases h : i = j
  · subst h
    simp [stepPt, unit]
    ring
  · simp [stepPt, unit, h]

theorem lineS_grad {M : Type} [AddCommGroup M] (φ : Pt ℤ → M) (j : Dir) (u : Pt ℤ) (n : ℤ) :
    lineS (grad φ) j u n = φ (stepPt u j n) - φ u := by
  have h0 : stepPt u j 0 = u := by funext i; by_cases h : i = j <;> simp [stepPt, h]
  unfold lineS
  by_cases hn : 0 ≤ n
  · simp only [hn, if_true, one_smul]
    have : ∀ t : ℕ, grad φ (lineLink j u n t) = φ (stepPt u j ((t + 1 : ℕ) : ℤ)) - φ (stepPt u j t) := by
      intro t
      simp only [lineLink, hn, if_true, grad, Link.tgt]
      rw [stepPt_add_unit]
      push_cast
      rfl
    simp_rw [this]
    rw [Finset.sum_range_sub (fun t : ℕ => φ (stepPt u j (t : ℤ)))]
    have e1 : ((n.natAbs : ℕ) : ℤ) = n := Int.natAbs_of_nonneg hn
    simp only [e1, Nat.cast_zero, h0]
  · simp only [hn, if_false]
    push Not at hn
    have : ∀ t : ℕ, grad φ (lineLink j u n t) =
        φ (stepPt u j (-(t : ℤ))) - φ (stepPt u j (-((t + 1 : ℕ) : ℤ))) := by
      intro t
      simp only [lineLink, not_le.2 hn, if_false, grad, Link.tgt]
      rw [stepPt_add_unit]
      push_cast
      congr 2
      ring_nf
    simp_rw [this]
    rw [Finset.sum_range_sub' (fun t : ℕ => φ (stepPt u j (-(t : ℤ))))]
    have e1 : ((n.natAbs : ℕ) : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
    simp only [e1, neg_neg, Nat.cast_zero, neg_zero, h0]
    simp

/-- The potential along the path `0 → x`. -/
def pathPot {M : Type} [AddCommGroup M] (D : Field ℤ M) (x : Pt ℤ) : M :=
  lineS D 0 0 (x 0) + lineS D 1 (stepPt 0 0 (x 0)) (x 1) +
    lineS D 2 (stepPt (stepPt 0 0 (x 0)) 1 (x 1)) (x 2) +
    lineS D 3 (stepPt (stepPt (stepPt 0 0 (x 0)) 1 (x 1)) 2 (x 2)) (x 3)

theorem stepPt_last (x : Pt ℤ) :
    stepPt (stepPt (stepPt (stepPt 0 0 (x 0)) 1 (x 1)) 2 (x 2)) 3 (x 3) = x := by
  funext i
  fin_cases i <;> simp [stepPt]

theorem pathPot_grad {M : Type} [AddCommGroup M] (φ : Pt ℤ → M) (x : Pt ℤ) :
    pathPot (grad φ) x = φ x - φ 0 := by
  unfold pathPot
  rw [lineS_grad, lineS_grad, lineS_grad, lineS_grad, stepPt_last]
  have h0 : stepPt (0 : Pt ℤ) 0 0 = 0 := by funext i; by_cases h : i = 0 <;> simp [stepPt, h]
  abel

section L2

variable {Ω₀ : Type} [MeasurableSpace Ω₀]

theorem norm_lineS_sq {M : Type} [NormedAddCommGroup M] (D : Field ℤ M) (j : Dir) (u : Pt ℤ) (n : ℤ) :
    ‖lineS D j u n‖ ^ 2 ≤ n.natAbs * ∑ t ∈ Finset.range n.natAbs, ‖D (lineLink j u n t)‖ ^ 2 := by
  have h1 : ‖lineS D j u n‖ ≤ ∑ t ∈ Finset.range n.natAbs, ‖D (lineLink j u n t)‖ := by
    unfold lineS
    have : ‖(if 0 ≤ n then (1 : ℤ) else -1) • ∑ t ∈ Finset.range n.natAbs, D (lineLink j u n t)‖ =
        ‖∑ t ∈ Finset.range n.natAbs, D (lineLink j u n t)‖ := by
      split_ifs <;> simp
    rw [this]
    exact norm_sum_le _ _
  calc ‖lineS D j u n‖ ^ 2 ≤ (∑ t ∈ Finset.range n.natAbs, ‖D (lineLink j u n t)‖) ^ 2 := by
        gcongr
    _ ≤ (Finset.range n.natAbs).card * ∑ t ∈ Finset.range n.natAbs, ‖D (lineLink j u n t)‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = _ := by simp

theorem measurable_lineS {D : Ω₀ → Field ℤ (Lie N)} (hD : ∀ e, Measurable fun ω => D ω e)
    (j : Dir) (u : Pt ℤ) (n : ℤ) : Measurable fun ω => lineS (D ω) j u n := by
  have hs : Measurable fun ω => ∑ t ∈ Finset.range n.natAbs, D ω (lineLink j u n t) :=
    Finset.measurable_sum _ fun t _ => hD _
  by_cases hn : 0 ≤ n
  · simp only [lineS, hn, if_true, one_smul]
    exact hs
  · simp only [lineS, hn, if_false, neg_smul, one_smul]
    exact hs.neg

theorem line_L2 {P : Measure Ω₀} {D : Ω₀ → Field ℤ (Lie N)} {V : ℝ} (hD : ∀ e, Measurable fun ω => D ω e)
    (hV : ∀ e, Integrable (fun ω => ‖D ω e‖ ^ 2) P ∧ ∫ ω, ‖D ω e‖ ^ 2 ∂P ≤ V)
    (j : Dir) (u : Pt ℤ) (n : ℤ) :
    Integrable (fun ω => ‖lineS (D ω) j u n‖ ^ 2) P ∧
      ∫ ω, ‖lineS (D ω) j u n‖ ^ 2 ∂P ≤ (n.natAbs : ℝ) ^ 2 * V := by
  have hI : Integrable (fun ω => (n.natAbs : ℝ) * ∑ t ∈ Finset.range n.natAbs,
      ‖D ω (lineLink j u n t)‖ ^ 2) P :=
    (integrable_finsetSum _ fun t _ => (hV _).1).const_mul _
  have hmeas : Measurable fun ω => ‖lineS (D ω) j u n‖ ^ 2 := by
    have hs : Measurable fun ω => ∑ t ∈ Finset.range n.natAbs, D ω (lineLink j u n t) :=
      Finset.measurable_sum _ fun t _ => hD _
    by_cases hn : 0 ≤ n
    · simp only [lineS, hn, if_true, one_smul]
      exact hs.norm.pow_const 2
    · simp only [lineS, hn, if_false, neg_smul, one_smul, norm_neg]
      exact hs.norm.pow_const 2
  have hint : Integrable (fun ω => ‖lineS (D ω) j u n‖ ^ 2) P :=
    hI.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact norm_lineS_sq _ _ _ _)
  refine ⟨hint, ?_⟩
  calc ∫ ω, ‖lineS (D ω) j u n‖ ^ 2 ∂P ≤ ∫ ω, (n.natAbs : ℝ) * ∑ t ∈ Finset.range n.natAbs,
        ‖D ω (lineLink j u n t)‖ ^ 2 ∂P :=
        integral_mono hint hI fun ω => norm_lineS_sq _ _ _ _
    _ = (n.natAbs : ℝ) * ∑ t ∈ Finset.range n.natAbs, ∫ ω, ‖D ω (lineLink j u n t)‖ ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun t _ => (hV _).1]
    _ ≤ (n.natAbs : ℝ) * ∑ _t ∈ Finset.range n.natAbs, V := by
        gcongr with t
        exact (hV _).2
    _ = (n.natAbs : ℝ) ^ 2 * V := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem pathPot_L2 {P : Measure Ω₀} {D : Ω₀ → Field ℤ (Lie N)} {V : ℝ}
    (hD : ∀ e, Measurable fun ω => D ω e)
    (hV : ∀ e, Integrable (fun ω => ‖D ω e‖ ^ 2) P ∧ ∫ ω, ‖D ω e‖ ^ 2 ∂P ≤ V) (x : Pt ℤ) :
    Integrable (fun ω => ‖pathPot (D ω) x‖ ^ 2) P ∧
      ∫ ω, ‖pathPot (D ω) x‖ ^ 2 ∂P ≤ 16 * V * (pdist x 0 : ℝ) ^ 2 := by
  set r : ℝ := (pdist x 0 : ℝ) with hr
  have hnat : ∀ j : Dir, ((x j).natAbs : ℝ) ≤ r := by
    intro j
    have := Lib.LatticeSym.natAbs_le_pdist x (0 : Pt ℤ) j
    simp only [Pi.zero_apply, sub_zero] at this
    rw [hr]; exact_mod_cast this
  set u1 := stepPt (0 : Pt ℤ) 0 (x 0)
  set u2 := stepPt u1 1 (x 1)
  set u3 := stepPt u2 2 (x 2)
  obtain ⟨i0, b0⟩ := line_L2 hD hV 0 0 (x 0)
  obtain ⟨i1, b1⟩ := line_L2 hD hV 1 u1 (x 1)
  obtain ⟨i2, b2⟩ := line_L2 hD hV 2 u2 (x 2)
  obtain ⟨i3, b3⟩ := line_L2 hD hV 3 u3 (x 3)
  have hdom : ∀ ω, ‖pathPot (D ω) x‖ ^ 2 ≤ 4 * (‖lineS (D ω) 0 0 (x 0)‖ ^ 2 +
      ‖lineS (D ω) 1 u1 (x 1)‖ ^ 2 + ‖lineS (D ω) 2 u2 (x 2)‖ ^ 2 + ‖lineS (D ω) 3 u3 (x 3)‖ ^ 2) := by
    intro ω
    have h : ‖pathPot (D ω) x‖ ≤ ‖lineS (D ω) 0 0 (x 0)‖ + ‖lineS (D ω) 1 u1 (x 1)‖ +
        ‖lineS (D ω) 2 u2 (x 2)‖ + ‖lineS (D ω) 3 u3 (x 3)‖ := by
      unfold pathPot
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have h0 := norm_nonneg (pathPot (D ω) x)
    nlinarith [sq_nonneg (‖lineS (D ω) 0 0 (x 0)‖ - ‖lineS (D ω) 1 u1 (x 1)‖),
      sq_nonneg (‖lineS (D ω) 0 0 (x 0)‖ - ‖lineS (D ω) 2 u2 (x 2)‖),
      sq_nonneg (‖lineS (D ω) 0 0 (x 0)‖ - ‖lineS (D ω) 3 u3 (x 3)‖),
      sq_nonneg (‖lineS (D ω) 1 u1 (x 1)‖ - ‖lineS (D ω) 2 u2 (x 2)‖),
      sq_nonneg (‖lineS (D ω) 1 u1 (x 1)‖ - ‖lineS (D ω) 3 u3 (x 3)‖),
      sq_nonneg (‖lineS (D ω) 2 u2 (x 2)‖ - ‖lineS (D ω) 3 u3 (x 3)‖),
      norm_nonneg (lineS (D ω) 0 0 (x 0)), norm_nonneg (lineS (D ω) 1 u1 (x 1)),
      norm_nonneg (lineS (D ω) 2 u2 (x 2)), norm_nonneg (lineS (D ω) 3 u3 (x 3))]
  have hI : Integrable (fun ω => 4 * (‖lineS (D ω) 0 0 (x 0)‖ ^ 2 +
      ‖lineS (D ω) 1 u1 (x 1)‖ ^ 2 + ‖lineS (D ω) 2 u2 (x 2)‖ ^ 2 +
      ‖lineS (D ω) 3 u3 (x 3)‖ ^ 2)) P := (((i0.add i1).add i2).add i3).const_mul _
  have hmeas : Measurable fun ω => ‖pathPot (D ω) x‖ ^ 2 := by
    refine (Measurable.norm ?_).pow_const 2
    unfold pathPot
    exact (((measurable_lineS hD _ _ _).add (measurable_lineS hD _ _ _)).add
      (measurable_lineS hD _ _ _)).add (measurable_lineS hD _ _ _)
  have hint : Integrable (fun ω => ‖pathPot (D ω) x‖ ^ 2) P :=
    hI.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom ω)
  refine ⟨hint, ?_⟩
  have hb : ∀ j : Dir, ((x j).natAbs : ℝ) ^ 2 * V ≤ r ^ 2 * V := by
    intro j
    have hV0 : 0 ≤ V := (integral_nonneg fun ω => by positivity).trans (hV ⟨0, 0⟩).2
    gcongr
    exact hnat j
  calc ∫ ω, ‖pathPot (D ω) x‖ ^ 2 ∂P ≤ ∫ ω, 4 * (‖lineS (D ω) 0 0 (x 0)‖ ^ 2 +
      ‖lineS (D ω) 1 u1 (x 1)‖ ^ 2 + ‖lineS (D ω) 2 u2 (x 2)‖ ^ 2 +
      ‖lineS (D ω) 3 u3 (x 3)‖ ^ 2) ∂P := integral_mono hint hI hdom
    _ = 4 * (∫ ω, ‖lineS (D ω) 0 0 (x 0)‖ ^ 2 ∂P + ∫ ω, ‖lineS (D ω) 1 u1 (x 1)‖ ^ 2 ∂P +
        ∫ ω, ‖lineS (D ω) 2 u2 (x 2)‖ ^ 2 ∂P + ∫ ω, ‖lineS (D ω) 3 u3 (x 3)‖ ^ 2 ∂P) := by
        rw [integral_const_mul]
        congr 1
        have s01 : Integrable (fun ω => ‖lineS (D ω) 0 0 (x 0)‖ ^ 2 +
            ‖lineS (D ω) 1 u1 (x 1)‖ ^ 2) P := i0.add i1
        have s012 : Integrable (fun ω => ‖lineS (D ω) 0 0 (x 0)‖ ^ 2 +
            ‖lineS (D ω) 1 u1 (x 1)‖ ^ 2 + ‖lineS (D ω) 2 u2 (x 2)‖ ^ 2) P := s01.add i2
        rw [integral_add s012 i3, integral_add s01 i2, integral_add i0 i1]
    _ ≤ 4 * (r ^ 2 * V + r ^ 2 * V + r ^ 2 * V + r ^ 2 * V) := by
        gcongr
        · exact b0.trans (hb 0)
        · exact b1.trans (hb 1)
        · exact b2.trans (hb 2)
        · exact b3.trans (hb 3)
    _ = 16 * V * r ^ 2 := by ring

theorem ae_pathPot_growth {P : Measure Ω₀} [IsProbabilityMeasure P] {D : Ω₀ → Field ℤ (Lie N)}
    {V : ℝ} (hD : ∀ e, Measurable fun ω => D ω e)
    (hV : ∀ e, Integrable (fun ω => ‖D ω e‖ ^ 2) P ∧ ∫ ω, ‖D ω e‖ ^ 2 ∂P ≤ V) :
    ∀ᵐ ω ∂P, GrowsPolyPt (pathPot (D ω)) := by
  have hV0 : 0 ≤ V := (integral_nonneg fun ω => by positivity).trans (hV ⟨0, 0⟩).2
  have := ae_polyGrowth (fun x : Pt ℤ => pdist x 0) (fun r => Lib.Torus.cubeN r) (S := 81) (W := 16 * V)
    (by norm_num) (by positivity) 2 mem_ballPts (fun r x hx => pdist_le_of_mem_ballPts hx)
    card_ballPts (fun x ω => ‖pathPot (D ω) x‖)
    (fun x => by
      refine Measurable.norm ?_
      unfold pathPot
      exact (((measurable_lineS hD _ _ _).add (measurable_lineS hD _ _ _)).add
        (measurable_lineS hD _ _ _)).add (measurable_lineS hD _ _ _))
    (fun x ω => norm_nonneg _)
    (fun x => by
      refine ⟨(pathPot_L2 hD hV x).1, (pathPot_L2 hD hV x).2.trans ?_⟩
      have : (pdist x 0 : ℝ) ^ 2 ≤ (1 + (pdist x 0 : ℝ)) ^ 2 := by
        gcongr; linarith
      nlinarith) (P := P)
  filter_upwards [this] with ω ⟨C, hC⟩
  exact ⟨C, 5, fun x => by simpa using hC x⟩

end L2

end YMFlow.M1.ManySteps
