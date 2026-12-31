module

public import YMFlow.M2.Proofs.Comparison.NearPoint

/-!
# p.comparison: the sum over the tuples at a field

`large_as`: the weighted sum over the tuples `e_1, e_2, …` of the derivative of `Ψ` in the directions of the
basis is at most the tail bound for the tuples of diameter more than `r` (`psi_tail`) plus the number of the
other tuples times their weight times the bound of `near_point`. `small_as`: the crude bound (`ρ = 0`).
`cdm_le_sum`: the largest coefficient is at most the sum of the coefficients.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem cdm_le_sum {j : ℕ} (d : (Fin j → Lie N) → ℝ) :
    coordDerivMax d ≤ ∑ as : Fin j → LieIdx N, ‖d fun i => lieBasis N (as i)‖ₑ := by
  unfold coordDerivMax
  refine iSup_le fun as => ?_
  exact Finset.single_le_sum (f := fun as : Fin j → LieIdx N => ‖d fun i => lieBasis N (as i)‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_univ as)

/-- The weight of a tuple: the far part and the near part. -/
theorem weight_split {j' : ℕ} (r : ℕ) (D : ℝ) (e : Link ℤ) (es : Fin j' → Link ℤ) :
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) =
      farW ((r : ℝ) + 1) D e es +
        (if tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤ r then
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) else 0) := by
  rw [farW_eq]
  by_cases h : tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤ r
  · have : ¬ ((r : ℝ) + 1 ≤ (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ)) := by
      have : ((tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℕ) : ℝ) ≤ r := by exact_mod_cast h
      linarith
    rw [if_neg this, if_pos h, zero_add]
  · have : (r : ℝ) + 1 ≤ (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ) := by
      have : r + 1 ≤ tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) := by omega
      exact_mod_cast this
    rw [if_pos this, if_neg h, add_zero]

section Sums

variable (k : Cst) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
  {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N} {n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}

/-- The crude bound: all the tuples. -/
theorem small_as (hy : Hyp k F m hm1 W H n P) {D : ℝ} (hD : 0 ≤ D) {A : Field ℤ (Lie N)}
    (hA : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) (e₁ : Link ℤ) {j' : ℕ} (hj : j' < 3)
    (as : Fin (j' + 1) → LieIdx N) :
    ∑' es : Fin j' → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) *
          ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ es) (fun i => lieBasis N (as i))‖ₑ ≤
      ENNReal.ofReal (k.TA N n D K.params.b * F.βs m ^ k.TP D *
        (Real.log (F.βs m) ^ D + 1) ^ (n + 3)) := by
  have hL0 : 0 ≤ Real.log (F.βs m) ^ D :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [(beta_ge hm1).1, (beta_ge hm1).2])) _
  have h := psi_tail k hy (Z := Z) hD le_rfl (M := Real.log (F.βs m) ^ D + 1) (by linarith)
    (fun f => by linarith [hA f]) e₁ hj (fun i => lieBasis N (as i))
    (fun i => by rw [OrthonormalBasis.norm_eq_one])
  simp only [farW_zero] at h
  rw [decay_zero, mul_one] at h
  exact h

/-- **The sum at a field, `β` large**: the far tuples and the near tuples. -/
theorem large_as (hy : Hyp k F m hm1 W H n P) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (χ₀ : ℝ → ℝ)
    {DE D D₀ δ Cv : ℝ} (hDE : 6 ≤ DE) (hD : 0 ≤ D) (X₀ : Lie N) (hX₀ : ‖X₀‖ = 1)
    (hAvg : ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D + 1) →
      AvgAt F m hm1 W P Z B)
    (hSB : ∀ (o : Pt (Torus (F.side (m + 1)))) (d : ℕ), (d : ℝ) ≤ Real.log (F.βs (m + 1)) ^ D₀ →
      ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
      (∀ e, LinkOfCubeSideT o d e → ‖B e‖ ≤ Real.log (F.βs (m + 1)) ^ D₀) →
      ENNReal.ofReal (Real.exp (-(Real.log (F.βs (m + 1)) ^ DE))) ≤ F.law (m + 1) hm1
        {U | ∃ g : Gauge (Torus (F.side (m + 1))) N, ∀ e, LinkOfCubeSideT o d e →
          absSU (gaugeAct g U e) < c₁ ∧
            ‖F.βs (m + 1) ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) - B e‖ ≤ F.βs (m + 1) ^ (-D₀)})
    {j' : ℕ} (hj : j' < 3) (as : Fin (j' + 1) → LieIdx N)
    (hOE : ∀ (S : EventSetting F m hm1 c₁ χ₀ DE) (o' : Pt ℤ), proj (F.side (m + 1)) o' = S.o →
      ∀ es : Fin (j' + 1) → Link ℤ,
      (∀ i, InCube o' S.RY (es i).1 ∧ InCube o' S.RY (es i).tgt ∧
        (pdist (es i).1 o' : ℝ) ≤ Real.log (F.βs m) ^ 4) →
      AEMeasurable (fun V => PsiDerivZ F m hm1 W H n P Z (cubeLift o' S.RY (S.Bfld V)) es
          (fun i => lieBasis N (as i))) ((F.law (m + 1) hm1).restrict S.𝒰) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 1 (fun V =>
          PsiDerivZ F m hm1 W H n P Z (cubeLift o' S.RY (S.Bfld V)) es (fun i => lieBasis N (as i))) ≤
        ENNReal.ofReal Cv)
    {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) (e₁ : Link ℤ) {r R : ℕ}
    (t1 : (r : ℝ) ≤ Real.log (F.βs m) ^ 4) (t2 : r + 1 ≤ R) (hR : 0 < R)
    (t3 : Real.log (F.βs m) ^ 6 ≤ 2 * (R : ℝ) + 1) (t4 : 2 * (R : ℝ) + 1 ≤ Real.log (F.βs m) ^ DE)
    (t5 : 2 * R + 1 < (F.side (m + 1) : ℕ))
    (t6 : ((2 * R : ℕ) : ℝ) ≤ Real.log (F.βs (m + 1)) ^ D₀)
    (t7 : Real.log (F.βs m) ^ D ≤ Real.log (F.βs (m + 1)) ^ D₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (t8 : (F.βs m / F.βs (m + 1)) ^ ((1 : ℝ) / 2) * F.βs (m + 1) ^ (-D₀) < δ)
    (t9 : Real.log (F.βs m) ^ D + δ ≤ Real.log (F.βs m) ^ DE) :
    ∑' es : Fin j' → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) *
          ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ es) (fun i => lieBasis N (as i))‖ₑ ≤
      ENNReal.ofReal (k.TA N n D K.params.b * F.βs m ^ k.TP D *
        (Real.log (F.βs m) ^ D + 1) ^ (n + 3) * decay k.κT ((r : ℝ) + 1) (F.βs m)) +
      (((2 * r + 1) ^ 4 * 4) ^ j' : ℕ) * (ENNReal.ofReal ((1 + (r : ℝ)) ^ D) *
        (ENNReal.ofReal Cv + ENNReal.ofReal (k.KA N n K.params.b * F.βs m ^ k.KP *
          (Real.log (F.βs m) ^ D + 1) ^ (n + 3) * (δ + decay k.κ ((R : ℝ) - 1) (F.βs m))))) := by
  have hL0 : 0 ≤ Real.log (F.βs m) ^ D :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [(beta_ge hm1).1, (beta_ge hm1).2])) _
  rw [tsum_congr fun es => by rw [weight_split r D e₁ es, add_mul], ENNReal.tsum_add]
  refine add_le_add ?_ ?_
  · exact psi_tail k hy (Z := Z) hD (by positivity) (M := Real.log (F.βs m) ^ D + 1) (by linarith)
      (fun f => by linarith [hA f]) e₁ hj (fun i => lieBasis N (as i))
      (fun i => by rw [OrthonormalBasis.norm_eq_one])
  · simp_rw [ite_mul, zero_mul]
    refine near_sum_le e₁ r _ _ fun es hes => ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hD)) ?_
    · have : ((tupleDiam (Fin.cons e₁ es : Fin (j' + 1) → Link ℤ) : ℕ) : ℝ) ≤ r := by
        exact_mod_cast hes
      linarith
    · exact near_point k hy hc₁ χ₀ hDE X₀ hX₀ hAvg hSB hj as hOE hA e₁ es hes t1 t2 hR t3 t4 t5 t6 t7
        hδ0 hδ1 t8 t9

end Sums

end YMFlow.M2.Proofs.Comparison
