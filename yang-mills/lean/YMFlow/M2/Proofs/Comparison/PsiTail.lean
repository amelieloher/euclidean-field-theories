module

public import YMFlow.M2.Proofs.Comparison.PsiLip
import YMFlow.Lib.Misc.XU1

/-!
# p.comparison: the far tuples (Step 1 of the proof)

`psi_tail`: at a field with `|B| ≤ M`, the sum over the tuples `e, e_2, …` of diameter at least `ρ` of
`(1 + diam)^D` times the derivative of `Ψ` in unit directions is at most
`TA β^TP M^{n+3} exp(-κ_T ρ/(1 + (log β)²))`, part by part: layer cake for `S̄_{m+1}` (`far_family`), the
decay of `K'` (`quad_tail`), of `G'` (`poly_tail`), and of `J` with layer cake at the fine level for `𝓡`
(`gauss_tail`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The weight of the far tuples in the norm (e.norm). -/
def farW {j' : ℕ} (ρ D : ℝ) (e : Link ℤ) (es : Fin j' → Link ℤ) : ℝ≥0∞ :=
  if ρ ≤ (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ) then
    ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) else 0

theorem farW_eq {j' : ℕ} (ρ D : ℝ) (e : Link ℤ) (es : Fin j' → Link ℤ) :
    farW ρ D e es = if ρ ≤ (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ) then
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) else 0 := by
  rw [farW]

theorem farW_zero {j' : ℕ} {D : ℝ} (e : Link ℤ) (es : Fin j' → Link ℤ) :
    farW 0 D e es = ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) := by
  unfold farW; rw [if_pos (Nat.cast_nonneg _)]

namespace Cst

variable (k : Cst)

/-- The rate of the tail bound. -/
def κT : ℝ := min (min (k.cS / 8) (k.cF / 2)) (min (k.νG / 2) (min k.cR k.cJ / 8))

/-- The power of `β` in the tail bound. -/
def TP (D : ℝ) : ℝ := D + k.CS + k.CR + 1

theorem κT_pos : 0 < k.κT := by
  have := k.hcS; have := k.hcF; have := k.hνG; have := k.hcR; have := k.hcJ
  unfold κT
  simp only [lt_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by positivity⟩

theorem κT_le_cS : k.κT ≤ k.cS / 8 := (min_le_left _ _).trans (min_le_left _ _)
theorem κT_le_cF : k.κT ≤ k.cF / 2 := (min_le_left _ _).trans (min_le_right _ _)
theorem κT_le_νG : k.κT ≤ k.νG / 2 := (min_le_right _ _).trans (min_le_left _ _)
theorem κT_le_RJ : k.κT ≤ min k.cR k.cJ / 8 := (min_le_right _ _).trans (min_le_right _ _)

theorem TP_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ k.TP D := by
  have := k.hCS; have := k.hCR; unfold TP; linarith

end Cst

theorem rpow_le_TP {k : Cst} {β a D : ℝ} (hβ : 1 ≤ β) (ha : a ≤ k.TP D) : β ^ a ≤ β ^ k.TP D :=
  Real.rpow_le_rpow_of_exponent_le hβ ha

section Parts

variable (k : Cst) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
  {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N} {n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}

/-- The constant of the tail of `S̄_{m+1}`. -/
def Cst.TS (k : Cst) (D : ℝ) : ℝ :=
  (40 * D / k.cS) ^ D * Real.exp k.cS * (k.CS * (1 + 10 / k.cS))

/-- The tail of `S̄_{m+1}`. -/
theorem tailS (hy : Hyp k F m hm1 W H n P) {D ρ M : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hM : 1 ≤ M)
    (B : Field ℤ (Lie N)) (e : Link ℤ) {j' : ℕ} (hj : j' < 3) (Xs : Fin (j' + 1) → Lie N)
    (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' es : Fin j' → Link ℤ, farW ρ D e es *
        ‖∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (k.TS D * F.βs m ^ k.TP D * M ^ (n + 3) * decay k.κT ρ (F.βs m)) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hβ1 : 1 ≤ F.βs m := by linarith
  have hβ0 : 0 < F.βs (m + 1) := by linarith
  calc ∑' es : Fin j' → Link ℤ, farW ρ D e es *
        ‖∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B (Fin.cons e es) Xs‖ₑ
      ≤ ∑' es : Fin j' → Link ℤ, ∑' i, farW ρ D e es *
          dirDerivSup (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B
            (Fin.cons e es : Fin (j' + 1) → Link ℤ) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i =>
          enorm_dirDeriv_le_sup (hy.hS.1 i) (by omega) B _ Xs hXs)
    _ ≤ _ := far_family hy.hS k.hcS k.hCS hβ0 B e (by omega) hD
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hcS := k.hcS
        have hCS := k.hCS
        set L' := 1 + Real.log (F.βs (m + 1)) ^ 2 with hL'
        have hL'1 : 1 ≤ L' := by nlinarith [sq_nonneg (Real.log (F.βs (m + 1)))]
        have hL'5 : L' ≤ 5 * F.βs m := (one_add_log_sq_le (by linarith)).trans (by linarith)
        have h1 : (8 * D * L' / k.cS) ^ D ≤ (40 * D / k.cS) ^ D * F.βs m ^ D := by
          rw [← Real.mul_rpow (by positivity) (by linarith)]
          refine Real.rpow_le_rpow (by positivity) ?_ hD
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hcS]
          nlinarith
        have h2 : 1 + 2 * L' / k.cS ≤ F.βs m * (1 + 10 / k.cS) := by
          have : 2 * L' / k.cS ≤ F.βs m * (10 / k.cS) := by
            rw [div_le_iff₀ hcS, mul_assoc, div_mul_cancel₀ _ hcS.ne']; linarith
          nlinarith
        have h3 : F.βs (m + 1) ^ k.CS ≤ F.βs m ^ k.CS := Real.rpow_le_rpow (by linarith) hββ hCS.le
        have h4 : Real.exp (-(k.cS * ρ) / (8 * L')) ≤ decay k.κT ρ (F.βs m) := by
          have := exp_le_decay (c := k.cS / 8) (ρ := ρ) k.κT_pos.le k.κT_le_cS hρ (by linarith) hββ
          have e8 : -(k.cS * ρ) / (8 * L') = -(k.cS / 8 * ρ) / (1 + Real.log (F.βs (m + 1)) ^ 2) := by
            rw [hL']; field_simp
          rw [e8]; exact this
        have h5 : F.βs m ^ D * F.βs m ^ k.CS * F.βs m ≤ F.βs m ^ k.TP D := by
          rw [← Real.rpow_add (by linarith), ← Real.rpow_add_one (by linarith)]
          exact rpow_le_TP hβ1 (by unfold Cst.TP; linarith [k.hCR])
        have hM1 : 1 ≤ M ^ (n + 3) := one_le_pow_M hM _
        have hD0 := decay_pos k.κT ρ (F.βs m)
        have hp0 : 0 ≤ F.βs m ^ D := Real.rpow_nonneg (by linarith) _
        have hq0 : 0 ≤ F.βs (m + 1) ^ k.CS := Real.rpow_nonneg (by linarith) _
        have hr0 : 0 ≤ F.βs m ^ k.CS := Real.rpow_nonneg (by linarith) _
        calc (8 * D * L' / k.cS) ^ D * Real.exp k.cS * (k.CS * F.βs (m + 1) ^ k.CS *
              (1 + 2 * L' / k.cS)) * Real.exp (-(k.cS * ρ) / (8 * L'))
            ≤ ((40 * D / k.cS) ^ D * F.βs m ^ D) * Real.exp k.cS * (k.CS * F.βs m ^ k.CS *
              (F.βs m * (1 + 10 / k.cS))) * decay k.κT ρ (F.βs m) := by
              gcongr
          _ = k.TS D * (F.βs m ^ D * F.βs m ^ k.CS * F.βs m) * decay k.κT ρ (F.βs m) := by
              unfold Cst.TS; ring
          _ ≤ k.TS D * F.βs m ^ k.TP D * M ^ (n + 3) * decay k.κT ρ (F.βs m) := by
              have hTS : 0 ≤ k.TS D := by unfold Cst.TS; positivity
              rw [mul_assoc (k.TS D) (F.βs m ^ k.TP D)]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (h5.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) hM1)) hTS) hD0.le

/-- The constant of the tail of the quadratic part. -/
def Cst.TQ (k : Cst) (D : ℝ) : ℝ := 4 * k.CF * (1 + (2 * D / k.cF) ^ D * Real.exp k.cF)

/-- The tail of the quadratic part. -/
theorem tailQ (hy : Hyp k F m hm1 W H n P) {D ρ M : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hM : 1 ≤ M)
    {B : Field ℤ (Lie N)} (hB : ∀ f, ‖B f‖ ≤ M) (e : Link ℤ) {j' : ℕ} (hj : j' < 3)
    (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' es : Fin j' → Link ℤ, farW ρ D e es *
        ‖(1 / 2) * quadDeriv ((W 0).kernel.prime K.params) B (j' + 1) (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (k.TQ D * F.βs m ^ k.TP D * M ^ (n + 3) * decay k.κT ρ (F.βs m)) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hβ1 : 1 ≤ F.βs m := by linarith
  have hq := quad_tail k.hcF k.hCF hy.hK' hB (by linarith) hD hρ e hj Xs hXs
  refine le_trans (ENNReal.tsum_le_tsum fun es => ?_) (hq.trans ?_)
  · unfold farW
    gcongr
    rw [enorm_mul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  · refine ENNReal.ofReal_le_ofReal ?_
    have hCF := k.hCF
    have hcF := k.hcF
    have h4 : Real.exp (-(k.cF / 2 * ρ)) ≤ decay k.κT ρ (F.βs m) :=
      exp_le_decay' k.κT_pos.le k.κT_le_cF hρ
    have hM1 : 1 ≤ M ^ (n + 3) := one_le_pow_M hM _
    have hM' : M ≤ M ^ (n + 3) := le_self_pow₀ hM (by omega)
    have hT : 1 ≤ F.βs m ^ k.TP D :=
      Real.one_le_rpow hβ1 (by unfold Cst.TP; linarith [k.hCS, k.hCR])
    have hA : 0 ≤ 1 + (2 * D / k.cF) ^ D * Real.exp k.cF := by positivity
    have hD0 := decay_pos k.κT ρ (F.βs m)
    calc 2 * k.CF * (M + 1) * (1 + (2 * D / k.cF) ^ D * Real.exp k.cF) * Real.exp (-(k.cF / 2 * ρ))
        ≤ 2 * k.CF * (2 * M ^ (n + 3)) * (1 + (2 * D / k.cF) ^ D * Real.exp k.cF) *
            decay k.κT ρ (F.βs m) := by
          gcongr; linarith
      _ ≤ 4 * k.CF * (1 + (2 * D / k.cF) ^ D * Real.exp k.cF) * (F.βs m ^ k.TP D * M ^ (n + 3)) *
            decay k.κT ρ (F.βs m) := by
          rw [show 2 * k.CF * (2 * M ^ (n + 3)) * (1 + (2 * D / k.cF) ^ D * Real.exp k.cF) *
            decay k.κT ρ (F.βs m) = 4 * k.CF * (1 + (2 * D / k.cF) ^ D * Real.exp k.cF) *
            M ^ (n + 3) * decay k.κT ρ (F.βs m) by ring]
          gcongr
          exact le_mul_of_one_le_left (by positivity) hT
      _ = _ := by unfold Cst.TQ; ring

/-- The polynomial part by the derivatives of the polynomials of the degrees of each weight. -/
theorem enorm_P_le (β : ℝ) (hβ : 1 ≤ β) {l : ℕ} (B : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) :
    ‖∑ j ∈ Finset.Icc 1 n, β ^ (-(j : ℝ) / 2) *
        PjDerivZ K H q (W 0).kernel (actionForms W) j B es Xs‖ₑ ≤
      ∑ j ∈ Finset.Icc 1 n, ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0),
        ‖(heatOut (gammaZ K (W 0).kernel) (jZ K (W 0).kernel) (seedZ K H q (actionForms W)) j d).polyDeriv
          B es Xs‖ₑ := by
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [enorm_mul]
  have h1 : ‖β ^ (-(j : ℝ) / 2)‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos hβ (by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith))
  refine (mul_le_of_le_one_left zero_le h1).trans ?_
  unfold PjDerivZ
  exact enorm_sum_le _ _

/-- The constant of the tail of the polynomial part. -/
def Cst.TPP (k : Cst) (N n : ℕ) (D : ℝ) : ℝ :=
  ((n : ℝ) + 2) ^ 2 * ((2 * D / k.νG) ^ D * Real.exp (k.νG / 2)) *
    (((Fintype.card (LieIdx N) : ℝ) + 1) ^ (n + 2) * k.CG)

/-- The tail of the polynomial part. -/
theorem tailP (hy : Hyp k F m hm1 W H n P) {D ρ M : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hM : 1 ≤ M)
    {B : Field ℤ (Lie N)} (hB : ∀ f, ‖B f‖ ≤ M) (e : Link ℤ) {j' : ℕ}
    (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' es : Fin j' → Link ℤ, farW ρ D e es *
        ‖∑ j ∈ Finset.Icc 1 n, F.βs m ^ (-(j : ℝ) / 2) *
          PjDerivZ K H q (W 0).kernel (actionForms W) j B (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (k.TPP N n D * F.βs m ^ k.TP D * M ^ (n + 3) * decay k.κT ρ (F.βs m)) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hβ1 : 1 ≤ F.βs m := by linarith
  set cl : ℝ := (Fintype.card (LieIdx N) : ℝ) with hcl
  have hcl0 : 0 ≤ cl := Nat.cast_nonneg _
  have hCG := k.hCG
  have hν := k.hνG
  set T : ℝ := (2 * D / k.νG) ^ D * Real.exp (k.νG / 2) * decay k.κT ρ (F.βs m) * M ^ (n + 2) *
    ((cl + 1) ^ (n + 2) * k.CG) with hT
  have hT0 : 0 ≤ T := by have := decay_pos k.κT ρ (F.βs m); positivity
  calc ∑' es : Fin j' → Link ℤ, farW ρ D e es *
        ‖∑ j ∈ Finset.Icc 1 n, F.βs m ^ (-(j : ℝ) / 2) *
          PjDerivZ K H q (W 0).kernel (actionForms W) j B (Fin.cons e es) Xs‖ₑ
      ≤ ∑' es : Fin j' → Link ℤ, ∑ j ∈ Finset.Icc 1 n,
          ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0), farW ρ D e es *
          ‖(heatOut (gammaZ K (W 0).kernel) (jZ K (W 0).kernel) (seedZ K H q (actionForms W)) j
            d).polyDeriv B (Fin.cons e es) Xs‖ₑ := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        simp_rw [← Finset.mul_sum]
        gcongr
        exact enorm_P_le (F.βs m) hβ1 B _ Xs
    _ = ∑ j ∈ Finset.Icc 1 n,
          ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0),
          ∑' es : Fin j' → Link ℤ, farW ρ D e es *
          ‖(heatOut (gammaZ K (W 0).kernel) (jZ K (W 0).kernel) (seedZ K H q (actionForms W)) j
            d).polyDeriv B (Fin.cons e es) Xs‖ₑ := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    _ ≤ ∑ j ∈ Finset.Icc 1 n,
          ∑ d ∈ (Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0), ENNReal.ofReal T := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun d hd => ?_
        have hjn := Finset.mem_Icc.1 hj
        obtain ⟨hd1, hd2, hdb⟩ := mem_degs hd
        have hw := hy.hG ((j + 2 - d) / 2) d hd1 (by rw [badDeg_iff] at hdb; omega)
          (by rw [badDeg_iff] at hdb; omega)
        rw [gprimeZ_eq H q _ _ hjn.1 hd1 hdb] at hw
        refine (poly_tail _ hν hw hB hM hD e Xs hXs (ρ := ρ)).trans ?_
        have hcard : ((Fintype.card (Fin d → LieIdx N) : ℕ) : ℝ≥0∞) ≤
            ENNReal.ofReal ((cl + 1) ^ (n + 2)) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          have hc : ((Fintype.card (Fin d → LieIdx N) : ℕ) : ℝ) = cl ^ d := by rw [hcl]; simp
          rw [hc]
          calc cl ^ d ≤ (cl + 1) ^ d := pow_le_pow_left₀ hcl0 (by linarith) d
            _ ≤ (cl + 1) ^ (n + 2) := pow_le_pow_right₀ (by linarith) (by omega)
        have hD0 := decay_pos k.κT ρ (F.βs m)
        have h4 : Real.exp (-(k.νG / 2 * ρ)) ≤ decay k.κT ρ (F.βs m) :=
          exp_le_decay' k.κT_pos.le k.κT_le_νG hρ
        have hMd : M ^ d ≤ M ^ (n + 2) := pow_le_pow_right₀ hM (by omega)
        have hA0 : 0 ≤ (2 * D / k.νG) ^ D * Real.exp (k.νG / 2) := by positivity
        have hreal : (2 * D / k.νG) ^ D * Real.exp (k.νG / 2) * Real.exp (-(k.νG / 2 * ρ)) * M ^ d ≤
            (2 * D / k.νG) ^ D * Real.exp (k.νG / 2) * decay k.κT ρ (F.βs m) * M ^ (n + 2) := by
          gcongr
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) (mul_le_mul' hcard le_rfl)).trans
          (le_of_eq ?_)
        rw [hT, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∑ j ∈ Finset.Icc 1 n, ENNReal.ofReal (((n : ℝ) + 2) * T) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine card_mul_ofReal_le ?_ hT0
        have := card_degs_le j
        have : ((((Finset.Icc 1 (j + 2)).filter (fun d => (j + 2 - d) % 2 = 0)).card : ℕ) : ℝ) ≤
            (j : ℝ) + 2 := by exact_mod_cast this
        have : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hj).2
        linarith
    _ ≤ ENNReal.ofReal (((n : ℝ) + 2) * (((n : ℝ) + 2) * T)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        exact card_mul_ofReal_le (by linarith) (by positivity)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hTP : 1 ≤ F.βs m ^ k.TP D :=
          Real.one_le_rpow hβ1 (by unfold Cst.TP; linarith [k.hCS, k.hCR])
        have hMp : M ^ (n + 2) ≤ M ^ (n + 3) := pow_le_pow_right₀ hM (by omega)
        have hD0 := decay_pos k.κT ρ (F.βs m)
        have hA : 0 ≤ (2 * D / k.νG) ^ D * Real.exp (k.νG / 2) := by positivity
        rw [hT]
        unfold Cst.TPP
        have hM2 : 0 ≤ M ^ (n + 2) := by positivity
        calc ((n : ℝ) + 2) * (((n : ℝ) + 2) * ((2 * D / k.νG) ^ D * Real.exp (k.νG / 2) *
              decay k.κT ρ (F.βs m) * M ^ (n + 2) * ((cl + 1) ^ (n + 2) * k.CG)))
            = ((n : ℝ) + 2) ^ 2 * ((2 * D / k.νG) ^ D * Real.exp (k.νG / 2)) *
                ((cl + 1) ^ (n + 2) * k.CG) * (1 * M ^ (n + 2)) * decay k.κT ρ (F.βs m) := by ring
          _ ≤ ((n : ℝ) + 2) ^ 2 * ((2 * D / k.νG) ^ D * Real.exp (k.νG / 2)) *
                ((cl + 1) ^ (n + 2) * k.CG) * (F.βs m ^ k.TP D * M ^ (n + 3)) *
                decay k.κT ρ (F.βs m) := by
              gcongr
          _ = _ := by ring

/-- The constant of the tail of `𝓡`. -/
def Cst.TR (k : Cst) (D : ℝ) (b : ℕ) : ℝ :=
  (40 * D / min k.cR k.cJ) ^ D * Real.exp (min k.cR k.cJ / 8) *
    ((k.CJ * (Real.exp (k.cJ / 2 * b) * YMFlow.Lib.Series.Sρ (k.cJ / 2)) + 1) ^ 2 *
      ((k.CJ * YMFlow.Lib.Series.Sρ (k.cJ / 2)) *
        (k.CR * Real.exp (min k.cR k.cJ / 4) * (1 + 10 / k.cR))))

/-- The far weight by an exponential weight (`far_weight_le`). -/
theorem farW_le_exp {j' : ℕ} {ρ D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 < κ) (e : Link ℤ)
    (es : Fin j' → Link ℤ) :
    farW ρ D e es ≤ ENNReal.ofReal ((D / κ) ^ D * Real.exp κ * Real.exp (-(κ * ρ))) *
      ENNReal.ofReal (Real.exp (2 * κ * tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ))) := by
  unfold farW
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((far_weight_le (Nat.cast_nonneg _) hD hκ h).trans
      (le_of_eq (by ring)))
  · exact zero_le

/-- The tail of `𝓡`. -/
theorem tailR (hy : Hyp k F m hm1 W H n P) {D ρ M : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hM : 1 ≤ M)
    (B : Field ℤ (Lie N)) (e : Link ℤ) {j' : ℕ} (hj : j' < 3)
    (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' es : Fin j' → Link ℤ, farW ρ D e es *
        ‖∑' p : F.RemIdx m q × (Fin (j' + 1) → Link ℤ),
          remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B (Fin.cons e es) Xs p.1 p.2‖ₑ ≤
      ENNReal.ofReal (k.TR D K.params.b * F.βs m ^ k.TP D * M ^ (n + 3) * decay k.κT ρ (F.βs m)) := by
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  have hβ1 : 1 ≤ F.βs m := by linarith
  have hβ0 : 0 < F.βs m := by linarith
  haveI := hy.hP
  have hb : 1 ≤ K.params.b := by have := K.three_le_b; exact (by omega : 1 ≤ K.b)
  have hcR := k.hcR
  have hcJ := k.hcJ
  have hCR := k.hCR
  have hCJ := k.hCJ
  set L2 := 1 + Real.log (F.βs m) ^ 2 with hL2
  have hL21 : 1 ≤ L2 := by nlinarith [sq_nonneg (Real.log (F.βs m))]
  set mn := min k.cR k.cJ with hmn
  have hmn0 : 0 < mn := lt_min hcR hcJ
  set κ := mn / (8 * L2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκR : 2 * (2 * κ) ≤ k.cR / (2 * (1 + Real.log (F.βs m) ^ 2)) := by
    rw [← hL2, hκ]
    rw [show 2 * (2 * (mn / (8 * L2))) = mn / (2 * L2) by field_simp; ring]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hκJ : 2 * (2 * κ) ≤ k.cJ / 2 := by
    rw [hκ, show 2 * (2 * (mn / (8 * L2))) = mn / (2 * L2) by field_simp; ring]
    calc mn / (2 * L2) ≤ mn / 2 := div_le_div_of_nonneg_left hmn0.le (by norm_num) (by linarith)
      _ ≤ k.cJ / 2 := by linarith [min_le_right k.cR k.cJ]
  have hg := gauss_tail hy.hR hcR hCR hβ0 P Z ((W 0).kernel.jmap K.params) hb hcJ hy.hJ B e
    (by omega : j' < 6) (by positivity : 0 ≤ 2 * κ) hκR hκJ Xs hXs
  set A := (D / κ) ^ D * Real.exp κ * Real.exp (-(κ * ρ)) with hA
  have hA0 : 0 ≤ A := by positivity
  calc ∑' es : Fin j' → Link ℤ, farW ρ D e es *
        ‖∑' p : F.RemIdx m q × (Fin (j' + 1) → Link ℤ),
          remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B (Fin.cons e es) Xs p.1 p.2‖ₑ
      ≤ ∑' es : Fin j' → Link ℤ, ENNReal.ofReal A *
          (ENNReal.ofReal (Real.exp (2 * κ * tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ))) *
          ∑' p : F.RemIdx m q × (Fin (j' + 1) → Link ℤ),
            ‖remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B (Fin.cons e es) Xs
              p.1 p.2‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [← mul_assoc]
        exact mul_le_mul' (farW_le_exp hD hκ0 e es) enorm_tsum_le_tsum_enorm
    _ = ENNReal.ofReal A * ∑' es : Fin j' → Link ℤ,
          ENNReal.ofReal (Real.exp (2 * κ * tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ))) *
          ∑' p : F.RemIdx m q × (Fin (j' + 1) → Link ℤ),
            ‖remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B (Fin.cons e es) Xs
              p.1 p.2‖ₑ := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal A * ((ENNReal.ofReal k.CJ * ENNReal.ofReal (Real.exp (k.cJ / 2 * K.params.b) *
          YMFlow.Lib.Series.Sρ (k.cJ / 2))) ^ j' *
          ((ENNReal.ofReal k.CJ * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (k.cJ / 2))) *
          ENNReal.ofReal (k.CR * F.βs m ^ k.CR * Real.exp (2 * κ) *
            (1 + 2 * (1 + Real.log (F.βs m) ^ 2) / k.cR)))) := by
        gcongr
        exact hg
    _ ≤ _ := by
        have hS0 := Lib.Misc.Sρ_nonneg (half_pos hcJ)
        set a := k.CJ * YMFlow.Lib.Series.Sρ (k.cJ / 2) with ha
        set B₀ := k.CJ * (Real.exp (k.cJ / 2 * K.params.b) * YMFlow.Lib.Series.Sρ (k.cJ / 2))
          with hB₀
        have ha0 : 0 ≤ a := by positivity
        have hB0 : 0 ≤ B₀ := by positivity
        set X := k.CR * F.βs m ^ k.CR * Real.exp (2 * κ) * (1 + 2 * (1 + Real.log (F.βs m) ^ 2) / k.cR)
          with hX
        have hX0 : 0 ≤ X := by positivity
        rw [← ENNReal.ofReal_mul hCJ, ← ENNReal.ofReal_mul hCJ, ← ENNReal.ofReal_pow hB0,
          ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hA0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hL25 : L2 ≤ 5 * F.βs m := one_add_log_sq_le hβ1
        have hκ8 : κ ≤ mn / 8 := div_le_div_of_nonneg_left hmn0.le (by norm_num) (by linarith)
        have h1 : (D / κ) ^ D ≤ (40 * D / mn) ^ D * F.βs m ^ D := by
          rw [← Real.mul_rpow (by positivity) hβ0.le]
          refine Real.rpow_le_rpow (by positivity) ?_ hD
          rw [hκ, div_div_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hmn0]
          nlinarith
        have h2 : Real.exp κ ≤ Real.exp (mn / 8) := Real.exp_le_exp.2 hκ8
        have h3 : Real.exp (-(κ * ρ)) ≤ decay k.κT ρ (F.βs m) := by
          have := exp_le_decay (c := mn / 8) (ρ := ρ) k.κT_pos.le k.κT_le_RJ hρ hβ1 le_rfl
          rw [show -(κ * ρ) = -(mn / 8 * ρ) / (1 + Real.log (F.βs m) ^ 2) by
            rw [hκ, ← hL2]; field_simp]
          exact this
        have h4 : B₀ ^ j' ≤ (B₀ + 1) ^ 2 :=
          (pow_le_pow_left₀ hB0 (by linarith) j').trans (pow_le_pow_right₀ (by linarith) (by omega))
        have h5 : X ≤ k.CR * Real.exp (mn / 4) * (1 + 10 / k.cR) * F.βs m ^ (k.CR + 1) := by
          rw [hX, ← hL2, Real.rpow_add hβ0, Real.rpow_one]
          have e1 : Real.exp (2 * κ) ≤ Real.exp (mn / 4) := Real.exp_le_exp.2 (by linarith)
          have e2 : 1 + 2 * L2 / k.cR ≤ F.βs m * (1 + 10 / k.cR) := by
            have : 2 * L2 / k.cR ≤ F.βs m * (10 / k.cR) := by
              rw [div_le_iff₀ hcR, mul_assoc, div_mul_cancel₀ _ hcR.ne']; linarith
            nlinarith
          have hp0 : 0 ≤ F.βs m ^ k.CR := Real.rpow_nonneg hβ0.le _
          calc k.CR * F.βs m ^ k.CR * Real.exp (2 * κ) * (1 + 2 * L2 / k.cR)
              ≤ k.CR * F.βs m ^ k.CR * Real.exp (mn / 4) * (F.βs m * (1 + 10 / k.cR)) := by
                gcongr
            _ = _ := by ring
        have h6 : F.βs m ^ D * F.βs m ^ (k.CR + 1) ≤ F.βs m ^ k.TP D * M ^ (n + 3) := by
          rw [← Real.rpow_add hβ0]
          exact (rpow_le_TP hβ1 (by unfold Cst.TP; linarith [k.hCS])).trans
            (le_mul_of_one_le_right (Real.rpow_nonneg hβ0.le _) (one_le_pow_M hM _))
        have hD0 := decay_pos k.κT ρ (F.βs m)
        have hq0 : 0 ≤ (40 * D / mn) ^ D := by positivity
        have hp0 : 0 ≤ F.βs m ^ D := Real.rpow_nonneg hβ0.le _
        calc A * (B₀ ^ j' * (a * X))
            ≤ ((40 * D / mn) ^ D * F.βs m ^ D * Real.exp (mn / 8) * decay k.κT ρ (F.βs m)) *
                ((B₀ + 1) ^ 2 * (a * (k.CR * Real.exp (mn / 4) * (1 + 10 / k.cR) *
                  F.βs m ^ (k.CR + 1)))) := by
              rw [hA]
              gcongr
          _ = k.TR D K.params.b * (F.βs m ^ D * F.βs m ^ (k.CR + 1)) * decay k.κT ρ (F.βs m) := by
              unfold Cst.TR; rw [← hmn, ← ha, ← hB₀]; ring
          _ ≤ k.TR D K.params.b * (F.βs m ^ k.TP D * M ^ (n + 3)) * decay k.κT ρ (F.βs m) := by
              have hTR : 0 ≤ k.TR D K.params.b := by unfold Cst.TR; rw [← hmn]; positivity
              gcongr
          _ = _ := by ring

/-- The constant of the tail bound. -/
def Cst.TA (k : Cst) (N n : ℕ) (D : ℝ) (b : ℕ) : ℝ := k.TS D + k.TQ D + k.TPP N n D + k.TR D b

/-- **The far tuples** (Step 1 of the proof). -/
theorem psi_tail (hy : Hyp k F m hm1 W H n P) {D ρ M : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hM : 1 ≤ M)
    {B : Field ℤ (Lie N)} (hB : ∀ f, ‖B f‖ ≤ M) (e : Link ℤ) {j' : ℕ} (hj : j' < 3)
    (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' es : Fin j' → Link ℤ, farW ρ D e es * ‖PsiDerivZ F m hm1 W H n P Z B (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal (k.TA N n D K.params.b * F.βs m ^ k.TP D * M ^ (n + 3) *
        decay k.κT ρ (F.βs m)) := by
  have hS := tailS k hy hD hρ hM B e hj Xs hXs (n := n)
  have hQ := tailQ k hy hD hρ hM hB e hj Xs hXs
  have hPp := tailP k hy hD hρ hM hB e Xs hXs
  have hR := tailR k hy hD hρ hM B e hj Xs hXs (Z := Z)
  obtain ⟨hβ3, hββ⟩ := beta_ge hm1
  set G := F.βs m ^ k.TP D * M ^ (n + 3) * decay k.κT ρ (F.βs m) with hG
  have hG0 : 0 ≤ G := by
    have := decay_pos k.κT ρ (F.βs m)
    have : 0 ≤ F.βs m ^ k.TP D := Real.rpow_nonneg (by linarith) _
    positivity
  have r : ∀ x : ℝ, x * F.βs m ^ k.TP D * M ^ (n + 3) * decay k.κT ρ (F.βs m) = x * G :=
    fun x => by rw [hG]; ring
  rw [r] at hS hQ hPp hR
  rw [r, show k.TA N n D K.params.b * G = k.TS D * G + k.TQ D * G + k.TPP N n D * G +
    k.TR D K.params.b * G by unfold Cst.TA; ring]
  have h0 : 0 ≤ k.TS D := by unfold Cst.TS; have := k.hcS; have := k.hCS; positivity
  have h1 : 0 ≤ k.TQ D := by unfold Cst.TQ; have := k.hcF; have := k.hCF; positivity
  have h2 : 0 ≤ k.TPP N n D := by unfold Cst.TPP; have := k.hνG; have := k.hCG; positivity
  have h3 : 0 ≤ k.TR D K.params.b := by
    unfold Cst.TR
    have := k.hcR; have := k.hcJ; have := k.hCR; have := k.hCJ
    have := Lib.Misc.Sρ_nonneg (half_pos k.hcJ); have := lt_min k.hcR k.hcJ
    positivity
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (ENNReal.tsum_le_tsum fun es => mul_le_mul' le_rfl (enorm_sub4_le _ _ _ _)) ?_
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add]
  exact add_le_add (add_le_add (add_le_add hS hQ) hPp) hR

end Parts

end YMFlow.M2.Proofs.Comparison
