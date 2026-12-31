module

public import YMFlow.M3.Proofs.Annulus.MainLines

/-!
# l.annulus, helper: the small leading terms and the continuum lines (B:982, B:988, B:996)

The leading integral `∫ lead g x M M'` of a function of the class `BdR ORg e k` supported in `ORg` is
`O(R^{e+2}(log R)^k|M||M'|)` (`int_lead_le`). Hence the leading terms of the pieces in which a vertex contributes its
coefficient of `tʲ`, `j ≥ 1`, are `O(R⁻²(log R)³)` (`leadP_low`), and replacing the line data by data which differ
by `BdT OL (-4) 1` (the remainders of l.kernels (i) and l.insert) changes the leading terms by `O(R⁻²(log R)³)`
(`leadP_sub`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ}

/-- The leading integral of a function of the class `BdR ORg e k` supported in `ORg`. -/
lemma int_lead_le {g : ℝ → Sp3 → ℝ} {e : ℤ} {k : ℕ} (hg : BdR ORg e k g)
    (hs : ∀ R, 32 ≤ R → tsupport (g R) ⊆ ORg R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R → ∀ M M' : Fin 3 → Dir → ℝ,
      |∫ x, lead (g R) x M M'| ≤ C * (R ^ e * Real.log R ^ k) * R ^ 2 * (‖M‖ * ‖M'‖) := by
  obtain ⟨C, hC0, hb⟩ := hg
  refine ⟨18 ^ 4 * C, by positivity, fun R hR M M' => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨-, hd⟩ := (hb R hR).global (BdR.inv_nonneg' hR) (hs R hR)
  have hsupp : ∀ p : Sp3, 9 * R < ‖p.1‖ → g R p = 0 := fun p hp => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := (hs R hR h).2.1
    linarith [YMFlow.Lib.Poly.norm_le_enorm4 p.1]
  have hRk : 0 ≤ R ^ e * Real.log R ^ k := BdR.rk_nonneg hR e k
  have hB : ∀ x, |lead (g R) x M M'| ≤ C * (R ^ e * Real.log R ^ k) * R⁻¹ ^ 2 * (‖M‖ * ‖M'‖) := fun x =>
    (abs_lead_le x M M').trans (mul_le_mul_of_nonneg_right (hd _ 2 (by norm_num)) (by positivity))
  have hI := int_bound (ρ := 9 * R) (by linarith) (fun x hx => lead_supp hsupp hx M M') hB
  refine hI.trans (le_of_eq ?_)
  field_simp
  ring

/-- The first moments are bounded. -/
lemma norm_Mo_le {c₀ : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c₀ Cj} {X : Lie N} {c A : ℝ} (hW : WgtFacts W X c A)
    (δ : D3) (α : Fin 3 → LieIdx N) (n : Fin 3) : ‖Mo W X δ α n‖ ≤ A := by
  obtain ⟨-, -, hs, hA, -⟩ := hW δ α n
  refine (tsum_of_norm_bounded hs.hasSum fun s => ?_).trans hA
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖offE δ s‖ ≤ (1 + ‖offE δ s‖) ^ 3 := by
    have h0 := norm_nonneg (offE δ s)
    nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ 1 + ‖offE δ s‖) 3,
      sq_nonneg ‖offE δ s‖]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

variable {χ : ℝ → ℝ} {ψ : ℝ → (Dir → ℝ) → ℝ} {X : Lie N}

lemma tsupport_gF' (hχ : IsCutoff χ) {F : LineData N} (q r : Fin 3 → LieIdx N) (n : Fin 3) :
    ∀ R, 32 ≤ R → tsupport (gF χ ψ X F q r n R) ⊆ ORg R := fun R hR =>
  tsupport_gF hχ (by linarith) q r n

/-- **The leading terms with a vertex at the order `tʲ`, `j ≥ 1`.** -/
lemma leadP_low {c₀ : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c₀ Cj} {F : LineDataD N} {c A : ℝ}
    (hχ : IsCutoff χ) (hW : WgtFacts W X c A) (hψ : BdR (OA (1 / 9) 9) 0 0 ψ)
    (hF : ∀ i i' b γ ρ, BdT OL (-2) 1 (fun R w => F i i' b R w γ ρ)) (q r : Fin 3 → LieIdx N)
    (k : Fin 3 × Fin 3 × Fin 3) (hk : (k.2.2 : ℕ) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R → |leadP χ ψ W X F q r k R| ≤ C * R⁻¹ * Real.log R ^ 3 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (norm_Mo_le hW (0, 0, 0) q 0)
  have hd := fun δ : D3 × D3 => int_lead_le (bdR_gF hχ hψ (X := X) (F := Fd F δ) (fun b γ ρ => hF _ _ b γ ρ) q r k.2.2)
    (tsupport_gF' hχ q r k.2.2)
  choose Cf hCf0 hCf using hd
  refine ⟨∑ δ, Cf δ * A * A, Finset.sum_nonneg fun δ _ => by have := hCf0 δ; positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  unfold leadP
  split_ifs
  swap
  · rw [abs_zero]; exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun δ _ => by have := hCf0 δ; positivity)
      (inv_nonneg.2 hR0.le)) (pow_nonneg hl 3)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun δ _ => ?_)
  refine (hCf δ R hR _ _).trans ?_
  have hM := norm_Mo_le hW δ.1 q k.1
  have hM' := norm_Mo_le hW δ.2 r k.2.1
  have hz : R ^ (-6 + 2 * ((k.2.2 : ℕ) : ℤ)) * R ^ 2 ≤ R⁻¹ := by
    have h1 : -6 + 2 * ((k.2.2 : ℕ) : ℤ) ≤ -4 := by omega
    calc R ^ (-6 + 2 * ((k.2.2 : ℕ) : ℤ)) * R ^ 2 ≤ R ^ (-4 : ℤ) * R ^ 2 :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by linarith) h1) (by positivity)
      _ = R⁻¹ * R⁻¹ := by rw [zpow_neg]; field_simp
      _ ≤ R⁻¹ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith)) (by positivity)
      _ = R⁻¹ := mul_one _
  have h0 := hCf0 δ
  calc Cf δ * (R ^ (-6 + 2 * ((k.2.2 : ℕ) : ℤ)) * Real.log R ^ 3) * R ^ 2 * (‖Mo W X δ.1 q k.1‖ * ‖Mo W X δ.2 r k.2.1‖)
      = Cf δ * (R ^ (-6 + 2 * ((k.2.2 : ℕ) : ℤ)) * R ^ 2) * Real.log R ^ 3 *
        (‖Mo W X δ.1 q k.1‖ * ‖Mo W X δ.2 r k.2.1‖) := by ring
    _ ≤ Cf δ * R⁻¹ * Real.log R ^ 3 * (A * A) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz h0) (pow_nonneg hl 3))
          (mul_le_mul hM hM' (norm_nonneg _) hA) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (mul_nonneg h0 (inv_nonneg.2 hR0.le)) (pow_nonneg hl 3))
    _ = Cf δ * A * A * R⁻¹ * Real.log R ^ 3 := by ring

/-! ## The continuum lines -/

/-- `Π_b(A_b + D_b) - Π_bA_b` with `A_b` of `BdT (-2) 0` and `D_b` of `BdT (-4) 1` has `BdT (-8) 3`. -/
lemma bdT_prod_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : ℝ → Set E}
    {A D : Fin 3 → ℝ → E → T3} (hA : ∀ b, BdT O (-2) 0 (A b)) (hD : ∀ b, BdT O (-4) 1 (D b)) :
    BdT O (-8) 3 (fun R p => ∏ b, (A b R p + D b R p) - ∏ b, A b R p) := by
  have hAD : ∀ b, BdT O (-2) 1 (fun R p => A b R p + D b R p) := fun b =>
    ((hA b).mono le_rfl zero_le_one).add ((hD b).mono (by norm_num) le_rfl)
  have t1 := ((hD 0).mul ((hAD 1).mul (hAD 2))).mono (e' := -8) (k' := 3) (by norm_num) (by norm_num)
  have t2 := ((hA 0).mul ((hD 1).mul (hAD 2))).mono (e' := -8) (k' := 3) (by norm_num) (by norm_num)
  have t3 := ((hA 0).mul ((hA 1).mul (hD 2))).mono (e' := -8) (k' := 3) (by norm_num) (by norm_num)
  refine ((t1.add t2).add t3).congr fun R _ p _ => ?_
  simp only [Fin.prod_univ_three]
  ring

variable {c₀ : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c₀ Cj}

/-- The difference of the smooth functions of two line data. -/
lemma bdR_gF_sub (hχ : IsCutoff χ) (hψ : BdR (OA (1 / 9) 9) 0 0 ψ) {F FA : LineData N}
    (hFA : ∀ b γ ρ, BdT OL (-2) 0 (fun R w => FA b R w γ ρ))
    (hD : ∀ b γ ρ, BdT OL (-4) 1 (fun R w => F b R w γ ρ - FA b R w γ ρ)) (q r : Fin 3 → LieIdx N) (n : Fin 3) :
    BdR ORg (-8 + 2 * (n : ℕ)) 3 (fun R p => gF χ ψ X F q r n R p - gF χ ψ X FA q r n R p) := by
  have hA : ∀ b, BdT ORg (-2) 0 (fun R p => ∑ γ, phT X b (q b) γ p * FA b R (legMap b p) γ (r b)) := fun b => by
    refine BdT.sum _ isOpen_ORg' fun γ _ => ?_
    have := (bdT_phT X b (q b) γ).mul (bdT_leg (hFA b γ (r b)) b)
    simpa using this
  have hDb : ∀ b, BdT ORg (-4) 1 (fun R p => ∑ γ, phT X b (q b) γ p *
      (F b R (legMap b p) γ (r b) - FA b R (legMap b p) γ (r b))) := fun b => by
    refine BdT.sum _ isOpen_ORg' fun γ _ => ?_
    have := (bdT_phT X b (q b) γ).mul (bdT_leg (hD b γ (r b)) b)
    simpa using this
  have hP := bdT_prod_sub hA hDb n
  have := ((bdR_cutF hχ).mul (bdR_fstORg hψ)).mul hP
  refine ((this.of_eq (by ring)).of_eqk (by ring)).congr fun R _ p _ => ?_
  simp only [gF, gL]
  have e : ∀ b, ∑ γ, phT X b (q b) γ p * F b R (legMap b p) γ (r b) =
      ∑ γ, phT X b (q b) γ p * FA b R (legMap b p) γ (r b) + ∑ γ, phT X b (q b) γ p *
        (F b R (legMap b p) γ (r b) - FA b R (legMap b p) γ (r b)) := fun b => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by ring
  simp only [e]
  rw [YMFlow.Lib.Ward.T3.sub_apply]
  ring

/-- **The continuum lines**: line data which differ by `BdT OL (-4) 1` change the leading terms by
`O(R⁻²(log R)³)`. -/
lemma leadP_sub {F FA : LineDataD N} {c A : ℝ} (hχ : IsCutoff χ) (hW : WgtFacts W X c A)
    (hψ : BdR (OA (1 / 9) 9) 0 0 ψ)
    (hFA : ∀ i i' b γ ρ, BdT OL (-2) 0 (fun R w => FA i i' b R w γ ρ))
    (hD : ∀ i i' b γ ρ, BdT OL (-4) 1 (fun R w => F i i' b R w γ ρ - FA i i' b R w γ ρ))
    (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R →
      |leadP χ ψ W X F q r k R - leadP χ ψ W X FA q r k R| ≤ C * R⁻¹ * Real.log R ^ 3 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (norm_Mo_le hW (0, 0, 0) q 0)
  have hF : ∀ i i' b γ ρ, BdT OL (-2) 1 (fun R w => F i i' b R w γ ρ) := fun i i' b γ ρ =>
    (((hFA i i' b γ ρ).mono le_rfl zero_le_one).add ((hD i i' b γ ρ).mono (by norm_num) le_rfl)).congr
      fun R _ w _ => by ring
  have hd := fun δ : D3 × D3 => int_lead_le (bdR_gF_sub hχ hψ (X := X) (F := Fd F δ) (FA := Fd FA δ)
    (fun b γ ρ => hFA _ _ b γ ρ) (fun b γ ρ => hD _ _ b γ ρ) q r k.2.2)
    (fun R hR => (tsupport_sub _ _).trans (union_subset (tsupport_gF' hχ q r k.2.2 R hR)
      (tsupport_gF' hχ q r k.2.2 R hR)))
  choose Cf hCf0 hCf using hd
  have hg := fun (F' : LineDataD N) (hF' : ∀ i i' b γ ρ, BdT OL (-2) 1 (fun R w => F' i i' b R w γ ρ))
    (δ : D3 × D3) => gF_global hχ hψ (X := X) (F := Fd F' δ) (fun b γ ρ => hF' _ _ b γ ρ) q r k.2.2
  have hFA' : ∀ i i' b γ ρ, BdT OL (-2) 1 (fun R w => FA i i' b R w γ ρ) := fun i i' b γ ρ =>
    (hFA i i' b γ ρ).mono le_rfl zero_le_one
  refine ⟨∑ δ, Cf δ * A * A, Finset.sum_nonneg fun δ _ => by have := hCf0 δ; positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  unfold leadP
  split_ifs
  swap
  · rw [sub_zero, abs_zero]; exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun δ _ => by
      have := hCf0 δ; positivity) (inv_nonneg.2 hR0.le)) (pow_nonneg hl 3)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun δ _ => ?_)
  obtain ⟨C1, -, h1⟩ := hg F hF δ
  obtain ⟨C2, -, h2⟩ := hg FA hFA' δ
  obtain ⟨c1, s1, -, -⟩ := h1 R hR
  obtain ⟨c2, s2, -, -⟩ := h2 R hR
  have hl1 : ∀ x, lead (fun p => gF χ ψ X (Fd F δ) q r k.2.2 R p - gF χ ψ X (Fd FA δ) q r k.2.2 R p) x
      (Mo W X δ.1 q k.1) (Mo W X δ.2 r k.2.1) = lead (gF χ ψ X (Fd F δ) q r k.2.2 R) x (Mo W X δ.1 q k.1)
        (Mo W X δ.2 r k.2.1) - lead (gF χ ψ X (Fd FA δ) q r k.2.2 R) x (Mo W X δ.1 q k.1) (Mo W X δ.2 r k.2.1) := by
    intro x
    simp only [lead]
    rw [show (fun p => gF χ ψ X (Fd F δ) q r k.2.2 R p - gF χ ψ X (Fd FA δ) q r k.2.2 R p) =
      gF χ ψ X (Fd F δ) q r k.2.2 R - gF χ ψ X (Fd FA δ) q r k.2.2 R from rfl,
      iteratedFDeriv_sub_apply (c1.of_le (by norm_num)).contDiffAt (c2.of_le (by norm_num)).contDiffAt]
    rfl
  have i1 := integrable_of_supp (cont_lead c1 (Mo W X δ.1 q k.1) (Mo W X δ.2 r k.2.1))
    (fun x hx => lead_supp s1 hx _ _)
  have i2 := integrable_of_supp (cont_lead c2 (Mo W X δ.1 q k.1) (Mo W X δ.2 r k.2.1))
    (fun x hx => lead_supp s2 hx _ _)
  rw [← integral_sub i1 i2]
  simp only [← hl1]
  refine (hCf δ R hR _ _).trans ?_
  have hM := norm_Mo_le hW δ.1 q k.1
  have hM' := norm_Mo_le hW δ.2 r k.2.1
  have hz : R ^ (-8 + 2 * ((k.2.2 : ℕ) : ℤ)) * R ^ 2 ≤ R⁻¹ := by
    have h1 : -8 + 2 * ((k.2.2 : ℕ) : ℤ) ≤ -4 := by have := k.2.2.isLt; omega
    calc R ^ (-8 + 2 * ((k.2.2 : ℕ) : ℤ)) * R ^ 2 ≤ R ^ (-4 : ℤ) * R ^ 2 :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by linarith) h1) (by positivity)
      _ = R⁻¹ * R⁻¹ := by rw [zpow_neg]; field_simp
      _ ≤ R⁻¹ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith)) (by positivity)
      _ = R⁻¹ := mul_one _
  have h0 := hCf0 δ
  calc Cf δ * (R ^ (-8 + 2 * ((k.2.2 : ℕ) : ℤ)) * Real.log R ^ 3) * R ^ 2 *
        (‖Mo W X δ.1 q k.1‖ * ‖Mo W X δ.2 r k.2.1‖)
      = Cf δ * (R ^ (-8 + 2 * ((k.2.2 : ℕ) : ℤ)) * R ^ 2) * Real.log R ^ 3 *
        (‖Mo W X δ.1 q k.1‖ * ‖Mo W X δ.2 r k.2.1‖) := by ring
    _ ≤ Cf δ * R⁻¹ * Real.log R ^ 3 * (A * A) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz h0) (pow_nonneg hl 3))
          (mul_le_mul hM hM' (norm_nonneg _) hA) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (mul_nonneg h0 (inv_nonneg.2 hR0.le)) (pow_nonneg hl 3))
    _ = Cf δ * A * A * R⁻¹ * Real.log R ^ 3 := by ring

end YMFlow.M3.Proofs.Annulus
