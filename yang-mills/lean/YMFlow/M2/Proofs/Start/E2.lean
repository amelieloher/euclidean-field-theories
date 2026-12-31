module

public import YMFlow.M2.Proofs.Start.WData

/-!
# l.start: the `E`-terms of `S̄_{m+1}` at the scale `β_m^{-1/2}`

The `E`-terms of `S̄_{m+1}(exp(sA))` at `s = β_m^{-1/2}` are those of `𝓡_{m+1}` at the field `λA`,
`λ = (β_{m+1}/β_m)^{1/2} ≤ 1` (`sbar_E_eq`); their second derivatives at `0` are `λ²` times those of the
`E`-block of `𝓡_{m+1}`, bounded by `EBlockBounds K 1` at the level `m + 1`, and `β_{m+1} ≥ c β_m`
(`βs_lower`). This is the hypothesis `hE2` of `ktilde`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `β_{m+1} ≥ 3/(3 + 2κ log b) β_m`. -/
theorem βs_lower (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) :
    3 / (3 + 2 * kappa N * Real.log K.b) * F.βs m ≤ F.βs (m + 1) := by
  have h := (abs_le.1 (F.rough m hm1)).1
  have hk : 0 ≤ kappa N := by unfold kappa; positivity
  have hl : 0 ≤ Real.log K.b :=
    Real.log_nonneg (by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b))
  have hε := K.ε_le
  have h3 : 3 ≤ F.βs (m + 1) := (F.adm (m + 1) hm1).three_le
  have hKb : 0 ≤ 2 * kappa N * Real.log K.b := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 : F.βs m - F.βs (m + 1) ≤ 2 * kappa N * Real.log K.b := by nlinarith [mul_nonneg hk hl]
  nlinarith [mul_nonneg hKb (by linarith : (0 : ℝ) ≤ F.βs (m + 1) - 3)]

/-- The `E`-terms of `S̄_m(exp(sA))` are those of `𝓡_m` at `(s/β_m^{-1/2}) A`. -/
theorem sbar_E_eq (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ) {q : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    (W : Fin (q + 1) → LocalAction N c Cj)
    (i : (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
      (Link (Torus (F.side m)) × Pt ℤ)) :
    F.sbarTerm m hm s (Sum.inr i) =
      fun A => F.remTerm m hm q W (Sum.inr (Sum.inl i)) ((s / F.βs m ^ (-(1 : ℝ) / 2)) • A) := by
  have h0 : F.βs m ^ (-(1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by have := (F.adm m hm).three_le; linarith) _).ne'
  obtain ⟨⟨σ, X⟩, e₀, y⟩ := i
  funext A
  simp only [Flow.sbarTerm, Flow.remTerm, smul_smul, mul_div_cancel₀ s h0]

/-- **The hypothesis `hE2` of `ktilde`** from the bounds of the `E`-block at the level `m + 1`. -/
theorem e2_of_EB (hNo : Normal.Stmt N ε K) (hRem : M2.Remainder.Stmt N ε K) (hEB : EBlockBounds K 1) :
    ∀ δ : ℝ, 0 < δ → ∃ CE : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (e : Link ℤ)
      (a : LieIdx N), ∑' fs : Fin 1 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e fs : Fin 2 → Link ℤ) : ℝ)) ^ (4 : ℝ)) *
          ENNReal.ofReal |∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr i)) 0
            (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| ≤
        ENNReal.ofReal (CE * F.βs m ^ (-(1 : ℝ) / 2 + δ)) := by
  intro δ hδ
  set η : ℝ := min δ (1 / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηδ : η ≤ δ := min_le_left _ _
  obtain ⟨CE, hCE⟩ := hEB 4 (by norm_num) η hη0
  obtain ⟨cR, CR', -, -, hEFall⟩ := hRem.2.2.2.2.2.2.1 0 K.c (nC hNo)
  set c0 : ℝ := 3 / (3 + 2 * kappa N * Real.log K.b) with hc0
  have hk : 0 ≤ kappa N := by unfold kappa; positivity
  have hl : 0 ≤ Real.log K.b :=
    Real.log_nonneg (by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b))
  have hc00 : 0 < c0 := by positivity
  refine ⟨|CE| * c0 ^ (-1 + η), fun F m hm1 e a => ?_⟩
  obtain ⟨YE, BE, hYE, -, -, -, hZE⟩ := hCE 0 K.c (nC hNo) F (m + 1) hm1 (wtData hNo F (m + 1) hm1)
  have hEF := hEFall F (m + 1) hm1 (wtData hNo F (m + 1) hm1)
  have hβ3 : 3 ≤ F.βs m := (F.adm m hm1.prev).three_le
  have hβ3' : 3 ≤ F.βs (m + 1) := (F.adm (m + 1) hm1).three_le
  have hβle := YMFlow.Lib.OneStep.beta_succ_le F hm1
  set lam : ℝ := F.βs m ^ (-(1 : ℝ) / 2) / F.βs (m + 1) ^ (-(1 : ℝ) / 2) with hlam
  have hlam2 : |lam ^ 2| ≤ 1 := by
    have hs : F.βs m ^ (-(1 : ℝ) / 2) ≤ F.βs (m + 1) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hβle (by norm_num)
    have hs0 : 0 < F.βs m ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : lam ≤ 1 := (div_le_one (lt_of_lt_of_le hs0 hs)).2 hs
    have h0 : 0 ≤ lam := by positivity
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hpt : ∀ fs : Fin 1 → Link ℤ,
      ENNReal.ofReal |∑' i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr i)) 0
        (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a)| ≤
      coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm (m + 1) hm1 0 (wtData hNo F (m + 1) hm1)
        (Sum.inr (Sum.inl i))) 0 (Fin.cons e fs : Fin 2 → Link ℤ) Xs) := by
    intro fs
    have h1 : ∀ i, dirDeriv (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) (Sum.inr i)) 0
        (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a) =
        lam ^ 2 * dirDeriv (F.remTerm (m + 1) hm1 0 (wtData hNo F (m + 1) hm1) (Sum.inr (Sum.inl i))) 0
          (Fin.cons e fs : Fin 2 → Link ℤ) (fun _ => lieBasis N a) := fun i => by
      rw [sbar_E_eq F (m + 1) hm1 _ (wtData hNo F (m + 1) hm1) i, dirDeriv_comp_smul,
        dirDeriv_smul_dirs (hYE i) (hEF.1 _) (by norm_num)]
    simp only [h1]
    rw [tsum_mul_left, abs_mul]
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) hlam2)) ?_
    rw [← Real.enorm_eq_ofReal_abs]
    exact YMFlow.Lib.Gaussian.le_coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm (m + 1) hm1 0 (wtData hNo F (m + 1) hm1)
      (Sum.inr (Sum.inl i))) 0 (Fin.cons e fs : Fin 2 → Link ℤ) Xs) fun _ => a
  refine (ENNReal.tsum_le_tsum fun fs => mul_le_mul' le_rfl (hpt fs)).trans ((hZE e).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have hx : -1 + η ≤ 0 := by linarith
  have hlow : c0 * F.βs m ≤ F.βs (m + 1) := βs_lower F hm1
  calc CE * F.βs (m + 1) ^ (-1 + η) ≤ |CE| * F.βs (m + 1) ^ (-1 + η) := by
        gcongr; exact le_abs_self _
    _ ≤ |CE| * (c0 * F.βs m) ^ (-1 + η) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hlow hx) (abs_nonneg _)
    _ = |CE| * c0 ^ (-1 + η) * F.βs m ^ (-1 + η) := by
        rw [Real.mul_rpow hc00.le (by linarith)]; ring
    _ ≤ |CE| * c0 ^ (-1 + η) * F.βs m ^ (-(1 : ℝ) / 2 + δ) := by
        gcongr
        · linarith
        · linarith

theorem eBlock_mono {u u' : ℝ} (hu : u' ≤ u) (hEB : EBlockBounds K u) : EBlockBounds K u' := by
  intro D hD η hη
  obtain ⟨CE, hCE⟩ := hEB D hD η hη
  refine ⟨|CE|, fun q c' Cj' F m hm W => ?_⟩
  obtain ⟨YE, BE, h1, h2, h3, h4, h5⟩ := hCE q c' Cj' F m hm W
  have hβ : 1 ≤ F.βs m := by have := (F.adm m hm).three_le; linarith
  have hle : ENNReal.ofReal (CE * F.βs m ^ (-u + η)) ≤ ENNReal.ofReal (|CE| * F.βs m ^ (-u' + η)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self _)
      (Real.rpow_le_rpow_of_exponent_le hβ (by linarith)) (by positivity) (abs_nonneg _))
  exact ⟨YE, BE, h1, h2, h3, fun e₁ => (h4 e₁).trans hle, fun e₁ => (h5 e₁).trans hle⟩

/-- **l.start from the bounds of the `E`-block** (`EBlockBounds K 1`). -/
theorem start_of_EB (hNo : Normal.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) (hSt : Stability.Stmt N ε K)
    (hCmp : M2.Comparison.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K) (hRem : M2.Remainder.Stmt N ε K)
    (H : HaarChart N) (hEB : EBlockBounds K 1) : M2.Start.Stmt N ε K := by
  obtain ⟨CR, hData⟩ := wt_data hNo hRem hEB
  exact start_of_E hNo hFl hSt hCmp hGA hRem H hData (e2_of_EB hNo hRem hEB)
    (eBlock_mono (by norm_num) hEB)

end YMFlow.M2.Proofs.Start
