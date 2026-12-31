module

public import YMFlow.M2.Proofs.Polynomials.S2Flow
public import YMFlow.M2.Proofs.Polynomials.HalfData

/-!
# Polynomials, helper (Step 2): `|𝓜_𝓡 𝓜_𝓡 f| ≤ C β^{-2u+ε}` at the bounded fields

As (e.rvertex) (`HalfData.rvertex`), with the sum of the `F_e` of `G = 𝓜_𝓡 f` (`S2Flow.prem_G`, at most
`C β^{-u+ε/2}`) in place of that of `f`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **`|𝓜_𝓡 G| ≤ C β^{-2u+ε}`** for `G = 𝓜_𝓡 f`, `f` local with locality norm at most one. -/
theorem rvertex2 (hGE : M2.GaussEquation.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K)
    (hR : M2.Remainder.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) (q : ℕ) {u : ℝ} (hu : 0 ≤ u) (CW : ℝ) (CR : ℝ → ℝ → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (d : ℕ) {ν : ℝ} (hν : 0 < ν) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ A₀ C : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Yset : Finset (Pt (Torus (F.side m))))
      (o' : Pt (Torus (F.side m))), A₀ ≤ F.βs m → Yset.Nonempty →
      (∀ y ∈ Yset, (pdist y o' : ℝ) ≤ K.b * Real.log (F.βs m) ^ 4) →
      ∀ P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N, P.DegLE d →
      polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤ ENNReal.ofReal 1 →
      ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
        (∀ f, ‖B f‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
        |MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A')
          (MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
            (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn P d)) A B| ≤
          C * F.βs m ^ (-(2 * u) + ε₁) := by
  obtain ⟨c₀, CΓ, hc₀, hCΓ, hdec⟩ := exists_decay classFact hFl hc Cj CW
  have hCΓ0 : 0 ≤ CΓ := by linarith
  obtain ⟨Cf, Cfar, A₁, hfe⟩ := prem_G hGE hGA hR hFl hc Cj q hu CW CR hD d hν
  obtain ⟨CT, hCT⟩ := partT_pointwise hGA.2.1 c Cj q u CW CR (2 * D + 8) (by linarith) (ε₁ / 2)
    (half_pos hε₁)
  set RΓ := CΓ * (4 * YMFlow.Lib.LatticeSym.ptSum c₀)
  set k : ℝ := (Fintype.card (LieIdx N) : ℝ)
  refine ⟨max A₁ (Real.exp 2), max (Cf (ε₁ / 2)) 0 * (RΓ * (k * max CT 0)), ?_⟩
  intro W hW F m hm1 Yset o' hβ hY hYo P hP hPn A B hA hAρ hBρ
  set Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
  set J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
  set R := remainderR F m hm1.prev (W F m hm1.prev)
  set ρ := 2 * Real.log (F.βs m) ^ (2 * D + 7)
  set G := MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d) with hG_def
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  obtain ⟨hdΓ, hdJ⟩ := hdec (W F m hm1.prev 0) hW0 F m hm1
  have hβe : Real.exp 2 ≤ F.βs m := (le_max_right _ _).trans hβ
  have hβ0 : 0 < F.βs m := (Real.exp_pos 2).trans_le hβe
  have hL2 : 2 ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hβ0).2 hβe
  have hfe' := hfe W hW F m hm1 Yset o' ((le_max_left _ _).trans hβ) hY hYo P hP hPn
  have hsum := hfe'.1 (ε₁ / 2) (half_pos hε₁)
  have hfin : ∀ e : FreeT K.b (F.side m), FeSup K.b Γ J G ρ e.1 ≠ ⊤ := fun e =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ e)).trans hsum)
  have hF0 : ∀ e : FreeT K.b (F.side m), ‖fBracket Γ J G e.1 A B‖ ≤
      (FeSup K.b Γ J G ρ e.1).toReal := by
    intro e
    have h1 : (‖fBracket Γ J G e.1 A B‖₊ : ℝ≥0∞) ≤
        FeSup K.b Γ J G ρ e.1 := by
      unfold FeSup
      exact le_iSup₂_of_le e.1 e.2 (le_iSup₂_of_le A hA (le_iSup₂_of_le B hAρ
        (le_iSup_of_le hBρ (le_max_left _ _))))
    have := ENNReal.toReal_mono (hfin e) h1
    simpa using this
  have hS1 : ∑ e : FreeT K.b (F.side m), (FeSup K.b Γ J G ρ e.1).toReal ≤
      max (Cf (ε₁ / 2)) 0 * F.βs m ^ (-u + ε₁ / 2) := by
    rw [← ENNReal.toReal_sum fun e _ => hfin e]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hsum.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)
  have hRc : ContDiff ℝ 6 R :=
    YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hR.2.2.2.2.2.2.2 q c Cj F m hm1.prev (W F m hm1.prev) 0).1
  have hRd : Differentiable ℝ R := hRc.differentiable (by norm_num)
  have hL1 : 1 ≤ Real.log (F.βs m) := by linarith
  have hAT : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ (2 * D + 8) := fun e => (hAρ e).trans (by
    rw [show 2 * D + 8 = (2 * D + 7) + 1 by ring, Real.rpow_add_one (by linarith)]
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (F.βs m)) (2 * D + 7)
    nlinarith)
  have hQ : ∀ e' : FreeT K.b (F.side m), ‖coordGrad (fun A' => R A') A e'.1‖ ≤
      k * (max CT 0 * F.βs m ^ (-u + ε₁ / 2)) := by
    intro e'
    have hT := hCT W hW F m hm1.prev A hAT 0 (by simp) e'.1
    have h2 : coordDerivMax (fun Xs => dirDeriv R A (Fin.cons e'.1 Fin.elim0 : Fin 1 → Link (Torus (F.side m))) Xs) ≤
        ENNReal.ofReal (max CT 0 * F.βs m ^ (-u + ε₁ / 2)) := by
      have h := (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0)).trans hT
      refine le_trans ?_ (h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _))))
      refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
        (tupleDiam (Fin.cons e'.1 Fin.elim0 : Fin 1 → Link (Torus (F.side m))) : ℝ))]) (by linarith))
    have h1 := enorm_coordGrad_le hRd A e'.1
    have h3 : ‖coordGrad R A e'.1‖ₑ ≤ ENNReal.ofReal (k * (max CT 0 * F.βs m ^ (-u + ε₁ / 2))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact h1.trans (mul_le_mul' le_rfl h2)
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have hΓs : ∀ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m), |Γ e.1 e'.1| ≤ RΓ := fun e =>
    (YMFlow.Lib.Series.sum_free_le (fun e' => |Γ e.1 e'|) (fun _ => abs_nonneg _)).trans
      (sum_abs_le_of_decay hc₀ hCΓ0 hdΓ e.1)
  have hRΓ : 0 ≤ RΓ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    (sum_abs_le_of_decay hc₀ hCΓ0 hdΓ ((0, 0) : Link (Torus (F.side m))))
  have hΓt : ∀ e e', inTreeT K.b e → Γ e e' = 0 := fun e e' he =>
    gammaT_tree K.params _ _ _ e e' he
  have hΓt' : ∀ e e', inTreeT K.b e' → Γ e e' = 0 := fun e e' he => by
    rw [show Γ e e' = Γ e' e from hsym e e']; exact gammaT_tree K.params _ _ _ e' e he
  have h := YMFlow.Lib.Poly.abs_MG_le (J := J) (f := G) hΓt hΓt' (fun A' _ => R A') A B
    (Fe := fun e => (FeSup K.b Γ J G ρ e).toReal) (by positivity) hF0 hQ hΓs
  refine h.trans ?_
  calc (∑ e : FreeT K.b (F.side m), (FeSup K.b Γ J G ρ e.1).toReal) *
        (RΓ * (k * (max CT 0 * F.βs m ^ (-u + ε₁ / 2))))
      ≤ (max (Cf (ε₁ / 2)) 0 * F.βs m ^ (-u + ε₁ / 2)) * (RΓ * (k * (max CT 0 * F.βs m ^ (-u + ε₁ / 2)))) :=
        mul_le_mul_of_nonneg_right hS1 (by positivity)
    _ = max (Cf (ε₁ / 2)) 0 * (RΓ * (k * max CT 0)) * (F.βs m ^ (-u + ε₁ / 2) * F.βs m ^ (-u + ε₁ / 2)) := by ring
    _ = max (Cf (ε₁ / 2)) 0 * (RΓ * (k * max CT 0)) * F.βs m ^ (-(2 * u) + ε₁) := by
        rw [← Real.rpow_add hβ0 (-u + ε₁ / 2) (-u + ε₁ / 2)]
        congr 2
        ring

end YMFlow.M2.Proofs.Polynomials
