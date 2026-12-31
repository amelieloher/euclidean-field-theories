module

public import YMFlow.M2.Proofs.Polynomials.HalfMG
public import YMFlow.M2.Proofs.Polynomials.HalfAlg
public import YMFlow.M2.Proofs.Polynomials.CovMain
public import YMFlow.M2.Proofs.Polynomials.Kern
public import YMFlow.M2.Proofs.Polynomials.Meas

/-!
# Polynomials, helper: the bounds of Step 1 at the data

* (e.rvertex): `|𝓜_𝓡 f(A,B)| ≤ C β^{-u+ε}` at the fields with `|A|, |B| ≤ 2(log β)^{2D+7}` (`abs_MG_le` with
  `|f_{[e]}| ≤ F_e`, `Σ_e F_e ≤ C β^{ε/2}` and `|∂_{e'}𝓡| ≤ C β^{-u+ε/2}` from l.gaussaverage at a field);
* `|E f(JB+Z,B)| ≤ K β^{Dd} Σ|P|` for `|B| ≤ (log β)^D`;
* the argument `Φ_n(f)` of (e.halfway) and its measurability.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem continuous_polyFn {Lc Lf : ℕ+} (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) :
    Continuous (fun p : Field (Torus Lf) (Lie N) × Field (Torus Lc) (Lie N) =>
      M2.PolyBridge.polyFn P d p.1 p.2) :=
  continuous_polyEvalT _ _ fun x => by
    rcases x with x | x
    · exact (continuous_apply x).comp continuous_fst
    · exact (continuous_apply x).comp continuous_snd

/-- **(e.rvertex)**: `|𝓜_𝓡 f| ≤ C β^{-u+ε}` on the fields with `|A|, |B| ≤ 2(log β)^{2D+7}`, uniformly for the
local polynomials of degree at most `d` with locality norm at most `M`. -/
theorem rvertex (hGE : M2.GaussEquation.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K)
    (hPB : M2.PolyBridge.Stmt N) (hR : M2.Remainder.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D) (d : ℕ)
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ A₀ C : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Yset : Finset (Pt (Torus (F.side m))))
      (o' : Pt (Torus (F.side m))), A₀ ≤ F.βs m → Yset.Nonempty → Yset.card ≤ 3 →
      (∀ y ∈ Yset, (pdist y o' : ℝ) ≤ K.b * Real.log (F.βs m) ^ 4) →
      ∀ P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N, P.DegLE d →
      polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤ ENNReal.ofReal M →
      ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
        (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
        (∀ f, ‖B f‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
        |MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn P d) A B| ≤
          C * F.βs m ^ (-u + ε₁) := by
  obtain ⟨c₀, CΓ, hc₀, hCΓ, hdec⟩ := exists_decay classFact hFl hc Cj CW
  have hCΓ0 : 0 ≤ CΓ := by linarith
  obtain ⟨Cf, Cfar, A₁, hfe⟩ := fe_poly (D := D) hPB K.b d hν hc₀ (C₀ := CΓ) hM hD
  obtain ⟨CT, hCT⟩ := partT_pointwise hGA.2.1 c Cj q u CW CR (2 * D + 8) (by linarith) (ε₁ / 2)
    (half_pos hε₁)
  set RΓ := CΓ * (4 * YMFlow.Lib.LatticeSym.ptSum c₀)
  set k : ℝ := (Fintype.card (LieIdx N) : ℝ)
  refine ⟨max A₁ (Real.exp 2), max (Cf (ε₁ / 2)) 0 * (RΓ * (k * max CT 0)), ?_⟩
  intro W hW F m hm1 Yset o' hβ hY hY3 hYo P hP hPn A B hA hAρ hBρ
  set Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)
  set J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel
  set R := remainderR F m hm1.prev (W F m hm1.prev)
  set ρ := 2 * Real.log (F.βs m) ^ (2 * D + 7)
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  obtain ⟨hdΓ, hdJ⟩ := hdec (W F m hm1.prev 0) hW0 F m hm1
  have hβe : Real.exp 2 ≤ F.βs m := (le_max_right _ _).trans hβ
  have hβ0 : 0 < F.βs m := (Real.exp_pos 2).trans_le hβe
  have hL2 : 2 ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hβ0).2 hβe
  have hfe' := hfe (F.side (m + 1)) (F.side m) Γ J P Yset o' (F.βs m) (F.side_succ hm1) hS hsym hdΓ hdJ hP
    hPn hY hY3 hYo ((le_max_left _ _).trans hβ)
  have hsum := hfe'.1 (ε₁ / 2) (half_pos hε₁)
  have hfin : ∀ e : FreeT K.b (F.side m), FeSup K.b Γ J (M2.PolyBridge.polyFn P d) ρ e.1 ≠ ⊤ := fun e =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ e)).trans hsum)
  have hF0 : ∀ e : FreeT K.b (F.side m), ‖fBracket Γ J (M2.PolyBridge.polyFn P d) e.1 A B‖ ≤
      (FeSup K.b Γ J (M2.PolyBridge.polyFn P d) ρ e.1).toReal := by
    intro e
    have h1 : (‖fBracket Γ J (M2.PolyBridge.polyFn P d) e.1 A B‖₊ : ℝ≥0∞) ≤
        FeSup K.b Γ J (M2.PolyBridge.polyFn P d) ρ e.1 := by
      unfold FeSup
      exact le_iSup₂_of_le e.1 e.2 (le_iSup₂_of_le A hA (le_iSup₂_of_le B hAρ
        (le_iSup_of_le hBρ (le_max_left _ _))))
    have := ENNReal.toReal_mono (hfin e) h1
    simpa using this
  have hS1 : ∑ e : FreeT K.b (F.side m), (FeSup K.b Γ J (M2.PolyBridge.polyFn P d) ρ e.1).toReal ≤
      max (Cf (ε₁ / 2)) 0 * F.βs m ^ (ε₁ / 2) := by
    rw [← ENNReal.toReal_sum fun e _ => hfin e]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hsum.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [neg_zero, zero_add]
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
  have h := YMFlow.Lib.Poly.abs_MG_le (J := J) (f := M2.PolyBridge.polyFn P d) hΓt hΓt' (fun A' _ => R A') A B
    (Fe := fun e => (FeSup K.b Γ J (M2.PolyBridge.polyFn P d) ρ e).toReal) (by positivity) hF0 hQ hΓs
  refine h.trans ?_
  calc (∑ e : FreeT K.b (F.side m), (FeSup K.b Γ J (M2.PolyBridge.polyFn P d) ρ e.1).toReal) *
        (RΓ * (k * (max CT 0 * F.βs m ^ (-u + ε₁ / 2))))
      ≤ (max (Cf (ε₁ / 2)) 0 * F.βs m ^ (ε₁ / 2)) * (RΓ * (k * (max CT 0 * F.βs m ^ (-u + ε₁ / 2)))) :=
        mul_le_mul_of_nonneg_right hS1 (by positivity)
    _ = max (Cf (ε₁ / 2)) 0 * (RΓ * (k * max CT 0)) * (F.βs m ^ (ε₁ / 2) * F.βs m ^ (-u + ε₁ / 2)) := by ring
    _ = max (Cf (ε₁ / 2)) 0 * (RΓ * (k * max CT 0)) * F.βs m ^ (-u + ε₁) := by
        rw [← Real.rpow_add hβ0 (ε₁ / 2) (-u + ε₁ / 2)]
        congr 2
        ring

/-- `|E f(JB+Z,B)| ≤ K β^{Dd} Σ|P|` at the coarse fields with `|B| ≤ (log β)^D`. -/
theorem abs_Ef_le (hGE : M2.GaussEquation.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D) (d : ℕ) :
    ∃ KE : ℝ, 0 ≤ KE ∧ ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)), Real.exp 1 ≤ F.βs m →
      ∀ (P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N)
        (B : Field (Torus (F.side (m + 1))) (Lie N)), (∀ f, ‖B f‖ ≤ Real.log (F.βs m) ^ D) →
        |gaussExpT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (fun Z => M2.PolyBridge.polyFn P d
            (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B + Z) B)| ≤
          KE * F.βs m ^ (D * d) *
            ∑ a ∈ Finset.range (d + 1), ∑ s : Fin a → MSlot (Link (Torus (F.side m)))
              (Link (Torus (F.side (m + 1)))) N, |P a s| := by
  obtain ⟨c₀, CΓ, hc₀, hCΓ, hdec⟩ := exists_decay classFact hFl hc Cj CW
  have hCΓ0 : 0 ≤ CΓ := by linarith
  set R1 := max 1 (CΓ * (4 * YMFlow.Lib.LatticeSym.ptSum c₀))
  have hR1 : 1 ≤ R1 := le_max_left _ _
  set σ := Real.sqrt CΓ
  have hg := gam_nonneg d
  refine ⟨(1 + R1 + σ * gam d) ^ d, by positivity, fun W hW F m hm1 hL P B hB => ?_⟩
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  obtain ⟨hdΓ, hdJ⟩ := hdec (W F m hm1.prev 0) hW0 F m hm1
  have habsΓ := abs_le_of_decay hc₀ hdΓ
  have hβ0 : 0 < F.βs m := (Real.exp_pos 1).trans_le hL
  have hL1 : 1 ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hβ0).2 hL
  have hL0 : 0 ≤ Real.log (F.βs m) := by linarith
  have hLD : 1 ≤ Real.log (F.βs m) ^ D := Real.one_le_rpow hL1 hD
  have hrowJ : ∀ e, ∑ f, |jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e f| ≤ R1 :=
    fun e => (sum_abs_J_le_of_decay (F.side_succ hm1) hc₀ hCΓ0 hdJ e).trans (le_max_right _ _)
  have hρ0 : 0 ≤ R1 * Real.log (F.βs m) ^ D := by positivity
  have hJB := fun e => YMFlow.Lib.Poly.norm_applyJT_le
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B
    (Real.rpow_nonneg hL0 D) hB e (hrowJ e)
  have hBρ : ∀ f, ‖B f‖ ≤ R1 * Real.log (F.βs m) ^ D := fun f =>
    (hB f).trans (le_mul_of_one_le_left (Real.rpow_nonneg hL0 D) hR1)
  have hσ : ∀ i, Real.sqrt (covMatT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)) i i) ≤
      σ := fun i => Real.sqrt_le_sqrt (by
    simp only [covMatT, if_true]; exact (le_abs_self _).trans (habsΓ _ _))
  have h := abs_gaussExpT_polyFn_le hS (Real.sqrt_nonneg _) hσ P d hρ0 hJB hBρ
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hLβ : Real.log (F.βs m) ≤ F.βs m := (Real.log_le_sub_one_of_pos hβ0).trans (by linarith)
  have hLDβ : Real.log (F.βs m) ^ D ≤ F.βs m ^ D := Real.rpow_le_rpow hL0 hLβ hD
  have hσg : 0 ≤ σ * gam d := mul_nonneg (Real.sqrt_nonneg _) hg
  have hbase : 1 + R1 * Real.log (F.βs m) ^ D + σ * gam d ≤ (1 + R1 + σ * gam d) * F.βs m ^ D := by
    calc 1 + R1 * Real.log (F.βs m) ^ D + σ * gam d ≤ (1 + R1 + σ * gam d) * Real.log (F.βs m) ^ D := by
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + σ * gam d) (by linarith : (0 : ℝ) ≤ Real.log (F.βs m) ^ D - 1)]
      _ ≤ (1 + R1 + σ * gam d) * F.βs m ^ D := mul_le_mul_of_nonneg_left hLDβ (by linarith)
  calc (1 + R1 * Real.log (F.βs m) ^ D + σ * gam d) ^ d ≤ ((1 + R1 + σ * gam d) * F.βs m ^ D) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
    _ = (1 + R1 + σ * gam d) ^ d * F.βs m ^ (D * d) := by
        rw [mul_pow, ← Real.rpow_natCast (F.βs m ^ D), ← Real.rpow_mul hβ0.le]

end YMFlow.M2.Proofs.Polynomials
