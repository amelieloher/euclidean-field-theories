module

public import YMFlow.M1.Proofs.Kcompare.Wmvt
import YMFlow.Lib.Taylor.Taylor03

/-!
# Kcompare, helper: the second derivative of `B' ↦ β_{m+1} W̃_{m+1}(V(B'))` (Step 3(c),(d))

With `s = β_m^{-1/2}`, `s' = β_{m+1}^{-1/2}`, `λ = s/s'` and a logarithm `logW` of `SU(N)`:
`ι(exp(sB')) = exp(s'(w₀ + M B'))` with `(M B')_e = λB'_e` on the links of `P` and
`w₀ = s'⁻¹ log W` on the others. The second derivative is `λ² D²φ(w₀ + MB)`, `φ = phiW (m+1)`;
it is compared with `λ² D²φ(MB)` by (e.everyfield) (`far_compare`) and with `λ² D²φ(0)` by the mean
value bound (`mvt_flat`), and `D²φ(0) = K̃_{m+1}^Λ⟨·,·⟩` (`hess_phi`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `(M B')_e = λ B'_e` on the links of `P`, `0` on the others. -/
def mP {L : ℕ+} (P : Link (Torus L) → Prop) [DecidablePred P] (lam : ℝ) :
    Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B e => if P e then lam • B e else 0
      map_add' := fun B B' => by
        funext e; by_cases h : P e <;> simp [h, smul_add]
      map_smul' := fun c B => by
        funext e; by_cases h : P e <;> simp [h, smul_comm c lam] }

theorem mP_apply {L : ℕ+} (P : Link (Torus L) → Prop) [DecidablePred P] (lam : ℝ)
    (B : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    mP P lam B e = if P e then lam • B e else 0 := rfl

theorem mP_atLink {L : ℕ+} (P : Link (Torus L) → Prop) [DecidablePred P] (lam : ℝ)
    {e : Link (Torus L)} (he : P e) (X : Lie N) : mP P lam (atLink e X) = lam • atLink e X := by
  funext g
  rw [mP_apply]
  by_cases hg : g = e
  · subst hg; simp [he]
  · by_cases hP : P g <;> simp [hP, atLink, hg]

/-- The second derivative of `B' ↦ β_{m+1} W̃_{m+1}(ι(exp(sB')))`. -/
theorem w_part (hPR : PerRule.Stmt N) (hKF : KForm.Stmt N ε K) (hN : Normal.Stmt N ε K)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (d : Decomp (Torus (F.side (m + 1))) N)
    (hT : Data.TorusTermwise d (phiW F (m + 1) hm1)) {c' C' : ℝ}
    (hEv : EveryFieldAt c' C' (F.βs (m + 1)) d) {Cdw : ℝ}
    (hDW : ∀ (y : Field (Torus (F.side (m + 1))) (Lie N)) (e₁ : Link (Torus (F.side (m + 1))))
      (Xs : Fin 3 → Lie N), (∀ i, ‖Xs i‖ ≤ 1) → ∑ es : Fin 2 → Link (Torus (F.side (m + 1))),
        |dirDeriv (phiW F (m + 1) hm1) y (Fin.cons e₁ es : Fin 3 → Link (Torus (F.side (m + 1)))) Xs| ≤ Cdw)
    (logW : SU N → Lie N) (hlogW : ∀ V, expSU (logW V) = V)
    (P : Link (Torus (F.side (m + 1))) → Prop) [DecidablePred P]
    (W : Field (Torus (F.side (m + 1))) (SU N)) (e₁ e₂ : Link (Torus (F.side (m + 1))))
    (h1 : P e₁) (h2 : P e₂) (X₁ X₂ : Lie N) (hX₁ : ‖X₁‖ ≤ 1) (hX₂ : ‖X₂‖ ≤ 1)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) {ρ : ℝ} (hB : ∀ e, P e → ‖B e‖ ≤ ρ) (hρ : 0 ≤ ρ)
    {R : ℝ} (hR : 0 ≤ R) (hfar : ∀ g, ¬ P g → R ≤ (ldist e₁ g : ℝ)) :
    ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ => F.βs (m + 1) * F.Wt (m + 1) hm1 (iotaV P W
      (expField (F.βs m ^ (-(1 / 2 : ℝ)) • (B + ∑ i, t i • atLink (![e₁, e₂] i) (![X₁, X₂] i)))))) 0 ∧
    |dirDeriv (fun B' => F.βs (m + 1) * F.Wt (m + 1) hm1 (iotaV P W
        (expField (F.βs m ^ (-(1 / 2 : ℝ)) • B')))) B ![e₁, e₂] ![X₁, X₂] -
      F.βs (m + 1) / F.βs m *
        (perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂ * inner ℝ X₁ X₂)| ≤
      F.βs (m + 1) / F.βs m * (2 * max (C' * F.βs (m + 1) ^ C' *
          Real.exp (-(c' * R) / (1 + Real.log (F.βs (m + 1)) ^ 2))) 0 +
        (Module.finrank ℝ (Lie N) : ℝ) *
          (F.βs m ^ (-(1 / 2 : ℝ)) / F.βs (m + 1) ^ (-(1 / 2 : ℝ)) * ρ) * Cdw) := by
  classical
  set α := F.βs m with hα
  set β := F.βs (m + 1) with hβ
  have hα0 : 0 < α := by have := (F.adm m hm1.prev).three_le; linarith
  have hβ0 : 0 < β := by have := (F.adm (m + 1) hm1).three_le; linarith
  set s := α ^ (-(1 / 2 : ℝ)) with hs
  set s' := β ^ (-(1 / 2 : ℝ)) with hs'
  have hs'0 : 0 < s' := Real.rpow_pos_of_pos hβ0 _
  have hs0 : 0 < s := Real.rpow_pos_of_pos hα0 _
  set lam := s / s' with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set w₀ : Field (Torus (F.side (m + 1))) (Lie N) := fun e => if P e then 0 else s'⁻¹ • logW (W e)
    with hw₀
  set M := mP (N := N) P lam with hM
  set φ := phiW F (m + 1) hm1 with hφ
  have hφc6 : ContDiff ℝ 6 φ := Lib.Taylor.contDiff_of_smoothSlices hT.2.1
  have hφc3 : ContDiff ℝ 3 φ := hφc6.of_le (by norm_num)
  have hφc2 : ContDiff ℝ 2 φ := hφc6.of_le (by norm_num)
  -- the function as `φ ∘ (w₀ + M ·)`
  have hfun : (fun B' => β * F.Wt (m + 1) hm1 (iotaV P W (expField (s • B')))) =
      fun B' => φ (w₀ + M B') := by
    funext B'
    simp only [hφ, phiW, ← hβ, ← hs']
    congr 2
    funext e
    simp only [iotaV, expField, Pi.smul_apply, Pi.add_apply, hw₀, hM, mP_apply]
    by_cases hP : P e
    · simp only [hP, if_true, zero_add, smul_smul]
      congr 2
      rw [hlam]; field_simp
    · simp only [hP, if_false, add_zero, smul_smul, mul_inv_cancel₀ hs'0.ne', one_smul, hlogW]
  refine ⟨?_, ?_⟩
  · have e1 : (fun t : Fin 2 → ℝ => β * F.Wt (m + 1) hm1 (iotaV P W
        (expField (s • (B + ∑ i, t i • atLink (![e₁, e₂] i) (![X₁, X₂] i)))))) =
        fun t => φ (w₀ + M (B + ∑ i, t i • atLink (![e₁, e₂] i) (![X₁, X₂] i))) := by
      funext t
      exact congrFun hfun _
    rw [e1]
    refine (hφc2.comp ?_).contDiffAt
    exact contDiff_const.add (M.contDiff.comp (contDiff_const.add (ContDiff.sum fun i _ =>
      (contDiff_apply ℝ ℝ i).smul contDiff_const)))
  -- the derivative is `λ² D²φ(w₀ + MB)`
  rw [hfun, Lib.Taylor.dirDeriv_comp_aff φ M w₀ B _ _ hφc2.contDiffAt]
  have hu : (fun i => M (atLink ((![e₁, e₂] : Fin 2 → Link (Torus (F.side (m + 1)))) i)
      ((![X₁, X₂] : Fin 2 → Lie N) i))) = fun i => lam • ![atLink e₁ X₁, atLink e₂ X₂] i := by
    funext i; fin_cases i
    · exact mP_atLink P lam h1 X₁
    · exact mP_atLink P lam h2 X₂
  rw [hu, ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlam2 : lam ^ 2 = β / α := by
    rw [hlam, div_pow, hs, hs', ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hα0.le,
      ← Real.rpow_mul hβ0.le, show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp
  rw [hlam2]
  set u : Fin 2 → Field (Torus (F.side (m + 1))) (Lie N) := ![atLink e₁ X₁, atLink e₂ X₂] with hu'
  -- (c): `w₀ + MB` and `MB` agree on `P`
  have hc : |iteratedFDeriv ℝ 2 φ (w₀ + M B) u - iteratedFDeriv ℝ 2 φ (M B) u| ≤
      2 * max (C' * β ^ C' * Real.exp (-(c' * R) / (1 + Real.log β ^ 2))) 0 := by
    have h := far_compare d φ hT hEv {g | P g} (w₀ + M B) (M B) (by
      intro e he
      simp only [Set.mem_setOf_eq] at he
      simp [hw₀, he]) e₁ e₂ X₁ X₂ hX₁ hX₂ R hR (fun g hg => hfar g hg)
    rw [dirDeriv_eq_iter _ _ hφc2.contDiffAt, dirDeriv_eq_iter _ _ hφc2.contDiffAt] at h
    have e2 : (fun i => atLink ((![e₁, e₂] : Fin 2 → Link (Torus (F.side (m + 1)))) i)
        ((![X₁, X₂] : Fin 2 → Lie N) i)) = u := by
      funext i; fin_cases i <;> rfl
    rw [e2] at h
    exact h
  -- (d): from `MB` to `0`
  have hMB : ∀ e, ‖M B e‖ ≤ lam * ρ := by
    intro e
    rw [hM, mP_apply]
    by_cases hP : P e
    · simp only [hP, if_true, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0]
      exact mul_le_mul_of_nonneg_left (hB e hP) hlam0
    · simp only [hP, if_false, norm_zero]; positivity
  have hd := mvt_flat φ hφc3 Cdw hDW (M B) hMB e₁ e₂ X₁ X₂ hX₁ hX₂
  have h0 := hess_phi hPR hKF hN F (m + 1) hm1 e₁ e₂ X₁ X₂
  rw [← hφ] at h0
  have hβα : 0 ≤ β / α := by positivity
  rw [← h0]
  calc |β / α * iteratedFDeriv ℝ 2 φ (w₀ + M B) u - β / α * iteratedFDeriv ℝ 2 φ 0 u|
      = β / α * |iteratedFDeriv ℝ 2 φ (w₀ + M B) u - iteratedFDeriv ℝ 2 φ 0 u| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hβα]
    _ ≤ β / α * (2 * max (C' * β ^ C' * Real.exp (-(c' * R) / (1 + Real.log β ^ 2))) 0 +
        (Module.finrank ℝ (Lie N) : ℝ) * (lam * ρ) * Cdw) := by
        refine mul_le_mul_of_nonneg_left ?_ hβα
        have := abs_sub_le (iteratedFDeriv ℝ 2 φ (w₀ + M B) u) (iteratedFDeriv ℝ 2 φ (M B) u)
          (iteratedFDeriv ℝ 2 φ 0 u)
        linarith

end YMFlow.M1.Kcompare
