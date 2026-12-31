module

public import YMFlow.M2.Proofs.Polynomials.HalfData
public import YMFlow.M2.Proofs.Polynomials.HalfBase

/-!
# Polynomials, helper: the statement (e.halfway) and the polynomials `𝓜_{Y_i} f`

`halfPhi … P d n` is the argument `⟨f⟩ - Σ_{j≤n} s^j⟨f⟩_j + ⟨𝓜_𝓡 f⟩` of (e.halfway) for `f = P` (degree `d`), with the
vertices `Y_i` written as the polynomials `vtx i` (equal to `Y_i` on the fields which vanish on `𝒯`).
`HalfStmt n` is (e.halfway) at the order `n`, for all degrees, rates and sizes of the locality norm.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The argument of (e.halfway). -/
def halfPhi (H : HaarChart N) (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj)
    {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} (S : EventSetting F m hm1 c₁ χ₀ D)
    (P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N) (d n : ℕ)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  S.avg (M2.PolyBridge.polyFn P d) V -
    ∑ j ∈ Finset.range (n + 1), S.s ^ j *
      formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
        (fun i => M2.PolyBridge.polyFn (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) (i + 2))
        (M2.PolyBridge.polyFn P d) j (S.Bfld V) +
    S.avg (MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
      (fun A _ => remainderR F m hm1.prev (W F m hm1.prev) A) (M2.PolyBridge.polyFn P d)) V

theorem measurable_halfPhi (hGE : M2.GaussEquation.Stmt N ε K) (hR : M2.Remainder.Stmt N ε K)
    (hc₁ : LogRadius N c₁) (hχ : CutoffSpec χ₀) (H : HaarChart N) {u CW : ℝ} {CR : ℝ → ℝ → ℝ}
    {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : M2.OneStepDataWith K q W u CW CR) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
    (S : EventSetting F m hm1 c₁ χ₀ D) (P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N)
    {d : ℕ} (hP : P.DegLE d) (n : ℕ) : Measurable (halfPhi H W S P d n) := by
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  have hRc : ContDiff ℝ 1 (remainderR F m hm1.prev (W F m hm1.prev)) :=
    (YMFlow.Lib.Taylor.contDiff_of_smoothSlices
      (hR.2.2.2.2.2.2.2 q c Cj F m hm1.prev (W F m hm1.prev) 0).1).of_le (by norm_num)
  have hB := YMFlow.Lib.Misc.measurable_Bfld hc₁ S
  have h1 := measurable_avg hc₁ hχ S (continuous_polyFn P d).measurable
  have h2 : Measurable fun V => ∑ j ∈ Finset.range (n + 1), S.s ^ j *
      formalAvgT (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
        (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
        (fun i => M2.PolyBridge.polyFn (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) (i + 2))
        (M2.PolyBridge.polyFn P d) j (S.Bfld V) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      ((measurable_formalAvgT _ _ (fun i => continuous_polyFn _ _) (continuous_polyFn P d) j).comp hB)
  have h3 := measurable_avg hc₁ hχ S (continuous_MG_R hS hsym
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) hP hRc).measurable
  exact (h1.sub h2).add h3

/-- **(e.halfway)** at the order `n`. -/
def HalfStmt (K : Construction N ε) (c : ℝ) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ) (H : HaarChart N)
    (c₁ : ℝ) (χ₀ : ℝ → ℝ) (D : ℝ) (n : ℕ) : Prop :=
  ∀ (d : ℕ) (ν M : ℝ), 0 < ν → 0 ≤ M → ∀ p : ℝ, 1 ≤ p → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ A₀ C : ℝ,
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D)
      (Yset : Finset (Pt (Torus (F.side m)))), A₀ ≤ F.βs m → Yset.Nonempty → Yset.card ≤ 3 →
      (∀ y ∈ Yset, (pdist y (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ K.b * Real.log (F.βs m) ^ 4) →
      ∀ P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N, P.DegLE d →
      polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤ ENNReal.ofReal M →
      normPU (F.law (m + 1) hm1) S.𝒰 p (halfPhi H W S P d n) ≤
        ENNReal.ofReal (C * F.βs m ^ (-min (u + 1 / 2) (((n : ℝ) + 1) / 2) + ε₁))

/-- **The polynomials `Q_i = 𝓜_{Y_i} f`** (x.polybridge LocMG with the vertex bounds), with (e.halfway) at the
order `n - i` (from the induction hypothesis) and (e.rvertex) for them. -/
theorem exists_Q (hGE : M2.GaussEquation.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K)
    (hPB : M2.PolyBridge.Stmt N) (hR : M2.Remainder.Stmt N ε K) (hV : M2.Vertices.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hc : 0 < c) (Cj : ℕ → ℝ) (q : ℕ) (u CW : ℝ) (CR : ℝ → ℝ → ℝ)
    (H : HaarChart N) (c₁ : ℝ) (χ₀ : ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D) (n : ℕ)
    (ih : ∀ n' < n, HalfStmt K c Cj q u CW CR H c₁ χ₀ D n') (d : ℕ) {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {p : ℝ} (hp : 1 ≤ p) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (i : ℕ) :
    ∃ Ai Ci : ℝ, ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D)
      (Yset : Finset (Pt (Torus (F.side m)))), Ai ≤ F.βs m → Yset.Nonempty → Yset.card ≤ 3 →
      (∀ y ∈ Yset, (pdist y (coarsePt (F.side_succ hm1) S.o) : ℝ) ≤ K.b * Real.log (F.βs m) ^ 4) →
      ∀ P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N, P.DegLE d →
      polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤ ENNReal.ofReal M →
      ∃ Q : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N, 1 ≤ i → i ≤ n →
        Q.DegLE (d + i) ∧
        (∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
          M2.PolyBridge.polyFn Q (d + i) A B =
            MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
              (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
              (M2.PolyBridge.polyFn (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) (i + 2))
              (M2.PolyBridge.polyFn P d) A B) ∧
        normPU (F.law (m + 1) hm1) S.𝒰 p (halfPhi H W S Q (d + i) (n - i)) ≤
          ENNReal.ofReal (Ci * F.βs m ^ (-min (u + 1 / 2) ((((n - i : ℕ) : ℝ) + 1) / 2) + ε₁)) ∧
        ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
          (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
          (∀ f, ‖B f‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
          |MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
            (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn Q (d + i)) A B| ≤
            Ci * F.βs m ^ (-u + ε₁) := by
  by_cases hi : 1 ≤ i ∧ i ≤ n
  swap
  · exact ⟨0, 0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩⟩
  obtain ⟨hi1, hin⟩ := hi
  obtain ⟨c₀, CΓ, hc₀, hCΓ, hdec⟩ := exists_decay classFact hFl hc Cj CW
  have hCΓ0 : 0 ≤ CΓ := by linarith
  set c₀' := min c₀ (c / 2)
  have hc₀' : 0 < c₀' := lt_min hc₀ (half_pos hc)
  obtain ⟨CY, hCY0, hCY⟩ := vtx_norm (q := q) (Cj := Cj) hV hc hc₀'.le (min_le_right _ _) i
  set C₀i := max CΓ CY
  obtain ⟨ν', CL, hν', hLoc⟩ := hPB.2.2.2.2.2.2.1 K.b ν c₀' C₀i d i hν hc₀'
  set Mi := max CL 0 * M
  have hMi : 0 ≤ Mi := by positivity
  obtain ⟨Ah, Ch, hh⟩ := ih (n - i) (by omega) (d + i) ν' Mi hν' hMi p hp ε₁ hε₁
  obtain ⟨Av, Cv, hv⟩ := rvertex hGE hGA hPB hR hFl hc Cj q u CW CR hD (d + i) hν' hMi hε₁
  refine ⟨max (max Ah Av) 1, max Ch Cv, fun W hW F m hm1 S Yset hβ' hY hY3 hYo P hP hPn => ?_⟩
  have hβ := (le_max_left _ _).trans hβ'
  have hβpos : 0 < F.βs m := zero_lt_one.trans_le ((le_max_right _ _).trans hβ')
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  obtain ⟨hdΓ, hdJ⟩ := hdec (W F m hm1.prev 0) hW0 F m hm1
  have hexp : ∀ x : ℝ, 0 ≤ x → CΓ * Real.exp (-(c₀ * x)) ≤ C₀i * Real.exp (-(c₀' * x)) := fun x hx =>
    mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)))
      (Real.exp_pos _).le (hCΓ0.trans (le_max_left _ _))
  obtain ⟨Q, hQd, hQ, hQn⟩ := hLoc (F.side (m + 1)) (F.side m)
    (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
    (vtx K H q (W F m hm1.prev) (F.side (m + 1)) (F.side m) i) P Yset (F.side_succ hm1) hS hsym
    (fun e e' => (hdΓ e e').trans (hexp _ (Nat.cast_nonneg _)))
    (fun e f => (hdJ e f).trans (hexp _ (Nat.cast_nonneg _)))
    (vtx_degLE hV H (W F m hm1.prev) _ _ i)
    (fun d' => (hCY H (W F m hm1.prev) _ _ (F.side_succ hm1) d').trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))) hP
  have hQn' : polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν' Q ≤ ENNReal.ofReal Mi := by
    refine hQn.trans ?_
    calc ENNReal.ofReal CL * polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P
        ≤ ENNReal.ofReal (max CL 0) * ENNReal.ofReal M :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hPn
      _ = ENNReal.ofReal Mi := (ENNReal.ofReal_mul (le_max_right _ _)).symm
  refine ⟨Q, fun _ _ => ⟨hQd, hQ, ?_, fun A B hA hAρ hBρ => ?_⟩⟩
  · have hβ1 : 0 ≤ F.βs m ^ (-min (u + 1 / 2) ((((n - i : ℕ) : ℝ) + 1) / 2) + ε₁) := by
      positivity
    exact (hh W hW F m hm1 S Yset ((le_max_left _ _).trans hβ) hY hY3 hYo Q hQd hQn').trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ1))
  · have hβ1 : 0 ≤ F.βs m ^ (-u + ε₁) := by
      positivity
    exact (hv W hW F m hm1 Yset (coarsePt (F.side_succ hm1) S.o) ((le_max_right _ _).trans hβ) hY hY3 hYo Q
      hQd hQn' A B hA hAρ hBρ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ1)

end YMFlow.M2.Proofs.Polynomials
