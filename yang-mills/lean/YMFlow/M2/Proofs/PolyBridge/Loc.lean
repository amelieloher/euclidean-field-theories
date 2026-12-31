module

public import YMFlow.M2.Proofs.PolyBridge.Torus
public import YMFlow.Lib.Poly.PC1
import YMFlow.Lib.Poly.Poly02
import YMFlow.Lib.Poly.Poly04

/-!
# x.polybridge, helper: the clauses `LocMG` and `Loc`

`LocMG`: `Q = MFam.MG Γ J Y P` (degree `≤ d + i`, `MG_eq_polyF`) at the rate `ν' = min(ν, c₀/2)` (`loc_MG`).
`Loc`: by strong induction on `j`, at the rate `ν'`: `⟨f⟩_0 = S_J T_1 f` (`loc_gauss`), and
`‖⟨f⟩_{j+1}‖ ≤ Σ_i ‖⟨𝓜_{Y_{i+1}} f⟩_{j-i}‖` with the induction hypothesis at the degrees `d + i + 1`.
-/

public section

noncomputable section

open Finset

namespace YMFlow.M2.Proofs.PolyBridge

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem polyLocNorm_mono_rate {X R : Type} [Fintype X] [CommRing R] [CoordAbs R] (pos : X → Pt R)
    (Ys : Finset (Pt R)) {r ν : ℝ} (hr : 0 ≤ r) (hrν : r ≤ ν) (P : (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) {D : ℕ}
    (hP : ∀ d, D < d → P d = 0) : polyLocNorm pos Ys r P ≤ polyLocNorm pos Ys ν P := by
  rw [polyLocNorm_eq r P hP, polyLocNorm_eq ν P hP]
  exact ENNReal.ofReal_le_ofReal (tot_mono_rate hr hrν 0 P D)

theorem polyLocNorm_neg_sum_le {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (Ys : Finset (Pt R))
    (r : ℝ) {n : ℕ} (F : Fin n → (d : ℕ) → (Fin d → X × LieIdx N) → ℝ) :
    polyLocNorm pos Ys r (fun d s => -∑ i, F i d s) ≤ ∑ i, polyLocNorm pos Ys r (F i) := by
  unfold polyLocNorm
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [← Finset.mul_sum]
  gcongr
  rw [nnnorm_neg, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
  exact nnnorm_sum_le _ _

theorem polyFn_congr_deg {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D T : ℕ} (hP : P.DegLE D) (h : D ≤ T) :
    M2.PolyBridge.polyFn P T = M2.PolyBridge.polyFn P D := by
  rw [Lib.Poly.polyFn_fP, Lib.Poly.polyFn_fP, Lib.Poly.polyF_of_degLE hP h]

theorem locMG (N : ℕ) : M2.PolyBridge.LocMG N := by
  intro b ν c₀ C₀ d i hν hc₀
  refine ⟨min ν (c₀ / 2), mgC c₀ C₀ d i, lt_min hν (by linarith), ?_⟩
  intro Lc Lf Γ J Y P Yset h hΓ hsym hΓd hJd hY hYk hP
  have hr0 : 0 ≤ min ν (c₀ / 2) := (lt_min hν (by linarith)).le
  have hQ := MG_degLE' Γ J hY hP
  refine ⟨MFam.MG Γ J Y P, hQ, fun A B => ?_, ?_⟩
  · rw [← polyFn_congr_deg hP (Nat.le_add_right d 1),
      Lib.Poly.MG_eq_polyF Γ hΓ hsym J (Lib.Poly.degLE_mono hP (Nat.le_add_right d 1)) hY (M := d + i + 1) (by omega),
      polyFn_congr_deg hQ (Nat.le_add_right (d + i) 1)]
  · refine (loc_MG hc₀ hr0 (min_le_right _ _) h hΓd hJd hY hYk hP Yset).trans ?_
    gcongr
    exact polyLocNorm_mono_rate _ _ hr0 (min_le_left _ _) P hP

/-- The constant of the locality of `E[f(JB+Z,B)]`. -/
@[expose] def gaussC (c₀ C₀ : ℝ) (d : ℕ) : ℝ := (d + 1) * (subC c₀ C₀ ^ d * Lib.Poly.heatC |C₀| d)

theorem gaussC_nonneg (c₀ C₀ : ℝ) (d : ℕ) : 0 ≤ gaussC c₀ C₀ d := by
  unfold gaussC
  have := one_le_subC c₀ C₀
  have := Lib.Poly.heatC_nonneg (abs_nonneg C₀) d
  positivity

theorem gaussAvg_degLE (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ} (hP : P.DegLE d) :
    ∀ e, d < e → MFam.gaussAvg Γ J P e = 0 := by
  intro e he
  unfold MFam.gaussAvg
  rw [Lib.Poly.heat_degLE Γ 1 hP e he, Lib.Poly.substJ_eq_subK]
  funext s
  simp [Lib.Poly.subK]

theorem loc_gauss {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hr0 : 0 ≤ r) (hr : r ≤ c₀ / 2) (h : (Lf : ℕ) = b * Lc)
    {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ))))
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ))))
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ} (hP : P.DegLE d) (Yset : Finset (Pt (Torus Lf))) :
    polyLocNorm (posAllT b Lc Lf ∘ Sum.inr) Yset r (MFam.gaussAvg Γ J P) ≤
      ENNReal.ofReal (gaussC c₀ C₀ d) * polyLocNorm (posAllT b Lc Lf) Yset r P := by
  rw [polyLocNorm_eq r _ (gaussAvg_degLE Γ J hP), polyLocNorm_eq r _ hP,
    ← ENNReal.ofReal_mul (gaussC_nonneg c₀ C₀ d)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK := one_le_subC c₀ C₀
  have hH := Lib.Poly.heatC_nonneg (abs_nonneg C₀) d
  have hT := Lib.Poly.tot_nonneg (pos := posAllT b Lc Lf) (Ys := Yset) r 0 P d
  unfold Lib.Poly.tot
  calc ∑ e ∈ range (d + 1), Lib.Poly.nrm (posAllT b Lc Lf ∘ Sum.inr) Yset r 0 (MFam.gaussAvg Γ J P e)
      ≤ ∑ _e ∈ range (d + 1), subC c₀ C₀ ^ d * (Lib.Poly.heatC |C₀| d * Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d) := by
        refine Finset.sum_le_sum fun e he => ?_
        have he' : e ≤ d := by simp only [mem_range] at he; omega
        unfold MFam.gaussAvg
        rw [Lib.Poly.substJ_eq_subK]
        refine (Lib.Poly.nrm_subK_le hr0 0 _ (row_slotS_le hc₀ hr h hJ) _).trans ?_
        refine mul_le_mul (pow_le_pow_right₀ hK he') ?_ (Lib.Poly.nrm_nonneg _ _ _) (by positivity)
        exact Lib.Poly.nrm_heat_le hr0 0 (abs_nonneg C₀) (fun x y => abs_le_of_decay hc₀ _ (hΓ x y)) hP
          (by norm_num) e
    _ = gaussC c₀ C₀ d * Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, gaussC]
        push_cast
        ring

theorem loc_core {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hr0 : 0 ≤ r) (hr : r ≤ c₀ / 2) (j : ℕ) :
    ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
      (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N)
      (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (Yset : Finset (Pt (Torus Lf))),
      (Lf : ℕ) = b * Lc →
      (∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) →
      (∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ)))) →
      (∀ i, 1 ≤ i → i ≤ j → (Ys i).DegLE (i + 2) ∧
        ∀ d', kernANorm (posAllT b Lc Lf) c₀ (Ys i d') ≤ ENNReal.ofReal C₀) →
      P.DegLE d →
        polyLocNorm (posAllT b Lc Lf ∘ Sum.inr) Yset r (formalAvgZ Γ J Ys j P) ≤
          ENNReal.ofReal C * polyLocNorm (posAllT b Lc Lf) Yset r P := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro d
  cases j with
  | zero =>
    refine ⟨gaussC c₀ C₀ d, gaussC_nonneg _ _ _, fun Lc Lf Γ J Ys P Yset h hΓ hJ _ hP => ?_⟩
    rw [formalAvgZ]
    exact loc_gauss hc₀ hr0 hr h hΓ hJ hP Yset
  | succ j =>
    have H := fun i : Fin (j + 1) => ih (j - i) (by omega) (d + i + 1)
    choose Cf hCf0 hCf using H
    refine ⟨∑ i, Cf i * mgC c₀ C₀ d (i + 1),
      Finset.sum_nonneg fun i _ => mul_nonneg (hCf0 i) (mgC_nonneg _ _ _ _), ?_⟩
    intro Lc Lf Γ J Ys P Yset h hΓ hJ hYs hP
    rw [formalAvgZ]
    refine (polyLocNorm_neg_sum_le _ _ r _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hCf0 i) (mgC_nonneg _ _ _ _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hYi := hYs (i + 1) (by omega) (by omega)
    have hQ : (MFam.MG Γ J (Ys (i + 1)) P).DegLE (d + i + 1) :=
      MG_degLE' (d := d) (i := (i : ℕ) + 1) Γ J hYi.1 hP
    refine (hCf i Lc Lf Γ J Ys _ Yset h hΓ hJ (fun i' h1 h2 => hYs i' h1 (by omega)) hQ).trans ?_
    rw [ENNReal.ofReal_mul (hCf0 i), mul_assoc]
    gcongr
    exact loc_MG hc₀ hr0 hr h hΓ hJ hYi.1 hYi.2 hP Yset

theorem loc (N : ℕ) : M2.PolyBridge.Loc N := by
  intro b ν c₀ C₀ d j hν hc₀
  have hr0 : 0 ≤ min ν (c₀ / 2) := (lt_min hν (by linarith)).le
  obtain ⟨C, -, hC⟩ := loc_core (N := N) (b := b) (C₀ := C₀) hc₀ hr0 (min_le_right _ _) j d
  refine ⟨min ν (c₀ / 2), C, lt_min hν (by linarith), ?_⟩
  intro Lc Lf Γ J Ys P Yset h hΓ hJ hYs hP
  refine (hC Lc Lf Γ J Ys P Yset h hΓ hJ hYs hP).trans ?_
  gcongr
  exact polyLocNorm_mono_rate _ _ hr0 (min_le_left _ _) P hP

end YMFlow.M2.Proofs.PolyBridge
