module

public import YMFlow.M2.Proofs.FixedField.P3.LimJ
import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Torus.Torus03

/-!
# l.fixedfield (i), helper: the limit of `D²𝒲_1^Λ(0)` (dominated convergence over pairs of links)

`Σ_{g,g'} K^Λ(g,g') Σ_α tJ(g)tJ(g') → Σ_{h,h' ∈ ℤ⁴} K(h,h') Σ_α dJ(h)dJ(h')`: the torus pairs are the
centred representatives (`sum_eq_tsum_section`); each term converges (`tendsto_perKern`, `tJ_tendsto`); the
terms are dominated by `S |𝔟| A₁A₂ e^{-c₁|cell h - e₁|}e^{-c₁|cell h' - e₂|}` (`abs_perKern_le`, `abs_tJ_box_le`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' c₁ C₁ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem box_of_eq {L : ℕ+} {h : Link ℤ} (hc : cLiftLink (projLink L h) = h) : Lib.Torus.lft (proj L h.1) = h.1 :=
  congrArg Prod.fst hc

theorem eventually_box (K : Construction N ε) (h : Link ℤ) :
    ∀ᶠ Lc : ℕ+ in atTop, cLiftLink (projLink (K.fineSide Lc) h) = h := by
  refine (eventually_cLiftPt h.1 (tendsto_fineSide K)).mono fun Lc hLc => ?_
  simp only [cLiftLink, projLink, hLc]

/-- **The limit of the torus second derivative of `𝒲`.** -/
theorem tendsto_hessW (hN : 0 < N) {Kk : Kern} (hTI : Kk.TransInv) {ν S : ℝ} (hν : 0 < ν)
    (hR : YMFlow.Lib.OneStep.WRow Kk ν S) (hr' : 0 < r') (hc₁ : 0 < c₁)
    (hBZ : CritCoeff.BoundZ K W0 r r' 1 c₁ C₁)
    (hBT : ∀ Lc : ℕ+, CritCoeff.BoundT K W0 r r' 1 c₁ C₁ Lc (K.fineSide Lc))
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hCmp : CritCoeff.Compare K W0 r r' 1 C₂)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, IsCritFamT K W0 r r' (UT Lc)) (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    Tendsto (fun Lc : ℕ+ => ∑ g, ∑ g', perKern (K.fineSide Lc) (K.fineSide Lc) Kk g g' *
        ∑ α, tJ K (UT Lc) g α (projLink Lc e₁) Y₁ * tJ K (UT Lc) g' α (projLink Lc e₂) Y₂) atTop
      (𝓝 (∑' hh : Link ℤ × Link ℤ, Kk hh.1 hh.2 * ∑ α, dJ Ustar hh.1 α e₁ Y₁ * dJ Ustar hh.2 α e₂ Y₂)) := by
  have hb := Lib.Misc.K_b_pos K
  have hsmT : ∀ (Lc : ℕ+) (g : Link (Torus (K.fineSide Lc))) (α : LieIdx N),
      SmoothSlicesAt 1 (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (UT Lc V g))) 1) 0 :=
    fun Lc g α => ((hBT Lc (UT Lc) (hUT Lc) 1 (S4.abs_one_lt_T hN hr')).1 g α).1
  set G : (Lc : ℕ+) → Link (Torus (K.fineSide Lc)) × Link (Torus (K.fineSide Lc)) → ℝ := fun Lc gg =>
    perKern (K.fineSide Lc) (K.fineSide Lc) Kk gg.1 gg.2 *
      ∑ α, tJ K (UT Lc) gg.1 α (projLink Lc e₁) Y₁ * tJ K (UT Lc) gg.2 α (projLink Lc e₂) Y₂ with hG
  set F : ℕ+ → Link ℤ × Link ℤ → ℝ := fun Lc hh =>
    if (cLiftLink (projLink (K.fineSide Lc) hh.1), cLiftLink (projLink (K.fineSide Lc) hh.2)) = hh then
      G Lc (projLink (K.fineSide Lc) hh.1, projLink (K.fineSide Lc) hh.2) else 0 with hF
  have hEq : (fun Lc : ℕ+ => ∑ g, ∑ g', perKern (K.fineSide Lc) (K.fineSide Lc) Kk g g' *
      ∑ α, tJ K (UT Lc) g α (projLink Lc e₁) Y₁ * tJ K (UT Lc) g' α (projLink Lc e₂) Y₂) =
      fun Lc => ∑' hh, F Lc hh := by
    funext Lc
    rw [← Fintype.sum_prod_type' (f := fun g g' => G Lc (g, g'))]
    exact sum_eq_tsum_section (fun gg => (cLiftLink gg.1, cLiftLink gg.2))
      (fun hh => (projLink (K.fineSide Lc) hh.1, projLink (K.fineSide Lc) hh.2))
      (fun gg => by simp only [projLink_cLiftLink]) (G Lc)
  rw [hEq]
  have hS : 0 ≤ S := (tsum_nonneg fun _ => by positivity).trans (hR ((0 : Pt ℤ), (0 : Dir))).2
  set A₁ := max C₁ 0 * Real.exp (2 * c₁ * (1 + pdist e₁.1 0)) * ‖Y₁‖ with hA₁
  set A₂ := max C₁ 0 * Real.exp (2 * c₁ * (1 + pdist e₂.1 0)) * ‖Y₂‖ with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  set f₁ : Link ℤ → ℝ := fun h => Real.exp (-(c₁ * pdist (cellZ K.b h.1) e₁.1)) with hf₁
  set f₂ : Link ℤ → ℝ := fun h => Real.exp (-(c₁ * pdist (cellZ K.b h.1) e₂.1)) with hf₂
  have hBs : Summable fun hh : Link ℤ × Link ℤ =>
      (S * Fintype.card (LieIdx N) * A₁ * A₂) * (f₁ hh.1 * f₂ hh.2) :=
    (Summable.mul_of_nonneg (summable_cell hb hc₁ e₁.1) (summable_cell hb hc₁ e₂.1)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
  refine tendsto_tsum_of_dominated_convergence hBs (fun hh => ?_) (Eventually.of_forall fun Lc hh => ?_)
  · have hev : ∀ᶠ Lc : ℕ+ in atTop, F Lc hh =
        G Lc (projLink (K.fineSide Lc) hh.1, projLink (K.fineSide Lc) hh.2) := by
      filter_upwards [eventually_box K hh.1, eventually_box K hh.2] with Lc h1 h2
      simp only [hF, h1, h2, if_true]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    refine (tendsto_perKern hTI hν hR (tendsto_fineSide K) hh.1 hh.2).mul
      (tendsto_finsetSum _ fun α _ => ?_)
    exact (tJ_tendsto hr' hBZ hfam hC₂ hCmp UT hUT hsmT hh.1 α e₁ Y₁).mul
      (tJ_tendsto hr' hBZ hfam hC₂ hCmp UT hUT hsmT hh.2 α e₂ Y₂)
  · simp only [hF]
    split_ifs with hc
    · have h1 := box_of_eq (congrArg Prod.fst hc)
      have h2 := box_of_eq (congrArg Prod.snd hc)
      rw [Real.norm_eq_abs, hG, abs_mul]
      have hk := abs_perKern_le hν.le hR (K.fineSide Lc) (projLink (K.fineSide Lc) hh.1)
        (projLink (K.fineSide Lc) hh.2)
      have hsum : |∑ α, tJ K (UT Lc) (projLink (K.fineSide Lc) hh.1) α (projLink Lc e₁) Y₁ *
          tJ K (UT Lc) (projLink (K.fineSide Lc) hh.2) α (projLink Lc e₂) Y₂| ≤
          Fintype.card (LieIdx N) * ((A₁ * f₁ hh.1) * (A₂ * f₂ hh.2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ α ∈ (Finset.univ : Finset (LieIdx N)),
            |tJ K (UT Lc) (projLink (K.fineSide Lc) hh.1) α (projLink Lc e₁) Y₁ *
              tJ K (UT Lc) (projLink (K.fineSide Lc) hh.2) α (projLink Lc e₂) Y₂| ≤
            (A₁ * f₁ hh.1) * (A₂ * f₂ hh.2) := fun α _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_tJ_box_le hN hr' hc₁.le (hBT Lc) (hUT Lc) h1 α e₁ Y₁)
            (abs_tJ_box_le hN hr' hc₁.le (hBT Lc) (hUT Lc) h2 α e₂ Y₂) (abs_nonneg _)
            (mul_nonneg hA₁0 (Real.exp_pos _).le)
        refine (Finset.sum_le_sum this).trans ?_
        simp [Finset.sum_const, Finset.card_univ]
      have hf0 : 0 ≤ (A₁ * f₁ hh.1) * (A₂ * f₂ hh.2) :=
        mul_nonneg (mul_nonneg hA₁0 (Real.exp_pos _).le) (mul_nonneg hA₂0 (Real.exp_pos _).le)
      calc _ ≤ S * (Fintype.card (LieIdx N) * ((A₁ * f₁ hh.1) * (A₂ * f₂ hh.2))) :=
            mul_le_mul hk hsum (abs_nonneg _) hS
        _ = _ := by ring
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

end YMFlow.M2.Proofs.FixedField.P3
