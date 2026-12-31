module

public import YMFlow.M2.Proofs.FixedField.P3.LimW
import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Torus.Torus03

/-!
# l.fixedfield (i), helper: the limit of `Σ_s D²(log 𝒞)_{ss}` (dominated convergence over free links)

`Σ_{s} D²logCfieldT(s,s)[e₁,e₂] → Σ_{p ∈ FreeLinkZ} D²(log 𝒞)(p,p)[e₁,e₂]`: the torus free links are the
projections of the centred representatives; each term converges (x.critcoeff `Compare`, order two); the terms
are dominated by `C e^{-c₁|cell p - e₁|}` (`BoundT`).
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

theorem b_dvd_fine (K : Construction N ε) (Lc : ℕ+) : K.b ∣ ((K.fineSide Lc : ℕ+) : ℕ) :=
  ⟨Lc, rfl⟩

/-- The torus free link of a free link of `ℤ⁴`. -/
def projF (K : Construction N ε) (Lc : ℕ+) (p : FreeLinkZ K.b N) : FreeLinkT K.b (K.fineSide Lc) N :=
  ⟨(projLink (K.fineSide Lc) p.1.1, p.1.2), by
    rw [YMFlow.Lib.Graphs.inTreeT_projLink_iff (b_dvd_fine K Lc)]; exact p.2⟩

/-- The centred representative of a torus free link. -/
def liftF (K : Construction N ε) (Lc : ℕ+) (s : FreeLinkT K.b (K.fineSide Lc) N) : FreeLinkZ K.b N :=
  ⟨(cLiftLink s.1.1, s.1.2), by
    rw [← YMFlow.Lib.Graphs.inTreeT_projLink_iff (b_dvd_fine K Lc), projLink_cLiftLink]; exact s.2⟩

theorem projF_liftF (K : Construction N ε) (Lc : ℕ+) (s : FreeLinkT K.b (K.fineSide Lc) N) :
    projF K Lc (liftF K Lc s) = s := by
  apply Subtype.ext
  simp [projF, liftF, projLink_cLiftLink]

theorem eventually_liftF (K : Construction N ε) (p : FreeLinkZ K.b N) :
    ∀ᶠ Lc : ℕ+ in atTop, liftF K Lc (projF K Lc p) = p := by
  refine (eventually_box K p.1.1).mono fun Lc hLc => ?_
  apply Subtype.ext
  simp only [liftF, projF, hLc]

theorem ptDiam_two_ge {R : Type} [CommRing R] [CoordAbs R] (a a' : Pt R) (fs : Fin 2 → Pt R) :
    pdist a (fs 0) ≤ ptDiam (Fin.append ![a, a'] fs) := by
  unfold ptDiam
  have h := Finset.le_sup (f := fun st : Fin (2 + 2) × Fin (2 + 2) =>
    pdist (Fin.append ![a, a'] fs st.1) (Fin.append ![a, a'] fs st.2))
    (Finset.mem_univ (Fin.castAdd 2 0, Fin.natAdd 2 0))
  have e1 : Fin.append ![a, a'] fs (Fin.castAdd 2 0) = a := Fin.append_left _ _ 0
  have e2 : Fin.append ![a, a'] fs (Fin.natAdd 2 0) = fs 0 := Fin.append_right _ _ 0
  rw [e1, e2] at h
  exact h

/-- One entry of `D²log 𝒞` on the torus converges to the entry on `ℤ⁴` (any free link). -/
theorem tendsto_entry_p (hsmZ : ∀ p : FreeLinkZ K.b N, SmoothSlicesAt 2 (coarseChart (fun V => Lst V p p) 1) 0)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hCmp : CritCoeff.Compare K W0 r r' 2 C₂)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, IsCritFamT K W0 r r' (UT Lc))
    (hsmT : ∀ (Lc : ℕ+) (s : FreeLinkT K.b (K.fineSide Lc) N), SmoothSlicesAt 2 (P1.entT K W0 (UT Lc) s) 0)
    (p : FreeLinkZ K.b N) (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    Tendsto (fun Lc : ℕ+ => dirDeriv (P1.entT K W0 (UT Lc) (projF K Lc p)) 0
        ![projLink Lc e₁, projLink Lc e₂] ![Y₁, Y₂]) atTop
      (𝓝 (dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂])) := by
  have hpr : ∀ Lc : ℕ+, (fun j => projLink Lc (![e₁, e₂] j)) = ![projLink Lc e₁, projLink Lc e₂] :=
    fun Lc => by funext j; fin_cases j <;> rfl
  have h := S4.tendsto_of_unit (coarseChart (fun V => Lst V p p) 1)
    (fun Lc => P1.entT K W0 (UT Lc) (projF K Lc p)) ![e₁, e₂] ![Y₁, Y₂] hC₂ (hsmZ p)
    (Eventually.of_forall fun Lc => hsmT Lc _) (by
      filter_upwards [P1.eventually_half_ge (ptDiam (Fin.append ![cellZ K.b p.1.1.1,
        cellZ K.b p.1.1.1] fun i => (![e₁, e₂] i).1))] with Lc hLc Ys' hYs'
      exact ((hCmp Ustar Cst Lst hfam Lc (K.fineSide Lc) rfl (UT Lc) (hUT Lc) ![e₁, e₂] Ys' hYs').2
        p p (projF K Lc p) (projF K Lc p) rfl rfl hLc).2.2)
  simpa only [hpr] using h

/-- `|D² logCfieldT(s,s)| ≤ C e^{-c₁|cell s - e₁|}` at a centred representative. -/
theorem abs_entT_box_le (hN : 0 < N) (hr' : 0 < r') (hc₁ : 0 ≤ c₁) {Lc : ℕ+}
    (hBT : CritCoeff.BoundT K W0 r r' 2 c₁ C₁ Lc (K.fineSide Lc))
    {UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} (hUT : IsCritFamT K W0 r r' UT)
    {p : FreeLinkZ K.b N} (hp : Lib.Torus.lft (proj (K.fineSide Lc) p.1.1.1) = p.1.1.1) (e₁ e₂ : Link ℤ)
    (Y₁ Y₂ : Lie N) :
    |dirDeriv (P1.entT K W0 UT (projF K Lc p)) 0 ![projLink Lc e₁, projLink Lc e₂] ![Y₁, Y₂]| ≤
      max C₁ 0 * Real.exp (2 * c₁ * (1 + pdist e₁.1 0)) * (‖Y₁‖ * ‖Y₂‖) *
        Real.exp (-(c₁ * pdist (cellZ K.b p.1.1.1) e₁.1)) := by
  have h := ((hBT UT hUT 1 (S4.abs_one_lt_T hN hr')).2 (projF K Lc p) (projF K Lc p)).2.2.2
    ![projLink Lc e₁, projLink Lc e₂] ![Y₁, Y₂]
  set a := cellT K.b Lc (projF K Lc p).1.1.1
  have hd := ptDiam_two_ge a a (fun i => (![projLink Lc e₁, projLink Lc e₂] i).1)
  have hd' : (pdist a (proj Lc e₁.1) : ℝ) ≤
      (ptDiam (Fin.append ![a, a] fun i => (![projLink Lc e₁, projLink Lc e₂] i).1) : ℝ) := by
    exact_mod_cast hd
  have hc := pdist_cell_le (Lib.Misc.K_b_pos K) (Lc := Lc) (Lf := K.fineSide Lc) rfl hp e₁.1
  have hpr : ∏ i, ‖(![Y₁, Y₂] : Fin 2 → Lie N) i‖ = ‖Y₁‖ * ‖Y₂‖ := by
    rw [Fin.prod_univ_two]; rfl
  rw [hpr] at h
  unfold P1.entT
  refine h.trans ?_
  have hY : 0 ≤ ‖Y₁‖ * ‖Y₂‖ := by positivity
  have h0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hex : Real.exp (-(c₁ * ptDiam (Fin.append ![a, a] fun i => (![projLink Lc e₁, projLink Lc e₂] i).1))) ≤
      Real.exp (2 * c₁ * (1 + pdist e₁.1 0)) * Real.exp (-(c₁ * pdist (cellZ K.b p.1.1.1) e₁.1)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (pdist a (proj Lc e₁.1) : ℝ) = pdist (cellT K.b Lc (proj (K.fineSide Lc) p.1.1.1)) (proj Lc e₁.1) := rfl
    nlinarith
  calc C₁ * Real.exp (-(c₁ * ptDiam (Fin.append ![a, a] fun i => (![projLink Lc e₁, projLink Lc e₂] i).1))) *
        (‖Y₁‖ * ‖Y₂‖) ≤ max C₁ 0 * (Real.exp (2 * c₁ * (1 + pdist e₁.1 0)) *
          Real.exp (-(c₁ * pdist (cellZ K.b p.1.1.1) e₁.1))) * (‖Y₁‖ * ‖Y₂‖) := by
        gcongr
        · exact le_max_left _ _
    _ = _ := by ring

theorem summable_cellF (hb : 0 < K.b) (hc₁ : 0 < c₁) (y : Pt ℤ) :
    Summable fun p : FreeLinkZ K.b N => Real.exp (-(c₁ * pdist (cellZ K.b p.1.1.1) y)) := by
  have h := Summable.mul_of_nonneg (summable_cell hb hc₁ y) (Summable.of_finite (f := fun _ : LieIdx N => (1 : ℝ)))
    (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
  have h2 := h.comp_injective (Subtype.val_injective (p := fun q : Link ℤ × LieIdx N => ¬ inTree K.b q.1))
  simp only [mul_one] at h2
  exact h2

/-- **The limit of the torus `ℓ`-term.** -/
theorem tendsto_hessL (hN : 0 < N) (hr' : 0 < r') (hc₁ : 0 < c₁)
    (hsmZ : ∀ p : FreeLinkZ K.b N, SmoothSlicesAt 2 (coarseChart (fun V => Lst V p p) 1) 0)
    (hBT : ∀ Lc : ℕ+, CritCoeff.BoundT K W0 r r' 2 c₁ C₁ Lc (K.fineSide Lc))
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hCmp : CritCoeff.Compare K W0 r r' 2 C₂)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, IsCritFamT K W0 r r' (UT Lc)) (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    Tendsto (fun Lc : ℕ+ => ∑ s, dirDeriv (P1.entT K W0 (UT Lc) s) 0
        ![projLink Lc e₁, projLink Lc e₂] ![Y₁, Y₂]) atTop
      (𝓝 (∑' p : FreeLinkZ K.b N, dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂])) := by
  have hb := Lib.Misc.K_b_pos K
  have hsmT : ∀ (Lc : ℕ+) (s : FreeLinkT K.b (K.fineSide Lc) N), SmoothSlicesAt 2 (P1.entT K W0 (UT Lc) s) 0 :=
    fun Lc s => ((hBT Lc (UT Lc) (hUT Lc) 1 (S4.abs_one_lt_T hN hr')).2 s s).2.2.1
  set G : (Lc : ℕ+) → FreeLinkT K.b (K.fineSide Lc) N → ℝ := fun Lc s =>
    dirDeriv (P1.entT K W0 (UT Lc) s) 0 ![projLink Lc e₁, projLink Lc e₂] ![Y₁, Y₂] with hG
  set F : ℕ+ → FreeLinkZ K.b N → ℝ := fun Lc p =>
    if liftF K Lc (projF K Lc p) = p then G Lc (projF K Lc p) else 0 with hF
  have hEq : (fun Lc : ℕ+ => ∑ s, G Lc s) = fun Lc => ∑' p, F Lc p := by
    funext Lc
    exact sum_eq_tsum_section (liftF K Lc) (projF K Lc) (projF_liftF K Lc) (G Lc)
  show Tendsto (fun Lc : ℕ+ => ∑ s, G Lc s) atTop _
  rw [hEq]
  set A := max C₁ 0 * Real.exp (2 * c₁ * (1 + pdist e₁.1 0)) * (‖Y₁‖ * ‖Y₂‖) with hA
  have hA0 : 0 ≤ A := by positivity
  refine tendsto_tsum_of_dominated_convergence ((summable_cellF hb hc₁ e₁.1).mul_left A) (fun p => ?_)
    (Eventually.of_forall fun Lc p => ?_)
  · have hev : ∀ᶠ Lc : ℕ+ in atTop, F Lc p = G Lc (projF K Lc p) := by
      filter_upwards [eventually_liftF K p] with Lc h1
      simp only [hF, h1, if_true]
    exact Tendsto.congr' (EventuallyEq.symm hev)
      (tendsto_entry_p hsmZ hfam hC₂ hCmp UT hUT hsmT p e₁ e₂ Y₁ Y₂)
  · simp only [hF]
    split_ifs with hc
    · have h1 : Lib.Torus.lft (proj (K.fineSide Lc) p.1.1.1) = p.1.1.1 := by
        have := congrArg (fun q : FreeLinkZ K.b N => q.1.1.1) hc
        simpa [liftF, projF, cLiftLink, projLink] using this
      rw [Real.norm_eq_abs]
      exact abs_entT_box_le hN hr' hc₁.le (hBT Lc) (hUT Lc) h1 e₁ e₂ Y₁ Y₂
    · rw [norm_zero]
      exact mul_nonneg hA0 (Real.exp_pos _).le

end YMFlow.M2.Proofs.FixedField.P3
