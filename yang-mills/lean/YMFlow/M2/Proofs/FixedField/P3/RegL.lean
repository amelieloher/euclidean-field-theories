module

public import YMFlow.M2.Proofs.FixedField.P3.LimL
public import YMFlow.M2.Proofs.FixedField.P1.Lcoeff
import YMFlow.Lib.Misc.Misc14

/-!
# l.fixedfield (i), helper: `Σ_x D²ℓ(0)[e - x] = -½ Σ_{p} D²(log 𝒞)_{pp}(0)[e]` on `ℤ⁴`

The entries of a shifted family (`P1.shift_family`) and of the family itself are limits of the same torus
quantities (`tendsto_entry_p`), so `D²(log 𝒞)_{(0,a)(0,a)}[e - x] = D²(log 𝒞)_{(x,a)(x,a)}[e]`
(`dirDeriv_Lst_shift`); then regroup `(x, a) ↦ FI.e (x, a)` (`tsum_ell_shift`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r ρ c₁ C₁ C₂ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem mv_FI (FI : S2.FreeIx K.b N) (x : Pt ℤ) (a : FreeIdx K.b N) :
    (P1.xfT K.b (-x)).mv (FI.e (x, a)) (FI.e (x, a)).1.2 = FI.e (0, a) := by
  apply Subtype.ext
  rw [P1.xfT_mv_link, FI.link x a, FI.link 0 a]
  simp only [CellIdx.link, Prod.mk.injEq, and_true]
  funext α
  simp only [Pi.add_apply, coarseZ, Pi.neg_apply, Pi.zero_apply, mul_zero, zero_add]
  ring

/-- **Translation covariance of the derivatives of `log 𝒞` at `V = 1`.** -/
theorem dirDeriv_Lst_shift (hN : 0 < N) (hρ : 0 < ρ) (hB : CritField.Body K W0 r ρ)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r ρ n c₁ C₁)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst)
    (hdec : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ ρ) →
      P1.Xf.DecM fun p p' => (critHessZ K W0 V (Ustar V) p p' : ℂ))
    (hBT : ∀ Lc : ℕ+, CritCoeff.BoundT K W0 r ρ 2 c₁ C₁ Lc (K.fineSide Lc)) (hC₂ : 0 < C₂)
    (hCmp : CritCoeff.Compare K W0 r ρ 2 C₂)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, IsCritFamT K W0 r ρ (UT Lc)) (FI : S2.FreeIx K.b N) (x : Pt ℤ) (a : FreeIdx K.b N)
    (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    dirDeriv (coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1) 0
        ![e₁.shiftBy x, e₂.shiftBy x] ![Y₁, Y₂] =
      dirDeriv (coarseChart (fun V => Lst V (FI.e (x, a)) (FI.e (x, a))) 1) 0 ![e₁, e₂] ![Y₁, Y₂] := by
  have hsmT : ∀ (Lc : ℕ+) (s : FreeLinkT K.b (K.fineSide Lc) N), SmoothSlicesAt 2 (P1.entT K W0 (UT Lc) s) 0 :=
    fun Lc s => ((hBT Lc (UT Lc) (hUT Lc) 1 (S4.abs_one_lt_T hN hρ)).2 s s).2.2.1
  have hfam' := P1.shift_family hB hfam hdec x
  have h1 := tendsto_entry_p (fun p => P1.smooth_Lst hρ hBZ hfam' p 2) hfam' hC₂ hCmp UT hUT hsmT
    (FI.e (x, a)) e₁ e₂ Y₁ Y₂
  have h2 := tendsto_entry_p (fun p => P1.smooth_Lst hρ hBZ hfam p 2) hfam hC₂ hCmp UT hUT hsmT
    (FI.e (x, a)) e₁ e₂ Y₁ Y₂
  have heq := tendsto_nhds_unique h1 h2
  rw [P1.dirDeriv_shift_entry, mv_FI] at heq
  rw [← heq]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `|D²(log 𝒞)_{pp}(0)[e₁,e₂]| ≤ C₁⁺ |Y₁||Y₂| e^{-c₁|cell p - e₁|}` (`BoundZ`). -/
theorem abs_dLst_le (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁) (hBZ : CritCoeff.BoundZ K W0 r ρ 2 c₁ C₁)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (p : FreeLinkZ K.b N) (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    |dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂]| ≤
      max C₁ 0 * (‖Y₁‖ * ‖Y₂‖) * Real.exp (-(c₁ * pdist (cellZ K.b p.1.1.1) e₁.1)) := by
  have h := ((hBZ Ustar Cst Lst hfam 1 (YMFlow.Lib.Taylor.abs_one_lt K hρ)).2 p p).2.2.2 ![e₁, e₂] ![Y₁, Y₂]
  have hd := ptDiam_two_ge (cellZ K.b p.1.1.1) (cellZ K.b p.1.1.1) (fun i => (![e₁, e₂] i).1)
  have hd' : (pdist (cellZ K.b p.1.1.1) e₁.1 : ℝ) ≤
      (ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p.1.1.1] fun i => (![e₁, e₂] i).1) : ℝ) := by
    exact_mod_cast hd
  have hpr : ∏ i, ‖(![Y₁, Y₂] : Fin 2 → Lie N) i‖ = ‖Y₁‖ * ‖Y₂‖ := by rw [Fin.prod_univ_two]; rfl
  rw [hpr] at h
  refine h.trans ?_
  have hY : 0 ≤ ‖Y₁‖ * ‖Y₂‖ := by positivity
  have hex := Real.exp_le_exp.2 (show -(c₁ * (ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p.1.1.1]
      fun i => (![e₁, e₂] i).1) : ℝ)) ≤ -(c₁ * pdist (cellZ K.b p.1.1.1) e₁.1) by nlinarith)
  calc C₁ * Real.exp (-(c₁ * (ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p.1.1.1]
      fun i => (![e₁, e₂] i).1) : ℝ))) * (‖Y₁‖ * ‖Y₂‖) ≤
        max C₁ 0 * Real.exp (-(c₁ * pdist (cellZ K.b p.1.1.1) e₁.1)) * (‖Y₁‖ * ‖Y₂‖) := by
        gcongr
        exact le_max_left _ _
    _ = _ := by ring

theorem summable_dLst (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hBZ : CritCoeff.BoundZ K W0 r ρ 2 c₁ C₁)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    Summable fun p : FreeLinkZ K.b N => dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂] :=
  Summable.of_norm_bounded ((summable_cellF (Lib.Misc.K_b_pos K) hc₁ e₁.1).mul_left (max C₁ 0 * (‖Y₁‖ * ‖Y₂‖)))
    fun p => by rw [Real.norm_eq_abs]; exact abs_dLst_le hρ hc₁.le hBZ hfam p e₁ e₂ Y₁ Y₂

/-- **The regrouping on `ℤ⁴`**: `Σ_x D²ℓ(0)[e - x] = -½ Σ_p D²(log 𝒞)_{pp}(0)[e]`. -/
theorem tsum_ell_shift (hN : 0 < N) (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hB : CritField.Body K W0 r ρ)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r ρ n c₁ C₁)
    (hBZ2 : CritCoeff.BoundZ K W0 r ρ 2 c₁ C₁)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst)
    (hdec : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ ρ) →
      P1.Xf.DecM fun p p' => (critHessZ K W0 V (Ustar V) p p' : ℂ))
    (hBT : ∀ Lc : ℕ+, CritCoeff.BoundT K W0 r ρ 2 c₁ C₁ Lc (K.fineSide Lc)) (hC₂ : 0 < C₂)
    (hCmp : CritCoeff.Compare K W0 r ρ 2 C₂)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, IsCritFamT K W0 r ρ (UT Lc)) (FI : S2.FreeIx K.b N) (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    ∑' x : Pt ℤ, dirDeriv (coarseChart (P1.ellF FI Lst) 1) 0 ![e₁.shiftBy x, e₂.shiftBy x] ![Y₁, Y₂] =
      -(1 / 2) * ∑' p : FreeLinkZ K.b N,
        dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂] := by
  obtain ⟨g, hg⟩ : ∃ g : FreeLinkZ K.b N → ℝ,
      ∀ p, g p = dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂] := ⟨_, fun _ => rfl⟩
  have hgf : (fun p : FreeLinkZ K.b N => dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂]) = g :=
    funext fun p => (hg p).symm
  rw [hgf]
  have hs : Summable g := hgf ▸ summable_dLst hρ hc₁ hBZ2 hfam e₁ e₂ Y₁ Y₂
  have hs' : Summable fun xa : Pt ℤ × FreeIdx K.b N => g (FI.e xa) := (FI.e.summable_iff).2 hs
  have hterm : ∀ x : Pt ℤ, dirDeriv (coarseChart (P1.ellF FI Lst) 1) 0 ![e₁.shiftBy x, e₂.shiftBy x] ![Y₁, Y₂] =
      -(1 / 2) * ∑ a : FreeIdx K.b N, g (FI.e (x, a)) := fun x => by
    rw [P1.dirDeriv_ellB hρ hBZ hfam FI]
    refine congrArg (fun t => -(1 / 2) * t) (Finset.sum_congr rfl fun a _ => ?_)
    rw [hg]
    exact dirDeriv_Lst_shift hN hρ hB hBZ hfam hdec hBT hC₂ hCmp UT hUT FI x a e₁ e₂ Y₁ Y₂
  simp only [hterm]
  rw [tsum_mul_left, ← FI.e.tsum_eq, hs'.tsum_prod' fun x => (Summable.of_finite)]
  congr 1
  refine tsum_congr fun x => ?_
  rw [tsum_fintype]

end YMFlow.M2.Proofs.FixedField.P3
