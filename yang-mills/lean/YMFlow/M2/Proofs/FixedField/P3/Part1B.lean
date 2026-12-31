module

public import YMFlow.M2.Proofs.FixedField.P3.Part1A
public import YMFlow.M2.Proofs.FixedField.P3.Hess1
public import YMFlow.Lib.Taylor.Taylor24

/-!
# l.fixedfield (i), helper: `K_𝔣` on `ℤ⁴`

`K_𝔣(e₁,e₂)[Y₁,Y₂] = Σ_x 𝔣^ℓ(e - x) + Σ_x 𝔣^W(e - x)
  = -½ Σ_p D²(log 𝒞)_{pp}(0)[e₁,e₂;Y₁,Y₂] + Σ_{h,h'} K₁(h,h') Σ_α J_α(h,e₁)Y₁ J_α(h',e₂)Y₂`
(`tsum_ell_shift`, `tsum_Fw_shift`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r ρ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem shift_fin2 (e₁ e₂ : Link ℤ) (x : Pt ℤ) :
    (fun i => ((![e₁, e₂] : Fin 2 → Link ℤ) i).shiftBy x) = ![e₁.shiftBy x, e₂.shiftBy x] := by
  funext i; fin_cases i <;> rfl

/-- **`K_𝔣` at a pair of links.** -/
theorem dform_eq (hN : 0 < N) (hρ : 0 < ρ) (hB : CritField.Body K W0 r ρ)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r ρ n c₁ C₁)
    {c₂ C₂ : ℝ} (hc₂ : 0 < c₂) (hBZ2 : CritCoeff.BoundZ K W0 r ρ 2 c₂ C₂)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst)
    (hdec : ∀ V : Field ℤ (SU N), (∀ f, absSU (V f) ≤ ρ) →
      P1.Xf.DecM fun p p' => (critHessZ K W0 V (Ustar V) p p' : ℂ))
    (hBT2 : ∀ Lc : ℕ+, CritCoeff.BoundT K W0 r ρ 2 c₂ C₂ Lc (K.fineSide Lc)) {C₃ : ℝ} (hC₃ : 0 < C₃)
    (hCmp2 : CritCoeff.Compare K W0 r ρ 2 C₃)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hUT : ∀ Lc, IsCritFamT K W0 r ρ (UT Lc)) (FI : S2.FreeIx K.b N)
    (hsm : ∀ g α, SmoothSlicesAt 1 (Lib.Taylor.Gα Ustar g α) 0)
    {D : Form N 2} {cD M CJ c₁ : ℝ} (hD : P1.Dec2 D cD M) (hcD : 0 < cD) (hJ : P2.JBound Ustar K.b CJ c₁)
    {Df : (l : ℕ) → Form N l} (hDf : Df 2 = D) {Kk : Kern}
    (hDF : ∀ (h h' : Link ℤ) (a a' : Lie N), densityForm Df ![h, h'] ![a, a'] = Kk h h' * inner ℝ a a')
    (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    densityForm (dens (fadd (P1.ddForm (coarseChart (P1.ellF FI Lst) 1) 2) (P2.FwF D Ustar K.b)))
        ![e₁, e₂] ![Y₁, Y₂] =
      ∑' hh : Link ℤ × Link ℤ, Kk hh.1 hh.2 * ∑ α, dJ Ustar hh.1 α e₁ Y₁ * dJ Ustar hh.2 α e₂ Y₂ -
        1 / 2 * ∑' p : FreeLinkZ K.b N, dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂] := by
  subst hDf
  rw [densityForm_dens_fadd (half_pos hc₂) (half_pos (lt_min hcD hJ.2.1))
    (norm_Fell_le hρ hc₂.le hBZ hBZ2 hfam FI) (P2.norm_FwF_le hD hcD hJ)]
  have e1 : ∑' x : Pt ℤ, P1.ddForm (coarseChart (P1.ellF FI Lst) 1) 2
        (fun i => ((![e₁, e₂] : Fin 2 → Link ℤ) i).shiftBy x) ![Y₁, Y₂] =
      ∑' x : Pt ℤ, dirDeriv (coarseChart (P1.ellF FI Lst) 1) 0 ![e₁.shiftBy x, e₂.shiftBy x] ![Y₁, Y₂] :=
    tsum_congr fun x => by
      rw [shift_fin2]; exact P1.ddForm_apply (P1.smooth_ellB hρ hBZ hfam FI 2) _ _
  have e2 : ∑' x : Pt ℤ, P2.FwF (Df 2) Ustar K.b
        (fun i => ((![e₁, e₂] : Fin 2 → Link ℤ) i).shiftBy x) ![Y₁, Y₂] =
      ∑' x : Pt ℤ, P2.FwF (Df 2) Ustar K.b ![e₁.shiftBy x, e₂.shiftBy x] ![Y₁, Y₂] :=
    tsum_congr fun x => by rw [shift_fin2]
  rw [e1, e2, tsum_ell_shift hN hρ hc₂ hB hBZ hBZ2 hfam hdec hBT2 hC₃ hCmp2 UT hUT FI e₁ e₂ Y₁ Y₂,
    tsum_Fw_shift hN hρ hB hfam hsm hD hcD hJ hDF e₁ e₂ Y₁ Y₂]
  ring

end YMFlow.M2.Proofs.FixedField.P3
