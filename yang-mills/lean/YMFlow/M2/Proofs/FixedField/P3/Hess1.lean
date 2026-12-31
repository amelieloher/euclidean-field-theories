module

public import YMFlow.M2.Proofs.FixedField.P3.TorH
public import YMFlow.M2.Proofs.FixedField.P3.LimW
public import YMFlow.M2.Proofs.FixedField.P3.LimL
public import YMFlow.M2.Proofs.FixedField.P3.TorOne
public import YMFlow.M2.Proofs.FixedField.S1.Limit
public import YMFlow.Lib.Resolvent.Resolvent08
public import YMFlow.Lib.Resolvent.Resolvent09
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Laplace.RQ17

/-!
# l.fixedfield (i), helper: the block `P₂₂` as a limit of torus Hessians

`P₂₂ = lim ½ symD Hc^L` (`S1.block_limits`), `½ symD Hc = D²Wc₁ - ½ Σ_s D²(log 𝒞)_{ss}` (`hess_Hc`), and the
limits of the two parts (`tendsto_hessW`, `tendsto_hessL`):
`P₂₂(e₁,e₂)[Y₁,Y₂] = Σ_{h,h'} K₁(h,h') Σ_α J_α(h,e₁)Y₁ J_α(h',e₂)Y₂ - ½ Σ_p D²(log 𝒞)_{pp}(0)[e₁,e₂;Y₁,Y₂]`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Equiv

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}

/-- The torus identity `½ symD Hc = D²Wc₁ - ½ Σ_s D²(log 𝒞)_{ss}` at a pair of coarse links. -/
theorem symD_Hc_eq (hN : 0 < N) (H : HaarChart N) {r ρ cH : ℝ} (hB : CritField.Body K (W 0) r ρ)
    (hr : 0 < r) (hρ : 0 < ρ)
    (hcrit : ∀ r₁, 0 < r₁ → r₁ ≤ r → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r₁ r')
    (hη : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V) (hq : 1 ≤ q) {Lc : ℕ+}
    {U : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} (hT : S1.CritT K (W 0) Lc r ρ cH U)
    {c₂ C₂ : ℝ} (hBT : CritCoeff.BoundT K (W 0) r ρ 2 c₂ C₂ Lc (K.fineSide Lc))
    (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    1 / 2 * S1.symD (S1.Hc K W U) 2 ![e₁, e₂] ![Y₁, Y₂] =
      ∑ g, ∑ g', perKern (K.fineSide Lc) (K.fineSide Lc) (W ⟨1, by omega⟩).kernel g g' *
        ∑ α, tJ K U g α (projLink Lc e₁) Y₁ * tJ K U g' α (projLink Lc e₂) Y₂ -
      1 / 2 * ∑ s, dirDeriv (P1.entT K (W 0) U s) 0 ![projLink Lc e₁, projLink Lc e₂] ![Y₁, Y₂] := by
  have hU1 : U 1 = 1 := ustarT_one hB hN hr.le hρ.le hT.crit
  have hsm : ∀ s, ContDiffAt ℝ 2 (P1.entT K (W 0) U s) 0 := fun s =>
    S1.contDiffAt_of_slices ((hBT U hT.crit 1 (S4.abs_one_lt_T hN hρ)).2 s s).2.2.1
  have h : 1 / 2 * S1.symD (S1.Hc K W U) 2 ![e₁, e₂] ![Y₁, Y₂] =
      fderiv ℝ (fderiv ℝ (S1.Wc K W U ⟨1, by omega⟩)) 0 (atLink (projLink Lc e₁) Y₁)
          (atLink (projLink Lc e₂) Y₂) -
        1 / 2 * ∑ s, fderiv ℝ (fderiv ℝ (P1.entT K (W 0) U s)) 0 (atLink (projLink Lc e₁) Y₁)
          (atLink (projLink Lc e₂) Y₂) :=
    hess_Hc hN H hB hr hρ hcrit hT hq hU1 hη hsm
      (fun i => atLink (projLink Lc ((![e₁, e₂] : Fin 2 → Link ℤ) i)) ((![Y₁, Y₂] : Fin 2 → Lie N) i))
  rw [h, hess_Wc_links hN hT hρ hU1 hη ⟨1, by omega⟩ (projLink Lc e₁) (projLink Lc e₂) Y₁ Y₂]
  have h3 : ∀ s, fderiv ℝ (fderiv ℝ (P1.entT K (W 0) U s)) 0 (atLink (projLink Lc e₁) Y₁)
      (atLink (projLink Lc e₂) Y₂) = dirDeriv (P1.entT K (W 0) U s) 0 ![projLink Lc e₁, projLink Lc e₂] ![Y₁, Y₂] :=
    fun s => (YMFlow.Lib.Laplace.dirDeriv_two _ _ (hsm s) _ _ _ _).symm
  simp only [h3]

/-- **The block `P₂₂` at a pair of links**, from the torus limits. -/
theorem p22_eq (hN : 0 < N) (H : HaarChart N) {P : ℕ → (l : ℕ) → Form N l} (hP : IsBlockAverage K W P)
    {r ρ cH : ℝ} (hB : CritField.Body K (W 0) r ρ) (hr : 0 < r) (hρ : 0 < ρ)
    (hcrit : ∀ r₁, 0 < r₁ → r₁ ≤ r → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r₁ r')
    (hη : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V) (hq : 1 ≤ q)
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hT : ∀ Lc, S1.CritT K (W 0) Lc r ρ cH (UT Lc))
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K (W 0) r ρ Ustar Cst Lst)
    {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hBZ1 : CritCoeff.BoundZ K (W 0) r ρ 1 c₁ C₁)
    (hBT1 : ∀ Lc : ℕ+, CritCoeff.BoundT K (W 0) r ρ 1 c₁ C₁ Lc (K.fineSide Lc)) (hC₂ : 0 < C₂)
    (hCmp1 : CritCoeff.Compare K (W 0) r ρ 1 C₂)
    {c₂ C₂' C₃ : ℝ} (hc₂ : 0 < c₂) (hBT2 : ∀ Lc : ℕ+, CritCoeff.BoundT K (W 0) r ρ 2 c₂ C₂' Lc (K.fineSide Lc))
    (hC₃ : 0 < C₃) (hCmp2 : CritCoeff.Compare K (W 0) r ρ 2 C₃)
    (hsmZ : ∀ p : FreeLinkZ K.b N, SmoothSlicesAt 2 (coarseChart (fun V => Lst V p p) 1) 0)
    (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    P 2 2 ![e₁, e₂] ![Y₁, Y₂] =
      ∑' hh : Link ℤ × Link ℤ, (W ⟨1, by omega⟩).kernel hh.1 hh.2 *
          ∑ α, dJ Ustar hh.1 α e₁ Y₁ * dJ Ustar hh.2 α e₂ Y₂ -
        1 / 2 * ∑' p : FreeLinkZ K.b N, dirDeriv (coarseChart (fun V => Lst V p p) 1) 0 ![e₁, e₂] ![Y₁, Y₂] := by
  obtain ⟨K₂, hK₂, hwn⟩ := YMFlow.Lib.Resolvent.exists_wnorm (N := N) (W 0).c_pos
  have hR := YMFlow.Lib.OneStep.wrow_of_wnorm (by positivity) (hwn Cj (W ⟨1, by omega⟩).toLocalTerms)
  have hA := tendsto_hessW hN (YMFlow.Lib.Resolvent.kernel_transInv (W ⟨1, by omega⟩).toLocalTerms)
    (half_pos (W 0).c_pos) hR hρ hc₁ hBZ1 hBT1 hfam hC₂ hCmp1 UT (fun Lc => (hT Lc).crit) e₁ e₂ Y₁ Y₂
  have hL := tendsto_hessL hN hρ hc₂ hsmZ hBT2 hfam hC₃ hCmp2 UT (fun Lc => (hT Lc).crit) e₁ e₂ Y₁ Y₂
  have hlim := hA.sub (hL.const_mul (1 / 2))
  have hblk := (S1.block_limits hN H hP hB hr hρ hcrit UT hT).2.2.2 ![e₁, e₂] ![Y₁, Y₂]
  refine tendsto_nhds_unique hblk (hlim.congr fun Lc => ?_)
  exact (symD_Hc_eq hN H hB hr hρ hcrit hη hq (hT Lc) (hBT2 Lc) e₁ e₂ Y₁ Y₂).symm

end YMFlow.M2.Proofs.FixedField.P3
