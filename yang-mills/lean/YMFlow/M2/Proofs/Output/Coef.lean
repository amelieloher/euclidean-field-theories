module

public import YMFlow.M2.Proofs.Output.Series
import YMFlow.Lib.Taylor.Taylor23

/-!
# The forms `G'_{h,l}` as limits of torus derivatives

`G'_{h,l} = seriesForms (l + 2h - 2) l` (both sides `0` for `l = 0` and `(h, l) = (0, 1)`), so `G'_{h,l}` at
`e_1, …, e_l` and `X_1, …, X_l` is the limit of the mixed derivatives at `0` of `P^Λ_{l+2h-2}` at the projected
links (`tendsto_gprime`). An identity between torus derivatives which holds for large `L_c` gives the
identity for `G'_{h,l}` (`gprime_eq_of_eventually`); the invariance principle `torusPj_inv`: a map `Φ` of the coarse
torus fields which leaves the Laplace integral unchanged leaves `P^Λ_j` unchanged (uniqueness of the expansion).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Filter Topology Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem gprime_eq_series (K : Construction N ε) (H : HaarChart N) (q : ℕ) (Kq : Kern)
    (G : ℕ → (l : ℕ) → Form N l) (h l : ℕ) :
    GprimeZ K H q Kq G h l = seriesForms K H q Kq G (l + 2 * h - 2) l := by
  unfold seriesForms
  by_cases hm : 1 ≤ l ∧ l ≤ l + 2 * h - 2 + 2 ∧ (l + 2 * h - 2 + 2 - l) % 2 = 0
  · rw [if_pos hm]
    have : (l + 2 * h - 2 + 2 - l) / 2 = h := by omega
    rw [this]
  · rw [if_neg hm]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [GprimeZ, Lib.Taylor.toForm_zero]
    · have hh : h = 0 := by omega
      have hl1 : l = 1 := by omega
      subst hh hl1
      have : primeCoord (N := N) (Kq.prime K.params) 1 = 0 := by
        funext s
        simp [primeCoord]
      simp [GprimeZ, this, Lib.Taylor.toForm_zero]

/-- **`G'_{h,l}` is the limit of the torus derivatives.** -/
theorem tendsto_gprime (K : Construction N ε) (hP : _root_.YMFlow.M2.HeatGauss.PartP K)
    (hG : _root_.YMFlow.M2.HeatGauss.PartG K) (hGT : _root_.YMFlow.M2.GraphsTorus.Stmt N ε K)
    (hF : _root_.YMFlow.Fluctuation.Stmt N ε K) (hDN : DerivNorm.Stmt N) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Tendsto (fun Lc : ℕ+ => dirDeriv (torusPj K W H (K.fineSide Lc) (l + 2 * h - 2)) 0
        (fun i => projLink Lc (es i)) Xs)
      atTop (𝓝 (GprimeZ K H q (W 0).kernel (actionForms W) h l es Xs)) := by
  rw [gprime_eq_series]
  exact tendsto_series K hP hG hGT hF hDN W hW H _ l es Xs

/-- The hypotheses of l.output which the torus derivatives use. -/
structure Hyps (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop where
  hL : _root_.YMFlow.M2.Laplace.Stmt N ε K
  hHG : _root_.YMFlow.M2.HeatGauss.Stmt N ε K
  hGT : _root_.YMFlow.M2.GraphsTorus.Stmt N ε K
  hF : _root_.YMFlow.Fluctuation.Stmt N ε K
  hDN : DerivNorm.Stmt N

theorem Hyps.tendsto {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h l : ℕ) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Tendsto (fun Lc : ℕ+ => dirDeriv (torusPj K W H (K.fineSide Lc) (l + 2 * h - 2)) 0
        (fun i => projLink Lc (es i)) Xs)
      atTop (𝓝 (GprimeZ K H q (W 0).kernel (actionForms W) h l es Xs)) :=
  tendsto_gprime K hy.hHG.1 hy.hHG.2.1 hy.hGT hy.hF hy.hDN W hW H h l es Xs

/-- An identity of the torus derivatives for large `L_c` gives the identity of the coefficients. -/
theorem Hyps.gprime_eq {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h l : ℕ) (es es' : Fin l → Link ℤ) (Xs Xs' : Fin l → Lie N) (m : ℕ)
    (he : ∀ Lc : ℕ+, m ≤ (Lc : ℕ) →
      dirDeriv (torusPj K W H (K.fineSide Lc) (l + 2 * h - 2)) 0 (fun i => projLink Lc (es' i)) Xs' =
        dirDeriv (torusPj K W H (K.fineSide Lc) (l + 2 * h - 2)) 0 (fun i => projLink Lc (es i)) Xs) :
    GprimeZ K H q (W 0).kernel (actionForms W) h l es' Xs' =
      GprimeZ K H q (W 0).kernel (actionForms W) h l es Xs := by
  refine tendsto_nhds_unique (hy.tendsto W hW H h l es' Xs') ?_
  refine (hy.tendsto W hW H h l es Xs).congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.succPNat m)] with Lc hLc
  have : ((Nat.succPNat m : ℕ+) : ℕ) ≤ Lc := hLc
  rw [Nat.succPNat_coe] at this
  exact (he Lc (by omega)).symm

/-- **The invariance principle.** -/
theorem torusPj_inv (K : Construction N ε) (hL : _root_.YMFlow.M2.Laplace.Stmt N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (Lc : ℕ+) (Φ : Field (Torus Lc) (Lie N) → Field (Torus Lc) (Lie N))
    (hΦ : ∀ c' β : ℝ, ∀ B, 0 < c' → c' ≤ K.δ₀ / 4 → laplaceInt K W Lc c' β (Φ B) = laplaceInt K W Lc c' β B)
    (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H (K.fineSide Lc) j (Φ B) = torusPj K W H (K.fineSide Lc) j B := by
  have h1 := torusBA K hL W hW H Lc
  have h2 : IsTorusBlockAverage K W Lc (fun j B => torusPj K W H (K.fineSide Lc) j (Φ B)) := by
    refine ⟨h1.1, ?_⟩
    obtain ⟨c₀, hc₀, hc₀δ, hP⟩ := h1.2
    refine ⟨c₀, hc₀, hc₀δ, fun c' hc' hc'₀ B J => ?_⟩
    obtain ⟨C, β₀, hβ₀, hb⟩ := hP c' hc' hc'₀ (Φ B) J
    refine ⟨C, β₀, hβ₀, fun β hβ => ?_⟩
    have e1 := hΦ c' β B hc' (hc'₀.trans hc₀δ)
    have := hb β hβ
    rwa [e1] at this
  exact torus_unique K W h2 h1 j B

/-- `dirDeriv` after a linear change of the field which maps the directions. -/
theorem dirDeriv_comp {R : Type} [CommRing R] [DecidableEq R] {j : ℕ} (F : Field R (Lie N) → ℝ)
    (Φ : Field R (Lie N) → Field R (Lie N)) (hF : ∀ B, F (Φ B) = F B) (es es' : Fin j → Link R)
    (Xs Xs' : Fin j → Lie N)
    (hΦ : ∀ t : Fin j → ℝ, Φ (∑ i, t i • atLink (es' i) (Xs' i)) = ∑ i, t i • atLink (es i) (Xs i)) :
    dirDeriv F 0 es Xs = dirDeriv F 0 es' Xs' := by
  unfold dirDeriv
  simp only [zero_add]
  congr 2
  funext t
  rw [← hΦ, hF]

end YMFlow.M2.Proofs.Output
