module

public import SigmaModel.Statements.Lift.Product

/-! At L4289 the finitely many derivative orders in L4117–L4128 require a common
accuracy, error budget, and margin. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.LiftProductError

theorem uniform_offsets (hOffset : LiftOffsetBound.Stmt)
    {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L) (hdy : IsDyadic L)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {K : StepRules} {C_L : ℝ}
    {σpoly : ℕ → ℕ → ℝ} {d : ℕ → ℕ} {c C : ℝ}
    (hK : LocRegularRules K φ L A C_L σpoly) (hc : 0 < c) (hC : c ≤ C)
    {P Dlog H M₀ : ℝ} (hP : 1000 ≤ P) (hH : 2 ≤ H) (hM₀ : 0 < M₀)
    {Dcut : ℕ} (hDcut : 1 ≤ Dcut) (hfar : LocDerivativeFar.AtExponent Dcut)
    (p a : ℝ) (r : ℕ) (hp : 1 ≤ p) (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧
    ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ) (Cerror : ℝ), 0 < Cerror →
    ∃ W P₀ : ℝ, 0 < W ∧ 0 < P₀ ∧
    ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
      let X := rectChain t w
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      ∀ (i : Fin J), i.val < m₀ → 1 ≤ b i → ∀ (D : LiftStepData n L),
        D.Matches K b κ Cfree i → D.IsLocal φ A F σpoly C_L d Cjet →
        D.order = Jorder → D.upper = C →
        (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
        (∀ (α : LiftLabel (X.Grp (i.val + 1)) n),
          let z := fun q : X.LocHistory J n =>
            X.liftError K.grid b β i (D.kernel X i) (Pi.single α 1) (q i.castSucc) (q i.succ)
          MemLp z (ENNReal.ofReal (2 * p)) μ ∧
          eLpNorm z (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (Cerror * (b i) ^ (-M))) →
        ∀ h, 1 ≤ h → h < r → ∀ τ,
          X.liftOffsetNorm K.grid b β i (D.kernel X i) τ h (2 * p) ≤
            ENNReal.ofReal (W * (b i) ^ (-a)) := by
  classical
  let I := {h : Fin r // 1 ≤ h.val}
  have h (j : I) := hOffset n hn φ A F L hL hdy K C_L σpoly d c C hK hc hC
    P Dlog H M₀ hP hH hM₀ Dcut hDcut hfar p a j.val.val hp ha j.property
  choose m hm hs using h
  let M := 1 + ∑ j : I, m j
  have hM (j : I) : m j ≤ M := by
    have h := Finset.single_le_sum (f := m) (fun j _ => (hm j).le) (Finset.mem_univ j)
    dsimp [M]
    linarith
  have hmSum : 0 ≤ ∑ j : I, m j := Finset.sum_nonneg fun j _ => (hm j).le
  refine ⟨M, by dsimp [M]; linarith, ?_⟩
  intro Jorder Cjet Cerror hCe
  have hh (j : I) := hs j Jorder Cjet Cerror hCe
  choose wgt per hw hp' hrest using hh
  let W := 1 + ∑ j : I, wgt j
  let P₀ := 1 + ∑ j : I, per j
  have hW (j : I) : wgt j ≤ W := by
    have h := Finset.single_le_sum (f := wgt) (fun j _ => (hw j).le) (Finset.mem_univ j)
    dsimp [W]
    linarith
  have hPer (j : I) : per j ≤ P₀ := by
    have h := Finset.single_le_sum (f := per) (fun j _ => (hp' j).le) (Finset.mem_univ j)
    dsimp [P₀]
    linarith
  have hwSum : 0 ≤ ∑ j : I, wgt j := Finset.sum_nonneg fun j _ => (hw j).le
  refine ⟨W, P₀, by dsimp [W]; linarith,
    by dsimp [P₀]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => (hp' j).le)], ?_⟩
  intro Pper hPper
  have hhh (j : I) := hrest j Pper ((hPer j).trans hPper)
  choose cut hcut hfinal using hhh
  let B₀ := 2 + ∑ j : I, cut j
  have hB₀ (j : I) : cut j ≤ B₀ := by
    have h := Finset.single_le_sum (f := cut) (fun j _ => (zero_lt_one.trans (hcut j)).le)
      (Finset.mem_univ j)
    dsimp [B₀]
    linarith
  have hsum : 0 ≤ ∑ j : I, cut j := Finset.sum_nonneg
    (fun j _ => (zero_lt_one.trans (hcut j)).le)
  refine ⟨B₀, by dsimp [B₀]; linarith, ?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hform hbase hfree hhist hB X μ i hi hb D
    hmatch hloc ho hu hspec herr h hh hr τ
  let j : I := ⟨⟨h, hr⟩, hh⟩
  have he := hfinal j s β b B Y κ Cfree J m₀ t w hform hbase hfree hhist
    ((hB₀ j).trans hB) i hi D hmatch hloc ho hu hspec (fun α =>
      ⟨(herr α).1, (herr α).2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
          (neg_le_neg (hM j))) hCe.le))⟩) τ
  change X.liftOffsetNorm K.grid b β i (D.kernel X i) τ h (2 * p) ≤
    ENNReal.ofReal (wgt j * (b i) ^ (-a)) at he
  exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hW j)
    (Real.rpow_nonneg (by linarith) _)))

end SigmaModel.LiftProductError
