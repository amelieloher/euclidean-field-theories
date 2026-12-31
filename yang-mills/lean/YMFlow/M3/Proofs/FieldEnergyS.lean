module

public import YMFlow.M3.Proofs.FieldEnergyS.Asm
public import YMFlow.M3.Proofs.FieldEnergyS.ClauseAll
public import YMFlow.M2.Statements.Heat
public import YMFlow.M1.Statements.Gauss

/-!
# l.fieldenergy (Lemma B.1): `a_{∞,2} = 2[t²]𝔉₂(t)` for every gauge condition

The absolute convergence of `𝔉₂` is `f2AbsConvS_of_gauge` (Part A). The identity (`energy`) follows from the critical family of
l.criticalfield on the tori of side `m + 1`, the graphs of x.vacuumgraphs, the limit of the second derivatives of `F₂` of
x.reproduction, the Maxwell coefficients of l.flowseries (iv) and l.fieldmaxwell (Part B, `CSeq.energy`).
-/

public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

/-- The sides of the tori. -/
def side (m : ℕ) : ℕ+ := ⟨m + 1, m.succ_pos⟩

theorem side_tendsto : Tendsto (fun m => (side m : ℕ)) atTop atTop := tendsto_add_atTop_nat 1

/-- **The identity.** -/
theorem energy {N : ℕ} {ε : ℝ} {K : Construction N ε} (hR : M3.Reproduction.Stmt N ε K) (hV : M3.VacuumGraphs.Stmt N ε K)
    (hS : M2.FlowSeries.Stmt N ε K) (hC : M2.CriticalField.Stmt N ε K) (hFM : M2.FieldMaxwell.Stmt N) {q : ℕ} (hq : 2 ≤ q)
    (Fd : M2.PertFlow K q) {T : Type} {TT : ℕ+ → Type} {G : GaugeCond N T TT} (hG : IsGaugeCond K.b G) {X : Lie N}
    (hX : ‖X‖ = 1) (H : HaarChart N) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hG0 : IsTreeInv0 K (Fd.Winf ⟨0, by omega⟩) X G0) :
    Fd.ainf 2 = 2 * frakF2 K (Fd.Winf ⟨0, by omega⟩) (Fd.Winf ⟨1, by omega⟩) (Fd.Winf ⟨2, by omega⟩) H X G.tgZ G.onZ G0 2 := by
  obtain ⟨hR1, -, hR3⟩ := hR q hq Fd
  choose F hF using fun m => hR1 (side m)
  obtain ⟨-, -, hM0, hM, -⟩ := (hS q (by omega) Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit
  obtain ⟨c₀, hc₀, -, hC⟩ := hC.2 q (by omega) Fd
  obtain ⟨η, hη, hlog⟩ := YMFlow.Lib.Taylor.expSU_logSU_of_absSU (N := N) (YMFlow.Lib.Critical.hN1 K)
  obtain ⟨r', hr', hC⟩ := hC (min c₀ η) (lt_min hc₀ hη) (min_le_left _ _)
  obtain ⟨hB1, hB2, hB3⟩ := hC r' hr' le_rfl
  obtain ⟨UZ, CZ, LZ, UT, c₁, C₁, C₂, h, hu, hbZ, cH, hcH, hpos⟩ := YMFlow.Lib.Critical.exists_family side_tendsto (lt_min hc₀ hη) hr'
    (fun V hV => hlog V (hV.trans (min_le_right _ _))) hB1 hB2
  obtain ⟨δ, c, C, g, hrep, htg⟩ := GSeq.of hG side_tendsto
  have hgr := fun m => (CSeq.graph_ev (h := h)) H m (F2 := F m 2) (S := fun V U => graphSumT K (Fd.Winf ⟨0, by omega⟩)
    (Fd.Winf ⟨1, by omega⟩) (Fd.Winf ⟨2, by omega⟩) H V U (G.tgT (YMFlow.Lib.Critical.fS K side m)) (G.onT (YMFlow.Lib.Critical.fS K side m)) 2 le_rfl) (by
      obtain ⟨cv, hcv, h1⟩ := hV q hq Fd (side m) (F m) (hF m) T TT G hG H
      refine ⟨cv, hcv, fun c' h0 h2 => ?_⟩
      obtain ⟨c'', hc'', κ, h3⟩ := h1 c' h0 h2
      exact ⟨c'', hc'', κ, fun V hV U hU => h3 V hV _ U hU⟩)
  choose κ hκ using hgr
  refine ((CSeq.energy (h := h)) g _ _ H hFM (Fd.Winf ⟨0, by omega⟩).c_pos hM0 (hM ⟨2, by omega⟩ two_ne_zero) hu htg hrep hcH hpos hbZ hB3 hX
    hG0 (Fd.ainf 2) hκ fun es Ys => ?_).symm
  have h4 := hR3 side F side_tendsto hF 2 2 le_rfl (by norm_num) es Ys
  rw [if_neg (by decide)] at h4
  exact h4

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Reproduction.Stmt N ε K) → (_root_.YMFlow.M3.VacuumGraphs.Stmt N ε K) → (_root_.YMFlow.M2.FlowSeries.Stmt N ε K) → (_root_.YMFlow.M2.CriticalField.Stmt N ε K) → (_root_.YMFlow.M2.FieldMaxwell.Stmt N) → (_root_.YMFlow.M2.FieldDensity.Stmt N) → (_root_.YMFlow.M2.FixedField.Stmt N ε K) → (_root_.YMFlow.M2.Laplace.Stmt N ε K) → (_root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) → (_root_.YMFlow.M2.GraphsTorus.Stmt N ε K) → (_root_.YMFlow.M2.HeatGauss.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) → _root_.YMFlow.M3.FieldEnergyS.Stmt N ε K := by
  intro N ε K hR hV hS hC hFM _ _ _ _ _ _ _ q hq Fd T TT G hG X hX H G0 hG0
  have e0 : (0 : Fin (q + 1)) = ⟨0, by omega⟩ := rfl
  have e1 : (1 : Fin (q + 1)) = ⟨1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (show 1 < q + 1 by omega))
  have e2 : (2 : Fin (q + 1)) = ⟨2, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (show 2 < q + 1 by omega))
  refine ⟨fun nt => f2AbsConvS_of_gauge _ _ _ hG hX H hG0 nt, ?_⟩
  rw [e1, e2]
  exact energy hR hV hS hC hFM hq Fd hG hX H hG0

end YMFlow.M3.Proofs.FieldEnergyS
