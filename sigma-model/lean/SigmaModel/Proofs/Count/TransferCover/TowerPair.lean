module

public import SigmaModel.Proofs.Count.TransferCover.TowerFrame
public import SigmaModel.Proofs.Count.TransferCover.RowsDiff

/-! Common-depth row inputs for the two towers, L7055–L7071. -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

theorem coefBound_mono {p : PolyCoef} {σ : ℕ → ℕ → ℝ} {B B' : ℝ}
    (h : CoefBound p σ B) (hB : B ≤ B') : CoefBound p σ B' :=
  fun k hk => ⟨(h k hk).1, fun F => ((h k hk).2 F).trans hB⟩

theorem towerPairInputs {n L : ℕ} {φ : ℝ → ℝ} {Cl : StepClass}
    {T V : CountTower} (hT : T.IsRegular .plus φ n L Cl)
    (hV : V.IsRegular .minus φ n L Cl) (σ : ℕ → ℕ → ℝ) (rate d t : ℝ)
    (hrate : 0 ≤ rate) (hdt : d ≤ t)
    (s : StepScales n) (i : ℕ) (b W Kc : ℝ)
    (D : BulkPart ℂ n) {e v : Amb n} (h : IsFrame e v)
    (hd : T.DiffLe V (ordinaryGrid φ L) (i + 1) rate d)
    (hc : CoefBound (T.formal.poly (i + 1) - V.formal.poly (i + 1)) σ d)
    (hraw : CountRemainder.smoothNorm Periods.plane 7 (s.M (i + 1)) (s.u (i + 1)) 32
      (((T.stepData Cl s i b W Kc).onPlane D).smoothOut -
        ((V.stepData Cl s i b W Kc).onPlane D).smoothOut) ≤ ENNReal.ofReal t)
    (hstrength : ‖((T.stepData Cl s i b W Kc).restoration D h).strength -
      ((V.stepData Cl s i b W Kc).restoration D h).strength‖ ≤ t) :
    RowPairInputs ((T.stepData Cl s i b W Kc).restoration D h)
      ((V.stepData Cl s i b W Kc).restoration D h) σ t := by
  let R := (T.stepData Cl s i b W Kc).restoration D h
  let S := (V.stepData Cl s i b W Kc).restoration D h
  have hsym : R.sym = S.sym := hT.2.2.1.trans hV.2.2.1.symm
  have hc₀ : R.geom.c₀ = S.geom.c₀ := hT.2.2.2.c₀_eq.trans hV.2.2.2.c₀_eq.symm
  refine ⟨rfl, rfl, hsym, rfl, rfl, rfl, hc₀, rfl, rfl, hraw, ?_, ?_, hstrength⟩
  · intro e'
    have hh := EdgeCoef.distLe_row hrate hd.root e'
    simpa [rootRow, StepData.restoration, CountTower.stepData, FormalTower.stepData,
      FormalTower.rules, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane] using
      hh.2.trans hdt
  · rw [restoration_poly_eq hT, restoration_poly_eq hV]
    exact coefBound_mono hc hdt

end SigmaModel.CountTransferCover

