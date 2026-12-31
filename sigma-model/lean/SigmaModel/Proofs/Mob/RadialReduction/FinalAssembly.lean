module

public import SigmaModel.Proofs.Mob.RadialReduction.OutputBounds
public import SigmaModel.Proofs.Mob.RadialReduction.MeanControl

/-! L5237–L5240. Assemble the prepared tuple and radial approximation estimates. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

theorem final_assembly {n L i l c r : ℕ} [NeZero L] (hli : l ≤ i)
    (φ : ℝ → ℝ) {g : ℕ → StepGrid} (hg : g = fun _ => ordinaryGrid φ L)
    (b B : ℕ → ℝ) (β Pper bmin gap M p : ℝ) (hp : 2 ≤ p) (p' : ℝ≥0)
    (hpp : p.toNNReal ≤ p') (N : ℕ) (hb : 1 ≤ B i)
    (Cψ Ctuple : ℝ) (hCψ : 0 ≤ Cψ) (hCtuple : 0 ≤ Ctuple)
    (Z A : ℝ) (hA : 0 < A) (hZ : 0 < Z)
    (a : Fin (r+1) → ℝ) (Ψ : Amb n → Amb n) (T : SpinPredictionData n 1 g b 0)
    (F : ∀ x : Lattice, LocalTest
      (spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0 x l) (spinRadius 1 (b l))) n 1 1 1)
    (hF : ∀ x (q : Lattice → Amb n), (F x).test (fun v => q v.1) =
      A⁻¹ • T.test l x (fun v => q v.1))
    (htranslate : ∀ (x z : Lattice) (q : Config Lattice n),
      T.test l (x+((L:ℤ)^l) • z) (fun v => q v.1) =
        T.test l x (fun v => q (v.1+z)) ∧
      T.amplitude l (x+((L:ℤ)^l) • z) = T.amplitude l x)
    (hweight : ∀ x, 0 ≤ T.amplitude l x/Z ∧ T.amplitude l x/Z ≤ 4) :
    let j := i+c
    let d := 2*r+1
    let periods := reductionPeriods L N j B bmin gap (B i) Pper
    let eT := Ctuple*(B i)^(-M-3)
    let eA := Cψ*(B i)^(-M-1)
    ∀ (_hperiod : ∀ t ∈ periods, j ≤ t.k ∧
      IsProbabilityMeasure (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k)),
    (∀ (y : Fin 2 → Fin (L^c)) (jdeg : Fin (r+1)) (τ : Fin (2*jdeg.val+1) → Fin 2 → Fin (L^i)),
      ∃ G : LocalTest (spinWindow 0 (spinRadius 1 (b j))) n (2*jdeg.val+1) 1 ((d:ℝ)*(2*B i)),
        ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (J : Fin (2*jdeg.val+1) → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p'
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              ((∏ k : Fin (2*jdeg.val+1), (F (cellOffset (cellOffset 0 y) (τ k))).test
                (fun v => q ⟨l,by omega⟩
                  ((t.X.per l).proj (tupleShift φ L j l x+v.1))) (fun _ => J k)) -
              G.test (fun v => q ⟨j,by omega⟩ ((t.X.per j).proj (x+v.1))) J)) eT) →
    (∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (y : Lattice),
      SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p.toNNReal
        (fun q => Ψ (spinMeanVector 0 (L^i) Z t.X y none (q 0)) -
          ∑ jdeg : Fin (r+1), a jdeg • radialContract n jdeg.val
            (tensorPow (2*jdeg.val+1) (referenceMean (D := L^i) (l := l) T Z t.X y
              (by omega) q))) eA) →
    let Cw := ∑ jdeg : Fin (r+1), |a jdeg| * (4*A)^(2*jdeg.val+1) * ‖radialContract n jdeg.val‖
    let Kw := ∑ jdeg : Fin (r+1), |a jdeg| * (4*A)^(2*jdeg.val+1) * ‖radialContract n jdeg.val‖ *
      ((Fintype.card (Fin (2*jdeg.val+1) → Fin n)):ℝ)
    let C := 1+Cψ+2*d*Cw+Ctuple*Kw
    ∃ W : (spinWindow 0 (spinRadius 1 (b j)) → Amb n) → Amb n,
      SpinCOne W ∧ (∀ q : Config (spinWindow 0 (spinRadius 1 (b j))) n,
        ‖W (ambient q)‖ ≤ C ∧
        (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, W (ambient (rotConfig g q)) = g (W (ambient q))) ∧
        ∀ v : spinWindow 0 (spinRadius 1 (b j)) × Fin n,
          ‖fderiv ℝ W (ambient q) (FormCalc.frame q v)‖ ≤ C*(B i)^2) ∧
      ∀ (k : ℕ) (hjk : j ≤ k), bmin ≤ B k → gap*Real.log (B i) ≤ ((k-j:ℕ):ℝ) →
      ∀ (t w : ℕ) [NeZero t] [NeZero w],
        let T := towerSide L t k
        let W₀ := towerSide L w k
        MobRectWindow L N k (T 0) (W₀ 0) (B k) Pper →
        let X := rectChain T W₀
        let μ := X.locHistoryLaw (n := n) g b β k
        ∀ corner : Lattice,
          eLpNorm (fun q : X.LocHistory k n => spinCellMean (L^(k-i)) corner none
            (fun x => Ψ (spinMeanVector 0 (L^i) Z X x none (q 0))) -
              spinCellMean (L^(k-j)) corner none (fun x => W fun y =>
                q ⟨j,by omega⟩ ((X.per j).proj (x+y.1)))) (ENNReal.ofReal p) μ ≤
                  ENNReal.ofReal (C*(B i)^(-M-1)) := by
  intro j d periods eT eA hperiod hTuple hApprox Cw Kw C
  have hq : 1 ≤ p.toNNReal := by exact_mod_cast ((by norm_num : (1:ℝ) ≤ 2).trans
    (hp.trans (Real.le_coe_toNNReal p)))
  have hCw : 0 ≤ Cw := by dsimp [Cw]; positivity
  have hKw : 0 ≤ Kw := by dsimp [Kw]; positivity
  obtain ⟨W,hW,hWbound,hWerror⟩ := prepared_assembly (n := n) (L := L)
    (i := i) (l := l) (r := r) (c := c) hli φ b β p.toNNReal p' hq hpp Z A ((d:ℝ)*(2*B i))
    eT eA hA hZ (by positivity) (by dsimp [eT]; positivity) (by dsimp [eA]; positivity)
    a Ψ T F hF htranslate hweight periods hperiod hTuple
    (by simpa only [referenceMean] using hApprox)
  exact final_output_bounds hg b B β Pper bmin gap M p hp N (by dsimp [j]; omega) hb
    (by dsimp [d]; omega) Cw Kw Cψ Ctuple hCw hKw hCψ hCtuple Z Ψ W hW hWbound hWerror

end SigmaModel.MobRadialReduction
