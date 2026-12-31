module

public import SigmaModel.Proofs.Mob.RadialReduction.FinalAssembly
public import SigmaModel.Proofs.Mob.RadialReduction.LocalApproximation
public import SigmaModel.Proofs.Mob.RadialReduction.MeanControl

/-! L5237–L5240. Assemble the prepared tuple and radial approximation estimates. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

theorem finish_from_prefix {n L i l c r : ℕ} [NeZero L] (hli : l ≤ i)
    (φ : ℝ → ℝ) {g : ℕ → StepGrid} (hg : g = fun _ => ordinaryGrid φ L)
    (b B : ℕ → ℝ) (β Pper bmin gap M p : ℝ) (hp : 2 ≤ p) (p' : ℝ≥0)
    (hpp : p.toNNReal ≤ p') (s : StepScales n) (Areg : ℝ) (Ag : ℕ → ℝ) (hb : 1 ≤ B i)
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
    (hweight : ∀ x, 0 ≤ T.amplitude l x/Z ∧ T.amplitude l x/Z ≤ 4)
    (Zl δ η : ℝ) (hZl : 0 < Zl) (hη : 0 ≤ η) (hratio : Zl/Z ≤ 2)
    (hn : 3 ≤ n)
    (hT : ∀ x, SpinCOne (T.test l x))
    (hbound : ∀ x (q : Config (spinPredWindow g b 0 l x) n),
      ‖T.test l x (ambientConfig q)‖ ≤ A)
    (hlen : ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t i) (towerSide L w i)
      X.IsAdmitted g s Areg i →
      MobRectWindow L s.N i (towerSide L t i 0) (towerSide L w i 0) (B i) Pper →
      ∀ y : Lattice, eLpNorm (fun q : X.LocHistory i n =>
        ‖spinMeanVector 0 (L^i) Z X y none (q 0)‖-1) (p':ℝ≥0∞)
        (X.locHistoryLaw g b β i) ≤ ENNReal.ofReal δ)
    (href : ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t i) (towerSide L w i)
      X.IsAdmitted g s Areg i →
      MobRectWindow L s.N i (towerSide L t i 0) (towerSide L w i 0) (B i) Pper →
      ∀ y : Lattice, eLpNorm (fun q : X.LocHistory i n =>
        spinMeanVector 0 (L^i) Zl X y none (q 0) -
        referenceMean (D := L^i) T Zl X y hli q) (p':ℝ≥0∞)
        (X.locHistoryLaw g b β i) ≤ ENNReal.ofReal (η/2))
    (hpoly : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f v : Ω → Amb n), StronglyMeasurable f → StronglyMeasurable v →
      (∀ q, ‖v q‖ ≤ 4*A) →
      SpinLpLe μ p' (fun q => ‖f q‖-1) δ →
      SpinLpLe μ p' (fun q => ‖f q-v q‖) η →
      SpinLpLe μ p.toNNReal (fun q => Ψ (f q) -
        ∑ jdeg : Fin (r+1), a jdeg • radialContract n jdeg.val
          (tensorPow (2*jdeg.val+1) (v q))) (Cψ*(B i)^(-M-1))) :
    let j := i+c
    let d := 2*r+1
    let periods := reductionPeriods L s.N j B bmin gap (B i) Pper
    let eT := Ctuple*(B i)^(-M-3)
    let _eA := Cψ*(B i)^(-M-1)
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
    (∀ t ∈ periods, i ≤ t.k ∧
      ∃ (t₀ w₀ : ℕ) (ht : NeZero t₀) (hw : NeZero w₀),
        letI := ht
        letI := hw
        t.X = rectChain (towerSide L t₀ t.k) (towerSide L w₀ t.k) ∧
        t.X.IsAdmitted (fun _ => ordinaryGrid φ L) s Areg t.k ∧
        (∀ u < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b u) ∧
        MobRectWindow L s.N t.k (towerSide L t₀ t.k 0) (towerSide L w₀ t.k 0) (B t.k) Pper ∧
        LocMargin L s.N i (towerSide L t₀ t.k 0) (towerSide L w₀ t.k 0) (B i) Pper) →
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
        MobRectWindow L s.N k (T 0) (W₀ 0) (B k) Pper →
        let X := rectChain T W₀
        let μ := X.locHistoryLaw (n := n) g b β k
        ∀ corner : Lattice,
          eLpNorm (fun q : X.LocHistory k n => spinCellMean (L^(k-i)) corner none
            (fun x => Ψ (spinMeanVector 0 (L^i) Z X x none (q 0))) -
              spinCellMean (L^(k-j)) corner none (fun x => W fun y =>
                q ⟨j,by omega⟩ ((X.per j).proj (x+y.1)))) (ENNReal.ofReal p) μ ≤
                  ENNReal.ofReal (C*(B i)^(-M-1)) := by
  intro j d periods eT eA hperiod hTuple hprefix Cw Kw C
  have hApprox := local_approximation_of_prefix hn hli (show i ≤ j by dsimp [j]; omega)
    hg b B β s Areg Pper Ag p.toNNReal p' Z Zl A δ η eA hZ hZl hA.le hη hratio
    a Ψ T hT hbound hweight hlen href hpoly (periods := periods) hprefix
  exact final_assembly (n := n) (L := L) (i := i) (l := l) (c := c) (r := r) hli
    φ hg b B β Pper bmin gap M p hp p' hpp s.N hb Cψ Ctuple hCψ hCtuple
    Z A hA hZ a Ψ T F hF htranslate hweight hperiod hTuple hApprox

end SigmaModel.MobRadialReduction
