module

public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceObservables
public import SigmaModel.Proofs.Mob.RadialReduction.RadialApproximation
public import SigmaModel.Proofs.Mob.RadialReduction.NestedAverage
public import SigmaModel.Proofs.Mob.RadialReduction.PeriodContext

/-! L5237–L5240. Assemble the canonical tensor tests into one vector test. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

theorem prepared_assembly {n L i l c r : ℕ} [NeZero L] (hli : l ≤ i)
    (φ : ℝ → ℝ) (b : ℕ → ℝ) (β : ℝ) (p p' : ℝ≥0) (hp : 1 ≤ p) (hpp : p ≤ p')
    (Z A B eT eA : ℝ) (hA : 0 < A) (hZ : 0 < Z) (hB : 0 ≤ B) (heT : 0 ≤ eT) (heA : 0 ≤ eA)
    (a : Fin (r+1) → ℝ) (Ψ : Amb n → Amb n)
    {g : ℕ → StepGrid} (T : SpinPredictionData n 1 g b 0)
    (F : ∀ x : Lattice, LocalTest
      (spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0 x l) (spinRadius 1 (b l))) n 1 1 1)
    (hF : ∀ x (q : Lattice → Amb n), (F x).test (fun v => q v.1) =
      A⁻¹ • T.test l x (fun v => q v.1))
    (htranslate : ∀ (x z : Lattice) (q : Config Lattice n),
      T.test l (x+((L:ℤ)^l) • z) (fun v => q v.1) =
        T.test l x (fun v => q (v.1+z)) ∧
      T.amplitude l (x+((L:ℤ)^l) • z) = T.amplitude l x)
    (hweight : ∀ x, 0 ≤ T.amplitude l x/Z ∧ T.amplitude l x/Z ≤ 4)
    (periods : Set TuplePeriod) :
    let j := i+c
    ∀ (_hperiod : ∀ t ∈ periods, j ≤ t.k ∧
      IsProbabilityMeasure (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k)),
    (∀ (y : Fin 2 → Fin (L^c)) (jdeg : Fin (r+1)) (τ : Fin (2*jdeg.val+1) → Fin 2 → Fin (L^i)),
      ∃ G : LocalTest (spinWindow 0 (spinRadius 1 (b j))) n (2*jdeg.val+1) 1 B,
        ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (J : Fin (2*jdeg.val+1) → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p'
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              ((∏ k : Fin (2*jdeg.val+1), (F (cellOffset (cellOffset 0 y) (τ k))).test
                (fun v => q ⟨l,by omega⟩
                  ((t.X.per l).proj (tupleShift φ L j l x+v.1))) (fun _ => J k)) -
              G.test (fun v => q ⟨j,by omega⟩ ((t.X.per j).proj (x+v.1))) J)) eT) →
    (∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (y : Lattice),
      SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
        (fun q =>
          Ψ (spinMeanVector 0 (L^i) Z t.X y none (q 0)) -
          ∑ jdeg : Fin (r+1), a jdeg • radialContract n jdeg.val
            (tensorPow (2*jdeg.val+1) (Z⁻¹ • spinCellMean (L^i) y none (fun z =>
              T.amplitude l z • readVector (T.eval (t.X.per l) l z (q ⟨l,by omega⟩)))))) eA) →
    let Cw := ∑ jdeg : Fin (r+1), |a jdeg| * (4*A)^(2*jdeg.val+1) * ‖radialContract n jdeg.val‖
    let Kw := ∑ jdeg : Fin (r+1), |a jdeg| * (4*A)^(2*jdeg.val+1) * ‖radialContract n jdeg.val‖ *
      ((Fintype.card (Fin (2*jdeg.val+1) → Fin n)):ℝ)
    ∃ W : (spinWindow 0 (spinRadius 1 (b j)) → Amb n) → Amb n,
      SpinCOne W ∧ (∀ q : Config (spinWindow 0 (spinRadius 1 (b j))) n,
        ‖W (ambientConfig q)‖ ≤ Cw ∧
        (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, W (ambientConfig (rotConfig g q)) = g (W (ambientConfig q))) ∧
        ∀ u : spinWindow 0 (spinRadius 1 (b j)) × Fin n,
          ‖fderiv ℝ W (ambientConfig q) (FormCalc.frame q u)‖ ≤ Cw*B) ∧
      ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (corner : Lattice),
        t.cells = spinDescendants (L^(t.k-j)) corner none →
        SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
          (fun q => spinCellMean (L^(t.k-i)) corner none
            (fun x => Ψ (spinMeanVector 0 (L^i) Z t.X x none (q 0))) -
            spinCellMean (L^(t.k-j)) corner none (fun x => W fun y =>
              q ⟨j,by omega⟩ ((t.X.per j).proj (x+y.1)))) (eA+Kw*eT) := by
  classical
  intro j hperiod hTuple hApprox Cw Kw
  let Yoff := Fin 2 → Fin (L^c)
  let Soff := Fin 2 → Fin (L^i)
  let w : Yoff → Soff → ℝ := fun y x => cellWeight (l := l) T A Z (L^i) (cellOffset 0 y) x
  have hw (y : Yoff) : ∑ x : Soff, |w y x| ≤ 4*A :=
    cellWeight_sum T hA.le (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) i) hweight _
  choose G hG using hTuple
  let Period := {t : TuplePeriod // t ∈ periods}
  let Ω := fun t : Period => t.1.X.LocHistory t.1.k n
  let μ := fun t : Period => t.1.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.1.k
  have hjk (t : Period) : j ≤ t.1.k := (hperiod t.1 t.2).1
  have hμprob (t : Period) : IsProbabilityMeasure (μ t) := (hperiod t.1 t.2).2
  let f (t : Period) (q : Ω t) (x : Lattice) (y : Yoff) (z : Soff) : Amb n :=
    readVector ((F (cellOffset (cellOffset 0 y) z)).test
      (fun v => q ⟨l,by have := hjk t; omega⟩
        ((t.1.X.per l).proj (tupleShift φ L j l x+v.1))))
  let v (t : Period) (q : Ω t) (x : Lattice) (y : spinWindow 0 (spinRadius 1 (b j))) :
      Amb n := q ⟨j,by have := hjk t; omega⟩ ((t.1.X.per j).proj (x+y.1))
  have hG' (y : Yoff) (jdeg : Fin (r+1)) (τ : Fin (2*jdeg.val+1) → Soff)
      (t : Period) (J : Fin (2*jdeg.val+1) → Fin n) :
      SpinLpLe (μ t) p (fun q => ((t.1.cells.card:ℝ)⁻¹) * ∑ x ∈ t.1.cells,
        ((∏ k, f t q x y (τ k) (J k))-(G y jdeg τ).test (v t q x) J)) eT := by
    let _ := hμprob t
    have hh := spinLpLe_moment_le hpp (hG y jdeg τ t.1 t.2 (hjk t) J)
    simpa only [f,v,readVector_apply] using hh
  obtain ⟨W,hW,hWbound,hWerror⟩ := aggregate_predictions hB (by positivity : 0 ≤ 4*A)
    μ p hp eT heT a w hw (fun t => t.1.cells) f v G hG'
  let u (t : Period) (q : Ω t) (x : Lattice) (y : Yoff) : Amb n :=
    spinMeanVector 0 (L^i) Z t.1.X (cellOffset x y) none (q 0)
  let vr (t : Period) (q : Ω t) (x : Lattice) (y : Yoff) : Amb n :=
    Z⁻¹ • spinCellMean (L^i) (cellOffset x y) none (fun z => T.amplitude l z •
      readVector (T.eval (t.1.X.per l) l z (q ⟨l,by have := hjk t; omega⟩)))
  have hvr (t : Period) (q : Ω t) (x : Lattice) (y : Yoff) :
      vr t q x y = ∑ z : Soff, w y z • f t q x y z := by
    have hy : cellOffset x y = cellOffset 0 y+((L:ℤ)^c) • x := by
      funext a
      simp [cellOffset,add_comm,Nat.cast_pow]
    let qL : Config Lattice n := fun z => q ⟨l,by have := hjk t; omega⟩ ((t.1.X.per l).proj z)
    have hh := reference_cell_read (L := L) (i := i) (l := l) (c := c) hli
      T A Z hA hZ F hF htranslate (cellOffset 0 y) x qL
    dsimp only [vr,f,w,j]
    rw [hy]
    convert hh using 1
    rfl
  let Pol (t : Period) (q : Ω t) (x : Lattice) (y : Yoff) : Amb n :=
    ∑ jdeg : Fin (r+1), a jdeg • radialContract n jdeg.val
      (tensorPow (2*jdeg.val+1) (∑ z : Soff, w y z • f t q x y z))
  have hloc (t : Period) (x : Lattice) (y : Yoff) : SpinLpLe (μ t) p
      (fun q => Ψ (u t q x y)-Pol t q x y) eA := by
    have hh := hApprox t.1 t.2 (hjk t) (cellOffset x y)
    change SpinLpLe (μ t) p (fun q => Ψ (u t q x y) -
      ∑ jdeg : Fin (r+1), a jdeg • radialContract n jdeg.val
        (tensorPow (2*jdeg.val+1) (vr t q x y))) eA at hh
    simpa only [hvr,Pol] using hh
  let Uavg (t : Period) (q : Ω t) : Amb n := (t.1.cells.card:ℝ)⁻¹ •
    ∑ x ∈ t.1.cells, (Fintype.card Yoff:ℝ)⁻¹ • ∑ y : Yoff, Ψ (u t q x y)
  let Pavg (t : Period) (q : Ω t) : Amb n := (t.1.cells.card:ℝ)⁻¹ •
    ∑ x ∈ t.1.cells, (Fintype.card Yoff:ℝ)⁻¹ • ∑ y : Yoff, Pol t q x y
  let Vavg (t : Period) (q : Ω t) : Amb n :=
    (t.1.cells.card:ℝ)⁻¹ • ∑ x ∈ t.1.cells, W (v t q x)
  have hKw : 0 ≤ Kw := by dsimp [Kw]; positivity
  have hFinal (t : Period) : SpinLpLe (μ t) p (Uavg t-Vavg t) (eA+Kw*eT) := by
    have h₁ := nested_average_error (μ := μ t) (p := p) hp
      t.1.cells (fun q x y => Ψ (u t q x y)-Pol t q x y)
      eA heA (fun x _ y => hloc t x y)
    have h₁' : SpinLpLe (μ t) p (Uavg t-Pavg t) eA := by
      convert h₁ using 1
      funext q
      simp only [Uavg,Pavg,Pi.sub_apply,← smul_sub,← Finset.sum_sub_distrib]
    have h₂' : SpinLpLe (μ t) p (Pavg t-Vavg t) (Kw*eT) := by
      convert hWerror t using 1
      funext q
      simp only [Pavg,Vavg,Pol,Pi.sub_apply,← smul_sub,← Finset.sum_sub_distrib]
    have h₃ := SpinPredictionBounds.lp_sub_triangle hp heA (mul_nonneg hKw heT) h₁' h₂'
    rwa [show Uavg t-Pavg t+(Pavg t-Vavg t) = Uavg t-Vavg t by abel] at h₃
  refine ⟨W,hW,hWbound,?_⟩
  intro t ht hj corner hcells
  let t' : Period := ⟨t,ht⟩
  have hh := hFinal t'
  convert hh using 1
  funext q
  change spinCellMean (L^(t.k-i)) corner none
    (fun x => Ψ (spinMeanVector 0 (L^i) Z t.X x none (q 0))) -
    spinCellMean (L^(t.k-j)) corner none (fun x => W (v t' q x)) =
    Uavg t' q-Vavg t' q
  congr 1
  · have hmul : L^c*L^(t.k-j) = L^(t.k-i) := by rw [← pow_add]; congr 1; omega
    rw [← hmul,← cellMean_nested]
    unfold Uavg spinCellMean
    dsimp only [t']
    rw [hcells]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    change spinCellMean (L^c) x none
      (fun z => Ψ (spinMeanVector 0 (L^i) Z t.X z none (q ⟨0,by omega⟩))) = _
    rw [cellMean_offsets]
    simp only [u,Yoff,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    rfl
  · unfold Vavg spinCellMean
    dsimp only [t']
    rw [hcells]

end SigmaModel.MobRadialReduction
