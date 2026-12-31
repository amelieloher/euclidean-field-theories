module

public import SigmaModel.Proofs.Spin.ErrorFields.ChartMoments
public import SigmaModel.Proofs.Spin.ErrorFields.SourceData
public import SigmaModel.Proofs.Spin.Output.Lifted

/-! Chart geometry and moments for L3582–L3591. -/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory SpinPredictionBounds SpinContraction
open scoped ENNReal NNReal

variable {L r n l : ℕ} [NeZero L] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  [Fintype G] [Fintype G'] {S : Finset Lattice}

omit [Fintype G] [Fintype G'] in
theorem pole_eq (D : LocalChart (L := L) (r := r) (n := n) (l := l)
    (G := G) (G' := G') S) (v : Config G' n) :
    D.pole v = v (D.T'.proj (D.grid.index D.o)) := by
  change v (D.T'.proj (D.grid.index D.o + ((spinAux L r).per 1).lift 0)) = _
  have h : ((spinAux L r).per 1).lift 0 = 0 := by
    funext i
    fin_cases i <;> simp [spinAux,rectChain,Periods.square]
  rw [h,add_zero]

omit [Fintype G] [Fintype G'] in
theorem chart_injections
    (D : LocalChart (L := L) (r := r) (n := n) (l := l) (G := G) (G' := G') S)
    {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L) (hlaw : D.grid.IsLawful)
    (hS : S ⊆ spinWindow D.o r)
    (hread : ∀ y ∈ spinWindow D.o r,
      SpinAuxiliary.inputLift D.grid (D.grid.index D.o)
        (inputLabel (L := L) (r := r) D.grid D.o y) = y)
    (hwin : ∀ y : (spinAux L r).Grp 0,
      SpinAuxiliary.inputLift D.grid (D.grid.index D.o) y ∈ spinWindow D.o (6*r))
    (hT : Set.InjOn D.T.proj (spinWindow D.o (6*r))) :
    Function.Injective D.inputSite ∧ Function.Injective D.outerSite ∧ Set.InjOn D.T.proj S := by
  refine ⟨?_,?_,?_⟩
  · intro y z h
    have H := congrArg (SpinAuxiliary.inputLift D.grid (D.grid.index D.o)) h
    exact Subtype.ext ((hread y (hS y.2)).symm.trans (H.trans (hread z (hS z.2))))
  · intro y z h
    have H := hT (hwin y) (hwin z) h
    have hh := congrArg (inputLabel (L := L) (r := r) D.grid D.o) H
    simpa only [hg,inputLift_project (hg ▸ hlaw)] using hh
  · have hs (y : Lattice) (hy : y ∈ S) : y ∈ spinWindow D.o (6*r) := by
      apply Fintype.mem_piFinset.mpr
      intro i
      have hi := Fintype.mem_piFinset.mp (hS hy) i
      rw [Finset.mem_Icc] at hi ⊢
      push_cast
      omega
    exact fun y hy z hz h => hT (hs y hy) (hs z hz) h

theorem input_chord_bounds
    (D : LocalChart (L := L) (r := r) (n := n) (l := l) (G := G) (G' := G') S)
    {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L) (hlaw : D.grid.IsLawful)
    (μ : Measure (Config G n × Config G' n)) (p : ℝ≥0) (hp : 1 ≤ p)
    (A : ℝ) (hA : 0 ≤ A) (hn : 0 ≤ spinNoise D.aux.b)
    (hsp : ∀ x (d : Fin 2), eLpNorm (fun q : Config G n × Config G' n =>
      (q.1 (D.T.proj (x+unitStep d)) : Amb n)-q.1 (D.T.proj x)) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (A*spinNoise D.aux.b))
    (hpar : ∀ o : Lattice, SpinLpLe μ p (fun q =>
      (q.1 (D.T.proj o) : Amb n)-q.2 (D.T'.proj (D.grid.index o))) (A*spinNoise D.aux.b)) :
    (∀ y : (spinAux L r).Grp 0, SpinLpLe μ p
      (fun q => (q.1 (D.outerSite y) : Amb n)-D.pole q.2)
      (A*(17+16*L)*spinNoise D.aux.b*
        (1+((spinAux L r).per 0).dist y (inputLabel D.grid D.o D.o))^2)) ∧
    (∀ y : S, SpinLpLe μ p (fun q => (q.1 (D.T.proj y.1) : Amb n)-D.pole q.2)
      (A*(17+16*L)*spinNoise D.aux.b*(1+euclNorm (y.1-D.o))^2)) := by
  have H := input_to_parent_moment D.T D.T' D.grid μ p hp _
    (mul_nonneg hA hn) hsp hpar
  constructor
  · intro y
    let z := SpinAuxiliary.inputLift D.grid (D.grid.index D.o) y
    have hh := H z D.o
    simp only [← pole_eq D] at hh
    refine ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hrad := inputLift_radial (r := r) (hg ▸ hlaw) D.o y
    rw [← hg] at hrad
    rw [Tools.dist_symm] at hrad
    let d := ((spinAux L r).per 0).dist y (inputLabel D.grid D.o D.o)
    have hd : 0 ≤ d := Tools.dist_nonneg _ _ _
    change euclNorm (z-D.o) ≤ 8*L+4*d at hrad
    have h₁ : 1+2*euclNorm (z-D.o) ≤ (17+16*(L:ℝ))*(1+d)^2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hd,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sq_nonneg d)]
    calc
      _ ≤ (A*spinNoise D.aux.b)*((17+16*L)*(1+d)^2) :=
        mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA hn)
      _ = _ := by ring
  · intro y
    have hh := H y.1 D.o
    simp only [← pole_eq D] at hh
    refine ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    let d := euclNorm (y.1-D.o)
    have hd : 0 ≤ d := ObsTorus.euclNorm_nonneg _
    have h₁ : 1+2*d ≤ (17+16*(L:ℝ))*(1+d)^2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hd,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sq_nonneg d)]
    calc
      _ ≤ (A*spinNoise D.aux.b)*((17+16*L)*(1+d)^2) :=
        mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA hn)
      _ = _ := by ring

theorem output_chord_bounds
    (D : LocalChart (L := L) (r := r) (n := n) (l := l) (G := G) (G' := G') S)
    (μ : Measure (Config G n × Config G' n)) (p : ℝ≥0) (hp : 1 ≤ p)
    (A : ℝ) (hA : 0 ≤ A) (hn : 0 ≤ spinNoise D.aux.b)
    (hsp : ∀ x (d : Fin 2), eLpNorm (fun q : Config G n × Config G' n =>
      (q.2 (D.T'.proj (x+unitStep d)) : Amb n)-q.2 (D.T'.proj x)) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (A*spinNoise D.aux.b)) :
    ∀ y : (spinAux L r).Grp 1, SpinLpLe μ p
      (fun q => (D.output q.2 y : Amb n)-D.pole q.2)
      (2*A*spinNoise D.aux.b*((spinAux L r).per 1).dist 0 y) := by
  intro y
  let f := fun x (q : Config G n × Config G' n) => (q.2 (D.T'.proj x) : Amb n)
  have hf (x) : StronglyMeasurable (f x) := by
    apply Continuous.stronglyMeasurable
    fun_prop
  have hh := spatial_path_moment μ p hp f hf _ (mul_nonneg hA hn) hsp
    (D.grid.index D.o) (D.grid.index D.o + ((spinAux L r).per 1).lift y)
  rw [add_sub_cancel_left] at hh
  rw [← aux_output_dist] at hh
  refine ⟨?_,?_⟩
  · apply Continuous.stronglyMeasurable
    simp only [pole_eq,LocalChart.output,SpinAuxiliary.pullOutput]
    fun_prop
  · simpa only [f,pole_eq,LocalChart.output,SpinAuxiliary.pullOutput,mul_assoc,Pi.sub_def] using hh

end SigmaModel.SpinErrorFieldsBounds

