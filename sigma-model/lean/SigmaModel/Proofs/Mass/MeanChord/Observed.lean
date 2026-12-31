module

public import SigmaModel.Proofs.Mass.MeanChord.Geometry
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Cost.AngleTensor.History
public import SigmaModel.Proofs.Cost.AngleTensor.Lp
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Cost.LabelTwo.Geometry
public import SigmaModel.Statements.Spin.Means

/-! Compare the microscopic mean direction to the observed spin, L6264–L6267. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MassMeanChord

private theorem projected_descendants {R d : ℕ} (hd : d ≤ R) (Y : Lattice) :
    let S := spinDescendants d Y none
    let P := (Periods.square R R).proj
    let a := P (fun i => (d : ℤ) * Y i)
    S.image P = square a d ∧ Set.InjOn P S := by
  classical
  dsimp only
  let S := spinDescendants d Y none
  let P := (Periods.square R R).proj
  let a := P (fun i => (d : ℤ) * Y i)
  let f (k : Fin 2 → Fin d) : Lattice := fun i => (d : ℤ) * Y i + k i
  have hS : S = Finset.univ.image f := rfl
  have hf (k : Fin 2 → Fin d) :
      P (f k) = CostTuples.squareCorner a (k 0).val (k 1).val := by
    change P ((fun i => (d : ℤ) * Y i) + (fun i => ((k i).val : ℤ))) = _
    rw [map_add]
    simp [P, a, CostTuples.squareCorner, Periods.square]
  constructor
  · change S.image P = _
    rw [hS]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hf]
      exact CostTuples.mem_square_coords.mpr ⟨_, (k 0).isLt, _, (k 1).isLt, rfl⟩
    · intro hz
      obtain ⟨i, hi, j, hj, rfl⟩ := CostTuples.mem_square_coords.mp hz
      let k : Fin 2 → Fin d := ![⟨i, hi⟩, ⟨j, hj⟩]
      exact Finset.mem_image.mpr ⟨f k, Finset.mem_image.mpr ⟨k, by simp, rfl⟩,
        by rw [hf]; rfl⟩
  · change Set.InjOn P S
    rw [hS]
    intro u hu v hv huv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hv
    rw [hf, hf] at huv
    have hh := CostTuples.squareCorner_embedding a hd
      (a₁ := (k 0, k 1)) (a₂ := (k' 0, k' 1)) huv
    have he : k = k' := by
      funext i
      fin_cases i
      · exact congrArg Prod.fst hh
      · exact congrArg Prod.snd hh
    rw [he]

/-- A positive normalized descendant mean has the direction of the microscopic sum. -/
private theorem normalized_spinMeanVector {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    {n d : ℕ} (hd : d ≤ t 0) (hpos : 0 < d)
    (Y : Lattice) {Z : ℝ} (hZ : 0 < Z) (q : Config (Site (t 0) (t 0)) n) :
    let X := rectChain t t
    let v := spinMeanVector 0 d Z X Y none q
    ‖v‖⁻¹ • v =
      meanDir q (square ((X.per 0).proj (fun i => (d : ℤ) * Y i)) d) := by
  classical
  dsimp only
  obtain ⟨he, hi⟩ := projected_descendants (R := t 0) hd Y
  have hsum : (∑ x ∈ spinDescendants d Y none,
      (q (((rectChain t t).per 0).proj x) : Amb n)) =
      ∑ x ∈ square (((rectChain t t).per 0).proj (fun i => (d : ℤ) * Y i)) d,
        (q x : Amb n) := by
    change (∑ x ∈ spinDescendants d Y none, (q ((Periods.square (t 0) (t 0)).proj x) :
      Amb n)) = _
    rw [← Finset.sum_image (f := fun x => (q x : Amb n)) hi, he]
  have hs : 0 < (spinDescendants d Y none).card := by
    apply Finset.card_pos.mpr
    refine ⟨_, Finset.mem_image.mpr ⟨fun _ => ⟨0, hpos⟩, ?_, rfl⟩⟩
    simp [spinCellOffsets]
  have hv : spinMeanVector 0 d Z (rectChain t t) Y none q =
      (Z⁻¹ * ((spinDescendants d Y none).card : ℝ)⁻¹) •
      ∑ x ∈ square (((rectChain t t).per 0).proj (fun i => (d : ℤ) * Y i)) d,
        (q x : Amb n) := by
    unfold spinMeanVector spinCellMean
    dsimp only
    rw [hsum, smul_smul]
  rw [hv, normalized_pos_smul _ (mul_pos (inv_pos.mpr hZ) (by positivity))]
  rfl

private theorem harmonic_vector {X : TorusChain} {n k d : ℕ} (Z : ℝ)
    (Y : Lattice) (q : Config (X.Grp k) n) :
    spinMeanHarmonic 1 k d Z X Y none q =
      CostAngleChord.degreeOneIso n (spinMeanVector k d Z X Y none q) := by
  classical
  unfold spinMeanHarmonic spinMeanVector spinCellMean
  simp only [CostAngleChord.harmonic_one_eq, map_smul, map_sum]

/-- The degree-one descendant moment controls its Borel mean direction. -/
theorem observed_chord {n j L : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    {K : StepRules} {β A : ℝ} {b B : ℕ → ℝ} {p : ℝ≥0}
    (hL : 0 < L) (hd : L ^ j ≤ t 0)
    (hZ : 0 < spinAmplitude n 1 (B 0) (B j))
    (hs : SpinMeanAxes (n := n) K L 1 0 j β b B p A (rectChain t t))
    (Y : Lattice) :
    let X := rectChain t t
    let μ := X.locHistoryLaw (n := n) K.grid b β j
    SpinLpLe μ p (fun q => meanDir (q 0)
      (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Y i)) (L ^ j)) -
      (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y) : Amb n)) (2 * (A * spinNoise (b j))) := by
  dsimp only
  let X := rectChain t t
  have h := (hs Y none).1
  let Q (r : ℕ) : Prop := SpinLpLe (X.locHistoryLaw K.grid b β r) p
    ((fun q => spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B r)) X Y none
      (q ⟨0, Nat.zero_lt_succ r⟩)) -
      (fun q => harmonic 1 (q ⟨r, Nat.lt_succ_self r⟩ ((X.per r).proj Y) : Amb n)))
    (A * spinNoise (b r))
  change Q (0 + j) at h
  rw [Nat.zero_add] at h
  dsimp only [Q] at h
  have h' := h.smul 2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h'
  apply h'.of_pointwise
  · have hm : Measurable (fun q : X.LocHistory j n => meanDir (q 0)
        (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Y i)) (L ^ j))) :=
      (measurable_meanDir _).comp (measurable_pi_apply _)
    have he : Continuous (fun q : X.LocHistory j n =>
        (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y) : Amb n)) := by fun_prop
    exact (hm.sub he.measurable).stronglyMeasurable
  · intro q
    let v := spinMeanVector 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j)) X Y none
      (q ⟨0, Nat.zero_lt_succ j⟩)
    let e : Amb n := q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y)
    have he : ‖e‖ = 1 := by simp [e]
    have hh := norm_normalized_sub_le v e he
    have hv : ‖v‖⁻¹ • v = meanDir (q 0)
        (square ((X.per 0).proj (fun i => ((L ^ j : ℕ) : ℤ) * Y i)) (L ^ j)) :=
      normalized_spinMeanVector hd (pow_pos hL j) Y hZ (q ⟨0, Nat.zero_lt_succ j⟩)
    rw [hv] at hh
    refine hh.trans_eq ?_
    change 2 * ‖v - e‖ = ‖(2 : ℝ) •
      (spinMeanHarmonic 1 0 (L ^ j) (spinAmplitude n 1 (B 0) (B j)) X Y none
        (q ⟨0, Nat.zero_lt_succ j⟩) -
        harmonic 1 (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y)))‖
    rw [harmonic_vector, CostAngleChord.harmonic_one_eq, ← map_sub,
      norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by norm_num)]
/-- Move the short-history estimate to any rectangle having the same sides up to level j. -/
theorem observed_chord_congr {n j d : ℕ} {t t' : ℕ → ℕ}
    [∀ i, NeZero (t i)] [∀ i, NeZero (t' i)]
    (hs : ∀ i ≤ j, t i = t' i) {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {p : ℝ≥0} {A : ℝ} (Y : Lattice)
    (h : let X := rectChain t t
      SpinLpLe (X.locHistoryLaw (n := n) g b β j) p
        (fun q => meanDir (q 0)
          (square ((X.per 0).proj (fun i => (d : ℤ) * Y i)) d) -
          (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y) : Amb n)) A) :
    let X := rectChain t' t'
    SpinLpLe (X.locHistoryLaw (n := n) g b β j) p
      (fun q => meanDir (q 0)
        (square ((X.per 0).proj (fun i => (d : ℤ) * Y i)) d) -
        (q ⟨j, Nat.lt_succ_self j⟩ ((X.per j).proj Y) : Amb n)) A := by
  exact CostAngleTensor.history_prefix_congr t t t' t' (fun i hi => ⟨hs i hi, hs i hi⟩)
    g b β (fun a c _ _ μ => SpinLpLe μ p (fun q => meanDir (q 0)
      (square ((Periods.square (a 0) (c 0)).proj (fun i => (d : ℤ) * Y i)) d) -
      (q ⟨j, Nat.lt_succ_self j⟩ ((Periods.square (a ⟨j, Nat.lt_succ_self j⟩)
        (c ⟨j, Nat.lt_succ_self j⟩)).proj Y) : Amb n)) A) h

/-- The microscopic direction and its level-j observed spin are compared on a longer history. -/
theorem observed_chord_extend {n J j : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b A : ℕ → ℝ} {β C : ℝ} {p : ℝ≥0}
    (hn : 3 ≤ n) (hc : X.IsCompatible g J)
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (hj : j ≤ J)
    (Q : Finset (X.Grp 0)) (y : X.Grp j)
    (h : SpinLpLe (X.locHistoryLaw (n := n) g b β j) p
      (fun q => meanDir (q ⟨0, Nat.zero_lt_succ j⟩) Q -
        (q ⟨j, Nat.lt_succ_self j⟩ y : Amb n)) C) :
    SpinLpLe (X.locHistoryLaw (n := n) g b β J) p
      (fun q => meanDir (q ⟨0, Nat.zero_lt_succ J⟩) Q -
        (q ⟨j, Nat.lt_succ_of_le hj⟩ y : Amb n)) C := by
  let r : X.LocHistory J n → X.LocHistory j n :=
    fun q k => q (Fin.castLE (Nat.succ_le_succ hj) k)
  have hm : MeasurePreserving r (X.locHistoryLaw g b β J) (X.locHistoryLaw g b β j) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      LocHistoryRestriction.proof n hn g A b β J X hc hr j hj⟩
  have hh := h.pullback hm
  have he : ((fun q : X.LocHistory j n => meanDir (q ⟨0, Nat.zero_lt_succ j⟩) Q -
      (q ⟨j, Nat.lt_succ_self j⟩ y : Amb n)) ∘ r) =
      (fun q : X.LocHistory J n => meanDir (q ⟨0, Nat.zero_lt_succ J⟩) Q -
        (q ⟨j, Nat.lt_succ_of_le hj⟩ y : Amb n)) := by
    funext q
    rfl
  rw [he] at hh
  exact hh

end SigmaModel.MassMeanChord
