module

public import SigmaModel.Proofs.Cost.AngleTensor.History
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Spin.Prediction.PeriodTests
public import SigmaModel.Statements.Mob.Radial
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic

/-! L5186–L5191. Pass a reference estimate on an earlier rectangle to the final history. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

/-- The rectangle at a shorter depth has identical side functions on its prefix. -/
theorem towerSide_prefix_eq (L t : ℕ) {i k u : ℕ} (hui : u ≤ i) (hik : i ≤ k) :
    towerSide L (L^(k-i)*t) i u = towerSide L t k u := by
  simp only [towerSide,← mul_assoc,← pow_add]
  rw [show i-u+(k-i) = k-u by omega]

/-- An estimate of a measurable observable on the earlier rectChain law
holds on the corresponding prefix of the longer rectangle. -/
theorem tower_prefix_lp {n L i k : ℕ} [NeZero L] (hn : 3 ≤ n) (hik : i ≤ k)
    (t w : ℕ) [NeZero t] [NeZero w] {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {Ag : ℕ → ℝ} (hX : (rectChain (towerSide L t k) (towerSide L w k)).IsCompatible g k)
    (hreg : ∀ u < k, (g u).IsRegular Ag ∧ 0 < b u)
    {E : Type} [NormedAddCommGroup E] (p : ℝ≥0) (C : ℝ)
    (f : ∀ (a c : Fin (i+1) → ℕ) [∀ v, NeZero (a v)] [∀ v, NeZero (c v)],
      (∀ v : Fin (i+1), Config (Site (a v) (c v)) n) → E)
    (hf : ∀ (a c : Fin (i+1) → ℕ) [∀ v, NeZero (a v)] [∀ v, NeZero (c v)],
      StronglyMeasurable (f a c))
    (h : let t' := L^(k-i)*t
      let w' := L^(k-i)*w
      letI : NeZero t' := ⟨Nat.ne_of_gt (Nat.mul_pos
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) (Nat.pos_of_ne_zero (NeZero.ne t)))⟩
      letI : NeZero w' := ⟨Nat.ne_of_gt (Nat.mul_pos
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) (Nat.pos_of_ne_zero (NeZero.ne w)))⟩
      eLpNorm (f (fun u => towerSide L t' i u) (fun u => towerSide L w' i u))
        (p:ℝ≥0∞) ((rectChain (towerSide L t' i) (towerSide L w' i)).locHistoryLaw g b β i)
        ≤ ENNReal.ofReal C) :
    let X := rectChain (towerSide L t k) (towerSide L w k)
    SpinLpLe (X.locHistoryLaw g b β k) p
      (fun q => f (fun u => towerSide L t k u) (fun u => towerSide L w k u)
        (fun u => q (Fin.castLE (Nat.succ_le_succ hik) u))) C := by
  intro X
  let t' := L^(k-i)*t
  let w' := L^(k-i)*w
  let instT : NeZero t' := ⟨Nat.ne_of_gt (Nat.mul_pos
    (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) (Nat.pos_of_ne_zero (NeZero.ne t)))⟩
  let instW : NeZero w' := ⟨Nat.ne_of_gt (Nat.mul_pos
    (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) (Nat.pos_of_ne_zero (NeZero.ne w)))⟩
  have hside (u : ℕ) (hu : u ≤ i) :
      towerSide L t' i u = towerSide L t k u ∧ towerSide L w' i u = towerSide L w k u :=
    ⟨towerSide_prefix_eq L t hu hik,towerSide_prefix_eq L w hu hik⟩
  let P (a c : Fin (i+1) → ℕ) [∀ v, NeZero (a v)] [∀ v, NeZero (c v)]
      (ν : Measure (∀ v : Fin (i+1), Config (Site (a v) (c v)) n)) : Prop :=
    eLpNorm (f a c) (p:ℝ≥0∞) ν ≤ ENNReal.ofReal C
  have hP := CostAngleTensor.history_prefix_congr (towerSide L t' i) (towerSide L w' i)
    (towerSide L t k) (towerSide L w k) hside g b β P h
  let f₀ := f (fun u => towerSide L t k u) (fun u => towerSide L w k u)
  have hm : StronglyMeasurable f₀ := hf _ _
  have hnorm := CostAngleTensor.prefix_eLpNorm (β := β) hn hX hreg hik f₀
    hm.aestronglyMeasurable (p:ℝ≥0∞)
  exact ⟨hm.comp_measurable (measurable_pi_iff.mpr fun u => measurable_pi_apply _),
    hnorm.le.trans hP⟩

/-- The harmonic degree-one mean and the vector mean have identical lengths. -/
theorem degree_one_mean_norm {n k d : ℕ} (Z : ℝ) (X : TorusChain) (a : Lattice)
    (q : Config (X.Grp k) n) :
    ‖spinMeanHarmonic 1 k d Z X a none q‖ = ‖spinMeanVector k d Z X a none q‖ := by
  have h : spinMeanHarmonic 1 k d Z X a none q =
      CostAngleChord.degreeOneIso n (spinMeanVector k d Z X a none q) := by
    unfold spinMeanHarmonic spinMeanVector spinCellMean
    simp only [CostAngleChord.harmonic_one_eq,map_smul,map_sum]
  rw [h,LinearIsometryEquiv.norm_map]

/-- Transfer the length estimate for the microscopic vector on an earlier cell. -/
theorem prefix_length_estimate {n L i k : ℕ} [NeZero L] (hn : 3 ≤ n) (hik : i ≤ k)
    (t w : ℕ) [NeZero t] [NeZero w] {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {Ag : ℕ → ℝ} (hX : (rectChain (towerSide L t k) (towerSide L w k)).IsCompatible g k)
    (hreg : ∀ u < k, (g u).IsRegular Ag ∧ 0 < b u)
    (p : ℝ≥0) (C Z : ℝ) (a : Lattice)
    (h : let t' := L^(k-i)*t
      let w' := L^(k-i)*w
      letI : NeZero t' := ⟨Nat.ne_of_gt (Nat.mul_pos
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) (Nat.pos_of_ne_zero (NeZero.ne t)))⟩
      letI : NeZero w' := ⟨Nat.ne_of_gt (Nat.mul_pos
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) (Nat.pos_of_ne_zero (NeZero.ne w)))⟩
      let X := rectChain (towerSide L t' i) (towerSide L w' i)
      eLpNorm (fun q : X.LocHistory i n => ‖spinMeanVector 0 (L^i) Z X a none (q 0)‖-1)
        (p:ℝ≥0∞) (X.locHistoryLaw g b β i) ≤ ENNReal.ofReal C) :
    let X := rectChain (towerSide L t k) (towerSide L w k)
    SpinLpLe (X.locHistoryLaw g b β k) p
      (fun q : X.LocHistory k n => ‖spinMeanVector 0 (L^i) Z X a none (q 0)‖-1) C := by
  let f (s₀ w₀ : Fin (i+1) → ℕ) [∀ v, NeZero (s₀ v)] [∀ v, NeZero (w₀ v)]
      (q : ∀ v, Config (Site (s₀ v) (w₀ v)) n) :=
    ‖Z⁻¹ • spinCellMean (L^i) a none
      (fun x => (q 0 ((Periods.square (s₀ 0) (w₀ 0)).proj x) : Amb n))‖-1
  have hf (s₀ w₀ : Fin (i+1) → ℕ) [∀ v, NeZero (s₀ v)] [∀ v, NeZero (w₀ v)] :
      StronglyMeasurable (f s₀ w₀) := by
    apply Continuous.stronglyMeasurable
    unfold f spinCellMean
    dsimp only
    fun_prop
  exact tower_prefix_lp hn hik t w hX hreg p C f hf h

/-- The degree-one reference difference can be lifted from the reference estimate
on the earlier rectangle to the longer history. -/
theorem prefix_reference_estimate {n L r i k : ℕ} [NeZero L] (hn : 3 ≤ n)
    (hri : r ≤ i) (hik : i ≤ k) (t w : ℕ) [NeZero t] [NeZero w]
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hX : (rectChain (towerSide L t k) (towerSide L w k)).IsCompatible g k)
    (hreg : ∀ u < k, (g u).IsRegular Ag ∧ 0 < b u)
    (p : ℝ≥0) (C Z : ℝ) (a : Lattice) (T : SpinPredictionData n 1 g b 0)
    (hT : ∀ x, SpinCOne (T.test r x))
    (h : let t' := L^(k-i)*t
      let w' := L^(k-i)*w
      letI : NeZero t' := ⟨Nat.ne_of_gt (Nat.mul_pos
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) (Nat.pos_of_ne_zero (NeZero.ne t)))⟩
      letI : NeZero w' := ⟨Nat.ne_of_gt (Nat.mul_pos
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) (Nat.pos_of_ne_zero (NeZero.ne w)))⟩
      let X := rectChain (towerSide L t' i) (towerSide L w' i)
      eLpNorm (fun q : X.LocHistory i n => spinMeanVector 0 (L^i) Z X a none (q 0) -
        Z⁻¹ • spinCellMean (L^i) a none (fun x => T.amplitude r x •
          (WithLp.toLp 2 fun j : Fin n => T.eval (X.per r) r x (q ⟨r,by omega⟩) (fun _ => j))))
        (p:ℝ≥0∞) (X.locHistoryLaw g b β i) ≤ ENNReal.ofReal C) :
    let X := rectChain (towerSide L t k) (towerSide L w k)
    SpinLpLe (X.locHistoryLaw g b β k) p (fun q : X.LocHistory k n =>
      spinMeanVector 0 (L^i) Z X a none (q 0) -
      Z⁻¹ • spinCellMean (L^i) a none (fun x => T.amplitude r x •
        (WithLp.toLp 2 fun j : Fin n =>
          T.eval (X.per r) r x (q ⟨r,by omega⟩) (fun _ => j)))) C := by
  classical
  let f (s₀ w₀ : Fin (i+1) → ℕ) [∀ v, NeZero (s₀ v)] [∀ v, NeZero (w₀ v)]
      (q : ∀ v, Config (Site (s₀ v) (w₀ v)) n) :=
    Z⁻¹ • spinCellMean (L^i) a none
      (fun x => (q 0 ((Periods.square (s₀ 0) (w₀ 0)).proj x) : Amb n)) -
    Z⁻¹ • spinCellMean (L^i) a none (fun x => T.amplitude r x •
      (WithLp.toLp 2 fun j : Fin n =>
        T.eval (Periods.square (s₀ ⟨r,by omega⟩) (w₀ ⟨r,by omega⟩)) r x
          (q ⟨r,by omega⟩) (fun _ => j)))
  have hf (s₀ w₀ : Fin (i+1) → ℕ) [∀ v, NeZero (s₀ v)] [∀ v, NeZero (w₀ v)] :
      StronglyMeasurable (f s₀ w₀) := by
    dsimp only [f,spinCellMean]
    apply StronglyMeasurable.sub
    · apply Continuous.stronglyMeasurable
      fun_prop
    · let J : Fin (i+1) := ⟨r,by omega⟩
      let per := Periods.square (s₀ J) (w₀ J)
      have hm (x : Lattice) : StronglyMeasurable
          (fun q : ∀ v, Config (Site (s₀ v) (w₀ v)) n =>
            WithLp.toLp 2 fun j : Fin n => T.eval per r x (q J) (fun _ => j)) := by
        have hJ : Measurable (fun q : ∀ v, Config (Site (s₀ v) (w₀ v)) n => q J) :=
          measurable_pi_apply J
        have hh := (SpinPredictionBounds.eval_measurable per T x (hT x)).comp_measurable hJ
        let iso : Tensor n 1 ≃ₗᵢ[ℝ] Amb n :=
          LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n))
        have he : (fun q : ∀ v, Config (Site (s₀ v) (w₀ v)) n =>
          WithLp.toLp 2 fun j : Fin n => T.eval per r x (q J) (fun _ => j)) =
          fun q => iso (T.eval per r x (q J)) := by
          funext q
          ext j
          rfl
        rw [he]
        exact iso.continuous.comp_stronglyMeasurable hh
      exact ((Finset.stronglyMeasurable_fun_sum (spinDescendants (L^i) a none)
        (fun x _ => (hm x).const_smul (T.amplitude r x))).const_smul
        (((spinDescendants (L^i) a none).card:ℝ)⁻¹)).const_smul Z⁻¹
  exact tower_prefix_lp hn hik t w hX hreg p C f hf h

end SigmaModel.MobRadialReduction

