module

public import SigmaModel.Proofs.Mob.RadialReduction.GroupStage
public import SigmaModel.Proofs.Mob.RadialReduction.UniformOutput
public import SigmaModel.Proofs.Mob.RadialReduction.UniformDivergence

/-! L5196–L5227. A predictor chosen at a canonical centre can be used on all the periods. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- Period-uniform local prediction on a finite range of multipliers and ranks. -/
@[expose] def UniformPrediction (n L : ℕ) [NeZero L] (φ : ℝ → ℝ) (b : ℕ → ℝ)
    (β : ℝ) (p : ℝ≥0) (Cd acc : ℝ) (d amax : ℕ)
    (levels : Finset ℕ) (periods : Set TuplePeriod) : Prop :=
  ∀ u ∈ levels, ∀ (l a : ℕ), 1 ≤ l → l ≤ d → 1 ≤ a → a ≤ amax →
    ∀ o m (F : LocalTest (spinWindow o (spinRadius a (b u))) n l 1 m),
      ∃ P : LocalPrediction n l L (spinRadius a (b u)) (spinOutputRadius a (b (u+1)))
        (ordinaryGrid φ L) o (b u),
        LocalPrediction.Valid P (b (u+1)) m F ∧
        ∀ t ∈ periods, ∀ y : Lattice,
          RadiusFieldTransferAt t.X (fun _ => ordinaryGrid φ L) b β (i := u)
            (spinWindow y (spinRadius a (b u)))
            (spinWindow ((ordinaryGrid φ L).index y) (spinOutputRadius a (b (u+1))))
            y P.1 p Cd acc

/-- A single canonical chart gives all these predictors. Its local divergence
bound needs no information about the source test or the centre selected for the output. -/
theorem uniform_prediction_of_chart {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {β : ℝ} {p : ℝ≥0} {Cd acc : ℝ} {d amax : ℕ}
    {levels : Finset ℕ} {periods : Set TuplePeriod}
    (D : ∀ (u a : ℕ), SpinAuxiliary L (spinRadius a (b u)) n)
    (hchoose : ∀ u ∈ levels, ∀ (l a : ℕ), 1 ≤ l → l ≤ d → 1 ≤ a → a ≤ amax →
      ∀ o m (F : LocalTest (spinWindow o (spinRadius a (b u))) n l 1 m),
        ∃ P : LocalPrediction n l L (spinRadius a (b u)) (spinOutputRadius a (b (u+1)))
          (ordinaryGrid φ L) o (b u),
          P.1 = D u a ∧ LocalPrediction.Valid P (b (u+1)) m F)
    (hfield : ∀ u ∈ levels, ∀ (a : ℕ), 1 ≤ a → a ≤ amax →
      ∀ t ∈ periods, ∀ y : Lattice,
        RadiusFieldTransferAt t.X (fun _ => ordinaryGrid φ L) b β (i := u)
          (spinWindow y (spinRadius a (b u)))
          (spinWindow ((ordinaryGrid φ L).index y) (spinOutputRadius a (b (u+1))))
          y (D u a) p Cd acc) :
    UniformPrediction n L φ b β p Cd acc d amax levels periods := by
  intro u hu l a hl hld ha haa o m F
  obtain ⟨P,hP,hvalid⟩ := hchoose u hu l a hl hld ha haa o m F
  refine ⟨P,hvalid,fun t ht y => ?_⟩
  rw [hP]
  exact hfield u hu a ha haa t ht y

/-- Read the canonical prediction at a radius indexed by a natural multiplier. -/
theorem uniform_prediction_at_radius {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {β : ℝ} {p : ℝ≥0} {Cd acc : ℝ} {d amax : ℕ} {levels : Finset ℕ}
    {periods : Set TuplePeriod}
    (h : UniformPrediction n L φ b β p Cd acc d amax levels periods)
    {u l a r : ℕ} (hu : u ∈ levels) (hl : 1 ≤ l) (hld : l ≤ d) (ha : 1 ≤ a)
    (haa : a ≤ amax) (hr : r = spinRadius a (b u))
    (o : Lattice) (m : ℝ) (F : LocalTest (spinWindow o r) n l 1 m) :
    ∃ P : LocalPrediction n l L r (spinOutputRadius a (b (u+1)))
      (ordinaryGrid φ L) o (b u),
      LocalPrediction.Valid P (b (u+1)) m F ∧
      ∀ t ∈ periods, ∀ y : Lattice,
        RadiusFieldTransferAt t.X (fun _ => ordinaryGrid φ L) b β (i := u)
          (spinWindow y r)
          (spinWindow ((ordinaryGrid φ L).index y) (spinOutputRadius a (b (u+1))))
          y P.1 p Cd acc := by
  subst r
  exact h u hu l a hl hld ha haa o m F

/-- The local predictions of each group may be selected simultaneously. -/
theorem uniform_group_predictions {I : Type} [DecidableEq I]
    {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {b : ℕ → ℝ}
    {β : ℝ} {p : ℝ≥0} {Cd acc : ℝ} {d : ℕ} {levels : Finset ℕ}
    {periods : Set TuplePeriod}
    (h : UniformPrediction n L φ b β p Cd acc d (24^d) levels periods)
    {u : ℕ} (hu : u ∈ levels) {s : Finset I} (hs : s.card ≤ d)
    {o : I → Lattice} {B : ℝ} (F : GroupState s o (spinRadius 1 (b u)) n B) :
    ∃ pred : ∀ C ∈ F.1.1, LocalPrediction n C.1.card L
        (groupRadius (fun _ => 1) (spinRadius 1 (b u)) C)
        (spinOutputRadius ((24^C.1.card:ℕ):ℝ) (b (u+1))) (ordinaryGrid φ L) (o C.2) (b u),
      (∀ C (hC : C ∈ F.1.1),
        LocalPrediction.Valid (pred C hC) (b (u+1)) ((C.1.card:ℝ)*B) (F.1.2 C)) ∧
      ∀ t ∈ periods, ∀ C (hC : C ∈ F.1.1), ∀ y : Lattice,
        RadiusFieldTransferAt t.X (fun _ => ordinaryGrid φ L) b β (i := u)
          (spinWindow y (groupRadius (fun _ => 1) (spinRadius 1 (b u)) C))
          (spinWindow ((ordinaryGrid φ L).index y)
            (spinOutputRadius ((24^C.1.card:ℕ):ℝ) (b (u+1))))
          y (pred C hC).1 p Cd acc := by
  classical
  have hx (C : FactorGroup I) (hC : C ∈ F.1.1) : 1 ≤ C.1.card ∧ C.1.card ≤ d :=
    ⟨Finset.card_pos.mpr ⟨C.2,F.2.1.anchor C hC⟩,
      (Finset.card_le_card (F.2.1.subset C hC)).trans hs⟩
  have hc (C : FactorGroup I) (hC : C ∈ F.1.1) :=
    uniform_prediction_at_radius h hu (hx C hC).1 (hx C hC).2
      (a := 24^C.1.card) (by have := pow_pos (by decide : 0 < (24:ℕ)) C.1.card; omega)
      (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) (hx C hC).2)
      (by rw [groupRadius_one,radius_nat_mul]) (o C.2) ((C.1.card:ℝ)*B) (F.1.2 C)
  choose pred hpred hfield using hc
  exact ⟨pred,hpred,fun t ht C hC y => hfield C hC t ht y⟩

end SigmaModel.MobRadialReduction
