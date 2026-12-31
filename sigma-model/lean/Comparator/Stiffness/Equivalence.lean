module

public import Comparator.Stiffness.SolutionBasic
public import SigmaModel.Statements.Main

/-! # Identification with the library statements -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Matrix

namespace SigmaModelComparator.Stiffness

private def LocalFun.toLibrary {ι : Type*} {n : ℕ} (F : LocalFun ι n) :
    SigmaModel.LocalFun ι n := ⟨F.sites, F.toFun, F.smooth⟩

private def LocalFun.ofLibrary {ι : Type*} {n : ℕ} (F : SigmaModel.LocalFun ι n) :
    LocalFun ι n := ⟨F.sites, F.toFun, F.smooth⟩

private theorem gradGraph_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) : gradGraph μ = SigmaModel.gradGraph μ := by
  unfold gradGraph SigmaModel.gradGraph
  congr 2
  ext p
  constructor
  · rintro ⟨F, h₁, h₂⟩
    exact ⟨F.toLibrary, h₁, h₂⟩
  · rintro ⟨F, h₁, h₂⟩
    exact ⟨LocalFun.ofLibrary F, h₁, h₂⟩

private theorem heat_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) (t : ℝ) : heat μ t = SigmaModel.heat μ t := by
  unfold heat SigmaModel.heat
  have h := gradGraph_eq μ
  congr 1

private theorem gap_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) : gap μ = SigmaModel.gap μ := by
  unfold gap SigmaModel.gap
  simp only [gradGraph_eq]
  rfl

private theorem gapInv_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) : gapInv μ = SigmaModel.gapInv μ := by
  unfold gapInv SigmaModel.gapInv
  simp only [gradGraph_eq]
  rfl

private theorem corrHarmonic_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (t : ℝ) (x y : ι) :
    corrHarmonic μ l t x y = SigmaModel.corrHarmonic μ l t x y := by
  unfold corrHarmonic SigmaModel.corrHarmonic
  simp only [heat_eq]
  rfl

private theorem isModelLaw_iff {n R : ℕ} {a β : ℝ} {μ : Measure (Config (Site R R) n)} :
    IsModelLaw n a β R μ ↔ SigmaModel.IsModelLaw n a β R μ := by
  constructor
  · intro h
    cases h with
    | torus R h₃ hR => exact SigmaModel.IsModelLaw.torus R h₃ hR
    | plane μ h => exact SigmaModel.IsModelLaw.plane μ h
  · intro h
    cases h with
    | torus R h₃ hR => exact IsModelLaw.torus R h₃ hR
    | plane μ h => exact IsModelLaw.plane μ h

private theorem responseMin_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) (X : Config ι n → ℂ) (z : ℝ) :
    responseMin μ X z = SigmaModel.responseMin μ X z := by
  unfold responseMin SigmaModel.responseMin
  simp only [gradGraph_eq]

private theorem mobilityMin_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) (X : Config ι n → ℂ) (z : ℝ) :
    mobilityMin μ X z = SigmaModel.mobilityMin μ X z := by
  unfold mobilityMin SigmaModel.mobilityMin
  simp only [gradGraph_eq]

private theorem iterHeat_eq {ι : Type*} [Fintype ι] [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : List (ℝ≥0 × C(Config ι n, ℂ))) :
    iterHeat μ l = SigmaModel.iterHeat μ l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨s, f⟩ := p
    simp only [iterHeat, SigmaModel.iterHeat, heat_eq, ih]

private theorem pathProd_eq {ι : Type*} {n : ℕ} (q : ℝ≥0 → Config ι n)
    (t : ℝ≥0) (l : List (ℝ≥0 × C(Config ι n, ℂ))) :
    pathProd q t l = SigmaModel.pathProd q t l := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨s, f⟩ := p
    simp only [pathProd, SigmaModel.pathProd, ih]

private theorem isLangevin_iff {n R : ℕ} [NeZero R] (β : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ≥0 → Ω → Config (Site R R) n) :
    IsLangevin β R P q ↔ SigmaModel.IsLangevin β R P q := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₁, h₂, ?_⟩
  · intro l
    have hl := h₃ l
    simp only [iterHeat_eq, pathProd_eq] at hl ⊢
    exact hl
  · intro l
    have hl := h₃ l
    simp only [iterHeat_eq, pathProd_eq] at hl ⊢
    exact hl

private theorem isAnchorWeight_iff (h : E2 → ℝ) :
    IsAnchorWeight h ↔ SigmaModel.IsAnchorWeight h := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨h₁, h₂, h₃, h₄⟩

private theorem isLimitData_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n) :
    IsLimitData P E W ↔ SigmaModel.IsLimitData P E W := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨h₁, h₂, h₃, h₄⟩

private theorem fieldRates_iff (n : ℕ) : FieldRates n ↔ SigmaModel.FieldRates n := by
  unfold FieldRates SigmaModel.FieldRates
  simp only [isAnchorWeight_iff, isLangevin_iff, isLimitData_iff]
  rfl

private def SmoothForm.toLibrary {ι : Type*} [Fintype ι] {n : ℕ} (a : SmoothForm ι n) :
    SigmaModel.SmoothForm ι n := ⟨a.toFun, a.smooth⟩

private def SmoothForm.ofLibrary {ι : Type*} [Fintype ι] {n : ℕ} (a : SigmaModel.SmoothForm ι n) :
    SmoothForm ι n := ⟨a.toFun, a.smooth⟩

private def SmoothFun.toLibrary {ι : Type*} [Fintype ι] {n : ℕ} (g : SmoothFun ι n) :
    SigmaModel.SmoothFun ι n := ⟨g.toFun, g.smooth⟩

private def SmoothFun.ofLibrary {ι : Type*} [Fintype ι] {n : ℕ} (g : SigmaModel.SmoothFun ι n) :
    SmoothFun ι n := ⟨g.toFun, g.smooth⟩

private theorem isCodiff_iff {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n))
    (V : Config ι n → ι → ι → Fin n → Fin n → ℝ) (W : Config ι n → ι → Amb n) :
    IsCodiff ν V W ↔ SigmaModel.IsCodiff ν V W := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₁, h₂, ?_⟩
  · intro a
    exact h₃ (SmoothForm.ofLibrary a)
  · intro a
    exact h₃ a.toLibrary

private theorem isDivergence_iff {ι : Type*} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) (α : Config ι n → ι → Amb n) (f : Config ι n → ℝ) :
    IsDivergence ν α f ↔ SigmaModel.IsDivergence ν α f := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₁, h₂, ?_⟩
  · intro g
    exact h₃ (SmoothFun.ofLibrary g)
  · intro g
    exact h₃ g.toLibrary

private theorem isExterior_iff {ι : Type*} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) (α : Config ι n → ι → Amb n)
    (b : Config ι n → ι → ι → Fin n → Fin n → ℝ) :
    IsExterior ν α b ↔ SigmaModel.IsExterior ν α b := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₁, h₂, ?_⟩
  · intro ε hε
    obtain ⟨a, ha⟩ := h₃ ε hε
    exact ⟨a.toLibrary, ha⟩
  · intro ε hε
    obtain ⟨a, ha⟩ := h₃ ε hε
    exact ⟨SmoothForm.ofLibrary a, ha⟩

private theorem rotCost_eq {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n))
    (w : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    rotCost ν w A = SigmaModel.rotCost ν w A := by
  unfold rotCost SigmaModel.rotCost
  simp only [isCodiff_iff]
  rfl

private theorem traceCost_eq {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n)) (w : ℝ) :
    traceCost ν w = SigmaModel.traceCost ν w := by
  unfold traceCost SigmaModel.traceCost
  simp only [rotCost_eq]
  rfl

private theorem hodgePairing_eq {ι : Type*} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) (s : ℝ) (U : Config ι n → ι → Amb n) :
    hodgePairing ν s U = SigmaModel.hodgePairing ν s U := by
  unfold hodgePairing SigmaModel.hodgePairing
  simp only [isExterior_iff, isDivergence_iff]
  rfl

private theorem traceBound_iff {R n : ℕ} [NeZero R] (β B : ℝ) (a : Site R R)
    (ℓ : ℕ) (h m δ : ℝ) : TraceBound (n := n) β B a ℓ h m δ ↔
      SigmaModel.TraceBound (n := n) β B a ℓ h m δ := by
  unfold TraceBound SigmaModel.TraceBound
  simp only [traceCost_eq]
  rfl

private theorem matrixBound_iff {R n : ℕ} [NeZero R] (β B : ℝ) (a : Site R R)
    (ℓ : ℕ) (h m δ : ℝ) : MatrixBound (n := n) β B a ℓ h m δ ↔
      SigmaModel.MatrixBound (n := n) β B a ℓ h m δ := by
  unfold MatrixBound SigmaModel.MatrixBound squareCost SigmaModel.squareCost
  simp only [rotCost_eq]
  rfl

private theorem isBump_iff (φ : ℝ → ℝ) : IsBump φ ↔ SigmaModel.IsBump φ := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅⟩ <;> exact ⟨h₁, h₂, h₃, h₄, h₅⟩

private theorem isFrame_iff {n : ℕ} (e v : Amb n) : IsFrame e v ↔ SigmaModel.IsFrame e v := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, h₂, h₃⟩

private theorem obsSide_eq (L w j : ℕ) : obsSide L w j = SigmaModel.obsSide L w j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [obsSide, SigmaModel.obsSide, ih]

private theorem obsStep_heq {n L u v : ℕ} [NeZero L] [NeZero u] [NeZero v]
    (h : u = v) (φ : ℝ → ℝ) (b : ℝ)
    (f : Config (Site (L * u) (L * u)) n → ℝ)
    (f' : Config (Site (L * v) (L * v)) n → ℝ) (hf : HEq f f') :
    HEq (obsStep φ L u b f) (SigmaModel.obsStep φ L v b f') := by
  subst v
  cases hf
  rfl

private theorem initialDensity_heq {n u v : ℕ} [NeZero u] [NeZero v]
    (h : u = v) (β : ℝ) :
    HEq (fun q : Config (Site u u) n => Real.exp (-torusEnergy β q))
      (fun q : Config (Site v v) n => Real.exp (-SigmaModel.torusEnergy β q)) := by
  subst v
  rfl

private theorem obsIter_eq {n : ℕ} (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w]
    (j : ℕ) (b : ℕ → ℝ)
    (f : Config (Site (obsSide L w j) (obsSide L w j)) n → ℝ)
    (f' : Config (Site (SigmaModel.obsSide L w j) (SigmaModel.obsSide L w j)) n → ℝ)
    (hf : HEq f f') : obsIter φ L w j b f = SigmaModel.obsIter φ L w j b f' := by
  induction j generalizing b with
  | zero => exact eq_of_heq hf
  | succ j ih =>
    simp only [obsIter, SigmaModel.obsIter]
    apply ih
    exact obsStep_heq (obsSide_eq L w j) φ (b 0) f f' hf

private theorem obsDensity_eq {n : ℕ} (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w]
    (β : ℝ) (j : ℕ) (b : ℕ → ℝ) :
    obsIter (n := n) φ L w j b (fun q => Real.exp (-torusEnergy β q)) =
      SigmaModel.obsIter (n := n) φ L w j b (fun q => Real.exp (-SigmaModel.torusEnergy β q)) := by
  apply obsIter_eq
  exact initialDensity_heq (obsSide_eq L w j) β

private theorem levelPotential_eq {n : ℕ} (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w]
    (β : ℝ) (j : ℕ) (b : ℕ → ℝ) (V : Config (Site w w) n) :
    levelPotential φ L w β j b V = SigmaModel.levelPotential φ L w β j b V := by
  unfold levelPotential SigmaModel.levelPotential
  rw [obsDensity_eq]

private theorem stiffnessSum_eq {n : ℕ} {e v : Amb n} (h : IsFrame e v)
    (h' : SigmaModel.IsFrame e v) (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w]
    (β : ℝ) (j : ℕ) (b : ℕ → ℝ) :
    stiffnessSum h φ L w β j b = SigmaModel.stiffnessSum h' φ L w β j b := by
  unfold stiffnessSum SigmaModel.stiffnessSum
  simp only [levelPotential_eq]
  rfl

private theorem stiffnessSumValid_iff (n : ℕ) (φ : ℝ → ℝ) (L w : ℕ)
    [NeZero L] [NeZero w] (β : ℝ) (j : ℕ) (b : ℕ → ℝ) :
    StiffnessSumValid n φ L w β j b ↔ SigmaModel.StiffnessSumValid n φ L w β j b := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨?_, ?_⟩
  · intro V
    have hh := h₁ V
    rw [obsDensity_eq] at hh
    exact hh
  · intro e v h x
    have hh := h₂ e v ((isFrame_iff e v).mpr h) x
    simp only [levelPotential_eq] at hh
    exact hh
  · intro V
    rw [obsDensity_eq]
    exact h₁ V
  · intro e v h x
    have hh := h₂ e v ((isFrame_iff e v).mp h) x
    simp only [levelPotential_eq]
    exact hh

private theorem isStrength_iff (n : ℕ) (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (β : ℝ) (J : ℕ) (b : ℕ → ℝ) :
    IsStrength n φ L β J b ↔ SigmaModel.IsStrength n φ L β J b := by
  constructor <;> rintro ⟨h₀, h⟩ <;> refine ⟨h₀, ?_⟩
  · intro j hj
    obtain ⟨h₁, h₂, h₃⟩ := h j hj
    refine ⟨h₁, fun w _ hw => (stiffnessSumValid_iff n φ L w β j b).mp (h₂ w hw), ?_⟩
    intro e v hf
    have h' := h₃ e v ((isFrame_iff e v).mpr hf)
    simpa only [stiffnessSum_eq ((isFrame_iff e v).mpr hf) hf] using h'
  · intro j hj
    obtain ⟨h₁, h₂, h₃⟩ := h j hj
    refine ⟨h₁, fun w _ hw => (stiffnessSumValid_iff n φ L w β j b).mpr (h₂ w hw), ?_⟩
    intro e v hf
    have h' := h₃ e v ((isFrame_iff e v).mp hf)
    simpa only [stiffnessSum_eq hf ((isFrame_iff e v).mp hf)] using h'

private theorem strengthBounds_iff (n L : ℕ) [NeZero L] (φ : ℝ → ℝ)
    (α ζ : ℕ → ℝ) (C D H β : ℝ) (b : ℕ → ℝ) :
    StrengthBounds n L φ α ζ C D H β b ↔ SigmaModel.StrengthBounds n L φ α ζ C D H β b := by
  unfold StrengthBounds SigmaModel.StrengthBounds
  simp only [isStrength_iff]
  rfl

private def StepGeometry.toLibrary (G : StepGeometry) : SigmaModel.StepGeometry :=
  ⟨G.c₀, G.dStar, G.rStar, G.edge⟩

private def StepGeometry.ofLibrary (G : SigmaModel.StepGeometry) : StepGeometry :=
  ⟨G.c₀, G.dStar, G.rStar, G.edge⟩

private theorem freeStep_heq {L u v : ℕ} [NeZero L] [NeZero u] [NeZero v]
    (h : u = v) (φ : ℝ → ℝ)
    (K : Matrix (Site (L * u) (L * u)) (Site (L * u) (L * u)) ℝ)
    (K' : Matrix (Site (L * v) (L * v)) (Site (L * v) (L * v)) ℝ)
    (hK : HEq K K') : HEq (freeStep φ L u K) (SigmaModel.freeStep φ L v K') := by
  subst v
  cases hK
  rfl

private theorem initialKernel_heq {u v : ℕ} [NeZero u] [NeZero v] (h : u = v) :
    HEq ((diffMatrix u)ᵀ * diffMatrix u)
      ((SigmaModel.diffMatrix v)ᵀ * SigmaModel.diffMatrix v) := by
  subst v
  rfl

private theorem freeIter_eq (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (i : ℕ)
    (K : Matrix (Site (obsSide L w i) (obsSide L w i))
      (Site (obsSide L w i) (obsSide L w i)) ℝ)
    (K' : Matrix (Site (SigmaModel.obsSide L w i) (SigmaModel.obsSide L w i))
      (Site (SigmaModel.obsSide L w i) (SigmaModel.obsSide L w i)) ℝ)
    (hK : HEq K K') : freeIter φ L w i K = SigmaModel.freeIter φ L w i K' := by
  induction i with
  | zero => exact eq_of_heq hK
  | succ i ih =>
    simp only [freeIter, SigmaModel.freeIter]
    apply ih
    exact freeStep_heq (obsSide_eq L w i) φ K K' hK

private theorem freeKernel_eq (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (i : ℕ) :
    freeKernel φ L w i = SigmaModel.freeKernel φ L w i := by
  unfold freeKernel SigmaModel.freeKernel
  apply freeIter_eq
  exact initialKernel_heq (obsSide_eq L w i)

private theorem stepGeometryValid_iff (G : StepGeometry) (φ : ℝ → ℝ)
    (L : ℕ) [NeZero L] (C : ℝ) :
    G.IsValid φ L C ↔ (G.toLibrary).IsValid φ L C := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ <;>
    refine ⟨h₁, h₂, h₃, ?_, h₅, h₆, h₇⟩
  · intro i w _ hw f
    have hh := h₄ i w hw f
    simp only [freeKernel_eq] at hh ⊢
    exact hh
  · intro i w _ hw f
    have hh := h₄ i w hw f
    simp only [freeKernel_eq] at hh ⊢
    exact hh

private def BulkData.toLibrary {n : ℕ} (D : BulkData n) : SigmaModel.BulkData n :=
  ⟨D.vol, D.smooth, D.cover⟩

private def BulkData.ofLibrary {n : ℕ} (D : SigmaModel.BulkData n) : BulkData n :=
  ⟨D.vol, D.smooth, D.cover⟩

private theorem smoothRegular_iff {n l : ℕ} (F : SmoothFamily n l) (M : ℕ) (u s δ : ℝ) :
    F.IsRegular M u s δ ↔ SigmaModel.SmoothFamily.IsRegular F M u s δ := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ <;> exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

private theorem coverRegular_iff {n l : ℕ} (K : CoverFamily n l) (M : ℕ) (u s κ : ℝ) :
    K.IsRegular M u s κ ↔ SigmaModel.CoverFamily.IsRegular K M u s κ := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ <;> exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

private theorem bulkRegular_iff {n : ℕ} (D : BulkData n) (M : ℕ) (u s δ κ : ℝ) :
    D.IsRegular M u s δ κ ↔ D.toLibrary.IsRegular M u s δ κ := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
  · refine ⟨(smoothRegular_iff D.smooth M u s δ).mp h₁,
      (coverRegular_iff D.cover M u s κ).mp h₂, h₃, h₄, ?_⟩
    intro o P X e v h
    exact h₅ o P X e v ((isFrame_iff e v).mpr h)
  · refine ⟨(smoothRegular_iff D.smooth M u s δ).mpr h₁,
      (coverRegular_iff D.cover M u s κ).mpr h₂, h₃, h₄, ?_⟩
    intro o P X e v h
    exact h₅ o P X e v ((isFrame_iff e v).mp h)

private theorem isRegularPrefix_iff {n : ℕ} (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (G : StepGeometry) (a : ℕ → PolyCoef) (H P Dlog β : ℝ) (N : ℕ) (b : ℕ → ℝ)
    (D : ℕ → BulkData n) (j R : ℕ) :
    IsRegularPrefix φ L G a H P Dlog β N b D j R ↔
      SigmaModel.IsRegularPrefix φ L G.toLibrary a H P Dlog β N b (fun i => (D i).toLibrary) j R := by
  unfold IsRegularPrefix SigmaModel.IsRegularPrefix
  simp only [bulkRegular_iff, smoothRegular_iff, coverRegular_iff, obsDensity_eq]
  rfl

theorem theoremA_iff : TheoremA ↔ SigmaModel.TheoremA.Stmt := Iff.rfl

theorem theoremB_iff : TheoremB ↔ SigmaModel.TheoremB.Stmt := by
  constructor
  · intro h n hn φ hφ
    obtain ⟨L₀, hL₀⟩ := h n hn φ ((isBump_iff φ).mpr hφ)
    refine ⟨L₀, ?_⟩
    intro L _ hL hd
    obtain ⟨α, ζ, ρ, C_L, G, a, σ, hρ, hρ', hC, hα, hG, ha, P₀, hP₀⟩ := hL₀ L hL hd
    refine ⟨α, ζ, ρ, C_L, G.toLibrary, a, σ, hρ, hρ', hC, hα,
      (stepGeometryValid_iff G φ L C_L).mp hG, ha, P₀, ?_⟩
    intro P hP
    obtain ⟨D₀, hD₀⟩ := hP₀ P hP
    refine ⟨D₀, ?_⟩
    intro D hD
    obtain ⟨H₀, C, hH₀, hC'⟩ := hD₀ D hD
    refine ⟨H₀, C, hH₀, ?_⟩
    intro H β hH hβ
    obtain ⟨b, hb, Y, hY⟩ := hC' H β hH hβ
    refine ⟨b, (strengthBounds_iff n L φ α ζ C D H β b).mp hb,
      fun i => (Y i).toLibrary, ?_⟩
    intro j hj R hR
    exact (isRegularPrefix_iff φ L G a H P D β _ b Y j R).mp (hY j hj R hR)
  · intro h n hn φ hφ
    obtain ⟨L₀, hL₀⟩ := h n hn φ ((isBump_iff φ).mp hφ)
    refine ⟨L₀, ?_⟩
    intro L _ hL hd
    obtain ⟨α, ζ, ρ, C_L, G, a, σ, hρ, hρ', hC, hα, hG, ha, P₀, hP₀⟩ := hL₀ L hL hd
    refine ⟨α, ζ, ρ, C_L, StepGeometry.ofLibrary G, a, σ, hρ, hρ', hC, hα,
      (stepGeometryValid_iff (StepGeometry.ofLibrary G) φ L C_L).mpr hG, ha, P₀, ?_⟩
    intro P hP
    obtain ⟨D₀, hD₀⟩ := hP₀ P hP
    refine ⟨D₀, ?_⟩
    intro D hD
    obtain ⟨H₀, C, hH₀, hC'⟩ := hD₀ D hD
    refine ⟨H₀, C, hH₀, ?_⟩
    intro H β hH hβ
    obtain ⟨b, hb, Y, hY⟩ := hC' H β hH hβ
    refine ⟨b, (strengthBounds_iff n L φ α ζ C D H β b).mpr hb,
      fun i => BulkData.ofLibrary (Y i), ?_⟩
    intro j hj R hR
    exact (isRegularPrefix_iff φ L (StepGeometry.ofLibrary G) a H P D β _ b
      (fun i => BulkData.ofLibrary (Y i)) j R).mpr (hY j hj R hR)

private theorem lightEstimate_iff (n L w : ℕ) [NeZero L] [NeZero w]
    (φ : ℝ → ℝ) (β : ℝ) (j : ℕ) (b : ℕ → ℝ) (d : ℝ) :
    (∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤ d) ↔
    (∀ (e v : Amb n) (h : SigmaModel.IsFrame e v), |SigmaModel.stiffnessSum h φ L w β j b - b j| ≤ d) := by
  constructor
  · intro h e v hf
    simpa only [stiffnessSum_eq ((isFrame_iff e v).mpr hf) hf] using h e v ((isFrame_iff e v).mpr hf)
  · intro h e v hf
    simpa only [stiffnessSum_eq hf ((isFrame_iff e v).mp hf)] using h e v ((isFrame_iff e v).mp hf)

theorem theoremBLight_iff : TheoremBLight ↔ SigmaModel.TheoremB.LightStmt := by
  unfold TheoremBLight SigmaModel.TheoremB.LightStmt
  simp only [isBump_iff, strengthBounds_iff, lightEstimate_iff]
  rfl

theorem theoremC_iff : TheoremC ↔ SigmaModel.TheoremC.Stmt := by
  unfold TheoremC SigmaModel.TheoremC.Stmt
  simp only [traceBound_iff, matrixBound_iff, hodgePairing_eq]
  rfl

theorem theoremD_iff : TheoremD ↔ SigmaModel.TheoremD.Stmt := by
  unfold TheoremD SigmaModel.TheoremD.Stmt
  simp only [responseMin_eq, mobilityMin_eq]
  rfl

theorem theoremE_iff : TheoremE ↔ SigmaModel.TheoremE.Stmt := by
  unfold TheoremE SigmaModel.TheoremE.Stmt
  simp only [isModelLaw_iff, gap_eq, gapInv_eq]
  rfl

theorem theoremF_iff : TheoremF ↔ SigmaModel.TheoremF.Stmt := by
  unfold TheoremF SigmaModel.TheoremF.Stmt
  simp only [isModelLaw_iff, corrHarmonic_eq]
  rfl

theorem theoremG_iff : TheoremG ↔ SigmaModel.TheoremG.Stmt := by
  unfold TheoremG SigmaModel.TheoremG.Stmt
  simp only [isLangevin_iff, isAnchorWeight_iff, isLimitData_iff, fieldRates_iff]
  rfl

end SigmaModelComparator.Stiffness
