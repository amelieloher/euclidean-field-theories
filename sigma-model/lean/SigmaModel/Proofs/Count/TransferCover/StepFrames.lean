module

public import SigmaModel.Proofs.Count.TransferCover.BulkFrame
public import SigmaModel.Statements.Step.Assembly
public import SigmaModel.Proofs.Count.TransferCover.PointBudget

/-! The regular raw, energy, mask and restored estimates on the common
depth domain (L6974–L6988, L7005–L7028). -/

@[expose] public section

namespace SigmaModel.CountTransferCover

def BulkFrameAt (Q : BulkConclusion) (n : ℕ) (T V : CountTower) (Cl : StepClass)
    (φ : ℝ → ℝ) (L : ℕ) (H P Dlog W Kc C₀ : ℝ) : Prop :=
    3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧ ∃ m K,
    CountDepthDomain n φ L H C₀ fun j U U' w _ =>
      ∀ i, 0 < i → let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
        a.Admitted U turnCodes s i 8 64 2 w →
        ∀ F : CountTower, F = T ∨ F = V →
        let X := F.stepData Cl s i b W Kc
        Q m K X a.bulk (X.onPlane a.bulk) ∧
          Q m K X a.bulk (X.onTorus U U' a.smooth a.cover)

def BulkFrame (Q : BulkConclusion) : Prop :=
  CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P Dlog W Kc C₀ =>
    BulkFrameAt Q n T V Cl φ L H P Dlog W Kc C₀

def rawConclusion : BulkConclusion := fun m K _ _ X => X.HasExpLog 32 m K 8

theorem raw_frame (hE : ExpLogDisk.Stmt) : BulkFrame rawConclusion := by
  apply frame_of_bulk
  intro n Cl hn hCl
  obtain ⟨m, L₀, P₀, h⟩ := hE n Cl 32 hn hCl (by norm_num)
  refine ⟨m, L₀, P₀, fun L hL σ C => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  exact ⟨H₀, fun H hH j hj X hX G G' _ _ D Z δ κ w hz =>
    h H hH j hj X hX ℂ G G' Z 8 δ κ hz.data hz.regular⟩

def changeConclusion : BulkConclusion := fun m K X D Z =>
  ∀ e v (h : IsFrame e v) P V,
    ‖(X.restoration D h).changeOn Z.T' Z.smoothOut P V‖ ≤
      K * X.eps ^ (1 / 4 : ℝ) * X.big ^ m

theorem change_frame (hC : ChangeBounds.Stmt) : BulkFrame changeConclusion := by
  apply frame_of_bulk
  intro n Cl hn hCl
  obtain ⟨m, L₀, P₀, h⟩ := hC n Cl 0 hn hCl (by norm_num)
  refine ⟨m, L₀, P₀, fun L hL σ C => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨H₀, fun H hH j hj X hX G G' _ _ D Z δ κ w hz e v hf P V => ?_⟩
  obtain ⟨_, _, _, hactive, d, hd, hsite⟩ :=
    h H hH j hj X hX ℂ G G' D Z 8 δ κ w hz e v hf
  by_cases he : (X.restoration D hf).changeOn Z.T' Z.smoothOut P V = 0
  · rw [he, norm_zero]
    simpa using hsite (0 : G') ∅ (by simp)
  exact (hd P V).trans (hsite.value_le (by norm_num) P
    (hactive P V he).1 ((norm_nonneg _).trans (hd P V)))

/-- The energy row estimates at a given frame, independent of the input bulk family. -/
structure EnergyRows {n : ℕ} {e v : Amb n} (h : IsFrame e v)
    (F : TermFamily ℂ n Lattice) (u K : ℝ) : Prop where
  localEnergy : F.IsLocal Periods.plane 8 u
  slope : ∀ (μ : Fin 2) (Y : Lattice),
    let f (k : Finset Lattice × Finset (EdgeOf Lattice)) :=
      ‖iteratedDeriv 2 (fun t : ℝ => F Y k.1 k.2
        (fun x => tilt h (t * (x μ - Y μ : ℤ)))) 0‖
    Summable f ∧ (∑' k, f k) ≤ K

def energyConclusion : BulkConclusion := fun {n} {_ _} _ _ _ K X _ _ =>
  ∀ e v (h : IsFrame e v),
    EnergyRows h (X.restoration (⟨0, 0, 0⟩ : BulkPart ℂ n) h).energyRaw X.u' K

private theorem energy_uniform (hE : EnergyTerms.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun m K X₀ =>
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
        (D : BulkPart ℂ n) (X : StepOn ℂ n G G') (δ κ w : ℝ),
        X.IsOver X₀ D 8 K δ κ w true → energyConclusion m K X₀ D X := by
  obtain ⟨C, hC, m, L₀, P₀, h⟩ := hE n Cl 0 hn hCl (by norm_num)
  refine ⟨m, L₀, P₀, fun L hL σ A => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ A
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max K C, hK.trans (le_max_left _ _), fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨H₀, fun H hH j hj X hX G G' _ _ D Z δ κ w hz e v hf => ?_⟩
  obtain ⟨hloc, _, hb⟩ := h H hH j hj X hX ℂ e v hf
  refine ⟨hloc, fun μ Y => ?_⟩
  have hh := (hb μ Y).2
  simp only [zero_mul, Real.exp_zero, one_mul] at hh
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hh,
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hh).trans (le_max_right _ _)⟩

theorem energy_frame (hE : EnergyTerms.Stmt) : BulkFrame energyConclusion :=
  frame_of_bulk energyConclusion (energy_uniform hE)

def restoredConclusion : BulkConclusion := fun _ K X D Z =>
  ∀ e v (h : IsFrame e v),
    let R := X.restoration D h
    ‖R.strength - (X.b : ℂ)‖ ≤ X.b / 4 ∧
    (R.coverOn Z.T' Z.smoothOut Z.coverOut).IsRegular Z.T' X.M' X.u' 64
      (K * X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p))

end SigmaModel.CountTransferCover

