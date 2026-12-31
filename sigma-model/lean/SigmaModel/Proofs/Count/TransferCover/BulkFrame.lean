module

public import SigmaModel.Proofs.Count.TransferCover.InputRegular
public import SigmaModel.Statements.Step.RestoreAssembly

/-! Transport of the uniform regular-step estimates to the two common
Count steps (L6974–L6988, L7055–L7062). -/

public section

namespace SigmaModel.CountTransferCover

abbrev BulkConclusion := ∀ {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
  ℕ → ℝ → StepData → BulkPart ℂ n → StepOn ℂ n G G' → Prop

/-- Every uniform step estimate over a bulk input applies to both the
plane and the common output period at fixed remaining depth. -/
theorem frame_of_bulk (Q : BulkConclusion)
    (h : ∀ n Cl, 3 ≤ n → Cl.IsValid →
      Uniformly n Cl fun m K X₀ =>
        ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
          (D : BulkPart ℂ n) (X : StepOn ℂ n G G') (δ κ w : ℝ),
          X.IsOver X₀ D 8 K δ κ w true → Q m K X₀ D X) :
    CountContinuityFrame fun {n} {_ _} _ T V Cl φ L H P Dlog W Kc C₀ =>
      3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧ ∃ m K,
      CountDepthDomain n φ L H C₀ fun j U U' w _ =>
        ∀ i, 0 < i → let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
        ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          ∀ F : CountTower, F = T ∨ F = V →
          let X := F.stepData Cl s i b W Kc
          Q m K X a.bulk (X.onPlane a.bulk) ∧
            Q m K X a.bulk (X.onTorus U U' a.smooth a.cover) := by
  intro n hn φ hφ Cl hCl
  obtain ⟨m, L₀, P₀, h⟩ := h n Cl hn hCl
  refine ⟨L₀, 1, one_pos, ?_⟩
  intro L hL hL2 hev T V hT hV σ rate C ρ hrate hC hρ hρ' hco hdiff
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max 3 K, max P₀ 1001, le_max_left _ _, lt_max_of_lt_right (by norm_num), ?_⟩
  intro C' hC' P Dlog hP hDl
  obtain ⟨H₁, h⟩ := h P ((le_max_left _ _).trans hP)
  have hP1 : 1000 < P := by linarith [(le_max_right P₀ 1001).trans hP]
  obtain ⟨H₂, hH₂, hO⟩ := countStepOver n L hn hL2 φ hφ P Dlog hP1
  refine ⟨max H₁ H₂, hH₂.trans_le (le_max_right _ _), ?_⟩
  intro H hH e v hf
  have hH1 := (le_max_left _ _).trans hH
  have hH2 := (le_max_right _ _).trans hH
  refine ⟨hn, hL2, hH₂.trans_le hH2, m, K, ?_⟩
  intro j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' i hi s b hb a ha F hF X
  have hsc := hO H hH2 i j hi hj
  have hFr : F.formal.sym = turnCodes ∧ F.formal.grid i = ordinaryGrid φ L ∧
      F.formal.IsRegular Cl F.form (fun i => (F.formal.ops i).cov) F.root ∧
      CoefBound (F.formal.poly i) σ C := by
    rcases hF with rfl | rfl
    · refine ⟨hT.2.2.1, ?_, hT.2.2.2, (hco i).1⟩
      rw [hT.2.1]; cases i with
      | zero => omega
      | succ i => rfl
    · refine ⟨hV.2.2.1, ?_, hV.2.2.2, (hco i).2⟩
      rw [hV.2.1]; cases i with
      | zero => omega
      | succ i => rfl
  obtain ⟨hsym, hgrid, hreg, hcoef⟩ := hFr
  have hXr : X.IsRegular Cl n L σ C W Kc P H j := by
    have := hreg.isRegular_stepData (s := s) (W := W) (Kc := Kc) (i := i) (b := b)
      (by rw [hgrid]; exact .inl rfl) hcoef hb
    rwa [show s.N - i = j by change i + j - i = j; omega] at this
  have hKw : K * s.M (i + 1) ≤ w' := by
    refine le_trans ?_ hm'
    have : s.M (i + 1) = stepM n L H (j - 1) := by
      change stepM n L H (i + j - (i + 1)) = _
      congr 1; omega
    rw [this]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC') (Nat.cast_nonneg _)
  have hover := hsc.2.2 b hb X rfl hgrid hsym rfl rfl rfl rfl G G' U U' w w' K hc hl' hww hKw
    8 64 2 (.inr rfl) (by norm_num) (by norm_num) (by norm_num) a ha
  have hbulk := match hover with
    | ⟨_, hbulk, _, _, _, _⟩ => hbulk
  have hplane := StepData.isOver_plane hbulk hover.scale
  have h := h H hH1 j hj X hXr
  exact ⟨h Lattice Lattice _ _ _ _ _ hplane, h G G' _ _ _ _ _ hover⟩

end SigmaModel.CountTransferCover


