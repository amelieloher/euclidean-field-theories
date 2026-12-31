module

public import SigmaModel.Proofs.Count.RawTail.Frame
public import SigmaModel.Statements.Step.RestoredDisk
public import SigmaModel.Statements.Step.Low

/-! # Uniform regular-step estimates at a common fixed remaining depth (L7060–L7071).
The transport extends Count/RawTail/Frame.lean in this repository, retaining its constants. -/

public section

namespace SigmaModel.CountTransfer

/-- The scalar and tensor assumptions in the common two-tower frame. -/
structure TowerComparison (n L : ℕ) (φ : ℝ → ℝ) (Cl : StepClass) (T V : CountTower) where
  valid : Cl.IsValid
  minus : V.IsRegular .minus φ n L Cl
  plus : T.IsRegular .plus φ n L Cl
  σ : ℕ → ℕ → ℝ
  rate : ℝ
  size : ℝ
  ratio : ℝ
  rate_pos : 0 < rate
  constant_pos : 0 < size
  ratio_pos : 0 < ratio
  ratio_lt : ratio < 1
  coef : ∀ i, CoefBound (T.formal.poly i) σ size ∧ CoefBound (V.formal.poly i) σ size
  near : ∀ i, 0 < i → T.DiffLe V (ordinaryGrid φ L) i rate (size * ratio ^ i) ∧
    CoefBound (T.formal.poly i - V.formal.poly i) σ (size * ratio ^ i)

/-- A regular bulk step estimate retains its constants when specialized to the count frame. -/
theorem frame_of_bulk
    (Q : ∀ {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      IsFrame e v → ℝ → ℕ → ℝ → StepData → BulkPart ℂ n → StepOn ℂ n G G' → Prop)
    (h : ∀ n Cl, 3 ≤ n → Cl.IsValid → ∃ c,
      Uniformly n Cl fun m K X₀ =>
        ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
          (D : BulkPart ℂ n) (X : StepOn ℂ n G G') (δ κ w : ℝ),
          X.IsOver X₀ D 8 K δ κ w true → ∀ e v (f : IsFrame e v), Q f c m K X₀ D X) :
    CountContinuityFrame fun {n} {_ _} f T V Cl φ L H P Dlog W Kc C₀ =>
      3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧
      Nonempty (TowerComparison n L φ Cl T V) ∧
      ∃ c m K, 1 ≤ K ∧
      CountDepthDomain n φ L H C₀ fun j U U' w _ =>
        ∀ i, 0 < i → let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
        ∀ b, s.InRange i b → ∀ a : CountRemainder n _,
          a.Admitted U turnCodes s i 8 64 2 w →
          ∀ F : CountTower, F = T ∨ F = V →
            let X := F.stepData Cl s i b W Kc
            Q f c m K X a.bulk (X.onTorus U U' a.smooth a.cover) := by
  intro n hn φ hφ Cl hCl
  obtain ⟨c, m, L₀, P₀, h⟩ := h n Cl hn hCl
  refine ⟨L₀, 1, one_pos, ?_⟩
  intro L hL hL2 hev T V hT hV σ rate C ρ hrate hC hρ hρ' hco hdiff
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max 3 K, max P₀ 1001, le_max_left _ _, lt_max_of_lt_right (by norm_num), ?_⟩
  intro C' hC' P Dlog hP _
  obtain ⟨H₁, h⟩ := h P ((le_max_left _ _).trans hP)
  have hP1 : 1000 < P := by linarith [(le_max_right P₀ 1001).trans hP]
  obtain ⟨H₂, hH₂, hO⟩ := CountRawTail.countStepOver n L hn hL2 φ hφ P Dlog hP1
  refine ⟨max H₁ H₂, hH₂.trans_le (le_max_right _ _), ?_⟩
  intro H hH e v f
  have hH1 := (le_max_left _ _).trans hH
  have hH2 := (le_max_right _ _).trans hH
  refine ⟨hn, hL2, hH₂.trans_le hH2, ⟨⟨hCl,hV,hT,σ,rate,C,ρ,hrate,hC,hρ,hρ',hco,hdiff⟩⟩,
    c,m,K,hK,?_⟩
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
  obtain ⟨hsym,hgrid,hreg,hcoef⟩ := hFr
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
  exact h H hH1 j hj X hXr G G' a.bulk _ _ _ _ hover e v f

end SigmaModel.CountTransfer
