module

public import SigmaModel.Proofs.Lift.ProductError.Offsets
public import SigmaModel.Proofs.Lift.ProductError.Scales
public import SigmaModel.Proofs.Loc.Far.Closed

/-! L4289: choose the local action and inverse error accuracy before
the period, simultaneously for all the offsets used by the even moment. -/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace SigmaModel.LiftProductError

theorem score_offsets (hOneError : LiftOneError.Stmt) (hOffset : LiftOffsetBound.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (hφ : IsBump φ) :
    ∃ Le : ℕ, ∀ L [NeZero L], 2 ≤ L → Le ≤ L → IsDyadic L →
      ∀ (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σ → (∀ p ∈ polyOrders, 0 < σ p.1 p.2) →
      0 < c → c ≤ C →
      ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ →
      ∀ (r : ℕ) (a : ℝ), 2 ≤ r → 0 < a →
      ∃ (M : ℝ) (J₀ : ℕ) (q : ℝ≥0), 0 < M ∧ 1 ≤ q ∧
      ∀ Jorder ≥ J₀, ∀ (Cjet : ℕ → ℝ) (Cscore : ℝ), 0 < Cscore →
      ∃ W P₀ : ℝ, 0 < W ∧ 0 < P₀ ∧
      ∀ Pper : ℝ, P₀ ≤ Pper → ∃ B₀ : ℝ, 1 < B₀ ∧
      ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
        (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
        (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
        LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ → B₀ ≤ B m₀ →
        ∀ D : ℕ → LiftStepData n L,
          LiftProductFamily D K φ A F σ C_L d c C Jorder m₀ Cjet b κ Cfree →
          let X := rectChain t w
          (∀ j < m₀, SpinScoreLe K X β b j (D j).localAction q (Cscore * (b j)^(-M))) →
          ∀ (i : Fin J), i.val < m₀ → 1 ≤ b i →
            ∀ h, 1 ≤ h → h < r → ∀ τ,
              X.liftOffsetNorm K.grid b β i ((D i).kernel X i) τ h (2*(r:ℝ)) ≤
                ENNReal.ofReal (W * (b i)^(-a)) := by
  classical
  obtain ⟨Le, oneError⟩ := hOneError n hn φ A F hφ
  obtain ⟨Dcut, hDcut, hfar⟩ := LocDerivativeFar.proof
  refine ⟨Le, ?_⟩
  intro L _ hL hLe hdy K C_L σ d c C hreg hσ hc hC P Dlog H M₀ hP hH hM₀ r a hr ha
  have hr2 : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  let q : ℝ≥0 := ⟨2*(r : ℝ), by positivity⟩
  have hq : 1 ≤ q := by
    change (1 : ℝ) ≤ 2*(r:ℝ)
    linarith
  have h2p : (q : ℝ≥0∞) = ENNReal.ofReal (2*(r:ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  obtain ⟨M, hM, offsets⟩ := uniform_offsets hOffset (F := F) (d := d) (Dlog := Dlog)
    hn hL hdy hreg hc hC hP hH hM₀ hDcut hfar r a r (by linarith) ha
  obtain ⟨J₀, oneError⟩ := oneError L hL hLe hdy K C_L σ d c C hreg hσ hc hC
    P Dlog H M₀ hP hH hM₀ M hM
  refine ⟨M+2, J₀, q, by linarith, hq, ?_⟩
  intro Jorder hJorder Cjet Cscore hCscore
  obtain ⟨Pe, hPe, oneError⟩ := oneError Jorder hJorder Cjet
  obtain ⟨Be, hBe, oneError⟩ := oneError Pe le_rfl
  obtain ⟨Ce, hCe, oneError⟩ := oneError q hq Cscore hCscore
  obtain ⟨W, Po, hW, hPo, offsets⟩ := offsets Jorder Cjet Ce hCe
  refine ⟨W, max Pe Po, hW, hPe.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Bo, hBo, offsets⟩ := offsets Pper ((le_max_right _ _).trans hPper)
  refine ⟨max Be Bo, hBe.trans_le (le_max_left _ _), ?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hform hbase hfree hist hB D family X hscore i hi hb
  obtain ⟨hmatch, ho, hu, hl, hs⟩ := family i hi
  have hist' := margin_mono hist
    ((hBe.trans_le ((le_max_left _ _).trans hB)).le) ((le_max_left _ _).trans hPper)
  have hscore' : SpinScoreLe K X β b i (D i).localAction q (Cscore * (b i)^(-M-2)) := by
    rw [show -M-2 = -(M+2) by ring]
    exact hscore i hi
  have herr := oneError s β b B Y κ Cfree J m₀ t w hform hbase hfree hist'
    ((le_max_left _ _).trans hB) i hi (D i) hmatch hl ho hu hs hscore'
  exact offsets s β b B Y κ Cfree J m₀ t w hform hbase hfree hist
    ((le_max_right _ _).trans hB) i hi hb (D i) hmatch hl ho hu hs
    (by intro γ; simpa only [h2p, eq_self, ite_true] using herr γ)

end SigmaModel.LiftProductError
