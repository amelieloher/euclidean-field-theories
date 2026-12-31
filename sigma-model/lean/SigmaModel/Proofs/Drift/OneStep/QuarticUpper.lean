module

public import SigmaModel.Proofs.Drift.OneStep.QuarticOutput
public import SigmaModel.Proofs.Drift.OneStep.FoldPrediction
public import SigmaModel.Statements.Drift.MapRegularity
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.OneStep.Symmetry
import SigmaModel.Proofs.Drift.OneStep.Ward
import SigmaModel.Proofs.Drift.OneStep.JetInputs
import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# Uniform bound for the next leading quartic

L2383–L2385 and L2410–L2415. The zero-quartic correction is bounded by
regularity, and the quartic difference contracts by high prediction.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

/-- The zero tensor is localized at every rate. -/
theorem zero_tensor_local (d m : ℕ) (h : ℝ) :
    IsDriftTensor h (0 : DriftTensor d Lattice m) :=
  ⟨by simp, (fun _ => ⟨0, by simp⟩), by simp⟩

/-- A one-step bound for the leading quartic, uniform in the matched sequence. -/
theorem leading_quartic_upper (hReg : DriftMapRegularity.Stmt)
    (hHigh : DriftHighPrediction.Stmt) (d : ℕ) (hd : 2 ≤ d)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
      ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
        (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
        (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
        (∀ i, IsForm F (κ i)) → IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
        IsDriftMapTrajectory φ L κ a T M α ζ → (∀ i, IsDriftJetLocal h (T i)) →
        ∀ i, driftStripNorm (κ i) h ≤ ENNReal.ofReal U →
          driftTensorNorm (fun x y => euclNorm (y - x)) h ((T (i + 1)).F 0) ≤
            ENNReal.ofReal (1 / 4) *
              driftTensorNorm (fun x y => euclNorm (y - x)) h ((T i).F 0) + ENNReal.ofReal C := by
  obtain ⟨c, hR₀, hc, hRpos, _, hR⟩ := hReg φ hφ F d hd
  obtain ⟨hH₀, hHpos, hH⟩ := folded_prediction_diagonal hHigh d hd φ hφ F
  obtain ⟨G, Lg, hGrid⟩ := GridInstances.proof φ hφ
  refine ⟨min hH₀ (min c (2 * hR₀)), lt_min hHpos (lt_min hc (by positivity)), ?_⟩
  intro h hh hrate
  have hhR := hrate.trans (min_le_right _ _)
  have hhc : h ≤ c := hhR.trans (min_le_left _ _)
  obtain ⟨εR, _, LR, hR⟩ := hR (h / 2) (half_pos hh)
    (by linarith [hhR.trans (min_le_right c (2 * hR₀))])
  obtain ⟨εH, _, LH, hH⟩ := hH h hh (hrate.trans (min_le_left _ _))
  refine ⟨max Lg (max LR LH), ?_⟩
  intro L _ hL U hU
  have hg := (hGrid L ((le_max_left _ _).trans hL)).1
  have hL' := (le_max_right Lg (max LR LH)).trans hL
  obtain ⟨B, hB, high⟩ := hH L ((le_max_right _ _).trans hL')
  obtain ⟨R, hRp, reg⟩ := hR L ((le_max_left _ _).trans hL') 1 zero_lt_one
  refine ⟨B * U + R, by positivity, ?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i hPrev
  let k := κ i
  let f := (T i).F 0
  let g := ordinaryGrid φ L
  let r := fun x y : Lattice => euclNorm (y - x)
  let A : DriftTensors d Lattice := ⟨(T i).K 0, f, (T i).G⟩
  let A₀ : DriftTensors d Lattice := quarticInput k 0
  have hT := (hLoc i).2.1 0
  have hK : A.K = convKer k := (hTraj i).2.1
  have hεR : IsDriftScalar F (h / 2) εR k :=
    leading_isDriftScalar (by linarith) (hForm i) hK (hLoc i)
  have hεH : IsDriftScalar F (h / 4) εH k :=
    leading_isDriftScalar (by linarith) (hForm i) hK (hLoc i)
  have hInput (m : ℕ) (hm : m = 4 ∨ m = 6) :
      IsDriftTensor (h / 2) (A₀.entry m) ∧ IsDriftTensor (h / 2) (A₀.entry m) ∧
        driftTensorNorm r (h / 2) (A₀.entry m) ≤ ENNReal.ofReal 1 ∧
        driftTensorNorm r (h / 2) (A₀.entry m) ≤ ENNReal.ofReal 1 := by
    rcases hm with rfl | rfl
    · exact ⟨zero_tensor_local _ _ _, zero_tensor_local _ _ _, by simp [A₀, quarticInput,
        DriftTensors.entry], by simp [A₀, quarticInput, DriftTensors.entry]⟩
    · exact ⟨zero_tensor_local _ _ _, zero_tensor_local _ _ _, by simp [A₀, quarticInput,
        DriftTensors.entry], by simp [A₀, quarticInput, DriftTensors.entry]⟩
  obtain ⟨_, base⟩ := reg k k A₀ A₀ hεR hεR rfl rfl hInput 4 (.inr (.inl rfl))
  let N := driftTensorNorm r h f
  have hN : N ≠ ∞ := hT.1.ne
  let E := (1 / 4 : ℝ) * N.toReal + (B * U + R)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have he : ENNReal.ofReal E =
      ENNReal.ofReal (1 / 4) * N + ENNReal.ofReal (B * U + R) := by
    dsimp only [E]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), ENNReal.ofReal_toReal hN]
  change _ ≤ ENNReal.ofReal (1 / 4) * N + ENNReal.ofReal (B * U + R)
  rw [← he]
  refine plane_tensor_bound_of_square_limit hE (fun s => squareQuartic φ L s k f)
    (leading_quartic_limit hTraj i) fun s => ?_
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let V := squarePeriods s
  have hPV : Periods.IsCoarse g P V := ObsFold.square_coarse φ L (s + 3)
  have hBase := ((base P V hPV) 0).2.1 0 (by decide) 0 (by simp)
  have hzeroMix : (A₀.fold P).mix (A₀.fold P) 0 = A₀.fold P := by
    cases A₀.fold P
    simp [DriftTensors.mix]
  have hBase0 : driftTensorNorm V.dist c (squareQuartic φ L s k (0 : DriftTensor d Lattice 4)) ≤
      ENNReal.ofReal R := by
    simpa only [g, P, V, squareQuartic, A₀, hzeroMix, iteratedDeriv_zero, ite_true, pow_zero,
      mul_one, squarePeriods] using hBase
  have hBaseH := (tensorNorm_rate_mono V.dist (DriftHighPrediction.dist_nonneg V)
    (by decide) hhc _).trans hBase0
  have hs : 3 ≤ L * (s + 3) :=
    (by omega : 3 ≤ s + 3).trans (Nat.le_mul_of_pos_left _ (NeZero.pos L))
  have hWard : HasDriftWardAt (A.fold P) 3 :=
    (trajectory_square_ward hd hs hh hTraj hForm hLoc i).1.1
  obtain ⟨_, _, _, _, _, _, _, ⟨σ, U', hCoef⟩, _⟩ := hTraj i
  obtain ⟨k', hk', hSum, _, hSymK⟩ := (hLoc i).1 0
  have hkk : k' = k := by
    funext z
    simpa only [convKer, sub_zero] using
      congrFun (congrFun (hk'.symm.trans hK) 0) z
  subst k'
  have hSym := (folded_higher_input_symmetry hh hCoef (hLoc i) (hTraj i).1 hs).1 0
  have hPredBound := high k k (C₀ i) A 4 (.inl rfl) hεH (hFree.cov i) hK
    hSum (FreeStep.even_of_turn (fun x => (hSymK x).1))
    hT (hLoc i).2.2 P V hPV hWard hSym
  have hDiag := folded_quartic_sub hg (hForm i) (hFree.cov i) P V hPV hh hT
    (zero_tensor_local d 4 h) (by simpa using hSym)
  have hEq : squareQuartic φ L s k f =
      driftTensorPrediction (foldKernel P.lift V.proj (g.pred (C₀ i)))
        ((A.fold P).entry 4) + squareQuartic φ L s k 0 := by
    rw [← show squareQuartic φ L s k f - squareQuartic φ L s k 0 =
        driftTensorPrediction (foldKernel P.lift V.proj (g.pred (C₀ i)))
          ((A.fold P).entry 4) by simpa [squareQuartic, g, P, V, A, DriftTensors.fold,
            DriftTensors.entry] using hDiag]
    exact (sub_add_cancel _ _).symm
  rw [hEq, he, ENNReal.ofReal_add (by positivity) hRp.le, ← add_assoc]
  refine (tensorNorm_add_le _ _ _ _).trans (add_le_add ?_ hBaseH)
  have hPred' : driftTensorNorm V.dist h
      (driftTensorPrediction (foldKernel P.lift V.proj (g.pred (C₀ i))) ((A.fold P).entry 4)) ≤
        ENNReal.ofReal (1 / 4) * N + ENNReal.ofReal B * driftStripNorm k h := by
    simpa [A, N, f, r, DriftTensors.entry] using hPredBound
  refine hPred'.trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_mul hB.le]
  exact mul_le_mul_of_nonneg_left hPrev zero_le

end SigmaModel.DriftMapOneStepBounds
