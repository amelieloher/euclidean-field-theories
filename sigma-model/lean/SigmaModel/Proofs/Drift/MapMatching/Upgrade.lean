module

public import SigmaModel.Statements.Drift.MapMatching
public import SigmaModel.Statements.Drift.FiniteParts2
import SigmaModel.Proofs.Drift.OneStep.MatchedJetLimit
import SigmaModel.Proofs.Drift.FoldingJets.Entry
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.MapRegularity.Localization
import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Localization of matched coefficients, L2410–L2416

Keep the algebraic identities and symmetries from the energy coefficients
at a smaller rate, and read the improved localization from the output jets.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapMatching

open DriftMapOneStepBounds DriftMapRegularity DriftFoldingJets

private theorem weighted_of_exp_decay {h a B : ℝ} (ha : 2*h < a) (h0 : 0 ≤ h)
    (f : Lattice → ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B * Real.exp (-a * euclNorm x)) :
    Summable (fun x => |f x| * Real.exp (h * ∑ i, |(x i : ℝ)|)) := by
  have hs := (summable_exp_lattice (show 0 < a - 2*h by linarith)).mul_left B
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  have hsize := FreeStep.latticeSize_le_twice_euclNorm x
  calc
    _ ≤ (B * Real.exp (-a * euclNorm x)) * Real.exp (h * ∑ i, |(x i : ℝ)|) :=
      mul_le_mul_of_nonneg_right (hf x) (Real.exp_nonneg _)
    _ = B * Real.exp (-a * euclNorm x + h * ∑ i, |(x i : ℝ)|) := by
      rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
      change -a * euclNorm x + h * FreeStep.latticeSize x ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hsize h0]

private theorem scalar_matched_decay {d : ℕ} (hd : 0 < d)
    {T : DriftSeries d Lattice} {M : ℝ → DriftTensors d Lattice} {α ζ a J : ℝ}
    (ha : 0 ≤ a) (hJ : 0 ≤ J) (hm : DriftMapMatches M T α ζ)
    (hb : ∀ j ≤ 2, driftTensorNorm (fun x y => euclNorm (y-x)) a
      ((driftMapTimeJet M j).entry 2) ≤ ENNReal.ofReal J) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Fin 3, ∀ x y,
      |T.K k x y| ≤ B * Real.exp (-a * euclNorm (y-x)) := by
  let v : Amb d := EuclideanSpace.single ⟨0,hd⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hjet (k : Fin 3) (x y : Lattice) :
      |(driftMapTimeJet M k.val).K x y| ≤ J * Real.exp (-a * euclNorm (y-x)) := by
    let I : Fin 2 → Lattice := ![x,y]
    have hI : euclNorm (y-x) ≤ ⨆ i, ⨆ l, euclNorm (I l-I i) :=
      (Finite.le_ciSup (fun l : Fin 2 => euclNorm (I l-I 0)) 1).trans
        (Finite.le_ciSup (fun i : Fin 2 => ⨆ l, euclNorm (I l-I i)) 0)
    have h := entry_abs_le hJ (hb k.val (by omega)) I (fun _ => v) (fun _ => hv.le)
    rw [show (driftMapTimeJet M k.val).entry 2 I (fun _ => v) =
      (driftMapTimeJet M k.val).K x y by simp [DriftTensors.entry, I, hv]] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hI (neg_nonpos.mpr ha))) hJ)
  let B := (1 + |α| + |ζ|) * J
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,fun k x y => ?_⟩
  have h0 := hjet 0 x y
  have h1 := hjet 1 x y
  have h2 := hjet 2 x y
  have e0 := matching_scalar_entry hd hm x y 0
  have e1 := matching_scalar_entry hd hm x y 1
  have e2 := matching_scalar_entry hd hm x y 2
  norm_num [driftMapTimeJet] at h0 h1 h2 e0 e1 e2
  simp only [← neg_mul] at h0 h1 h2
  rw [e0] at h0
  rw [e1] at h1
  rw [e2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have hp : 0 ≤ J * Real.exp (-a * euclNorm (y-x)) := by positivity
  have hb0 : J * Real.exp (-a * euclNorm (y-x)) ≤ B * Real.exp (-a * euclNorm (y-x)) := by
    dsimp [B]
    nlinarith [mul_nonneg (abs_nonneg α) hp, mul_nonneg (abs_nonneg ζ) hp]
  fin_cases k
  · exact h0.trans hb0
  · change |T.K 1 x y| ≤ _
    have he : T.K 1 x y = (T.K 1 x y + α * T.K 0 x y) - α * T.K 0 x y := by ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg α),
      mul_nonneg (abs_nonneg ζ) hp]
  · change |T.K 2 x y| ≤ _
    have he : T.K 2 x y = (T.K 2 x y + ζ * T.K 0 x y) - ζ * T.K 0 x y := by ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg ζ),
      mul_nonneg (abs_nonneg α) hp]

private theorem quartic_matched_bounds {d : ℕ} {T : DriftSeries d Lattice}
    {M : ℝ → DriftTensors d Lattice} {α ζ a J : ℝ}
    (hJ : 0 ≤ J) (hm : DriftMapMatches M T α ζ)
    (hb : ∀ j ≤ 1, driftTensorNorm (fun x y => euclNorm (y-x)) a
      ((driftMapTimeJet M j).entry 4) ≤ ENNReal.ofReal J) :
    ∀ k : Fin 2, driftTensorNorm (fun x y => euclNorm (y-x)) a (T.F k) ≤
      ENNReal.ofReal ((1+|α|)*J) := by
  intro k
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let W := Real.exp (a * ⨆ (i : Fin 4) (l : Fin 4), euclNorm (I l-I i))
  have hb' (j : Fin 2) : W * |(driftMapTimeJet M j.val).F I w| ≤ J := by
    apply (ENNReal.ofReal_le_ofReal_iff hJ).mp
    have he : ENNReal.ofReal (W * |(driftMapTimeJet M j.val).F I w|) ≤
        driftTensorNorm (fun x y => euclNorm (y-x)) a
          ((driftMapTimeJet M j.val).entry 4) := by
      unfold driftTensorNorm
      exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
    exact he.trans (hb j.val (by omega))
  have h0 := hb' 0
  have h1 := hb' 1
  have e0 := matching_quartic_entry hm I w 0
  have e1 := matching_quartic_entry hm I w 1
  norm_num [driftMapTimeJet] at h0 h1 e0 e1
  rw [e0] at h0
  rw [e1] at h1
  fin_cases k
  · exact h0.trans (by nlinarith [mul_nonneg (abs_nonneg α) hJ])
  · change W * |T.F 1 I w| ≤ _
    have he : T.F 1 I w = (T.F 1 I w + α * T.F 0 I w) - α * T.F 0 I w := by ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_nonneg _)).trans ?_
    change W * (|T.F 1 I w + α * T.F 0 I w| + |α * T.F 0 I w|) ≤ _
    rw [abs_mul, mul_add, mul_left_comm W |α|]
    nlinarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg α)]

/-- A matched output jet with the map's entry estimates is localized at
every rate below half the output rate. -/
theorem upgrade_matched_local {d : ℕ} (hd : 0 < d) {T : DriftSeries d Lattice}
    {M : ℝ → DriftTensors d Lattice} {α ζ a h h' J : ℝ}
    (hh : 0 < h) (ha : 2*h < a) (hJ : 0 ≤ J)
    (hT : IsDriftJetLocal h' T) (hm : DriftMapMatches M T α ζ)
    (hb : ∀ m, m = 2 ∨ m = 4 ∨ m = 6 → ∀ j ≤ 2,
      driftTensorNorm (fun x y => euclNorm (y-x)) a
        ((driftMapTimeJet M j).entry m) ≤ ENNReal.ofReal J) :
    IsDriftJetLocal h T := by
  obtain ⟨B,hB,hscalar⟩ := scalar_matched_decay hd (by linarith) hJ hm (hb 2 (.inl rfl))
  have hle : h ≤ a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro k
    obtain ⟨κ,hK,_,hz,hs⟩ := hT.1 k
    refine ⟨κ,hK,weighted_of_exp_decay ha hh.le κ hB ?_,hz,hs⟩
    intro x
    simpa only [hK, convKer, sub_zero] using hscalar k 0 x
  · intro k
    refine ⟨?_,(hT.2.1 k).2.1,(hT.2.1 k).2.2⟩
    exact ((tensor_norm_rate_mono _ (fun x y => Real.sqrt_nonneg _) hle _).trans
      (quartic_matched_bounds hJ hm (fun j hj => hb 4 (.inr (.inl rfl)) j (by omega)) k)
      ).trans_lt ENNReal.ofReal_lt_top
  · refine ⟨?_,hT.2.2.2.1,hT.2.2.2.2⟩
    have he : (driftMapTimeJet M 0).entry 6 = T.G := by
      funext I w
      simpa [driftMapTimeJet, DriftTensors.entry, DriftSeries.eval, driftCoupling] using
        hm 6 (.inr (.inr rfl)) I w 0 (by decide)
    rw [← he]
    exact ((tensor_norm_rate_mono _ (fun x y => Real.sqrt_nonneg _) hle _).trans
      (hb 6 (.inr (.inr rfl)) 0 (by omega))).trans_lt ENNReal.ofReal_lt_top

end SigmaModel.DriftMapMatching
