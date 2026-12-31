module

public import SigmaModel.Proofs.Step.DiskSums.CounterData
public import SigmaModel.Proofs.Step.DiskSums.DiskSums
public import SigmaModel.Proofs.Step.Nominal.Proof

/-! RestoredCounterJets, with fixed model data (L7012–L7019, L7030–L7033). -/

public section

namespace SigmaModel.DiskSums

open Classical

variable {n r : ℕ} {X : StepData} {D : ℂ → BulkPart ℂ n} {U : Set ℂ}
    {e v : Amb n} (hf : IsFrame e v)

variable {G : Type} [AddCommGroup G]

/-- All coefficient changes use the same half disk and the identical projected graph. -/
theorem counter_series (H : RawDisk X D hf r U)
    (HM : ModelDisk X (X.restoration (⟨0, 0, 0⟩ : BulkPart ℂ n) hf))
    {a : ℂ} {d : ℝ} (hd : 0 < d) (hC : Metric.closedBall a d ⊆ U)
    (T : Periods G) (Y : G) (P : Finset G) (E : Finset (EdgeOf G))
    (V : Config G n) (hV : ∀ t ∈ E, ‖T.diff V t‖ < 4 * X.u')
    (j : ℕ) (hj : j ≤ r) (A : Fin j → G → Skew n) :
    DiskSeries U (Metric.ball a (d / 2)) j
      (fun z (p : {p : Key // p.1.image T.proj = P ∧ p.2.image T.projEdge = E}) t =>
        (X.restoration (D z) hf).counter (T.lift Y) p.val.1 p.val.2
          (fun x => rotateSpins A t V (T.proj x))) := by
  let R := fun z => X.restoration (D z) hf
  let R₀ := X.restoration (⟨0, 0, 0⟩ : BulkPart ℂ n) hf
  let I := {p : Key // p.1.image T.proj = P ∧ p.2.image T.projEdge = E}
  let W := Metric.ball a (d / 2)
  let q := fun t x => rotateSpins A t V (T.proj x)
  let o := T.lift Y
  have hWC : W ⊆ Metric.closedBall a d :=
    (Metric.ball_subset_ball (by linarith : d / 2 ≤ d)).trans Metric.ball_subset_closedBall
  have hW : W ⊆ U := hWC.trans hC
  have h8 : j ≤ 8 := hj.trans H.order.2
  have hshift := H.shift_holo
  obtain ⟨hv, hs⟩ := raw_test_majorants hf H.order.1 H.threshold H.jets H.regular hd hC
  have htest (p : I) := raw_test_holo hf H.order.1 H.threshold H.jets H.regular o p.val
  have hval : DiskSeries U W j (fun z (p : I) _ =>
      value (X := X) (D := D) hf o p.val z * (1 : ℂ)) :=
    DiskSeries.weighted _ (fun p => (htest p).1)
      (fun z hz => (summable_norm_iff.mp ((H.guard z hz).1 o).1).subtype _)
      ((hv o).subtype _) (fun _ => 1) contDiffAt_const
  have haxis (μ : Fin 2) : ContDiffAt ℝ j (fun t => (axisSquare μ o (q t) : ℂ)) 0 :=
    axis_smooth μ o (fun k x => A k (T.proj x)) (fun x => V (T.proj x))
  have hmu (μ : Fin 2) : DiskSeries U W j (fun z (p : I) t =>
      slope (X := X) (D := D) hf o μ p.val z * (axisSquare μ o (q t) : ℂ) +
        (R z).shift * (-R₀.testSlope μ o (R₀.energyRaw o p.val.1 p.val.2) *
          (axisSquare μ o (q t) : ℂ))) := by
    have hraw := DiskSeries.weighted (U := U) (W := W)
      (fun (p : I) z => slope (X := X) (D := D) hf o μ p.val z)
      (fun p => (htest p).2 μ)
      (fun z hz => (summable_norm_iff.mp (((H.guard z hz).1 o).2 μ)).subtype _)
      ((hs o μ).subtype _) _ (haxis μ)
    have hsum : Summable (fun (p : I) => -R₀.testSlope μ o
        (R₀.energyRaw o p.val.1 p.val.2)) :=
      ((summable_norm_iff.mp (HM.energy_slope o μ)).subtype _).neg
    have hfixed := DiskSeries.fixed (U := U) (W := W) _
      (RotationSeries.weighted _ hsum _ (haxis μ))
    exact hraw.add hW (hfixed.mul_compact hW _ hshift
      (isCompact_closedBall a d) hWC hC)
  obtain ⟨N, hN⟩ := HM.energy_budget
  have henergy := (DiskSeries.fixed (U := U) (W := W) _
    (folded_series T H.threshold HM.energy_local hN Y P E V hV h8 A)).mul_compact
      hW _ hshift (isCompact_closedBall a d) hWC hC
  have hp (i : Fin 3) := HM.poly_budget i
  have hpoly (i : Fin 3) : DiskSeries U W j (fun z (p : I) t =>
      strengthWeight X.b (R z).strength i *
        R₀.polyRaw (strengthNode X.b i) o p.val.1 p.val.2 (q t)) := by
    obtain ⟨hl, N, hN⟩ := hp i
    have hweight := strengthWeight_holo H.strength_holo (fun z hz => H.strength_ne_zero hz)
      (by linarith [H.strength] : X.b ≠ 0) i
    exact (DiskSeries.fixed _ (folded_series T H.threshold hl hN Y P E V hV h8 A)).mul_compact
      hW _ hweight (isCompact_closedBall a d) hWC hC
  have hall := (((((hval.add hW (hmu 0)).add hW (hmu 1)).add hW henergy).add hW
    (hpoly 0)).add hW (hpoly 1)).add hW (hpoly 2)
  apply hall.congr ?_ hW
  intro z hz
  funext p t
  change (R z).counter o p.val.1 p.val.2 (q t) = _
  unfold value slope
  exact counter_interpolated R₀ (X.onPlane (D z)).smoothOut X.b
    (by linarith [H.strength]) (H.strength_ne_zero hz) o p.val (q t)


end SigmaModel.DiskSums
/-! RestoredCounterJets (L7012–L7019, L7030–L7033). -/


namespace SigmaModel

open Classical

namespace DiskSums

private theorem energy_uniform (hE : EnergyTerms.Stmt) {n : ℕ} {Cl : StepClass}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ _ X => ∀ (e v : Amb n) (hf : IsFrame e v),
      let R := X.restoration (⟨0, 0, 0⟩ : BulkPart ℂ n) hf
      R.energyRaw.IsLocal Periods.plane 8 X.u' ∧
      (∃ N, R.energyRaw.NormLe Periods.plane 8 X.M' X.u' 0 N) ∧
      ∀ Y μ, Summable fun p : Key => ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖ := by
  obtain ⟨C, hC, hE⟩ := hE n Cl 0 hn hCl le_rfl
  refine Uniformly.mono (by omega : 2 ≤ n) hE ?_
  intro m K X hK hX h e v hf
  obtain ⟨hl, hb, hs⟩ := h ℂ e v hf
  refine ⟨hl, ⟨C * X.u' ^ 2, hb⟩, fun Y μ => ?_⟩
  apply summable_of_sum_le (fun _ => norm_nonneg _) (c := C)
  intro S
  simpa only [zero_mul, Real.exp_zero, one_mul] using (hs μ Y).2 S

private theorem poly_uniform (hP : NominalTerms.Stmt) {n : ℕ} {Cl : StepClass}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ _ X => ∀ (e v : Amb n) (hf : IsFrame e v),
      let R := X.restoration (⟨0, 0, 0⟩ : BulkPart ℂ n) hf
      ∀ i : Fin 3, (R.polyRaw (strengthNode X.b i)).IsLocal Periods.plane 8 X.u' ∧
        ∃ N, (R.polyRaw (strengthNode X.b i)).NormLe Periods.plane 8 X.M' X.u' 0 N := by
  refine Uniformly.mono (by omega : 2 ≤ n) (hP n Cl 0 hn hCl le_rfl) ?_
  intro m K X hK hX h e v hf
  dsimp only
  intro i
  have h' := h ℂ e v hf (strengthNode X.b i)
    (strengthNode_guard (by linarith [hX.strength]) i)
  exact ⟨h'.1, ⟨K * X.eps ^ 2 * X.big ^ m, h'.2.1⟩⟩

theorem model_uniform (hE : EnergyTerms.Stmt) (hP : NominalTerms.Stmt)
    {n : ℕ} {Cl : StepClass} (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ _ X =>
      ∀ (e v : Amb n) (hf : IsFrame e v),
        ModelDisk X (X.restoration (⟨0, 0, 0⟩ : BulkPart ℂ n) hf) := by
  have hn' : 2 ≤ n := by omega
  have h := Uniformly.and hn' (energy_uniform hE hn hCl) (poly_uniform hP hn hCl)
    (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h)
  refine Uniformly.mono hn' h ?_
  intro m K X hK hX h e v hf
  exact ⟨(h.1 e v hf).1, (h.1 e v hf).2.1,
    (h.1 e v hf).2.2, h.2 e v hf⟩

end DiskSums

private theorem restoredCounterJets_inputs (hExp : ExpLogDisk.Stmt) (hE : EnergyTerms.Stmt)
    (hP : NominalTerms.Stmt) (hS : LargeStep.Stmt) : RestoredCounterJets.Stmt := by
  intro n Cl hn hCl
  have hn' : 2 ≤ n := by omega
  have h := Uniformly.and hn' (DiskSums.raw_uniform hExp hn hCl)
    (DiskSums.model_uniform hE hP hn hCl) (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ h => h)
  refine Uniformly.step hS hn h (fun _ => 0) id (fun _ _ => 1) (fun _ K => K)
    (fun _ _ h => h) ?_
  intro m K X hK hL h G G' _ _ D Z r δ κ w U hU hO hT hJ e v hf a ha
  dsimp only
  intro hguard Y P E V hV j hj A
  have hInput (z : ℂ) (hz : z ∈ U) : X.Admits r δ κ (D z) true := by
    obtain ⟨_, hData, _, _, _, _⟩ := hO z hz
    exact hData
  have hr : 2 ≤ r ∧ r ≤ 8 := by
    rcases (hInput a ha).order with h | h <;> omega
  have H : DiskSums.RawDisk X D hf r U :=
    ⟨hU, hr, hL.ratioU.1.trans_le hL.ratioU.2.1, hL.normal.strength,
      fun z hz => h.1 (D z) r δ κ (hInput z hz), hJ, hguard⟩
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp hU a ha
  have hC : Metric.closedBall a (d / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hseries := DiskSums.counter_series hf H (h.2 e v hf)
    (by linarith : 0 < d / 2) hC (Z a).T' Y P E V hV j hj A
  refine ⟨⟨d / 2 / 2, by positivity, ?_, hseries.major⟩, hseries.holo, ?_⟩
  · exact (Metric.ball_subset_ball (by linarith : d / 2 / 2 ≤ d / 2)).trans
      (Metric.ball_subset_closedBall.trans hC)
  · intro z hz
    exact (hseries.series z hz).derivative_sum.tsum_eq.symm

theorem RestoredCounterJets.proof : RestoredCounterJets.Stmt :=
  restoredCounterJets_inputs DiskSums.expLogInput EnergyTerms.proof
    (NominalTerms.proof_of NominalFold.largeStepInput) NominalFold.largeStepInput

end SigmaModel



