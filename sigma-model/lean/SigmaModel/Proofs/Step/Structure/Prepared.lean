module

public import SigmaModel.Proofs.Step.Structure.Inputs
public import SigmaModel.Proofs.Step.Structure.Local
public import SigmaModel.Proofs.Step.NominalFold.RestorationIndependence

/-! Common regularity and small-scale premises for restoration (L2097–L2128). -/

public section

namespace SigmaModel.StepRestoration

open Classical RestoreBoundsAux

private theorem small_threshold {X : StepData} (hL : X.IsLarge 4 65536) :
    0 < X.u' ∧ 256 * X.u' ≤ 1 := by
  have hu := hL.ratioU.1.trans_le hL.ratioU.2.1
  have hb := hL.normal.big
  have hp : X.p ≤ X.big := by
    unfold StepData.big
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he := hL.normal.eps_pos.le
  have hs : 65536 * X.big * X.eps ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hb (by decide : 4 ≠ 0)) (by norm_num)) he).trans
      hL.small
  have hu' : X.u' ≤ 4 * (X.big * X.eps) := by
    calc
      _ ≤ 2 * X.u := hL.ratioU.2.2
      _ ≤ 2 * (2 * (X.eps * X.p)) :=
        mul_le_mul_of_nonneg_left hL.window.2 (by norm_num)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hp he]
  exact ⟨hu, by nlinarith⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Raw regularity, covariance and exact short-key comparison for both restoration proofs. -/
structure RawFacts (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G')
    (r : ℕ) (w : ℝ) : Prop where
  smooth : X.smoothOut.IsRegular X.T' r X₀.M' X₀.u' 0 (X₀.eps ^ (1 / 4 : ℝ))
  cover : X.coverOut.IsRegular X.T' X₀.M' X₀.u' 0
    (X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p))
  star : ∀ Y P E, X.smoothOut Y P E ≠ 0 →
    ∀ μ, (Y, μ) ∈ E ∧ (Y - X.T'.step μ, μ) ∈ E
  cov : (⟨0, (X₀.onPlane D).smoothOut, (X₀.onPlane D).coverOut⟩ :
    BulkPart 𝕜 n).IsCovariant X₀.sym
  agrees : (⟨0, (X₀.onPlane D).smoothOut, (X₀.onPlane D).coverOut⟩ :
    BulkPart 𝕜 n).Agrees X.T' w X.smoothOut X.coverOut

private theorem raw_facts (hLog : ExpLogDisk.Stmt) (hRaw : RawStructure.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun _ _ r _ _ w X₀ D X => RawFacts X₀ D X r w := by
  have hn₂ : 2 ≤ n := by omega
  have h := (ForDiskSteps.forBulk hn₂ (hLog n Cl 0 hn hCl le_rfl))
  have h' : ForBulk (disk := true) n Cl fun {_} _ {_ _} _ _ _ _ r _ _ _ X₀ _ X =>
      X.smoothOut.IsRegular X.T' r X₀.M' X₀.u' 0 (X₀.eps ^ (1 / 4 : ℝ)) ∧
      X.coverOut.IsRegular X.T' X₀.M' X₀.u' 0
        (X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p)) := by
    refine Uniformly.mono hn₂ h ?_
    intro _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO
    have hs := (H 𝕜 G G' D X r δ κ w hO).1
    have hk := (H 𝕜 G G' D X r δ κ w hO).2.2.2.1
    change X.smoothOut.IsRegular X.T' r X.toStepData.M' X.toStepData.u' 0
      (X.toStepData.eps ^ (1 / 4 : ℝ)) at hs
    change X.coverOut.IsRegular X.T' X.toStepData.M' X.toStepData.u' 0
      (X.toStepData.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.toStepData.p)) at hk
    rw [hO.data] at hs hk
    exact ⟨hs, hk⟩
  have hBoth := h'.and hn₂ (hRaw n Cl hn hCl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  exact Uniformly.mono hn₂ hBoth fun _ _ _ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO => by
    obtain ⟨⟨hs, hk⟩, hu, hc, ha⟩ := h 𝕜 G G' D X r δ κ w hO
    exact ⟨hs, hk, hu, hc, ha⟩

/-- The properties at one step required for local normalization and period transport. -/
structure Prepared (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G')
    (r : ℕ) (w : ℝ) : Prop where
  raw : RawFacts X₀ D X r w
  plane : RawFacts X₀ D (X₀.onPlane D) r w
  order : 2 ≤ r ∧ r ≤ 8
  threshold : 0 < X₀.u'
  radius : 0 < X₀.M'
  sym : X₀.sym = Finset.univ ∨ X₀.sym = turnCodes
  long : X.T'.Long w
  period : 4 * (X₀.M' : ℝ) + 4 ≤ w
  counter : ∀ (e v : Amb n) (h : IsFrame e v),
    let R := X₀.restoration D h
    (∃ N, R.counter.IsRegular Periods.plane r R.M R.u 0 N) ∧
      R.energyRaw.IsLocal Periods.plane r R.u ∧
      (R.polyRaw R.strength).IsLocal Periods.plane r R.u

private theorem prepared_fixed (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G')
    {r : ℕ} {w K CE δ κ : ℝ} (hL : X₀.IsLarge 4 65536)
    (hO : X.IsOver X₀ D r (max 8 K) δ κ w true)
    (hT : RawFacts X₀ D X r w) (hP : RawFacts X₀ D (X₀.onPlane D) r w)
    (hSym : X₀.sym = Finset.univ ∨ X₀.sym = turnCodes)
    (hE : ∀ (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration D h
      R.energyRaw.IsLocal Periods.plane 8 R.u ∧
        R.energyRaw.NormLe Periods.plane 8 R.M R.u 0 (CE * R.u ^ 2))
    (hN : ∀ (e v : Amb n) (h : IsFrame e v) (B : 𝕜),
      ‖B - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
      let R := X₀.restoration D h
      (R.polyRaw B).IsLocal Periods.plane 8 R.u ∧
        ∃ N, (R.polyRaw B).NormLe Periods.plane 8 R.M R.u 0 N) :
    Prepared X₀ D X r w := by
  have hr : 2 ≤ r ∧ r ≤ 8 := by
    obtain ⟨_, hbulk, _, _, _, _⟩ := hO
    rcases hbulk.order with h | h <;> omega
  obtain ⟨hu, hu1⟩ := small_threshold hL
  have hM := hP.smooth.scale_pos
  have hm : (1 : ℝ) ≤ X₀.M' := by exact_mod_cast hM
  have hw := hO.scale
  have hw' := mul_le_mul_of_nonneg_right (le_max_left 8 K)
    (Nat.cast_nonneg (α := ℝ) X₀.M')
  refine ⟨hT, hP, hr, hu, hM, hSym, hO.long, by linarith, ?_⟩
  intro e v hf
  let R := X₀.restoration D hf
  have hguard := strength_guard R hr.1 hL rfl rfl hP.smooth
  obtain ⟨hE₀, hEB₀⟩ := hE e v hf
  obtain ⟨hN₀, N, hNB₀⟩ := hN e v hf R.strength hguard
  have hel := hE₀.of_order hr.2
  have hpl := hN₀.of_order hr.2
  have hstar : StarLocal R r R.raw := by
    refine ⟨(TermFamily.isRegular_iff _).mp hP.smooth |>.2.1, ?_⟩
    intro Y P E h
    rw [ChangeBoundsProof.star_eq]
    intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hz
    obtain ⟨μ, rfl | rfl⟩ := hz
    · exact (hP.star Y P E h μ).1
    · exact (hP.star Y P E h μ).2
  exact ⟨counter_regular R hr.1 hr.2 hu hu1 hM hstar hP.smooth.bound hel
    (hEB₀.of_order hr.2 hu.le) hpl (hNB₀.of_order hr.2 hu.le), hel, hpl⟩

private theorem symmetry_uniform (n : ℕ) (Cl : StepClass) :
    Uniformly n Cl fun _ _ X => X.sym = Finset.univ ∨ X.sym = turnCodes := by
  refine ⟨0, 2, 0, fun _ _ _ _ => ⟨1, le_rfl, fun _ _ =>
    ⟨1, le_rfl, fun _ _ => ⟨1, le_rfl, fun _ _ =>
    ⟨2, fun _ _ _ _ _ hX => hX.sym⟩⟩⟩⟩⟩

/-- All small-scale support and jet hypotheses hold at common thresholds. -/
theorem prepared (hLog : ExpLogDisk.Stmt) (hRaw : RawStructure.Stmt)
    (hE : EnergyTerms.Stmt) (hN : NominalTerms.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun _ _ r _ _ w X₀ D X => Prepared X₀ D X r w := by
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨CE, _, HE⟩ := hE n Cl 0 hn hCl le_rfl
  have HN := hN n Cl 0 hn hCl le_rfl
  have HN' : Uniformly n Cl fun _ _ X₀ =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (h : IsFrame e v) (B : 𝕜),
        ‖B - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
        let R := X₀.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) h
        (R.polyRaw B).IsLocal Periods.plane 8 R.u ∧
          ∃ N, (R.polyRaw B).NormLe Periods.plane 8 R.M R.u 0 N := by
    exact Uniformly.mono hn₂ HN fun _ _ _ _ _ H 𝕜 _ e v h B hB =>
      ⟨(H 𝕜 e v h B hB).1, _, (H 𝕜 e v h B hB).2.1⟩
  have Hnom := (HE.and hn₂ HN' (fun _ _ _ _ _ _ _ _ _ H => H)
    (fun _ _ _ _ _ _ _ _ _ H => H)).and hn₂ (symmetry_uniform n Cl)
      (fun _ _ _ _ _ _ _ _ _ H => H) (fun _ _ _ _ _ _ _ _ _ H => H)
  have Hnom' : ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ _ _ _ _ X₀ D _ =>
      (X₀.sym = Finset.univ ∨ X₀.sym = turnCodes) ∧
      (∀ (e v : Amb n) (h : IsFrame e v),
        let R := X₀.restoration D h
        R.energyRaw.IsLocal Periods.plane 8 R.u ∧
          R.energyRaw.NormLe Periods.plane 8 R.M R.u 0 (CE * R.u ^ 2)) ∧
      (∀ (e v : Amb n) (h : IsFrame e v) (B : 𝕜), ‖B - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
        let R := X₀.restoration D h
        (R.polyRaw B).IsLocal Periods.plane 8 R.u ∧
          ∃ N, (R.polyRaw B).NormLe Periods.plane 8 R.M R.u 0 N) := by
    refine Uniformly.mono hn₂ Hnom ?_
    intro _ _ X₀ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO
    refine ⟨H.2, ?_, ?_⟩
    · intro e v h
      dsimp only
      rw [X₀.restoration_energyRaw_eq h D ⟨0,0,0⟩]
      exact ⟨(H.1.1 𝕜 e v h).1, (H.1.1 𝕜 e v h).2.1⟩
    · intro e v h B hB
      dsimp only
      rw [X₀.restoration_polyRaw_eq h D ⟨0,0,0⟩ B]
      exact H.1.2 𝕜 e v h B hB
  have H := (raw_facts hLog hRaw n Cl hn hCl).and hn₂ Hnom'
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  refine ForBulk.step NominalFold.largeStepInput hn H (fun _ => 4) id
    (fun _ _ => 65536) (fun _ K => max 8 K) (fun _ _ _ => le_max_right _ _) ?_
  intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m K hK hL hO hT hP
  have hL' : X₀.IsLarge 4 65536 := by simpa using hL
  exact prepared_fixed X₀ D X hL' hO hT.1 hP.1 hT.2.1 hT.2.2.1 hT.2.2.2

end SigmaModel.StepRestoration
