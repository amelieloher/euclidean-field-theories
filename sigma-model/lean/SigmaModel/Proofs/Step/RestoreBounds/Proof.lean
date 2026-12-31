module

public import SigmaModel.Proofs.Step.RestoreBounds.Fold
public import SigmaModel.Proofs.Step.RestoreBounds.Uniform
public import SigmaModel.Proofs.Step.NominalFold.Scales
public import SigmaModel.Proofs.Step.NominalFold.NominalBudget
public import SigmaModel.Proofs.Step.NominalFold.RestorationIndependence
public import SigmaModel.Proofs.Step.Nominal.Proof
public import SigmaModel.Proofs.Step.UnitBonds.Primitive
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.DiskHolomorphic.Inputs

/-! # RestoreBoundsParts and RestoreBounds (L2114–L2134)

The gathered bulk tests control the strength, and the folded normalized counter
correction controls the smooth error. The two estimates share their constants.
-/

public section

namespace SigmaModel

open RestoreBoundsAux

namespace RestoreBoundsAux

private theorem cutoff_small {X : StepData} {K : ℝ}
    (h : X.IsLarge 1 K) (hK : 1024 ≤ K) :
    0 < X.u' ∧ 256 * X.u' ≤ 1 := by
  have hu := h.ratioU.1.trans_le h.ratioU.2.1
  have hp : X.p ≤ X.big := by
    unfold StepData.big
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he := (NominalFold.eps_bounds h.normal).1
  have hx : 0 ≤ X.big := zero_le_one.trans h.normal.big
  have hg : 1024 * (X.big * X.eps) ≤ 1 := by
    apply le_trans _ h.small
    rw [pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hx) he
  refine ⟨hu, ?_⟩
  have hU := h.ratioU.2.2.trans
    (mul_le_mul_of_nonneg_left h.window.2 (by norm_num))
  have hU' := hU.trans (show 2 * (2 * (X.eps * X.p)) ≤ 4 * (X.big * X.eps) by
    have h := mul_le_mul_of_nonneg_left hp he
    nlinarith)
  linarith

private theorem period_long {G : Type} [AddCommGroup G] (T : Periods G)
    {M : ℕ} {K w : ℝ} (hM : 0 < M) (hK : 8 ≤ K)
    (hscale : K * M ≤ w) (hT : T.Long w) : T.Long (4 * (M : ℝ) + 4) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  apply hT.mono
  exact (show 4 * (M : ℝ) + 4 ≤ K * M by
    nlinarith [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) M)]).trans hscale

private structure PreparedInput {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (r : ℕ) (s : ℝ) (d c : 𝕜) (Ce eps : ℝ) : Prop where
  order : 2 ≤ r ∧ r ≤ 8
  threshold : 0 < R.u ∧ 256 * R.u ≤ 1
  radius : 0 < R.M
  decay : 0 ≤ s
  sym : R.sym = Finset.univ ∨ R.sym = turnCodes
  raw : ∃ N, R.raw.IsRegular Periods.plane r R.M R.u s N
  nominal : ∃ N, (R.nominal d c).IsRegular Periods.plane r R.M R.u s N
  star : StarLocal R r R.raw
  energy : R.energyRaw.IsLocal Periods.plane r R.u
  energy_budget : R.energyRaw.NormLe Periods.plane r R.M R.u s (Ce * R.u ^ 2)
  energy_sum : HasSum (fun p : PlaneKey => R.testSlope 0 0 (R.energyRaw 0 p.1 p.2)) 1
  poly : (R.polyRaw ((R.b : 𝕜) + c)).IsLocal Periods.plane r R.u
  guarded : ‖R.strength - (R.b : 𝕜)‖ ≤ R.b / 4 →
    (R.polyRaw R.strength).IsLocal Periods.plane r R.u ∧
    (R.polyRaw ((R.b : 𝕜) + c) - R.polyRaw R.strength).NormLe
      Periods.plane r R.M R.u s (eps * R.u ^ 2 * ‖R.shift - c‖)
  energy_constant : 0 ≤ Ce
  noise : 0 ≤ eps ∧ eps ≤ 1

private theorem fixed_bounds {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G]
    {n r : ℕ} [Nonempty (Sph n)] {s Ce Ca eps R₀ Ntor : ℝ}
    (R : Restoration 𝕜 n) (T : Periods G) (F : TermFamily 𝕜 n G) (d c : 𝕜)
    (h : PreparedInput R r s d c Ce eps) (hCa : 1 ≤ Ca)
    (hAxis : ∀ (𝕜 : Type) [RCLike 𝕜] (μ : Fin 2) (Y : Lattice)
      (E : Finset (EdgeOf Lattice)) (u : ℝ), 0 ≤ u → 256*u ≤ 1 →
      (Y, μ) ∈ E → (Y - unitStep μ, μ) ∈ E →
      Periods.plane.JetLe 8 u Y E (fun q : Config Lattice n => (axisSquare μ Y q : 𝕜))
        (Ca * u ^ 2))
    (hT : T.Long (4 * (R.M : ℝ) + 4)) (htor : F.IsRegular T r R.M R.u s Ntor)
    (hR₀ : 0 ≤ R₀)
    (hG : ((R.raw - R.nominal d c).gather Periods.plane R.M).NormLe
      Periods.plane r R.M R.u s R₀) :
    R.u ^ 2 * ‖R.shift - c‖ ≤ (1 + correctionConstant Ca Ce s) * R₀ ∧
      (‖R.strength - (R.b : 𝕜)‖ ≤ R.b / 4 →
        ((F - T.foldTerms (R.nominal d c)).gather T R.M).NormLe T r R.M R.u s R₀ →
        (R.smoothOn T F).NormLe T r R.M R.u s ((1 + correctionConstant Ca Ce s) * R₀)) := by
  obtain ⟨Nraw, hraw⟩ := h.raw
  obtain ⟨Nnom, hnom⟩ := h.nominal
  have hshift := shift_bound R h.order.1 h.threshold.1 h.decay h.radius h.sym d c
    hraw hnom h.energy h.poly h.energy_sum hG
  have hC : 0 ≤ correctionConstant Ca Ce s := by
    have hCe := h.energy_constant
    unfold correctionConstant
    positivity
  refine ⟨hshift.trans (le_mul_of_one_le_left hR₀ (by linarith)), ?_⟩
  intro hstrength hGtor
  obtain ⟨hnew, hdiff⟩ := h.guarded hstrength
  have hinputs : CounterInput R r s d c Ce eps :=
    ⟨h.order, h.threshold, h.radius, h.decay, h.sym, h.star, ⟨_, hraw.bound⟩,
      (TermFamily.isRegular_iff _).mp hnom |>.2.1, ⟨_, hnom.bound⟩, h.energy,
      h.energy_budget, h.poly, hnew, hdiff, h.energy_constant, h.noise⟩
  obtain ⟨Ndiff, hd, hdg⟩ := counter_budget R hinputs hCa hAxis hR₀ hG hshift
  exact fold_counter_budget R T (R.nominal d c) F h.threshold.1 h.decay hT hnom htor hd hdg hGtor

private abbrev PolyData {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) (s eps : ℝ) : Prop :=
  ∀ B : 𝕜, ‖B - (R.b : 𝕜)‖ ≤ R.b / 4 →
    (R.polyRaw B).IsLocal Periods.plane 8 R.u ∧
    (∃ N, (R.polyRaw B).NormLe Periods.plane 8 R.M R.u s N) ∧
    ∀ B' : 𝕜, ‖B' - (R.b : 𝕜)‖ ≤ R.b / 4 →
      (R.polyRaw B - R.polyRaw B').NormLe Periods.plane 8 R.M R.u s
        (eps * R.u ^ 2 * ‖B-B'‖)

private theorem poly_data_at_frame {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {s Ce : ℝ}
    (X₀ : StepData) (D : BulkPart 𝕜 n) (e v : Amb n) (hf : IsFrame e v)
    (hN : NominalData n X₀ s Ce) : PolyData (X₀.restoration D hf) s X₀.eps := by
  intro B hB
  have h := hN.poly 𝕜 e v hf B hB
  rw [show (X₀.restoration D hf).u = X₀.u' from rfl,
    show (X₀.restoration D hf).M = X₀.M' from rfl,
    show (X₀.restoration D hf).b = X₀.b from rfl]
  simpa only [← X₀.restoration_polyRaw_eq hf D (⟨0, 0, 0⟩ : BulkPart 𝕜 n)] using h

private theorem poly_inputs {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} {s eps : ℝ}
    (R : Restoration 𝕜 n) (c : 𝕜) (hr8 : r ≤ 8) (hu : 0 < R.u)
    (hB : ‖(R.b : 𝕜) + c - (R.b : 𝕜)‖ ≤ R.b / 4)
    (hP : PolyData R s eps) :
    (R.polyRaw ((R.b : 𝕜) + c)).IsLocal Periods.plane r R.u ∧
      (∃ N, (R.polyRaw ((R.b : 𝕜) + c)).NormLe Periods.plane r R.M R.u s N) ∧
      (‖R.strength - (R.b : 𝕜)‖ ≤ R.b / 4 →
        (R.polyRaw R.strength).IsLocal Periods.plane r R.u ∧
        (R.polyRaw ((R.b : 𝕜) + c) - R.polyRaw R.strength).NormLe
          Periods.plane r R.M R.u s (eps * R.u ^ 2 * ‖R.shift - c‖)) := by
  obtain ⟨hpol8, ⟨Np, hpolB8⟩, hdiff8⟩ := hP ((R.b : 𝕜) + c) hB
  refine ⟨hpol8.of_order hr8, ⟨Np, hpolB8.of_order hr8 hu.le⟩, fun hstrength => ?_⟩
  have hnewpol := ((hP R.strength hstrength).1).of_order hr8
  have hdiff := (hdiff8 R.strength hstrength).of_order hr8 hu.le
  have hnorm : ‖(R.b : 𝕜) + c - R.strength‖ = ‖R.shift - c‖ := by
    rw [Restoration.strength]
    rw [show (R.b : 𝕜) + c - ((R.b : 𝕜) + R.shift) = -(R.shift - c) by ring, norm_neg]
  rw [hnorm] at hdiff
  exact ⟨hnewpol, hdiff⟩


private theorem energy_regular_at_frame {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} {s Ce : ℝ}
    (X₀ : StepData) (D : BulkPart 𝕜 n) (e v : Amb n) (hf : IsFrame e v)
    (hr8 : r ≤ 8) (hu : 0 < X₀.u') (hN : NominalData n X₀ s Ce) :
    let R := X₀.restoration D hf
    R.energyRaw.IsLocal Periods.plane r R.u ∧
    R.energyRaw.NormLe Periods.plane r R.M R.u s (Ce * R.u ^ 2) := by
  let R := X₀.restoration D hf
  have h := hN.energy 𝕜 e v hf
  change R.energyRaw.IsLocal Periods.plane r R.u ∧
    R.energyRaw.NormLe Periods.plane r R.M R.u s (Ce * R.u ^ 2)
  rw [show R.u = X₀.u' from rfl, show R.M = X₀.M' from rfl]
  have hEq := X₀.restoration_energyRaw_eq hf D (⟨0, 0, 0⟩ : BulkPart 𝕜 n)
  rw [hEq]
  exact ⟨h.1.of_order hr8, h.2.1.of_order hr8 hu.le⟩

private theorem affine_frame_eq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X₀ : StepData)
    (D D' : BulkPart 𝕜 n) {e v : Amb n} (hf : IsFrame e v)
    (f : Config Lattice n → 𝕜) :
    (X₀.restoration D hf).testSlope 0 0 f = (X₀.restoration D' hf).testSlope 0 0 f := by
  let g (t : ℝ) := f fun x => tilt hf (t * (x 0 - (0 : Lattice) 0 : ℤ))
  have h₁ : (X₀.restoration D hf).testSlope 0 0 f = iteratedDeriv 2 g 0 :=
    Eq.refl (iteratedDeriv 2 g 0)
  have h₂ : (X₀.restoration D' hf).testSlope 0 0 f = iteratedDeriv 2 g 0 :=
    Eq.refl (iteratedDeriv 2 g 0)
  exact h₁.trans h₂.symm

private theorem energy_sum_at_frame {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {s Ce : ℝ}
    (X₀ : StepData) (D : BulkPart 𝕜 n) (e v : Amb n) (hf : IsFrame e v)
    (hN : NominalData n X₀ s Ce) :
    let R := X₀.restoration D hf
    HasSum (fun p : PlaneKey => R.testSlope 0 0 (R.energyRaw 0 p.1 p.2)) 1 := by
  let D₀ : BulkPart 𝕜 n := ⟨0, 0, 0⟩
  let R := X₀.restoration D hf
  let R₀ := X₀.restoration D₀ hf
  have heq : (fun p : PlaneKey => R.testSlope 0 0 (R.energyRaw 0 p.1 p.2)) =
      fun p => R₀.testSlope 0 0 (R₀.energyRaw 0 p.1 p.2) := by
    funext p
    have hE : R.energyRaw = R₀.energyRaw := X₀.restoration_energyRaw_eq hf D D₀
    rw [hE]
    exact affine_frame_eq X₀ D D₀ hf (R₀.energyRaw 0 p.1 p.2)
  change HasSum (fun p : PlaneKey => R.testSlope 0 0 (R.energyRaw 0 p.1 p.2)) 1
  rw [heq]
  exact (hN.energy 𝕜 e v hf).2.2


private theorem raw_data_at_frame {𝕜 G G' : Type} [RCLike 𝕜]
    [AddCommGroup G] [AddCommGroup G'] {n r : ℕ} {s : ℝ}
    {X₀ : StepData} {D : BulkPart 𝕜 n} {X : StepOn 𝕜 n G G'}
    (hRaw : RawData X₀ D X r s) {e v : Amb n} (hf : IsFrame e v) :
    let R := X₀.restoration D hf
    (∃ N, R.raw.IsRegular Periods.plane r R.M R.u s N) ∧ StarLocal R r R.raw := by
  let R := X₀.restoration D hf
  obtain ⟨Nraw, hraw⟩ := hRaw.plane
  have hraw' : R.raw.IsRegular Periods.plane r R.M R.u s Nraw := hraw
  refine ⟨⟨_, hraw'⟩, ⟨(TermFamily.isRegular_iff _).mp hraw' |>.2.1, ?_⟩⟩
  intro Y P E h
  rw [ChangeBoundsProof.star_eq]
  intro z hz
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hz
  obtain ⟨μ, rfl | rfl⟩ := hz
  · exact (hRaw.star Y P E h μ).1
  · exact (hRaw.star Y P E h μ).2

private theorem nominal_regular {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} {s Ne Np : ℝ}
    (R : Restoration 𝕜 n) (d c : 𝕜) (hs : 0 ≤ s) (hM : 0 < R.M)
    (hel : R.energyRaw.IsLocal Periods.plane r R.u)
    (heb : R.energyRaw.NormLe Periods.plane r R.M R.u s Ne)
    (hpoly : (R.polyRaw ((R.b : 𝕜) + c)).IsLocal Periods.plane r R.u)
    (hpolyB : (R.polyRaw ((R.b : 𝕜) + c)).NormLe Periods.plane r R.M R.u s Np) :
    ∃ N, (R.nominal d c).IsRegular Periods.plane r R.M R.u s N := by
  let N := R.nominal d c
  let P := R.polyRaw ((R.b : 𝕜) + c)
  have hnp := R.nominal_nonpoly_tested d c hs hM hel heb
  have hnom' := TermFamily.addTestedBounds (F := N-P) (H := P) hnp ⟨hpoly, hpolyB⟩
  rw [sub_add_cancel] at hnom'
  exact ⟨_, (TermFamily.isRegular_iff _).mpr ⟨hM, hnom'.1, hnom'.2⟩⟩

private theorem prepare {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
    {n r : ℕ} {s Ce K : ℝ} {X₀ : StepData} {D : BulkPart 𝕜 n} {X : StepOn 𝕜 n G G'}
    (hs : 0 ≤ s) (hCe : 0 < Ce) (hL : X₀.IsLarge 1 K) (hK : 1024 ≤ K)
    (hr : 2 ≤ r) (hr8 : r ≤ 8) (hclose : |X₀.increment n| ≤ X₀.b / 4)
    (hN : NominalData n X₀ s Ce) (hRaw : RawData X₀ D X r s)
    (e v : Amb n) (hf : IsFrame e v) :
    PreparedInput (X₀.restoration D hf) r s (X₀.drop n : 𝕜) (X₀.increment n : 𝕜)
      Ce X₀.eps := by
  let R := X₀.restoration D hf
  obtain ⟨hu, hu1⟩ := cutoff_small hL hK
  have hM : 0 < X₀.M' := by
    exact_mod_cast (show (0 : ℝ) < X₀.M' from (by linarith : 0 < K).trans_le hL.range.2)
  obtain ⟨hraw, hstar⟩ := raw_data_at_frame hRaw hf
  obtain ⟨hel, heb⟩ := energy_regular_at_frame X₀ D e v hf hr8 hu hN
  have heSum := energy_sum_at_frame X₀ D e v hf hN
  have hB : ‖(R.b : 𝕜) + (X₀.increment n : 𝕜) - (R.b : 𝕜)‖ ≤ R.b / 4 := by
    rw [add_sub_cancel_left, RCLike.norm_ofReal]
    exact hclose
  obtain ⟨hpoly, ⟨Np, hpolyB⟩, hguard⟩ :=
    poly_inputs R (X₀.increment n : 𝕜) hr8 hu hB (poly_data_at_frame X₀ D e v hf hN)
  have hnom := nominal_regular R (X₀.drop n : 𝕜) (X₀.increment n : 𝕜)
    hs hM hel heb hpoly hpolyB
  exact ⟨⟨hr, hr8⟩, ⟨hu, hu1⟩, hM, hs, hN.sym, hraw, hnom,
    hstar, hel, heb, heSum, hpoly, hguard, hCe.le, NominalFold.eps_bounds hL.normal⟩


private theorem pointwise {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
    {n r : ℕ} [Nonempty (Sph n)] {s Ce Ca K : ℝ}
    {X₀ : StepData} {D : BulkPart 𝕜 n} {X : StepOn 𝕜 n G G'}
    (hs : 0 ≤ s) (hCe : 0 < Ce) (hCa : 1 ≤ Ca)
    (hAxis : ∀ (𝕜 : Type) [RCLike 𝕜] (μ : Fin 2) (Y : Lattice)
      (E : Finset (EdgeOf Lattice)) (u : ℝ), 0 ≤ u → 256*u ≤ 1 →
      (Y, μ) ∈ E → (Y - unitStep μ, μ) ∈ E →
      Periods.plane.JetLe 8 u Y E (fun q : Config Lattice n => (axisSquare μ Y q : 𝕜))
        (Ca * u ^ 2))
    (hL : X₀.IsLarge 1 K) (hK : 1024 ≤ K) (hr : 2 ≤ r) (hr8 : r ≤ 8)
    (hclose : |X₀.increment n| ≤ X₀.b / 4)
    (hT : X.T'.Long (4 * (X₀.M' : ℝ) + 4))
    (hN : NominalData n X₀ s Ce) (hRaw : RawData X₀ D X r s)
    (e v : Amb n) (hf : IsFrame e v) (R₀ : ℝ) (hR₀ : 0 ≤ R₀) :
    let R := X₀.restoration D hf
    let N := R.nominal (X₀.drop n : 𝕜) (X₀.increment n : 𝕜)
    ((R.raw - N).gather Periods.plane X₀.M').NormLe Periods.plane r X₀.M' X₀.u' s R₀ →
      X₀.u' ^ 2 * ‖R.shift - (X₀.increment n : 𝕜)‖ ≤
        (1 + correctionConstant Ca Ce s) * R₀ ∧
      (R.RawTestsSummable → ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
        ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe
          X.T' r X₀.M' X₀.u' s R₀ →
        (R.smoothOn X.T' X.smoothOut).NormLe X.T' r X₀.M' X₀.u' s
          ((1 + correctionConstant Ca Ce s) * R₀)) := by
  dsimp only
  intro hG
  obtain ⟨Ntor, htor⟩ := hRaw.torus
  have hprep := prepare hs hCe hL hK hr hr8 hclose hN hRaw e v hf
  obtain ⟨hshift, hsmooth⟩ := fixed_bounds (X₀.restoration D hf) X.T' X.smoothOut
    (X₀.drop n : 𝕜) (X₀.increment n : 𝕜) hprep hCa hAxis hT htor hR₀ hG
  exact ⟨hshift, fun _ => hsmooth⟩

end RestoreBoundsAux

/-- The bulk shift and normalized smooth bounds, using the open Section 5 and 6 inputs. -/
private theorem restoreBoundsParts_of_inputs (hE : EnergyTerms.Stmt) (hN : NominalTerms.Stmt)
    (hS : LargeStep.Stmt) (hLog : ExpLogDisk.Stmt) (hStar : RawUnitBonds.Stmt) :
    RestoreBoundsParts.Stmt := by
  intro n Cl s hn hCl hs
  have hn₂ : 2 ≤ n := by omega
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Sph n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨Ce, hCe, hNom⟩ := nominal_data hE hN n Cl s hn hCl hs
  obtain ⟨Ca, hCa, hAxis⟩ := axis_jet_bound n
  have hC : 1 ≤ 1 + correctionConstant Ca Ce s := by
    apply le_add_of_nonneg_right
    unfold correctionConstant
    positivity
  refine ⟨1 + correctionConstant Ca Ce s, hC, ?_⟩
  have hI := StepIncrementBound.proof n Cl hn hCl
  have hBoth := hI.and hn₂ hNom
    (fun _ _ _ _ _ _ _ _ hkk h => h.trans hkk) (fun _ _ _ _ _ _ _ _ _ h => h)
  have hRaw := raw_data hLog hStar n Cl s hn hCl hs
  have hAll := hBoth.and hn₂ hRaw
    (fun _ _ _ _ _ _ _ _ hkk h => ⟨h.1.trans hkk, h.2⟩)
    (by
      intro _ _ K K' X₀ hX hm hK hkk h 𝕜 _ G G' _ _ D X r δ κ w hO
      exact h 𝕜 G G' D X r δ κ w (hO.mono hkk))
  refine Uniformly.step hS hn hAll (fun _ => 1) id
    (fun _ K => max 1024 (4*K)) (fun _ K => max 8 K)
    (fun _ _ _ => (by norm_num : (1 : ℝ) ≤ 8).trans (le_max_left _ _)) ?_
  intro m K X₀ hK hL h 𝕜 _ G G' _ _ D X r δ κ w hO
  have hclose := hL.nominal_close h.1.1 ((le_max_right _ _).trans (le_max_right _ _))
  have hKlarge : 1024 ≤ max 1 (max 1024 (4*K)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hM : 0 < X₀.M' := by
    exact_mod_cast (show (0 : ℝ) < X₀.M' from
      (by linarith : 0 < max 1 (max 1024 (4*K))).trans_le hL.range.2)
  have hT := period_long X.T' hM (le_max_left 8 K) hO.scale hO.long
  have hraw := h.2 𝕜 G G' D X r δ κ w (hO.mono (le_max_right _ _))
  have hOrder : r = 7 ∨ r = 8 := by
    obtain ⟨_, hInput, _, _, _, _⟩ := hO
    exact hInput.order
  have hr : 2 ≤ r := by rcases hOrder with h | h <;> omega
  have hr8 : r ≤ 8 := by rcases hOrder with h | h <;> omega
  refine ⟨h.1.1.trans (le_max_right _ _), ?_⟩
  intro e v hf R₀ h0 h1
  exact pointwise hs hCe hCa hAxis hL hKlarge hr hr8 hclose hT h.1.2 hraw e v hf R₀ h0

/-- The bulk shift and smooth restoration bounds. -/
theorem RestoreBoundsParts.proof : RestoreBoundsParts.Stmt :=
  restoreBoundsParts_of_inputs EnergyTerms.proof (NominalTerms.proof_of NominalFold.largeStepInput)
    NominalFold.largeStepInput DiskHolomorphic.logInput RawUnitBonds.proof

/-- Assemble the restoration bounds. -/
theorem RestoreBounds.proof : RestoreBounds.Stmt :=
  restoreBounds RestoreBoundsParts.proof

end SigmaModel
