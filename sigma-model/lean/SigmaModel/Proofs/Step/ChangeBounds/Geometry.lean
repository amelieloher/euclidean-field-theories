module

public import SigmaModel.Statements.Step.RestoreParts
public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Proofs.Step.ChangeBounds.Counter
public import SigmaModel.Proofs.Step.UnitBonds.Primitive
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.DiskSums.ExpInput

/-! # ChangeGeometry (L2075–L2079, L2116–L2137).

The affine and kinetic changes vanish on a short support. The same is true of each
gather change. Folding preserves connected supports and the local tests.
The energy-independence identity follows the calculation in sigma-model,
`SigmaModel/Proofs/Step/NominalFold/RestorationData.lean`.
-/

public section

namespace SigmaModel.ChangeBoundsProof
open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]

private theorem sum_geometry (R : Restoration 𝕜 n) (T : Periods G)
    (F : TermFamily 𝕜 n G)
    (hF : (F - T.foldTerms R.counter).ValueGeometry)
    (hR : R.restChange.IsSupported Periods.plane R.u) :
    (∀ P, Measurable (R.changeOn T F P)) ∧
    (∀ P, DependsOn (R.changeOn T F P) (P : Set G)) ∧
    (∀ P (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, R.changeOn T F P (rotConfig g V) =
      R.changeOn T F P V) ∧
    ∀ P V, R.changeOn T F P V ≠ 0 → P.Nonempty ∧ T.Connected P ∧
      ∃ f ∈ T.bondsIn P, R.u < ‖T.diff V f‖ := by
  have hg := gatherChange_supported T R.M R.u _ hF.measurable hF.depends hF.invariant
  have hf := foldChanges_supported T hR
  have h := hg.add hf
  let A : ChangeFamily 𝕜 n G :=
    (F - T.foldTerms R.counter).gatherChange T R.M R.u + T.foldChanges R.restChange
  have hA : A.IsSupported T R.u := h
  change (∀ P, Measurable (fun V => ∑ Y ∈ P, A Y P V)) ∧
    (∀ P, DependsOn (fun V => ∑ Y ∈ P, A Y P V) (P : Set G)) ∧
    (∀ P (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, (∑ Y ∈ P, A Y P (rotConfig g V)) =
      ∑ Y ∈ P, A Y P V) ∧ _
  refine ⟨fun P => Finset.measurable_sum _ fun Y _ => hA.measurable Y P, ?_, ?_, ?_⟩
  · intro P V W hVW
    exact Finset.sum_congr rfl fun Y _ => hA.depends Y P hVW
  · intro P g V
    exact Finset.sum_congr rfl fun Y _ => hA.invariant Y P g V
  · intro P V hne
    change (∑ Y ∈ P, A Y P V) ≠ 0 at hne
    have hneP : P.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hne
      exact hne rfl
    have hc : T.Connected P := by
      by_contra hn
      apply hne
      exact Finset.sum_eq_zero fun Y _ =>
        not_ne_iff.mp (fun hz => hn (hA.connected Y P V hz))
    have hl : ¬ T.Short R.u (T.bondsIn P) V := by
      intro hs
      apply hne
      exact Finset.sum_eq_zero fun Y _ => hA.short_zero Y P V hs
    refine ⟨hneP, hc, ?_⟩
    by_contra hn
    apply hl
    intro f hf
    exact le_of_not_gt (fun hg => hn ⟨f, hf, hg⟩)

private theorem affine_support (R : Restoration 𝕜 n) {r : ℕ} {s A : ℝ}
    (hraw : R.raw.IsRegular Periods.plane r R.M R.u s A)
    (hEnergy : R.energyRaw.IsLocal Periods.plane 8 R.u)
    (hunit : ∀ Y P E, R.raw Y P E ≠ 0 →
      ∀ μ, (Y, μ) ∈ E ∧ (Y - Periods.plane.step μ, μ) ∈ E) :
    AffineKeyGeometry R := by
  refine ⟨?_, fun Y P E h => (hraw.supp Y P E h).2,
    fun Y P E h => (hEnergy.supp Y P E h).2⟩
  intro Y P E h e he
  rcases (star_mem R Y e).mp he with he | he
  · have heq : e = (Y, e.2) := Prod.ext he rfl
    rw [heq]
    exact (hunit Y P E h e.2).1
  · have heq : e = (Y - Periods.plane.step e.2, e.2) := by
      refine Prod.ext ?_ rfl
      change e.1 + Periods.plane.step e.2 = Y at he
      rw [← he, add_sub_cancel_right]
    rw [heq]
    exact (hunit Y P E h e.2).2

private theorem uniform_geometry (n : ℕ) (Cl : StepClass) :
    Uniformly n Cl (fun _ _ X => X.S.rStar = Cl.R ∧
      (X.sym = Finset.univ ∨ X.sym = turnCodes)) := by
  refine ⟨0, 0, 0, ?_⟩
  intro L _ σ a
  refine ⟨1, le_rfl, ?_⟩
  intro W _
  refine ⟨1, le_rfl, ?_⟩
  intro Kc _
  refine ⟨1, le_rfl, ?_⟩
  intro P _
  refine ⟨0, ?_⟩
  intro H _ k _ X hX
  obtain ⟨ε, _, _, hS, _, _⟩ := hX.kernels
  refine ⟨?_, hX.sym⟩
  rw [hS]
  rfl

private theorem mask_scale {X : StepData} {Cl : StepClass} (hCl : Cl.IsValid)
    {K : ℝ} {a : ℕ} (hX : X.IsLarge a K) (hK : max 8 (4 * Cl.R) ≤ K) :
    1 ≤ X.M' ∧ 0 < Cl.R ∧ 0 < X.u' ∧
      Cl.R * Real.log (2 / X.u') + 3 ≤ X.M' := by
  have hR : 0 < Cl.R := by
    have hp : 0 < 2 * √(2 : ℝ) := by positivity
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hCl.c_pos.le hn))
      (hp.trans_le hCl.radius)
  have hu := hX.ratioU.1
  have hu' := hu.trans_le hX.ratioU.2.1
  have h8 : (8 : ℝ) ≤ X.M' := (le_max_left _ _).trans (hK.trans hX.range.2)
  have hM : 1 ≤ X.M' := by exact_mod_cast (show (1 : ℝ) ≤ X.M' by linarith)
  have hlog : Real.log (2 / X.u') ≤ Real.log (2 / X.u) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num)
      hu hX.ratioU.2.1)
  refine ⟨hM, hR, hu', ?_⟩
  by_cases hl : Real.log (2 / X.u') ≤ 0
  · linarith [mul_nonpos_of_nonneg_of_nonpos hR.le hl]
  · have h₁ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK)
      ((le_of_not_ge hl).trans hlog)
    have h₂ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * Cl.R by positivity)
    nlinarith [hX.mask, hX.ratioM.2]

private theorem raw_forBulk (hL : ExpLogDisk.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun {_} _ {_ _} _ _ _ _ r _ _ _ _ _ X =>
      X.smoothOut.IsRegular X.T' r X.M' X.u' 0 (X.eps ^ (1 / 4 : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  exact Uniformly.mono hn2 ((hL n Cl 0 hn hCl le_rfl).forBulk hn2)
    fun _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO => (H 𝕜 G G' D X r δ κ w hO).1

private theorem energyRaw_independent (X₀ : StepData) (D : BulkPart 𝕜 n)
    {e v : Amb n} (hf : IsFrame e v) :
    (X₀.restoration D hf).energyRaw =
      (X₀.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf).energyRaw := by
  funext Y P E V
  simp only [Restoration.energyRaw, Restoration.squareGraph, Restoration.graph,
    Restoration.squareAvg, Restoration.squarePart, Restoration.rootPart, StepData.restoration]
  apply congrArg RCLike.ofReal
  apply tsum_congr
  intro l
  exact if_congr Iff.rfl rfl rfl

private theorem energy_forBulk (hE : EnergyTerms.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ _ _ _ _ X₀ _ _ =>
      ∀ (e v : Amb n) (hf : IsFrame e v),
        (X₀.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf).energyRaw.IsLocal
          Periods.plane 8 X₀.u' := by
  obtain ⟨C, _, hEnergy⟩ := hE n Cl 0 hn hCl le_rfl
  refine Uniformly.mono (by omega) hEnergy ?_
  intro _ _ _ _ _ H 𝕜 _ _ _ _ _ _ _ _ _ _ _ _ e v hf
  exact (H 𝕜 e v hf).1

private theorem geometry_forBulk (n : ℕ) (Cl : StepClass) (hn : 2 ≤ n) :
    ForBulk (disk := true) n Cl fun {_} _ {_ _} _ _ _ _ _ _ _ _ X₀ _ _ =>
      X₀.S.rStar = Cl.R ∧ (X₀.sym = Finset.univ ∨ X₀.sym = turnCodes) :=
  Uniformly.mono hn (uniform_geometry n Cl) fun _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ _ _ _ => H

private structure Inputs {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (Cl : StepClass) (X₀ : StepData)
    (X : StepOn 𝕜 n G G') (r : ℕ) : Prop where
  raw : X.smoothOut.IsRegular X.T' r X.M' X.u' 0 (X.eps ^ (1 / 4 : ℝ))
  unit_bonds : ∀ Y P E, X.smoothOut Y P E ≠ 0 →
    ∀ μ, (Y, μ) ∈ E ∧ (Y - X.T'.step μ, μ) ∈ E
  energy : ∀ (e v : Amb n) (hf : IsFrame e v),
    (X₀.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf).energyRaw.IsLocal
      Periods.plane 8 X₀.u'
  radius : X₀.S.rStar = Cl.R
  sym : X₀.sym = Finset.univ ∨ X₀.sym = turnCodes

private theorem inputs_forBulk (hL : ExpLogDisk.Stmt) (hU : RawUnitBonds.Stmt)
    (hE : EnergyTerms.Stmt) (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun {_} _ {_ _} _ _ _ _ r _ _ _ X₀ _ X =>
      Inputs Cl X₀ X r := by
  have hn2 : 2 ≤ n := by omega
  have H₁ := (raw_forBulk hL n Cl hn hCl).and hn2 (hU n Cl hn hCl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  have H₂ := (energy_forBulk hE n Cl hn hCl).and hn2 (geometry_forBulk n Cl hn2)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  have H := H₁.and hn2 H₂
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
  refine Uniformly.mono hn2 H ?_
  intro _ _ X₀ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO
  obtain ⟨⟨hr, hu⟩, he, hs, hsym⟩ := h 𝕜 G G' D X r δ κ w hO
  exact ⟨hr, hu, he, hs, hsym⟩

private theorem proof_aux (hS : LargeStep.Stmt) (hL : ExpLogDisk.Stmt)
    (hU : RawUnitBonds.Stmt) (hE : EnergyTerms.Stmt) : ChangeGeometry.Stmt := by
  intro n Cl hn hCl
  refine ForBulk.step hS hn (inputs_forBulk hL hU hE n Cl hn hCl)
    (fun _ => 0) id (fun _ _ => max 8 (4 * Cl.R))
    (fun _ K => K) (fun _ _ _ => le_rfl) ?_
  intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m K _ hLarge hO hT hB e v hf
  let R := X₀.restoration D hf
  have hRraw : R.raw.IsRegular Periods.plane r R.M R.u 0 (X₀.eps ^ (1 / 4 : ℝ)) := hB.raw
  have hE' : R.energyRaw.IsLocal Periods.plane 8 R.u := by
    change (X₀.restoration D hf).energyRaw.IsLocal Periods.plane 8 X₀.u'
    rw [energyRaw_independent X₀ D hf]
    exact hT.energy e v hf
  have haff := affine_support R hRraw hE' hB.unit_bonds
  have hcounter := counter_geometry R haff hE' hT.sym
  have hGeomT := X.smoothOut_geometry hT.raw (fun _ => tilt hf 0)
  obtain ⟨hM, hR, hu, hmask⟩ := mask_scale hCl hLarge (le_max_right _ _)
  have hR' : R.geom.rStar = Cl.R := hT.radius
  have hM' : 1 ≤ R.M := hM
  have hu' : 0 < R.u := hu
  have hr := restChange_supported R haff (by rwa [hR']) hu' hM' (by
    change R.geom.rStar * Real.log (2 / X₀.u') + 3 ≤ X₀.M'
    rwa [hR'])
  exact sum_geometry R X.T' X.smoothOut (hGeomT.sub (hcounter.fold X.T')) hr

end SigmaModel.ChangeBoundsProof

namespace SigmaModel

theorem ChangeGeometry.proof_of (hS : LargeStep.Stmt) (hL : ExpLogDisk.Stmt)
    (hE : EnergyTerms.Stmt) : ChangeGeometry.Stmt :=
  ChangeBoundsProof.proof_aux hS hL RawUnitBonds.proof hE

theorem ChangeGeometry.proof : ChangeGeometry.Stmt :=
  ChangeGeometry.proof_of NominalFold.largeStepInput DiskSums.expLogInput EnergyTerms.proof

end SigmaModel


