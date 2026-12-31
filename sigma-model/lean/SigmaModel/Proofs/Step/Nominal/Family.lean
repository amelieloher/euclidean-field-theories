module

public import SigmaModel.Proofs.Step.Nominal.EnergyBudget
public import SigmaModel.Proofs.Step.RawError.RealJets
public import SigmaModel.Proofs.Step.RawAway.Bounds
public import SigmaModel.Proofs.Step.NominalFold.FamilyBounds
public import SigmaModel.Statements.Step.RawErrorAssembly

/-! Combining the real energy and polynomial graph sums at complex strengths (L2082–L2092). -/

public section

namespace SigmaModel.Nominal

open Classical

variable {𝕜 G I : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
    {T : Periods G} {u s A : ℝ}

@[expose] noncomputable def castFamily (F : TermFamily ℝ n G) : TermFamily 𝕜 n G :=
  fun o P E q => (F o P E q : 𝕜)

@[expose] noncomputable def scaleFamily (a : 𝕜) (F : TermFamily 𝕜 n G) : TermFamily 𝕜 n G :=
  fun o P E q => a * F o P E q

theorem cast_tested {F : TermFamily ℝ n G} (hl : F.IsLocal T r u)
    (hn : F.NormLe T r M u s A) :
    (castFamily (𝕜 := 𝕜) F).IsLocal T r u ∧
      (castFamily (𝕜 := 𝕜) F).NormLe T r M u s A := by
  obtain ⟨N, hN, hb⟩ := hn
  have hS o P E := (Periods.SmoothLe.ofReal (𝕜 := 𝕜)
    (show T.SmoothLe r u o E (F o P E) (N o P E) from ⟨hl.smooth o P E, hN o P E⟩))
  refine ⟨⟨?_, ?_, ?_, fun o P E => (hS o P E).1⟩,
    N, fun o P E => (hS o P E).2, hb⟩
  · intro o P E h
    apply hl.supp o P E
    intro hz
    apply h
    funext q
    simp [castFamily, hz]
  · intro o P E q q' hq
    exact congrArg (fun x : ℝ => (x : 𝕜)) (hl.isLocal o P E hq)
  · intro o P E g q
    exact congrArg (fun x : ℝ => (x : 𝕜)) (hl.invariant o P E g q)

theorem scale_tested {F : TermFamily 𝕜 n G} (a : 𝕜)
    (h : F.IsLocal T r u ∧ F.NormLe T r M u s A) :
    (scaleFamily a F).IsLocal T r u ∧ (scaleFamily a F).NormLe T r M u s (‖a‖*A) :=
  TermFamily.const_mul_tested h.1 h.2 a

theorem cast_away (F : TermFamily ℝ n G) :
    (castFamily (𝕜 := 𝕜) F).away T M = castFamily (F.away T M) := by
  funext o P E q
  unfold castFamily TermFamily.away
  split_ifs <;> simp

theorem scale_away (a : 𝕜) (F : TermFamily 𝕜 n G) :
    (scaleFamily a F).away T M = scaleFamily a (F.away T M) := by
  funext o P E q
  unfold scaleFamily TermFamily.away
  split_ifs <;> simp

theorem sum_away (S : Finset I) (F : I → TermFamily 𝕜 n G) :
    (∑ i ∈ S, F i).away T M = ∑ i ∈ S, (F i).away T M := by
  funext o P E q
  simp only [TermFamily.away, Finset.sum_apply]
  split_ifs <;> simp

theorem sum_tested (S : Finset I) (F : I → TermFamily 𝕜 n G) (a : I → ℝ)
    (h : ∀ i ∈ S, (F i).IsLocal T r u ∧ (F i).NormLe T r M u s (a i)) :
    (∑ i ∈ S, F i).IsLocal T r u ∧
      (∑ i ∈ S, F i).NormLe T r M u s (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, (fun _ _ _ => 0), ?_, by simp⟩
    · intro o P E h
      exact (h rfl).elim
    · intro o P E q q' hq
      rfl
    · intro o P E g q
      rfl
    · intro o P E q hq m Z
      exact contDiffAt_const
    · intro o P E
      exact Tools.jetLe_zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact TermFamily.addTestedBounds (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable (R : Restoration 𝕜 n)

theorem polyRaw_eq (B : 𝕜) :
    R.polyRaw B = ∑ p ∈ polyOrders,
      scaleFamily (B ^ ((p.2 : ℤ) - p.1)) (castFamily (polyType R p)) := by
  funext Y P E q
  unfold Restoration.polyRaw
  simp only [Finset.sum_apply, scaleFamily, castFamily]
  apply Finset.sum_congr rfl
  intro p _
  congr 2
  unfold polyType groupedTerms
  apply tsum_congr
  intro d
  have he : polyKey R Y d = (P,E) ↔
      Periods.plane.sites E = P ∧ R.graph Y d = E := by
    simp only [polyKey, Prod.ext_iff]
    constructor
    · rintro ⟨h₁,h₂⟩
      simpa [h₂] using And.intro h₁ h₂
    · rintro ⟨h₁,h₂⟩
      simpa [h₂] using And.intro h₁ h₂
  simp only [he]

theorem energyRaw_eq :
    R.energyRaw = castFamily (energyType R) := by
  funext Y P E q
  unfold Restoration.energyRaw castFamily energyType groupedTerms
  congr 1
  apply tsum_congr
  intro l
  have he : polyKey R Y (energyDisplacements Y l) = (P,E) ↔
      Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E := by
    change (Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2),
      R.squareGraph Y l.2.1 l.2.2) = (P,E) ↔ _
    rw [Prod.mk.injEq]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> simpa [h₂] using And.intro h₁ h₂
  simp only [he]

theorem polyRaw_sub_eq (B B' : 𝕜) :
    R.polyRaw B - R.polyRaw B' = ∑ p ∈ polyOrders,
      scaleFamily (B ^ ((p.2 : ℤ) - p.1) - B' ^ ((p.2 : ℤ) - p.1))
        (castFamily (polyType R p)) := by
  rw [polyRaw_eq R B, polyRaw_eq R B', ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  funext Y P E V
  simp only [scaleFamily, Pi.sub_apply, sub_mul]

theorem nominal_away_eq (d c : 𝕜) :
    (R.nominal d c).away Periods.plane R.M =
      scaleFamily c (R.energyRaw.away Periods.plane R.M) +
        ((R.polyRaw ((R.b : 𝕜) + c)).away Periods.plane R.M) := by
  funext Y P E V
  unfold TermFamily.away Restoration.nominal scaleFamily
  simp only [Pi.add_apply]
  by_cases h : P ⊆ Periods.plane.ball R.M Y ∧ E ⊆ Periods.plane.bondsIn
      (Periods.plane.ball R.M Y)
  · simp [h]
  · have he : ¬ (P = Periods.plane.ball R.M Y ∧
        E = Periods.plane.bondsIn (Periods.plane.ball R.M Y)) := by
      rintro ⟨rfl,rfl⟩
      exact h ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
    simp [h, he]

end SigmaModel.Nominal


