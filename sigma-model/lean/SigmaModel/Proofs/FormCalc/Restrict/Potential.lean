module

public import SigmaModel.Proofs.FormCalc.Restrict.Fibres
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint

/-! The ambient bond potential under freezing spins (L4836–L4840, L5924–L5927). -/

public section

open MeasureTheory ContinuousAlternatingMap
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FormCalc.Restrict

variable {n t w : ℕ}

noncomputable section

/-- Affine filling of a finite ambient spin configuration. -/
@[expose] def ambientGlue (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (u : Q → Amb n) (x : Site t w) : Amb n :=
  if h : x ∈ Q then u ⟨x,h⟩ else η x

theorem ambientGlue_smooth (Q : Finset (Site t w)) (η : Config (Site t w) n) (x : Site t w) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => ambientGlue Q η u x) := by
  by_cases h : x ∈ Q
  · simpa [ambientGlue, h] using (contDiff_apply ℝ (Amb n) (⟨x,h⟩ : Q))
  · simpa [ambientGlue, h] using
      (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : Q → Amb n => (η x : Amb n)))

@[expose] def bondPotential (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (u : Q → Amb n) : ℝ :=
  ∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i,
    β / 2 * ‖ambientGlue Q η u x - ambientGlue Q η u (x + step t w i)‖ ^ 2

theorem bondPotential_smooth (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (bondPotential β Q η) := by
  unfold bondPotential
  refine ContDiff.sum fun i _ => ContDiff.sum fun x _ => ?_
  have h := (ambientGlue_smooth Q η x).sub (ambientGlue_smooth Q η (x + step t w i))
  simpa only [real_inner_self_eq_norm_sq] using (contDiff_const (c := β / 2)).mul (h.inner ℝ h)

theorem bondPotential_val (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (q : Config Q n) : bondPotential β Q η (ambient q) = energyOn β Q (glue Q q η) := by
  have he (x : Site t w) : ambientGlue Q η (ambient q) x = (glue Q q η x : Amb n) := by
    by_cases h : x ∈ Q <;> simp [ambientGlue, glue, ambient, h]
  simp [bondPotential, energyOn, bondEnergy, he]

theorem condLaw_potential (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) :
    ∃ c : ℝ, condLaw β Q η = expLaw (fun u => bondPotential β Q η u + c) := by
  let U := bondPotential β Q η
  have hl : condLaw β Q η = normalize (expLaw U) := by
    simp [condLaw, expLaw, U, bondPotential_val]
  let z := expLaw U Set.univ
  have : IsProbabilityMeasure (normalize (expLaw U)) := hl ▸ isProbabilityMeasure_condLaw hn β Q η
  have hmass : z⁻¹ * z = 1 := by
    simpa only [normalize, Measure.smul_apply, smul_eq_mul] using
      (measure_univ (μ := normalize (expLaw U)))
  have hzero : z ≠ 0 := fun h => by simp [h] at hmass
  have htop : z ≠ ∞ := fun h => by simp [h] at hmass
  have hpos := ENNReal.toReal_pos hzero htop
  refine ⟨Real.log z.toReal, ?_⟩
  rw [hl]
  change z⁻¹ • expLaw U = _
  unfold expLaw
  rw [← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hzero)]
  congr 1
  funext q
  change z⁻¹ * ENNReal.ofReal (Real.exp (-U (ambient q))) =
    ENNReal.ofReal (Real.exp (-(U (ambient q) + Real.log z.toReal)))
  have hzinv : z⁻¹ = ENNReal.ofReal (Real.exp (-Real.log z.toReal)) := by
    rw [Real.exp_neg, Real.exp_log hpos, ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.ofReal_toReal htop]
  rw [hzinv, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

namespace Region

variable (R : Region n t w)

/-- Extend a child tangent vector by zero. -/
@[expose] def L : (R.Y → Amb n) →L[ℝ] (R.Q → Amb n) :=
  ContinuousLinearMap.pi fun x => if h : x.val ∈ R.Y then
    ContinuousLinearMap.proj (⟨x.val,h⟩ : R.Y) else 0

@[expose] def E (q : Config R.Q n) (u : R.Y → Amb n) : R.Q → Amb n :=
  R.L u + fun x => if x.val ∈ R.Y then 0 else (q x : Amb n)

theorem E_hasFDerivAt (q : Config R.Q n) (u : R.Y → Amb n) :
    HasFDerivAt (R.E q) R.L u := R.L.hasFDerivAt.add_const _

theorem E_at (q : Config R.Q n) (u : R.Y → Amb n) (x : R.Y) : R.E q u (R.s x) = u x := by
  simp [E,L,s,x.property]

theorem E_off (q : Config R.Q n) (u : R.Y → Amb n) (x : R.Q) (hx : x.val ∉ R.Y) :
    R.E q u x = q x := by
  simp [E,L,hx]

theorem E_ambient (q : Config R.Q n) (r : Config R.Y n) :
    R.E q (ambient r) = ambient (R.e q r) := by
  funext x
  by_cases hx : x.val ∈ R.Y
  · let y : R.Y := ⟨x.val,hx⟩
    have he : R.s y = x := Subtype.ext rfl
    rw [← he, R.E_at]
    change (r y : Amb n) = (R.e q r (R.s y) : Amb n)
    rw [R.e_at]
  · rw [R.E_off q _ x hx]
    change (q x : Amb n) = (R.e q r x : Amb n)
    rw [R.e_off q r x (fun ⟨y,hy⟩ => hx (hy ▸ y.property))]

theorem L_frame (q : Config R.Q n) (r : Config R.Y n) (b : R.Y × Fin n) :
    R.L (frame r b) = frame (R.e q r) (R.s b.1,b.2) := by
  classical
  let : DecidableEq R.Y := Classical.decEq _
  let : DecidableEq R.Q := Classical.decEq _
  funext x
  by_cases hx : x.val ∈ R.Y
  · let y : R.Y := ⟨x.val,hx⟩
    have he : R.s y = x := Subtype.ext rfl
    rw [← he]
    have hL (v : R.Y → Amb n) : R.L v (R.s y) = v y := by simp [L,s,y.property]
    rw [hL]
    by_cases hy : y = b.1
    · rw [hy]
      simp [frame,ambFrame,ambient,R.e_at]
    · unfold frame ambFrame
      rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne (R.s_injective.ne hy)]
  · have hne : x ≠ R.s b.1 := fun h => hx (h ▸ b.1.property)
    simp only [L, ContinuousLinearMap.pi_apply, dite_eq_right hx, zero_apply, frame, ambFrame]
    exact (Pi.single_eq_of_ne (M := fun _ : R.Q => Amb n) hne _).symm

private theorem ambientGlue_E (q : Config R.Q n) (u : R.Y → Amb n) :
    ambientGlue R.Q R.η (R.E q u) = ambientGlue R.Y (R.g q) u := by
  funext x
  by_cases hx : x ∈ R.Y
  · simp only [ambientGlue, dite_eq_left hx, dite_eq_left (R.subset hx)]
    exact R.E_at q u ⟨x,hx⟩
  · simp only [ambientGlue, dite_eq_right hx]
    by_cases hQ : x ∈ R.Q
    · simp only [dite_eq_left hQ]
      rw [R.E_off q u ⟨x,hQ⟩ hx]
      exact congrArg Subtype.val (glue_of_mem q R.η hQ).symm
    · simp only [dite_eq_right hQ]
      exact congrArg Subtype.val (glue_of_notMem q R.η hQ).symm

private theorem mem_bonds {Q : Finset (Site t w)} {i : Fin 2} {x : Site t w} :
    x ∈ bondsMeeting Q i ↔ x ∈ Q ∨ x + step t w i ∈ Q := by
  simp only [bondsMeeting, Finset.mem_union, Finset.mem_image, sub_eq_iff_eq_add]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr hy
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, rfl⟩

theorem potential_split (q : Config R.Q n) :
    ∃ c : ℝ, ∀ u, bondPotential R.β R.Q R.η (R.E q u) =
      bondPotential R.β R.Y (R.g q) u + c := by
  refine ⟨∑ i : Fin 2, ∑ x ∈ bondsMeeting R.Q i \ bondsMeeting R.Y i,
    bondEnergy R.β (R.g q) x i, fun u => ?_⟩
  unfold bondPotential
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hsub : bondsMeeting R.Y i ⊆ bondsMeeting R.Q i := fun x hx =>
    mem_bonds.mpr ((mem_bonds.mp hx).imp (@R.subset x) (@R.subset (x + step t w i)))
  rw [← Finset.sum_sdiff hsub, add_comm]
  simp only [R.ambientGlue_E]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have ho := (Finset.mem_sdiff.mp hx).2
  simp [ambientGlue, bondEnergy, show x ∉ R.Y from fun h => ho (mem_bonds.mpr (Or.inl h)),
    show x + step t w i ∉ R.Y from fun h => ho (mem_bonds.mpr (Or.inr h))]

end Region
end
end SigmaModel.FormCalc.Restrict


