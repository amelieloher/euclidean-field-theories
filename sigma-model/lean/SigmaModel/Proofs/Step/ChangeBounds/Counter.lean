module

public import SigmaModel.Proofs.Step.ChangeBounds.Kinetic
public import SigmaModel.Proofs.Step.ChangeBounds.TermGeometry
public import SigmaModel.Proofs.Obs.Classes.PolyTerms
public import SigmaModel.Proofs.Exp.Invariant.MeasurableIncoming

/-! # Geometry of the affine-subtraction and polynomial changes (L2116–L2137). -/

public section

namespace SigmaModel.ChangeBoundsProof
open Classical LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem axisSquare_measurable (μ : Fin 2) (Y : Lattice) :
    Measurable (axisSquare (n := n) μ Y) := by
  have hm (x : Site 0 0) : Measurable (fun V : Config Lattice n =>
      tangAt (Periods.plane.extend V) (toPlane Y) x) :=
    ExpInvariant.measurable_tang (ExpInvariant.measurable_spin
      (ExpInvariant.measurable_extend Periods.plane measurable_id) _)
      (ExpInvariant.measurable_spin (ExpInvariant.measurable_extend Periods.plane measurable_id) _)
  exact (((hm _).norm.pow_const 2).add ((hm _).norm.pow_const 2)).div_const 4

private theorem axisSquare_rot (μ : Fin 2) (Y : Lattice)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config Lattice n) :
    axisSquare μ Y (rotConfig g V) = axisSquare μ Y V := by
  simp only [axisSquare, ExpInvariant.extend_rot, tangAt, ExpInvariant.spin_rot,
    ExpInvariant.tang_rot, g.norm_map]

private theorem axisSquare_congr (μ : Fin 2) (Y : Lattice) {P : Finset Lattice}
    (hs : Periods.plane.sites (R.star Y) ⊆ P) {V W : Config Lattice n}
    (hVW : ∀ x ∈ P, V x = W x) : axisSquare μ Y V = axisSquare μ Y W := by
  let : DecidableEq Lattice := Classical.decEq Lattice
  have hf : (Y, μ) ∈ R.star Y := (star_mem R _ _).mpr (Or.inl rfl)
  have hg : (Y - unitStep μ, μ) ∈ R.star Y := (star_mem R _ _).mpr (Or.inr (by
    simp [Periods.tip, Periods.step, Periods.plane]))
  have hY := hs (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hf))
  have hplus := hs (Finset.mem_union_right _ (Finset.mem_image_of_mem Periods.plane.tip hf))
  have hminus := hs (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hg))
  change Y + unitStep μ ∈ P at hplus
  change Y - unitStep μ ∈ P at hminus
  rw [sub_eq_add_neg] at hminus
  have hneg : toLattice (-step 0 0 μ) = -unitStep μ := by
    fin_cases μ <;> ext j <;> fin_cases j <;> rfl
  unfold axisSquare
  simp only [tangAt, Periods.extend, Periods.plane, AddMonoidHom.id_apply,
    sub_eq_add_neg, toLattice_add, toLattice_toPlane, toLattice_step, hneg,
    hVW _ hY, hVW _ hplus, hVW _ hminus]

private theorem energyRaw_star (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (h : R.energyRaw Y P E ≠ 0) : R.star Y ⊆ E := by
  by_contra hn
  apply h
  funext V
  unfold Restoration.energyRaw
  have hz (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
      ¬ (Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E) := by
    rintro ⟨_, he⟩
    apply hn
    rw [← he]
    exact star_subset_graph R Y _
  simp only [hz, ite_false, tsum_zero, RCLike.ofReal_zero]
  rfl

private theorem energyRaw_measurable (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) : Measurable (R.energyRaw Y P E) := by
  unfold Restoration.energyRaw
  apply RCLike.continuous_ofReal.measurable.comp
  apply Measurable.tsum
  intro l
  split
  · unfold Restoration.squareAvg
    refine (Finset.measurable_sum _ fun γ _ => ?_).div_const _
    unfold Restoration.squarePart
    apply Measurable.add _ (rootPart_measurable R Y l.1 l.2.1 l.2.2 γ)
    split
    · exact ((ExpInvariant.measurable_diff Periods.plane (turned_measurable γ Y) l.1).norm.pow_const
        2).const_mul _
    · exact measurable_const
  · exact measurable_const

private theorem polyRaw_geometry (hSym : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (B : 𝕜) : (R.polyRaw B).ValueGeometry := by
  classical
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  have hpoly (p : ℕ × ℕ) (hp : p ∈ polyOrders) : 1 ≤ p.2 := by
    simp [polyOrders] at hp
    rcases hp with h|h|h|h|h <;> rw [h] <;> decide
  constructor
  · intro Y P E
    unfold Restoration.polyRaw
    apply Finset.measurable_sum
    intro p _
    apply Measurable.const_mul _ _
    apply RCLike.continuous_ofReal.measurable.comp
    apply Measurable.tsum
    intro a
    split
    · exact (ExpInvariant.measurable_polyTermOn
        (ExpInvariant.measurable_extend Periods.plane measurable_id) R.sym a
          (toPlane Y)).const_mul _
    · exact measurable_const
  · intro Y P E V W hVW
    unfold Restoration.polyRaw
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    apply congrArg RCLike.ofReal
    apply tsum_congr
    intro a
    split
    · rename_i ha
      have heq := (PolyTerms.proof n p.2 R.sym a (toPlane Y) (hpoly p hp) hSym).1
        (x := Periods.plane.extend V) (y := Periods.plane.extend W) (by
          intro x hx
          apply hVW
          change toLattice x ∈ P
          rw [← ha.1, ← ha.2]
          exact LocScore.polyGraphSites_map x _ hx)
      rw [heq]
    · rfl
  · intro Y P E g V
    unfold Restoration.polyRaw
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    apply congrArg RCLike.ofReal
    apply tsum_congr
    intro a
    split
    · rw [ExpInvariant.extend_rot,
        (PolyTerms.proof n p.2 R.sym a (toPlane Y) (hpoly p hp) hSym).2.1]
    · rfl

/-- The local data at a nonzero raw or energy key, including the four unit bonds. -/
structure AffineKeyGeometry : Prop where
  raw_star : ∀ Y P E, R.raw Y P E ≠ 0 → R.star Y ⊆ E
  raw_supp : ∀ Y P E, R.raw Y P E ≠ 0 → Periods.plane.sites E ⊆ P ∧ Periods.plane.Connected P
  energy_supp : ∀ Y P E, R.energyRaw Y P E ≠ 0 →
    Periods.plane.sites E ⊆ P ∧ Periods.plane.Connected P

private theorem affine_key (H : AffineKeyGeometry R) (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (h : ¬ (R.raw Y P E = 0 ∧ R.energyRaw Y P E = 0)) :
    R.star Y ⊆ E ∧ Periods.plane.sites E ⊆ P ∧ Periods.plane.Connected P := by
  by_cases hr : R.raw Y P E = 0
  · have he : R.energyRaw Y P E ≠ 0 := fun he => h ⟨hr, he⟩
    exact ⟨energyRaw_star R Y P E he, H.energy_supp Y P E he⟩
  · exact ⟨H.raw_star Y P E hr, H.raw_supp Y P E hr⟩

private theorem slope_zero (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (h : R.raw Y P E = 0 ∧ R.energyRaw Y P E = 0) (μ : Fin 2) :
    R.slopeRest μ Y P E = 0 := by
  simp [Restoration.slopeRest, Restoration.testSlope, h.1, h.2]

private theorem star_sites_subset (Y : Lattice) {E : Finset (EdgeOf Lattice)}
    {P : Finset Lattice} (hstar : R.star Y ⊆ E) (hE : Periods.plane.sites E ⊆ P) :
    Periods.plane.sites (R.star Y) ⊆ P := by
  let : DecidableEq Lattice := Classical.decEq Lattice
  exact (Finset.union_subset_union (Finset.image_subset_image hstar)
    (Finset.image_subset_image hstar)).trans hE

theorem counter_geometry (H : AffineKeyGeometry R) {r : ℕ}
    (hEnergy : R.energyRaw.IsLocal Periods.plane r R.u)
    (hsym : R.sym = Finset.univ ∨ R.sym = turnCodes) : R.counter.ValueGeometry := by
  have hE := TermFamily.ValueGeometry.of_local hEnergy (energyRaw_measurable R)
  have hP := polyRaw_geometry R hsym R.strength
  constructor
  · intro Y P E
    unfold Restoration.counter
    have hm (μ : Fin 2) : Measurable (fun V : Config Lattice n =>
        R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜)) :=
      (RCLike.continuous_ofReal.measurable.comp (axisSquare_measurable μ Y)).const_mul _
    exact ((measurable_const.add (Finset.measurable_sum _ fun μ _ => hm μ)).add
      ((hE.measurable Y P E).const_mul R.shift)).add (hP.measurable Y P E)
  · intro Y P E V W hVW
    unfold Restoration.counter
    rw [hE.depends Y P E hVW, hP.depends Y P E hVW]
    congr 3
    apply Finset.sum_congr rfl
    intro μ _
    by_cases hz : R.raw Y P E = 0 ∧ R.energyRaw Y P E = 0
    · rw [slope_zero R Y P E hz]
      simp
    · obtain ⟨hs, he, _⟩ := affine_key R H Y P E hz
      rw [axisSquare_congr R μ Y (star_sites_subset R Y hs he) hVW]
  · intro Y P E g V
    simp only [Restoration.counter, axisSquare_rot, hE.invariant, hP.invariant]

private noncomputable def affineChange (E : Finset (EdgeOf Lattice)) :
    ChangeFamily 𝕜 n Lattice := fun Y P V =>
  R.testValue (R.raw Y P E) * (1 - Periods.plane.short R.u E V) +
    ∑ μ, R.slopeRest μ Y P E * (axisSquare μ Y V : 𝕜) *
      (Periods.plane.short R.u (R.star Y) V - Periods.plane.short R.u E V)

private theorem affineChange_zero (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (h : R.raw Y P E = 0 ∧ R.energyRaw Y P E = 0)
    (V : Config Lattice n) : affineChange R E Y P V = 0 := by
  simp [affineChange, Restoration.testValue, h.1, slope_zero R Y P E h]

private theorem affineChange_supported (H : AffineKeyGeometry R) (E : Finset (EdgeOf Lattice)) :
    (affineChange R E).IsSupported Periods.plane R.u := by
  constructor
  · intro Y P
    unfold affineChange
    exact ((measurable_const.sub (short_measurable Periods.plane R.u E)).const_mul _).add
      (Finset.measurable_sum _ fun μ _ =>
        ((RCLike.continuous_ofReal.measurable.comp (axisSquare_measurable μ Y)).const_mul _).mul
          ((short_measurable Periods.plane R.u _).sub (short_measurable Periods.plane R.u _)))
  · intro Y P V W hVW
    by_cases hz : R.raw Y P E = 0 ∧ R.energyRaw Y P E = 0
    · rw [affineChange_zero R Y P E hz, affineChange_zero R Y P E hz]
    · obtain ⟨hs, he, _⟩ := affine_key R H Y P E hz
      have hstar := star_sites_subset R Y hs he
      simp only [affineChange, short_eq_of_agree Periods.plane R.u he hVW,
        short_eq_of_agree Periods.plane R.u hstar hVW, axisSquare_congr R _ Y hstar hVW]
  · intro Y P g V
    simp only [affineChange, axisSquare_rot, short_rot]
  · intro Y P V h
    exact (affine_key R H Y P E (fun hz => h (affineChange_zero R Y P E hz V))).2.2
  · intro Y P V h
    by_cases hz : R.raw Y P E = 0 ∧ R.energyRaw Y P E = 0
    · exact affineChange_zero R Y P E hz V
    · obtain ⟨hs, he, _⟩ := affine_key R H Y P E hz
      have hE : Periods.plane.Short R.u E V :=
        fun e he' => h e (bondsIn_of_sites_subset Periods.plane he he')
      have hS : Periods.plane.Short R.u (R.star Y) V := fun e he' => hE e (hs he')
      simp [affineChange, Periods.short, hE, hS]

theorem restChange_supported (H : AffineKeyGeometry R) (hR : 0 < R.geom.rStar)
    (hu : 0 < R.u) (hM₀ : 1 ≤ R.M)
    (hM : R.geom.rStar * Real.log (2 / R.u) + 3 ≤ R.M) :
    R.restChange.IsSupported Periods.plane R.u :=
  (ChangeFamily.IsSupported.tsum (affineChange_supported R H)).add
    ((energyChange_supported R hR hu hM₀ hM).const_mul R.shift)

end SigmaModel.ChangeBoundsProof


