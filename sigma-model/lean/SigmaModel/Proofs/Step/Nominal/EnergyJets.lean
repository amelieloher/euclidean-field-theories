module

public import SigmaModel.Proofs.Step.Nominal.PolyJets
public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Exp.Invariant.Rotation

/-! Rotation jets of the individual energy squares in NominalTerms (L2068–L2074). -/

public section

namespace SigmaModel.Nominal

open Tools LocSiteSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

abbrev EnergyLabel := EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice

@[expose] def energyDisplacements (Y : Lattice) (l : EnergyLabel) :
    Fin 2 → Site 0 0 × Site 0 0 :=
  ![(toPlane (l.2.1.1 - Y), toPlane (l.2.1.1 + unitStep l.2.1.2 - Y)),
    (toPlane (l.2.2.1 - Y), toPlane (l.2.2.1 + unitStep l.2.2.2 - Y))]

@[expose] noncomputable def energyCoeff (Y : Lattice) (l : EnergyLabel) : ℝ :=
  coarseEndWeight Periods.plane l.1 Y / 2 *
    ((if l.2.1 = l.1 ∧ l.2.2 = l.1 then R.geom.c₀ else 0) +
      R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
      R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2)

theorem squarePart_eq (Y : Lattice) (l : EnergyLabel) (V : Config Lattice n) :
    R.squarePart Y l.1 l.2.1 l.2.2 V =
      energyCoeff R Y l * inner ℝ (Periods.plane.diff V l.2.1) (Periods.plane.diff V l.2.2) := by
  unfold Restoration.squarePart Restoration.rootPart energyCoeff
  split_ifs with h
  · rw [h.1, h.2, real_inner_self_eq_norm_sq]
    ring
  · ring

theorem squareAvg_eq (Y : Lattice) (l : EnergyLabel) (V : Config Lattice n) :
    R.squareAvg Y l.1 l.2.1 l.2.2 V = energyCoeff R Y l *
      ((∑ γ ∈ R.sym, inner ℝ
        (Periods.plane.diff (Restoration.turned γ Y V) l.2.1)
        (Periods.plane.diff (Restoration.turned γ Y V) l.2.2)) / R.sym.card) := by
  unfold Restoration.squareAvg
  simp only [squarePart_eq, ← Finset.mul_sum]
  ring

theorem square_local (Y : Lattice) (l : EnergyLabel) :
    DependsOn (R.squareAvg Y l.1 l.2.1 l.2.2)
      (Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) : Set Lattice) := by
  intro q q' h
  simp only [squareAvg_eq]
  congr 2
  apply Finset.sum_congr rfl
  intro γ hγ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ChangeBoundsProof.squareGraph_reads R Y l.2.1 l.2.2 hγ
  simp only [Periods.diff, Restoration.turned, h _ h₁, h _ h₂, h _ h₃, h _ h₄]

theorem square_invariant (Y : Lattice) (l : EnergyLabel)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config Lattice n) :
    R.squareAvg Y l.1 l.2.1 l.2.2 (rotConfig g V) = R.squareAvg Y l.1 l.2.1 l.2.2 V := by
  simp only [squareAvg_eq]
  congr 2
  apply Finset.sum_congr rfl
  intro γ _
  have h : Restoration.turned γ Y (rotConfig g V) =
      rotConfig g (Restoration.turned γ Y V) := rfl
  rw [h, ExpInvariant.diff_rot, ExpInvariant.diff_rot, g.inner_map_map]

private theorem turned_chords (Y : Lattice) (l : EnergyLabel) (q : Config Lattice n)
    {u : ℝ} (hu : 0 ≤ u)
    (hq : ∀ e ∈ R.squareGraph Y l.2.1 l.2.2, ‖Periods.plane.diff q e‖ < 4*u) :
    ∀ γ ∈ R.sym, ∀ a ∈ ({l.2.1,l.2.2} : Finset (EdgeOf Lattice)),
      ‖(q (Y + symMap γ (a.1 - Y)) : Amb n) - q Y‖ ≤
        4*u*polyRadius (energyDisplacements Y l) ∧
      ‖(q (Y + symMap γ (Periods.plane.tip a - Y)) : Amb n) - q Y‖ ≤
        4*u*polyRadius (energyDisplacements Y l) := by
  have h := (poly_chords R Y (energyDisplacements Y l) q hu hq).2
  intro γ hγ a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact h γ hγ 0
  · exact h γ hγ 1

/-- The square term at fixed labels has an eighth-order jet bound proportional to the
absolute energy coefficient and to the squared short-chord scale. -/
theorem square_uniform_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (R : Restoration 𝕜 n) (Y : Lattice) (l : EnergyLabel)
      (u : ℝ) (q : Config Lattice n), 0 ≤ u → u ≤ 1 →
      (∀ e ∈ R.squareGraph Y l.2.1 l.2.2, ‖Periods.plane.diff q e‖ < 4*u) →
      JetAt 8 u (R.squareAvg Y l.1 l.2.1 l.2.2) q
        (C*u^2*(polyRadius (energyDisplacements Y l) : ℝ)^2*|energyCoeff R Y l|) := by
  obtain ⟨D, hD, hrel⟩ := relative_spin_bound n 8
  let Q : ℝ := 2 ^ 8 * ((9 : ℝ) ^ 8) ^ 2
  let C := Q*(8*D)^2
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num [Q])
    (one_le_pow₀ (by linarith))
  refine ⟨C, hC, ?_⟩
  intro 𝕜 _ R Y l u q hu hu₁ hq
  let t : ℝ := polyRadius (energyDisplacements Y l)
  have ht : 1 ≤ t := by
    dsimp [t]
    exact_mod_cast (show 1 ≤ polyRadius (energyDisplacements Y l) by unfold polyRadius; omega)
  have hut : u ≤ 4*u*t := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr ht), hu]
  have hj γ (hγ : γ ∈ R.sym) a (ha : a ∈ ({l.2.1,l.2.2} : Finset (EdgeOf Lattice))) :
      JetAt 8 u (fun V => Periods.plane.diff (Restoration.turned γ Y V) a) q (8*D*u*t) := by
    obtain ⟨hb, he⟩ := turned_chords R Y l q hu hq γ hγ a ha
    have h₁ := hrel Lattice q _ (q Y) u (4*u*t) hu hu₁ hut he
    have h₂ := hrel Lattice q _ (q Y) u (4*u*t) hu hu₁ hut hb
    convert jetAt_sub h₁ h₂ using 1
    · funext V
      unfold Periods.diff Restoration.turned
      abel
    · ring
  let f γ (V : Config Lattice n) :=
    inner ℝ (Periods.plane.diff (Restoration.turned γ Y V) l.2.1)
      (Periods.plane.diff (Restoration.turned γ Y V) l.2.2)
  have hf γ (hγ : γ ∈ R.sym) : JetAt 8 u (f γ) q (C*u^2*t^2) := by
    convert jetAt_inner (hj γ hγ l.2.1 (by simp)) (hj γ hγ l.2.2 (by simp)) using 1
    dsimp [C,Q]
    ring
  have hav := average_jet R.sym f (by positivity) hf
  have hfun : R.squareAvg Y l.1 l.2.1 l.2.2 =
      fun V => energyCoeff R Y l * ((∑ γ ∈ R.sym, f γ V) / R.sym.card) := by
    funext V
    exact squareAvg_eq R Y l V
  rw [hfun]
  convert jetAt_smul hav (energyCoeff R Y l) using 1
  dsimp [t]
  ring

end SigmaModel.Nominal

