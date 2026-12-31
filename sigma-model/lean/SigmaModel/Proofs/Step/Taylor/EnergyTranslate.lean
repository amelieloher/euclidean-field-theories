module

public import SigmaModel.Proofs.Step.Taylor.EnergyPairRows

/-! Translation of the restored pair energy to its prepared origin (L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ObsFold

private def edgeTranslate (Y : Lattice) : EdgeOf Lattice ≃ EdgeOf Lattice :=
  Equiv.prodCongr (Equiv.addLeft Y) (Equiv.refl _)

/-- The pair energy is covariant under translation of its anchor. -/
theorem pairEnergy_translate {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Lattice → E) :
    pairEnergy R 0 (fun x => v (Y + x)) = pairEnergy R Y v := by
  unfold pairEnergy
  let e := edgeTranslate Y
  let E₀ := Equiv.prodCongr e (Equiv.prodCongr e e)
  rw [← E₀.tsum_eq (fun p : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice =>
    energyPairCoeff R Y p.1 p.2.1 p.2.2 *
      inner ℝ (edgeDifference v p.2.1) (edgeDifference v p.2.2))]
  apply tsum_congr
  intro p
  have h1 : energyPairCoeff R 0 p.1 p.2.1 p.2.2 =
      energyPairCoeff R Y (e p.1) (e p.2.1) (e p.2.2) := by
    simp only [energyPairCoeff, e.injective.eq_iff]
    simp [e, edgeTranslate, coarseEndWeight, Periods.tip, Periods.plane,
      Periods.step, add_assoc, add_sub_add_left_eq_sub]
    left
    split_ifs <;> simp_all
  have h2 (f : EdgeOf Lattice) : edgeDifference (fun x => v (Y + x)) f =
      edgeDifference v (e f) := by
    simp [edgeDifference, e, edgeTranslate, add_assoc]
  simp only [E₀, Equiv.prodCongr_apply, h1, h2, Prod.map_fst, Prod.map_snd]

/-- Row energy at zero equals the translated, finite pair sum at the anchor of the field. -/
theorem rowEnergy_eq_pair_at {n : ℕ} (I : FormalInput Lattice Lattice) (R : Restoration ℝ n)
    (hT : I.coarse = Periods.plane) (hc₀ : I.c₀ = R.geom.c₀) (hc : 0 ≤ I.c₀)
    (hroot : ∀ e f : EdgeOf Lattice, I.ops.root' e f =
      R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2)
    (ha : AbsBound I.ops.root') (Y : Lattice)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : Lattice → E) {B : ℝ} (hB : ∀ x, ‖v x‖ ≤ B)
    (S : Finset (EdgeOf Lattice)) (hS : ∀ f ∉ S, edgeDifference v f = 0) :
    rowEnergy I (fun x => v (Y + x)) =
      ∑ e ∈ R.star Y, ∑ f ∈ S, ∑ h ∈ S, energyPairCoeff R Y e f h *
        inner ℝ (edgeDifference v f) (edgeDifference v h) := by
  let e := edgeTranslate Y
  let S₀ := S.image e.symm
  have hS₀ (f : EdgeOf Lattice) (hf : f ∉ S₀) :
      edgeDifference (fun x => v (Y + x)) f = 0 := by
    have h : e f ∉ S := fun he => hf (Finset.mem_image.mpr ⟨e f, he, e.symm_apply_apply f⟩)
    have he : edgeDifference (fun x => v (Y + x)) f = edgeDifference v (e f) := by
      simp [edgeDifference, e, edgeTranslate, add_assoc]
    rw [he, hS _ h]
  rw [rowEnergy_eq_pair I R hT hc₀ hc hroot ha _ (fun x => hB (Y + x)) S₀ hS₀,
    pairEnergy_translate, pairEnergy_finite R Y v S hS]

end SigmaModel.ModelTaylorAux
