module

public import SigmaModel.Statements.Reflection.Limits
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation

/-!
# Symmetries of dyadic plane limits

The finite Gibbs laws are invariant under the site relabellings and simultaneous
orthogonal maps in `DyadicPlaneSpatialSymmetry` and `DyadicPlaneSpinSymmetry` (L6582).
These actions commute with periodic extension, and invariance is closed under weak limits.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel

private theorem preserves_dyadic_limit {n : ℕ} {hn : 0 < n} {β : ℝ}
    {μ : ProbabilityMeasure (Config (Site 0 0) n)} (hμ : IsDyadicPlaneLimit hn β μ)
    {T : Config (Site 0 0) n → Config (Site 0 0) n} (hT : Continuous T)
    (hfinite : ∀ R, MeasurePreserving T (liftedSquareLaw hn β R).1 (liftedSquareLaw hn β R).1) :
    MeasurePreserving T μ.1 μ.1 := by
  obtain ⟨R, _, _, hlim⟩ := hμ
  have hmap : Tendsto (fun j => (liftedSquareLaw hn β (R j)).map T) atTop (𝓝 (μ.map T)) :=
    (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hlim
  have hfix (j : ℕ) : (liftedSquareLaw hn β (R j)).map T = liftedSquareLaw hn β (R j) :=
    ProbabilityMeasure.toMeasure_injective ((hfinite (R j)).map_eq)
  simp only [hfix] at hmap
  refine ⟨hT.measurable, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmap hlim)

private theorem preserves_liftedSquareLaw {n R : ℕ} (hn : 0 < n) (β : ℝ)
    {T : Config (Site 0 0) n → Config (Site 0 0) n} (hT : Measurable T)
    {S : Config (Site (R + 3) (R + 3)) n → Config (Site (R + 3) (R + 3)) n}
    (hS : MeasurePreserving S (torusLaw β (R + 3) (R + 3) n) (torusLaw β (R + 3) (R + 3) n))
    (hcomm : T ∘ unfold = unfold ∘ S) :
    MeasurePreserving T (liftedSquareLaw hn β R).1 (liftedSquareLaw hn β R).1 := by
  have hm : Measurable (unfold : Config (Site (R + 3) (R + 3)) n → Config (Site 0 0) n) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  refine ⟨hT, ?_⟩
  change Measure.map T (Measure.map unfold _) = Measure.map unfold _
  rw [Measure.map_map hT hm, hcomm, ← Measure.map_map hm hS.measurable, hS.map_eq]

private theorem continuous_spinRotation {ι : Type*} {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Continuous (rotConfig g : Config ι n → Config ι n) := by
  refine continuous_pi fun x => Continuous.subtype_mk ?_ _
  exact g.continuous.comp (continuous_subtype_val.comp (continuous_apply x))

theorem DyadicPlaneSpinSymmetry.proof : DyadicPlaneSpinSymmetry.Stmt := by
  intro n hn β μ hμ g
  have hc := continuous_spinRotation (ι := Site 0 0) g
  refine preserves_dyadic_limit hμ hc fun R => ?_
  let v : Sph n := ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ), by simp⟩
  have hrot : MeasurePreserving (rotConfig g) (torusLaw β (R + 3) (R + 3) n)
      (torusLaw β (R + 3) (R + 3) n) :=
    ⟨(continuous_spinRotation g).measurable,
      (Bg.CondLawRotation.proof n (R + 3) (R + 3) β ∅ (fun _ => v) g).2.2⟩
  exact preserves_liftedSquareLaw hn β hc.measurable hrot rfl

private def signEquiv (l : ℕ) (b : Bool) : Equiv.Perm (ZMod l) :=
  if b then Equiv.neg _ else Equiv.refl _

private def squareEquiv (l : ℕ) (g : Bool × Bool × Bool) : Equiv.Perm (Site l l) :=
  (if g.1 then Equiv.prodComm _ _ else Equiv.refl _).trans
    (Equiv.prodCongr (signEquiv l g.2.1) (signEquiv l g.2.2))

private def directionEquiv (g : Bool × Bool × Bool) : Equiv.Perm (Fin 2) :=
  if g.1 then Equiv.swap 0 1 else Equiv.refl _

private theorem squareEquiv_add (l : ℕ) (g : Bool × Bool × Bool) (x y : Site l l) :
    squareEquiv l g (x + y) = squareEquiv l g x + squareEquiv l g y := by
  rcases g with ⟨s, b, c⟩
  cases s <;> cases b <;> cases c <;>
    apply Prod.ext <;> simp [squareEquiv, signEquiv, add_comm]

private theorem squareEquiv_step (l : ℕ) (g : Bool × Bool × Bool) (i : Fin 2) :
    squareEquiv l g (step l l i) = step l l (directionEquiv g i) ∨
      squareEquiv l g (step l l i) = -step l l (directionEquiv g i) := by
  rcases g with ⟨s, b, c⟩
  cases s <;> cases b <;> cases c <;> fin_cases i <;>
    simp [squareEquiv, signEquiv, directionEquiv, step]

private def affineEquiv (l : ℕ) (a : Site l l) (g : Bool × Bool × Bool) :
    Equiv.Perm (Site l l) :=
  (squareEquiv l g).trans (Equiv.addLeft a)

private theorem affineEquiv_add (l : ℕ) (a : Site l l) (g : Bool × Bool × Bool)
    (x y : Site l l) :
    affineEquiv l a g (x + y) = affineEquiv l a g x + squareEquiv l g y := by
  simp [affineEquiv, squareEquiv_add, add_assoc]

private theorem toTorus_affineEquiv (l : ℕ) (a x : Site 0 0) (g : Bool × Bool × Bool) :
    toTorus l (a + sqMap g x) = affineEquiv l (toTorus l a) g (toTorus l x) := by
  have hadd (u v : ZMod 0) : coordInt (u + v) = coordInt u + coordInt v := rfl
  have hneg (u : ZMod 0) : coordInt (-u) = -coordInt u := rfl
  rcases g with ⟨s, b, c⟩
  cases s <;> cases b <;> cases c <;>
    apply Prod.ext <;>
    simp [toTorus, affineEquiv, squareEquiv, signEquiv, sqMap, hadd, hneg]

private noncomputable def directionalEnergy {l n : ℕ} [NeZero l] (β : ℝ)
    (q : Config (Site l l) n) (d : Site l l) : ℝ :=
  ∑ x : Site l l, β / 2 * ‖(q x : Amb n) - q (x + d)‖ ^ 2

private theorem directionalEnergy_neg {l n : ℕ} [NeZero l] (β : ℝ)
    (q : Config (Site l l) n) (d : Site l l) :
    directionalEnergy β q (-d) = directionalEnergy β q d := by
  unfold directionalEnergy
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight d)]
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  exact Finset.sum_congr rfl fun x _ => by rw [norm_sub_rev]

private theorem directionalEnergy_affine {l n : ℕ} [NeZero l] (β : ℝ)
    (q : Config (Site l l) n) (a : Site l l) (g : Bool × Bool × Bool) (d : Site l l) :
    directionalEnergy β (q ∘ affineEquiv l a g) d =
      directionalEnergy β q (squareEquiv l g d) := by
  unfold directionalEnergy
  conv_rhs => rw [← Equiv.sum_comp (affineEquiv l a g)]
  simp only [Function.comp_apply, affineEquiv_add]

private theorem torusEnergy_affine {l n : ℕ} [NeZero l] (β : ℝ)
    (q : Config (Site l l) n) (a : Site l l) (g : Bool × Bool × Bool) :
    torusEnergy β (q ∘ affineEquiv l a g) = torusEnergy β q := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  change (∑ i, directionalEnergy β (q ∘ affineEquiv l a g) (step l l i)) =
    ∑ i, directionalEnergy β q (step l l i)
  conv_rhs => rw [← Equiv.sum_comp (directionEquiv g)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [directionalEnergy_affine]
  rcases squareEquiv_step l g i with h | h
  · rw [h]
  · rw [h, directionalEnergy_neg]

private theorem productUnif_affine {l n : ℕ} [NeZero l] (hn : 0 < n)
    (a : Site l l) (g : Bool × Bool × Bool) :
    MeasurePreserving (fun q : Config (Site l l) n => q ∘ affineEquiv l a g)
      (productUnif (Site l l) n) (productUnif (Site l l) n) := by
  let _ : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let e := affineEquiv l a g
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site l l => Sph n) e.symm
  have hE : (E : Config (Site l l) n → Config (Site l l) n) = fun q => q ∘ e := by
    funext q x
    change Equiv.piCongrLeft (fun _ : Site l l => Sph n) e.symm q x = q (e x)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : Site l l => Sph n) e.symm q (e x)
  change MeasurePreserving (fun q : Config (Site l l) n => q ∘ e) _ _
  rw [← hE]
  exact measurePreserving_piCongrLeft (fun _ : Site l l => sphUnif n) e.symm

private theorem torusLaw_affine {l n : ℕ} [NeZero l] (hn : 0 < n) (β : ℝ)
    (a : Site l l) (g : Bool × Bool × Bool) :
    MeasurePreserving (fun q : Config (Site l l) n => q ∘ affineEquiv l a g)
      (torusLaw β l l n) (torusLaw β l l n) := by
  let T (q : Config (Site l l) n) := q ∘ affineEquiv l a g
  let d (q : Config (Site l l) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hT : MeasurePreserving T (productUnif (Site l l) n) (productUnif (Site l l) n) :=
    productUnif_affine hn a g
  have hd : Measurable d := by
    have hE : Continuous (torusEnergy β : Config (Site l l) n → ℝ) :=
      continuous_energyOn β Finset.univ
    exact (Real.continuous_exp.comp hE.neg).measurable.ennreal_ofReal
  have hcomp : d ∘ T = d := funext fun q => by
    simp only [Function.comp_apply, d, T, torusEnergy_affine]
  have hmap := Bg.LawTower.map_withDensity_comp hT hd
  rw [hcomp] at hmap
  refine ⟨hT.measurable, ?_⟩
  unfold torusLaw
  change (normalize ((productUnif (Site l l) n).withDensity d)).map T = normalize _
  rw [Bg.LawTower.normalize_map _ hT.measurable, hmap]

theorem DyadicPlaneSpatialSymmetry.proof : DyadicPlaneSpatialSymmetry.Stmt := by
  intro n hn β μ hμ a g
  have hc : Continuous (fun (q : Config (Site 0 0) n) x => q (a + sqMap g x)) :=
    continuous_pi fun x => continuous_apply (a + sqMap g x)
  refine preserves_dyadic_limit hμ hc fun R => ?_
  refine preserves_liftedSquareLaw hn β hc.measurable
    (torusLaw_affine hn β (toTorus (R + 3) a) g) ?_
  funext q x
  change q (toTorus (R + 3) (a + sqMap g x)) =
    q (affineEquiv (R + 3) (toTorus (R + 3) a) g (toTorus (R + 3) x))
  rw [toTorus_affineEquiv]

end SigmaModel
