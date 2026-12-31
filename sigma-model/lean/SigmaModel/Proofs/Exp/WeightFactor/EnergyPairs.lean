module

public import SigmaModel.Proofs.Exp.WeightFactor.UniformJets
public import SigmaModel.Defs.Obs.Energy

/-! # Algebraic comparison of the six terms of the energy decomposition (L7073–L7078).
The clipping and mask functions are common to the two compared data.
-/

public section

namespace SigmaModel.WeightFactor

variable {P E I J K H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] [Fintype K] [Fintype H] {n r : ℕ} {d : P → ℝ}

open EnergyData

open Classical in
/-- The clipped gradient before its common square-root multiplier. -/
@[expose] noncomputable def clippedGradient (D : EnergyData I J K H n) (j : J) : Amb n :=
  if D.Long j then (D.u' / ‖D.grad' j‖) • D.grad' j else D.grad' j

/-- Input jets for the finite polynomial expressions of the energy difference. -/
structure EnergyPairInputs (f g : P → E → EnergyData I J K H n) : Prop where
  sqrt : UniformJets r d (fun p z => √(f p z).c₀) (fun p z => √(g p z).c₀)
  root : ∀ i j, UniformJets r d (fun p z => (f p z).root i j) (fun p z => (g p z).root i j)
  root' : ∀ i j, UniformJets r d (fun p z => (f p z).root' i j) (fun p z => (g p z).root' i j)
  isoM : ∀ i j, UniformJets r d (fun p z => (f p z).isoM i j) (fun p z => (g p z).isoM i j)
  isoN : ∀ i j, UniformJets r d (fun p z => (f p z).isoN i j) (fun p z => (g p z).isoN i j)
  mask : ∀ i, UniformJets r d (fun p z => (f p z).mask i) (fun p z => (g p z).mask i)
  mask' : ∀ j, UniformJets r d (fun p z => (f p z).mask' j) (fun p z => (g p z).mask' j)
  grad : ∀ i, UniformJets r d (fun p z => (f p z).grad i) (fun p z => (g p z).grad i)
  grad' : ∀ j, UniformJets r d (fun p z => (f p z).grad' j) (fun p z => (g p z).grad' j)
  obs : ∀ k, UniformJets r d (fun p z => (f p z).obs k) (fun p z => (g p z).obs k)
  clipped : ∀ j, UniformJets r d (fun p z => clippedGradient (f p z) j)
    (fun p z => clippedGradient (g p z) j)
  surrogate : ∀ i, UniformJets r d
    (fun p z => surrogate (f p z).c₀ (f p z).d (f p z).u ‖(f p z).grad i‖)
    (fun p z => surrogate (g p z).c₀ (g p z).d (g p z).u ‖(g p z).grad i‖)
  C : ∀ j, UniformJets r d (fun p z => (f p z).C j) (fun p z => (g p z).C j)

namespace EnergyPairInputs

variable {f g : P → E → EnergyData I J K H n}
    (h : EnergyPairInputs (r := r) (d := d) f g)

include h in
omit [Fintype J] [Fintype K] [Fintype H] in
theorem fine (i : Fin 2 × I) : UniformJets r d
    (fun p z => (f p z).X i) (fun p z => (g p z).X i) := by
  classical
  by_cases hi : i.1 = 0
  · simpa only [EnergyData.X, hi, ite_true] using h.sqrt.smul (h.grad i.2)
  · simpa only [EnergyData.X, hi, ite_false] using
      UniformJets.sum Finset.univ (fun j _ => (h.root i.2 j).smul (h.grad j))

include h in
omit [Fintype I] [Fintype K] [Fintype H] in
theorem coarse (i : Fin 2 × J) : UniformJets r d
    (fun p z => (f p z).X' i) (fun p z => (g p z).X' i) := by
  classical
  by_cases hi : i.1 = 0
  · simpa only [EnergyData.X', hi, ite_true] using h.sqrt.smul (h.grad' i.2)
  · simpa only [EnergyData.X', hi, ite_false] using
      UniformJets.sum Finset.univ (fun j _ => (h.root' i.2 j).smul (h.grad' j))

include h in
omit [Fintype I] [Fintype K] [Fintype H] in
theorem insertion (i : Fin 2 × J) : UniformJets r d
    (fun p z => (f p z).ζ i) (fun p z => (g p z).ζ i) := by
  classical
  by_cases hi : i.1 = 0
  · simpa only [EnergyData.ζ, hi, ite_true, clippedGradient] using h.sqrt.smul (h.clipped i.2)
  · simpa only [EnergyData.ζ, hi, ite_false] using (h.mask' i.2).smul (h.coarse i)

include h in
omit [Fintype I] [Fintype K] [Fintype H] in
theorem carry (i : (Fin 2 × I) ⊕ K) : UniformJets r d
    (fun p z => (f p z).zw i) (fun p z => (g p z).zw i) := by
  unfold EnergyData.zw
  exact UniformJets.sum Finset.univ (fun j _ => (h.isoM i j).smul (h.insertion j))

include h in
omit [Fintype I] [Fintype K] [Fintype H] in
theorem correction (i : H) : UniformJets r d
    (fun p z => (f p z).Nζ i) (fun p z => (g p z).Nζ i) := by
  unfold EnergyData.Nζ
  exact UniformJets.sum Finset.univ (fun j _ => (h.isoN i j).smul (h.insertion j))

private theorem half {a b : P → E → ℝ} (h : UniformJets r d a b) :
    UniformJets r d (fun p z => a p z / 2) (fun p z => b p z / 2) := by
  have hc : UniformJets r d (fun _ (_ : E) => (1/2 : ℝ)) (fun _ _ => (1/2 : ℝ)) :=
    UniformJets.of_common (B := 1) zero_le_one
      (fun _ => (LiftFlatScore.JetAt.const r (1/2 : ℝ) (0:E)).mono (by norm_num))
  simpa only [div_eq_mul_inv,one_mul] using h.mul hc

include h in
omit [Fintype K] [Fintype H] in
theorem fineEnergy (i : I) : UniformJets r d
    (fun p z => (f p z).F i) (fun p z => (g p z).F i) := by
  unfold EnergyData.F
  exact (((h.surrogate i).add ((h.mask i).mul (half (h.fine (1,i)).normSq))).sub
    (UniformJets.sum Finset.univ (fun j _ => (h.carry (.inl (j,i))).inner (h.fine (j,i))))).add
      (half (UniformJets.sum Finset.univ (fun j _ => (h.carry (.inl (j,i))).normSq)))

include h in
omit [Fintype I] [Fintype K] [Fintype H] in
theorem blockEnergy (i : K) : UniformJets r d
    (fun p z => (f p z).B i) (fun p z => (g p z).B i) :=
  half ((h.obs i).sub (h.carry (.inr i))).normSq

include h in
omit [Fintype I] [Fintype K] [Fintype H] in
theorem correctionEnergy (i : H) : UniformJets r d
    (fun p z => (f p z).N i) (fun p z => (g p z).N i) :=
  half (h.correction i).normSq

include h in
omit [Fintype H] in
theorem mixedEnergy (i : J) : UniformJets r d
    (fun p z => (f p z).U i) (fun p z => (g p z).U i) := by
  unfold EnergyData.U
  apply UniformJets.sum
  intro j _
  exact (h.insertion (j,i)).inner
    (((UniformJets.sum Finset.univ (fun ρ _ => (h.isoM (.inl ρ) (j,i)).smul (h.fine ρ))).add
      (UniformJets.sum Finset.univ (fun k _ => (h.isoM (.inr k) (j,i)).smul (h.obs k)))).sub
      (h.coarse (j,i)))

include h in
theorem residualEnergy (i : J) : UniformJets r d
    (fun p z => (f p z).Z i) (fun p z => (g p z).Z i) := by
  unfold EnergyData.Z
  apply half
  apply UniformJets.sum
  intro j _
  exact (h.insertion (j,i)).inner
    (((h.insertion (j,i)).sub
      (UniformJets.sum Finset.univ (fun ρ _ => (h.isoM ρ (j,i)).smul (h.carry ρ)))).sub
      (UniformJets.sum Finset.univ (fun k _ => (h.isoN k (j,i)).smul (h.correction k))))

end EnergyPairInputs
end SigmaModel.WeightFactor
