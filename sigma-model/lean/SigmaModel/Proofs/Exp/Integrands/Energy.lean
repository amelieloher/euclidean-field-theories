module

public import SigmaModel.Proofs.Exp.Integrands.Fields

/-!
# Finite energy expressions for IntegrandBounded (L1204–L1224, L1433–L1456)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

private theorem bm_X (clip : Bool) (A : G' → Option Lattice) (i : Fin 2 × X.edges B) :
    BoundedMeasurable (fun q => (X.energyIn B clip q V (X.chosen A q)).X i) := by
  classical
  by_cases hi : i.1 = 0
  · simp only [EnergyData.X, hi, ite_true, StepOn.energyIn]
    exact (const (√X.S.c₀)).smul (bounded_diff X.T i.2)
  · simp only [EnergyData.X, hi, ite_false, StepOn.energyIn]
    exact BoundedMeasurable.finsetSum Finset.univ fun f _ =>
      (const (X.ker.root i.2 f)).smul (bounded_diff X.T f)

private theorem bm_obs (clip : Bool) (A : G' → Option Lattice) (Y : B) :
    BoundedMeasurable (fun q => (X.energyIn B clip q V (X.chosen A q)).obs Y) :=
  (const (V Y : Amb n)).sub (bounded_chosen X A Y)

private theorem energy_X'_value (clip : Bool) (A : G' → Option Lattice)
    (q : Config G n) (r : Fin 2 × X.T'.bondsIn B) :
    (X.energyIn B clip q V (X.chosen A q)).X' r =
      if r.1 = 0 then √X.S.c₀ • X.T'.diff V r.2 else
        ∑ f : X.T'.bondsIn B, X.ker.root' r.2 f • X.T'.diff V f := rfl

open Classical in
private theorem energy_ζ_value (clip : Bool) (A : G' → Option Lattice)
    (q : Config G n) (r : Fin 2 × X.T'.bondsIn B) :
    (X.energyIn B clip q V (X.chosen A q)).ζ r =
      if r.1 = 0 then √X.S.c₀ •
        (if clip = true ∧ X.u' < ‖X.T'.diff V r.2‖ then
          (X.u' / ‖X.T'.diff V r.2‖) • X.T'.diff V r.2 else X.T'.diff V r.2)
      else (if clip then X.T'.mask X.S.rStar X.u' V r.2 else 1) •
        (if r.1 = 0 then √X.S.c₀ • X.T'.diff V r.2 else
          ∑ f : X.T'.bondsIn B, X.ker.root' r.2 f • X.T'.diff V f) := by
  by_cases h : r.1 = 0
  · by_cases hl : clip = true ∧ X.u' < ‖X.T'.diff V r.2‖
    · simp only [EnergyData.ζ, EnergyData.Long, StepOn.energyIn, h, hl, ite_true]
    · simp only [EnergyData.ζ, EnergyData.Long, StepOn.energyIn, h, hl, ite_true, ite_false]
  · simp only [EnergyData.ζ, EnergyData.X', StepOn.energyIn, h, ite_false]

private theorem energy_isoM_value (clip : Bool) (A : G' → Option Lattice)
    (q : Config G n) (ρ : (Fin 2 × X.edges B) ⊕ B) (r : Fin 2 × X.T'.bondsIn B) :
    (X.energyIn B clip q V (X.chosen A q)).isoM ρ r =
      X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1, r.2) := rfl

private theorem energy_zw_parent (clip : Bool) (A : G' → Option Lattice)
    (q : Config G n) (ρ : (Fin 2 × X.edges B) ⊕ B) :
    (X.energyIn B clip q V (X.chosen A q)).zw ρ =
      (X.energyIn B clip (X.parent V) V (X.chosen A (X.parent V))).zw ρ := by
  simp only [EnergyData.zw, energy_ζ_value, energy_isoM_value]

theorem bm_phys (h : RowOf G ⊕ G') :
    BoundedMeasurable (fun q => X.phys B q V h) := by
  classical
  cases h with
  | inl r =>
    by_cases hr : r.2 ∈ X.edges B
    · simp only [StepOn.phys, hr, dite_true, StepOn.quad]
      have key := (bm_X X B V false (fun _ => none) (r.1, ⟨r.2, hr⟩)).sub
        (const ((X.energyIn B false (X.parent V) V
          (X.chosen (fun _ => none) (X.parent V))).zw (Sum.inl (r.1, ⟨r.2, hr⟩))))
      refine (congrArg BoundedMeasurable (funext fun q => ?_)).mpr key
      rw [energy_zw_parent X B V false (fun _ => none) q]
    · simp only [StepOn.phys, hr, dite_false]
      exact const _
  | inr Y =>
    by_cases hY : Y ∈ B
    · simp only [StepOn.phys, hY, dite_true, StepOn.quad]
      have key := (bm_obs X B V false (fun _ => none) ⟨Y, hY⟩).sub
        (const ((X.energyIn B false (X.parent V) V
          (X.chosen (fun _ => none) (X.parent V))).zw (Sum.inr ⟨Y, hY⟩)))
      refine (congrArg BoundedMeasurable (funext fun q => ?_)).mpr key
      rw [energy_zw_parent X B V false (fun _ => none) q]
    · simp only [StepOn.phys, hY, dite_false]
      exact const _

private theorem energy_U_parent (clip : Bool) (A : G' → Option Lattice)
    (q : Config G n) (f : X.T'.bondsIn B) :
    (X.energyIn B clip q V (X.chosen A q)).U f =
      ∑ i, inner ℝ ((X.energyIn B clip (X.parent V) V (X.chosen A (X.parent V))).ζ (i, f))
        (∑ ρ, (X.energyIn B clip (X.parent V) V (X.chosen A (X.parent V))).isoM
          (Sum.inl ρ) (i, f) • (X.energyIn B clip q V (X.chosen A q)).X ρ +
          ∑ Y, (X.energyIn B clip (X.parent V) V (X.chosen A (X.parent V))).isoM
            (Sum.inr Y) (i, f) • (X.energyIn B clip q V (X.chosen A q)).obs Y -
          (X.energyIn B clip (X.parent V) V (X.chosen A (X.parent V))).X' (i, f)) := by
  simp only [EnergyData.U, energy_ζ_value, energy_isoM_value, energy_X'_value]

theorem bm_F (clip : Bool) (A : G' → Option Lattice) (e : X.edges B) :
    BoundedMeasurable (fun q => (X.energyIn B clip q V (X.chosen A q)).F e) := by
  classical
  let D (q : Config G n) := X.energyIn B clip q V (X.chosen A q)
  let D₀ := D (X.parent V)
  have hsur : BoundedMeasurable
      (fun q : Config G n => surrogate X.S.c₀ X.S.dStar X.u ‖X.T.diff q e‖) := by
    unfold surrogate
    have h := (bounded_diff (n := n) X.T e.1).norm
    exact BoundedMeasurable.ite (measurableSet_le h.1 measurable_const)
      (((const _).mul (h.pow 2)).div_const 2) ((const _).mul h)
  have hmask := bounded_mask (n := n) X.T X.S.rStar X.u e.1
  have hrow (i : Fin 2) := bm_X X B V clip A (i, e)
  simp only [EnergyData.F, energy_zw_parent X B V clip A]
  exact ((hsur.add (hmask.mul (((hrow 1).norm.pow 2).div_const 2))).sub
    (BoundedMeasurable.finsetSum Finset.univ fun i _ =>
      (const (D₀.zw (Sum.inl (i, e)))).inner (hrow i))).add
    (const ((∑ i, ‖D₀.zw (Sum.inl (i, e))‖ ^ 2) / 2))

theorem bm_B (clip : Bool) (A : G' → Option Lattice) (Y : B) :
    BoundedMeasurable (fun q => (X.energyIn B clip q V (X.chosen A q)).B Y) := by
  let D₀ := X.energyIn B clip (X.parent V) V (X.chosen A (X.parent V))
  simp only [EnergyData.B, energy_zw_parent X B V clip A]
  exact (((bm_obs X B V clip A Y).sub (const (D₀.zw (Sum.inr Y)))).norm.pow 2).div_const 2

theorem bm_U (clip : Bool) (A : G' → Option Lattice) (f : X.T'.bondsIn B) :
    BoundedMeasurable (fun q => (X.energyIn B clip q V (X.chosen A q)).U f) := by
  let D (q : Config G n) := X.energyIn B clip q V (X.chosen A q)
  let D₀ := D (X.parent V)
  have h₁ (i : Fin 2) : BoundedMeasurable (fun q =>
      ∑ ρ, D₀.isoM (Sum.inl ρ) (i, f) • (D q).X ρ) :=
    BoundedMeasurable.finsetSum Finset.univ fun ρ _ =>
      (const (D₀.isoM (Sum.inl ρ) (i, f))).smul (bm_X X B V clip A ρ)
  have h₂ (i : Fin 2) : BoundedMeasurable (fun q =>
      ∑ Y, D₀.isoM (Sum.inr Y) (i, f) • (D q).obs Y) :=
    BoundedMeasurable.finsetSum Finset.univ fun Y _ =>
      (const (D₀.isoM (Sum.inr Y) (i, f))).smul (bm_obs X B V clip A Y)
  simp only [energy_U_parent X B V clip A]
  exact BoundedMeasurable.finsetSum Finset.univ fun i _ =>
    (const (D₀.ζ (i, f))).inner (((h₁ i).add (h₂ i)).sub (const (D₀.X' (i, f))))

theorem bm_rowRest (h : RowOf G ⊕ G') :
    BoundedMeasurable (fun q => X.rowRest ⟨B, m, V, q⟩ h) := by
  have ha := bounded_affineAt X B m V (z := fun q => X.coord V q) (bounded_coord X V) h
  exact (((bm_phys X B V h).norm.pow 2).sub (ha.norm.pow 2)).div_const 2

theorem bm_rowStat (h : RowOf G ⊕ G') :
    BoundedMeasurable (fun q => X.rowStat ⟨B, m, V, q⟩ h) := by
  have ha := bounded_affineAt X B m V (z := fun q x => X.mu ⟨B, m, V, q⟩ x)
    (bounded_mu X B m V) h
  exact (ha.norm.pow 2).div_const 2

theorem bm_within {f : Config G n → ℝ} (t : ℝ) (a : Lattice) (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun q => X.within m t a (f q)) := by
  classical
  by_cases h : X.Near m t a
  · simpa [StepOn.within, h] using hf
  · simpa [StepOn.within, h] using (const (Ω := Config G n) (0 : ℝ))

theorem bm_beyond {f : Config G n → ℝ} (t : ℝ) (a : Lattice) (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun q => X.beyond m t a (f q)) := by
  classical
  by_cases h : X.Near m t a
  · simpa [StepOn.beyond, h] using (const (Ω := Config G n) (0 : ℝ))
  · simpa [StepOn.beyond, h] using hf

end SigmaModel.IntegrandBounded
