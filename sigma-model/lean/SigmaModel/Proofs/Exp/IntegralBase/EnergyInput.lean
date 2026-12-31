module

public import SigmaModel.Proofs.Exp.IntegralBase.Stencil
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Locality of the energy factors for SelectionIntegralBase, L1437–L1456 and L1501. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G') (q' : Config G n)

/-- Agreement of two input configurations on sites in a place ball. -/
@[expose] def AgreeNear (a : Lattice) (r : ℝ) : Prop :=
  ∀ x, X.T.placeDist a (X.T.sitePlace x) ≤ r → q' x = s.q x

theorem AgreeNear.transfer {a b : Lattice} {r t : ℝ} (h : AgreeNear X s q' a r)
    (hab : X.T.placeDist a b + t ≤ r) : AgreeNear X s q' b t := by
  intro x hx
  apply h
  exact (torus_place_triangle X.T a b _).trans (by linarith)

theorem chord_near_congr (e : EdgeOf G) (h : AgreeNear X s q' (X.T.bondPlace e) (1/2)) :
    X.T.diff q' e = X.T.diff s.q e := by
  rw [Periods.diff, Periods.diff, h e.1 (site_bond_base X e), h (X.T.tip e) (site_bond_tip X e)]

theorem chosen_near_congr (hg : X.g.IsLawful) (A : G' → Option Lattice) (Y : G')
    (hA : ∀ k, A Y = some k → k ∈ X.g.block)
    (h : AgreeNear X s q' (X.g.blockPlace (X.T'.lift Y)) X.g.side) :
    X.chosen A q' Y = X.chosen A s.q Y := by
  unfold StepOn.chosen
  split
  · have he : X.g.mean (fun k => (q' (X.T.siteOf X.g X.T' Y k) : Amb n)) =
        X.g.mean (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
      unfold StepGrid.mean
      apply Finset.sum_congr rfl
      intro k hk
      simp only [h _ (site_block_distance X hg Y hk)]
    rw [he]
  · rename_i k hk
    rw [h _ (site_block_distance X hg Y (hA k hk))]

private theorem energy_X_congr (clip : Bool) (A : G' → Option Lattice)
    (r : Fin 2 × X.edges s.B) (h : AgreeNear X s q' (X.T.bondPlace r.2)
      ((cutRange X.M : ℝ) + 1)) :
    (X.energyIn s.B clip q' s.V (X.chosen A q')).X r =
      (X.energyIn s.B clip s.q s.V (X.chosen A s.q)).X r := by
  dsimp only [EnergyData.X, StepOn.energyIn]
  split
  · rw [chord_near_congr X s q' r.2 (fun x hx => h x (by
      linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)]))]
  · apply Finset.sum_congr rfl
    intro e he
    by_cases hz : X.ker.root r.2 e = 0
    · simp [hz]
    · have hc := root_place_support X r.2 e hz
      have h' := AgreeNear.transfer X s q' h (b := X.T.bondPlace e) (t := 1/2) (by linarith)
      rw [chord_near_congr X s q' e h']

private theorem energy_obs_congr (hg : X.g.IsLawful) (clip : Bool)
    (A : G' → Option Lattice) (Y : s.B)
    (hA : ∀ k, A Y = some k → k ∈ X.g.block)
    (h : AgreeNear X s q' (X.g.blockPlace (X.T'.lift Y)) X.g.side) :
    (X.energyIn s.B clip q' s.V (X.chosen A q')).obs Y =
      (X.energyIn s.B clip s.q s.V (X.chosen A s.q)).obs Y := by
  dsimp only [StepOn.energyIn]
  rw [chosen_near_congr X s q' hg A Y hA h]

private theorem energy_X'_eq (q : Config G n) (clip : Bool) (A : G' → Option Lattice)
    (r : Fin 2 × X.T'.bondsIn s.B) :
    (X.energyIn s.B clip q s.V (X.chosen A q)).X' r =
      if r.1 = 0 then √X.S.c₀ • X.T'.diff s.V r.2 else
        ∑ f : X.T'.bondsIn s.B, X.ker.root' r.2 f • X.T'.diff s.V f := rfl

private theorem energy_zeta_eq (q : Config G n) (clip : Bool) (A : G' → Option Lattice)
    (r : Fin 2 × X.T'.bondsIn s.B) :
    (X.energyIn s.B clip q s.V (X.chosen A q)).ζ r =
      if r.1 = 0 then √X.S.c₀ •
        (if clip = true ∧ X.u' < ‖X.T'.diff s.V r.2‖ then
          (X.u' / ‖X.T'.diff s.V r.2‖) • X.T'.diff s.V r.2 else X.T'.diff s.V r.2)
      else (if clip then X.T'.mask X.S.rStar X.u' s.V r.2 else 1) •
        (if r.1 = 0 then √X.S.c₀ • X.T'.diff s.V r.2 else
          ∑ f : X.T'.bondsIn s.B, X.ker.root' r.2 f • X.T'.diff s.V f) := by
  simp only [EnergyData.ζ, EnergyData.Long, EnergyData.X', StepOn.energyIn]
  by_cases h : clip = true ∧ X.u' < ‖X.T'.diff s.V r.2‖
  · simp only [h, ite_true]
  · simp only [h, ite_false]

private theorem energy_zw_congr (clip : Bool) (A : G' → Option Lattice)
    (ρ : (Fin 2 × X.edges s.B) ⊕ s.B) :
    (X.energyIn s.B clip q' s.V (X.chosen A q')).zw ρ =
      (X.energyIn s.B clip s.q s.V (X.chosen A s.q)).zw ρ := by
  unfold EnergyData.zw
  apply Finset.sum_congr rfl
  intro r hr
  let a := X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1,r.2)
  change a • (X.energyIn s.B clip q' s.V (X.chosen A q')).ζ r =
    a • (X.energyIn s.B clip s.q s.V (X.chosen A s.q)).ζ r
  rw [energy_zeta_eq X s q', energy_zeta_eq X s s.q]

theorem energy_F_congr (clip : Bool) (A : G' → Option Lattice) (e : X.edges s.B)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u) (M : ℝ)
    (hM : (cutRange X.M : ℝ) + 1 ≤ M)
    (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ M)
    (h : AgreeNear X s q' (X.T.bondPlace e) M) :
    (X.energyIn s.B clip q' s.V (X.chosen A q')).F e =
      (X.energyIn s.B clip s.q s.V (X.chosen A s.q)).F e := by
  let D := X.energyIn s.B clip s.q s.V (X.chosen A s.q)
  let D' := X.energyIn s.B clip q' s.V (X.chosen A q')
  have hX (i : Fin 2) : D'.X (i,e) = D.X (i,e) :=
    energy_X_congr X s q' clip A (i,e) (fun x hx => h x (hx.trans hM))
  have hgrad : D'.grad e = D.grad e := chord_near_congr X s q' e
    (fun x hx => h x (hx.trans (by linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)])))
  have hmask' : D'.mask e = D.mask e := mask_q_congr_near X s q' e hR hu M hmask h
  have hzw (ρ : (Fin 2 × X.edges s.B) ⊕ s.B) : D'.zw ρ = D.zw ρ :=
    energy_zw_congr X s q' clip A ρ
  change surrogate X.S.c₀ X.S.dStar X.u ‖D'.grad e‖ +
      D'.mask e * (‖D'.X (1,e)‖ ^ 2 / 2) -
      ∑ i, inner ℝ (D'.zw (Sum.inl (i,e))) (D'.X (i,e)) +
      (∑ i, ‖D'.zw (Sum.inl (i,e))‖ ^ 2) / 2 =
    surrogate X.S.c₀ X.S.dStar X.u ‖D.grad e‖ +
      D.mask e * (‖D.X (1,e)‖ ^ 2 / 2) -
      ∑ i, inner ℝ (D.zw (Sum.inl (i,e))) (D.X (i,e)) +
      (∑ i, ‖D.zw (Sum.inl (i,e))‖ ^ 2) / 2
  simp only [hgrad, hmask', hX, hzw]

private theorem block_energy_congr {𝔅 𝔅' 𝔜 ℌ : Type} [Fintype 𝔅'] {m : ℕ}
    (D D' : EnergyData 𝔅 𝔅' 𝔜 ℌ m) (Y : 𝔜) (hobs : D'.obs Y = D.obs Y)
    (hzw : D'.zw (Sum.inr Y) = D.zw (Sum.inr Y)) : D'.B Y = D.B Y := by
  unfold EnergyData.B
  rw [hobs, hzw]

theorem energy_B_congr (hg : X.g.IsLawful) (clip : Bool) (A : G' → Option Lattice)
    (Y : s.B) (hA : ∀ k, A Y = some k → k ∈ X.g.block)
    (h : AgreeNear X s q' (X.g.blockPlace (X.T'.lift Y)) X.g.side) :
    (X.energyIn s.B clip q' s.V (X.chosen A q')).B Y =
      (X.energyIn s.B clip s.q s.V (X.chosen A s.q)).B Y := by
  exact block_energy_congr _ _ Y (energy_obs_congr X s q' hg clip A Y hA h)
    (energy_zw_congr X s q' clip A (Sum.inr Y))

theorem energy_U_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (clip : Bool) (A : G' → Option Lattice) (f : X.T'.bondsIn s.B)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    (h : AgreeNear X s q' (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
      (2 * (cutRange X.M : ℝ) + X.g.side + 1)) :
    (X.energyIn s.B clip q' s.V (X.chosen A q')).U f =
      (X.energyIn s.B clip s.q s.V (X.chosen A s.q)).U f := by
  let D := X.energyIn s.B clip s.q s.V (X.chosen A s.q)
  let D' := X.energyIn s.B clip q' s.V (X.chosen A q')
  change D'.U f = D.U f
  unfold EnergyData.U
  apply Finset.sum_congr rfl
  intro i hi
  have hsum1 : ∑ ρ, D'.isoM (Sum.inl ρ) (i,f) • D'.X ρ =
      ∑ ρ, D.isoM (Sum.inl ρ) (i,f) • D.X ρ := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    let ρ' : RowOf G ⊕ G' := Sum.inl (ρ.1, ρ.2.val)
    let r' : RowOf G' := (i,f.val)
    change X.ker.isoM ρ' r' • D'.X ρ = X.ker.isoM ρ' r' • D.X ρ
    by_cases hz : X.ker.isoM ρ' r' = 0
    · simp [hz]
    · have ht := isoM_place_support X hc ρ' r' hz
      change X.T.placeDist (X.T.bondPlace ρ.2) (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2)) ≤ _ at ht
      rw [torus_place_symm X.T] at ht
      have h' := AgreeNear.transfer X s q' h (b := X.T.bondPlace ρ.2)
        (t := (cutRange X.M : ℝ) + 1) (by linarith [Nat.cast_nonneg (α:=ℝ) X.g.side])
      rw [energy_X_congr X s q' clip A ρ h']
  have hsum2 : ∑ Y, D'.isoM (Sum.inr Y) (i,f) • D'.obs Y =
      ∑ Y, D.isoM (Sum.inr Y) (i,f) • D.obs Y := by
    apply Finset.sum_congr rfl
    intro Y hY
    let r' : RowOf G' := (i,f.val)
    change X.ker.isoM (Sum.inr Y.val) r' • D'.obs Y =
      X.ker.isoM (Sum.inr Y.val) r' • D.obs Y
    by_cases hz : X.ker.isoM (Sum.inr Y.val) r' = 0
    · simp [hz]
    · have ht := isoM_place_support X hc (Sum.inr Y.val) r' hz
      change X.T.placeDist (X.g.blockPlace (X.T'.lift Y.val))
        (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2)) ≤ _ at ht
      rw [torus_place_symm X.T] at ht
      have h' := AgreeNear.transfer X s q' h (b := X.g.blockPlace (X.T'.lift Y.val))
        (t := X.g.side) (by linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)])
      rw [energy_obs_congr X s q' hg clip A Y (hA Y) h']
  rw [hsum1, hsum2, energy_zeta_eq X s q' clip A, energy_zeta_eq X s s.q clip A,
    energy_X'_eq X s q' clip A, energy_X'_eq X s s.q clip A]

theorem phys_near_congr (hg : X.g.IsLawful) (ρ : RowOf G ⊕ G')
    (h : AgreeNear X s q' (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ))
      ((cutRange X.M : ℝ) + X.g.side + 1)) :
    X.phys s.B q' s.V ρ = X.phys s.B s.q s.V ρ := by
  classical
  cases ρ with
  | inl r =>
    obtain ⟨i,e⟩ := r
    by_cases he : e ∈ X.edges s.B
    · simp only [StepOn.phys, dite_eq_left he, StepOn.quad]
      have hh : AgreeNear X s q' (X.T.bondPlace e) ((cutRange X.M : ℝ)+1) := by
        intro x hx
        exact h x (by
          change X.T.placeDist (X.T.bondPlace e) (X.T.sitePlace x) ≤ _
          linarith [Nat.cast_nonneg (α:=ℝ) X.g.side])
      rw [energy_X_congr X s q' false (fun _ => none) (i,⟨e,he⟩) hh,
        energy_zw_congr X s q' false (fun _ => none)]
    · simp [StepOn.phys, he]
  | inr Y =>
    by_cases hY : Y ∈ s.B
    · simp only [StepOn.phys, dite_eq_left hY, StepOn.quad]
      have hh : AgreeNear X s q' (X.g.blockPlace (X.T'.lift Y)) X.g.side := by
        intro x hx
        exact h x (by
          change X.T.placeDist (X.g.blockPlace (X.T'.lift Y)) (X.T.sitePlace x) ≤ _
          linarith [Nat.cast_nonneg (α:=ℝ) (cutRange X.M)])
      rw [energy_obs_congr X s q' hg false (fun _ => none) ⟨Y,hY⟩ (by simp) hh,
        energy_zw_congr X s q' false (fun _ => none)]
    · simp [StepOn.phys, hY]

theorem affineAt_near_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (ρ : RowOf G ⊕ G')
    (hfix : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x)
    (h : AgreeNear X s q' (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ))
      ((cutRange X.M : ℝ) + X.g.side + 1)) :
    X.affineAt {s with q := q'} (X.coord s.V q') ρ =
      X.affineAt s (X.coord s.V s.q) ρ := by
  dsimp only [StepOn.affineAt]
  rw [affine_q_congr X s q' hfix]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hz : X.rowK ρ x = 0
  · simp [hz]
  · have he := h x (rowK_place_support X hg hc havg ρ x hz)
    simp only [StepOn.coord, he]

theorem rowRest_near_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg) (ρ : RowOf G ⊕ G')
    (hfix : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x)
    (h : AgreeNear X s q' (rowPlace X.g X.T X.T' (Sum.map Prod.snd id ρ))
      ((cutRange X.M : ℝ) + X.g.side + 1)) :
    X.rowRest {s with q := q'} ρ = X.rowRest s ρ := by
  dsimp only [StepOn.rowRest]
  rw [phys_near_congr X s q' hg ρ h, affineAt_near_congr X s q' hg hc havg ρ hfix h]

end SigmaModel.IntegralBase

