module

public import SigmaModel.Proofs.Exp.KineticExponent.Mask
public import SigmaModel.Proofs.Exp.KineticExponent.Data

/-!
# Exact agreement of the clipped branch with the quadratic branch in far rows
(L1433–L1450, L1495)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem fold_nonzero {I J K L : Type*} {a : K → I} {b : J → L} {f : I → J → ℝ}
    {x : K} {y : L} (h : foldKernel a b f x y ≠ 0) :
    ∃ j, b j = y ∧ f (a x) j ≠ 0 := by
  by_contra! hn
  apply h
  unfold foldKernel
  have hz (z : {j : J // b j = y}) : f (a x) z.val = 0 := hn z z.property
  exact (tsum_congr hz).trans tsum_zero

private noncomputable def fineRowPlace (r : RowOf G ⊕ G') : Lattice :=
  rowPlace X.g X.T X.T' (Sum.map Prod.snd id r)

private def coarseRowPlace (r : RowOf G' ⊕ G') : Lattice :=
  Sum.elim (fun f => X.g.coarsePlace (X.T'.lift f.2.1, f.2.2))
    (fun Y => X.g.plaquettePlace (X.T'.lift Y)) r

private def outPlace (f : EdgeOf G') : Lattice :=
  X.g.coarsePlace (X.T'.lift f.1, f.2)

private theorem cut_le : (cutRange X.M : ℝ) ≤ X.M := by
  exact_mod_cast (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)

private theorem M_link (hc : X.T.IsCoarse X.g X.T') {ρ : RowOf G ⊕ G'} {r : RowOf G'}
    (h : X.ker.isoM ρ r ≠ 0) :
    ∃ a b : Lattice,
      (∃ p, X.T.proj p = 0 ∧ fineRowPlace X ρ = a + 2 • p) ∧
      (∃ p, X.T.proj p = 0 ∧ outPlace X r.2 = b + 2 • p) ∧
      placeDist a b ≤ X.M := by
  let l := Sum.map (fun ρ : RowOf G => (ρ.1, (X.T.lift ρ.2.1, ρ.2.2))) X.T'.lift
  let p := fun f : RowOf Lattice => (f.1, X.T'.projEdge f.2)
  change foldKernel l p (X.O.cut X.g (cutRange X.M)).isoM ρ r ≠ 0 at h
  obtain ⟨f, hf, hfne⟩ := fold_nonzero h
  let a := Sum.elim (fun ρ : RowOf Lattice => edgePlace ρ.2) X.g.blockPlace (l ρ)
  refine ⟨a, X.g.coarsePlace f.2, ⟨0, map_zero _, ?_⟩, ?_, ?_⟩
  · cases ρ <;> simp [a, l, fineRowPlace, rowPlace, Periods.bondPlace]
  · have hh : X.T'.projEdge f.2 = r.2 := congrArg Prod.snd hf
    rw [← hh]
    exact coarse_place_lift X.g X.T X.T' hc f.2
  · apply le_trans _ (cut_le X)
    by_contra! hn
    exact hfne (by simp [StepOps.cut, a, not_le.mpr hn])

private theorem N_link (hc : X.T.IsCoarse X.g X.T') {ρ : RowOf G' ⊕ G'} {r : RowOf G'}
    (h : X.ker.isoN ρ r ≠ 0) :
    ∃ a b : Lattice,
      (∃ p, X.T.proj p = 0 ∧ coarseRowPlace X ρ = a + 2 • p) ∧
      (∃ p, X.T.proj p = 0 ∧ outPlace X r.2 = b + 2 • p) ∧
      placeDist a b ≤ X.M := by
  let l := Sum.map (fun ρ : RowOf G' => (ρ.1, (X.T'.lift ρ.2.1, ρ.2.2))) X.T'.lift
  let p := fun f : RowOf Lattice => (f.1, X.T'.projEdge f.2)
  change foldKernel l p (X.O.cut X.g (cutRange X.M)).isoN ρ r ≠ 0 at h
  obtain ⟨f, hf, hfne⟩ := fold_nonzero h
  let a := Sum.elim (fun ρ : RowOf Lattice => X.g.coarsePlace ρ.2)
    X.g.plaquettePlace (l ρ)
  refine ⟨a, X.g.coarsePlace f.2, ⟨0, map_zero _, ?_⟩, ?_, ?_⟩
  · cases ρ <;> simp [a, l, coarseRowPlace]
  · have hh : X.T'.projEdge f.2 = r.2 := congrArg Prod.snd hf
    rw [← hh]
    exact coarse_place_lift X.g X.T X.T' hc f.2
  · apply le_trans _ (cut_le X)
    by_contra! hn
    exact hfne (by simp [StepOps.cut, a, not_le.mpr hn])

private theorem M_far (hc : X.T.IsCoarse X.g X.T') {ρ : RowOf G ⊕ G'} {r : RowOf G'}
    (h : X.ker.isoM ρ r ≠ 0) {t : ℝ} :
    (¬ X.Near s.m (t + 1) (fineRowPlace X ρ) → ¬ X.Near s.m t (outPlace X r.2)) ∧
    (¬ X.Near s.m (t + 1) (outPlace X r.2) → ¬ X.Near s.m t (fineRowPlace X ρ)) := by
  obtain ⟨a,b,ha,hb,hd⟩ := M_link X hc h
  constructor
  · intro hf
    exact not_near_transfer X s ha hb hf hd (by ring_nf; exact le_rfl)
  · intro hf
    rw [placeDist_comm] at hd
    exact not_near_transfer X s hb ha hf hd (by ring_nf; exact le_rfl)

private theorem N_far (hc : X.T.IsCoarse X.g X.T') {ρ : RowOf G' ⊕ G'} {r : RowOf G'}
    (h : X.ker.isoN ρ r ≠ 0) {t : ℝ} :
    (¬ X.Near s.m (t + 1) (coarseRowPlace X ρ) → ¬ X.Near s.m t (outPlace X r.2)) ∧
    (¬ X.Near s.m (t + 1) (outPlace X r.2) → ¬ X.Near s.m t (coarseRowPlace X ρ)) := by
  obtain ⟨a,b,ha,hb,hd⟩ := N_link X hc h
  constructor
  · intro hf
    exact not_near_transfer X s ha hb hf hd (by ring_nf; exact le_rfl)
  · intro hf
    rw [placeDist_comm] at hd
    exact not_near_transfer X s hb ha hf hd (by ring_nf; exact le_rfl)

variable (A : G' → Option Lattice)

private theorem zeta_eq (hu : 0 < X.u') (hR : 0 < X.S.rStar)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) * (X.S.rStar * Real.log (2 / X.u')) ≤ X.M)
    [Fintype G'] (hB : s.B = Finset.univ) (ht : X.IsTested s Finset.univ)
    (r : Fin 2 × X.T'.bondsIn s.B)
    (hfar : ¬ X.Near s.m 1 (outPlace X r.2.val)) :
    (activeData X s A).ζ r = (X.quad s.B s.q s.V).ζ r := by
  have hshort : ‖X.T'.diff s.V r.2.val‖ ≤ X.u' := by
    apply le_of_not_gt
    intro hh
    exact output_unmarked X s (by norm_num) hfar
      ((ht _ (hB ▸ r.2.property)).2 hh)
  have hm := output_mask X s hR hu hg hc hM hB ht r.2.val hfar
  unfold EnergyData.ζ EnergyData.Long EnergyData.X'
  simp [activeData, StepOn.quad, StepOn.energyIn, not_lt.mpr hshort, hm]


private theorem zw_eq (hc : X.T.IsCoarse X.g X.T')
    (hz : ∀ r : Fin 2 × X.T'.bondsIn s.B,
      ¬ X.Near s.m 1 (outPlace X r.2.val) →
      (activeData X s A).ζ r = (X.quad s.B s.q s.V).ζ r)
    (ρ : (Fin 2 × X.edges s.B) ⊕ s.B)
    (hf : ¬ X.Near s.m 2 (fineRowPlace X (Sum.map (Prod.map id Subtype.val) Subtype.val ρ))) :
    (activeData X s A).zw ρ = (X.quad s.B s.q s.V).zw ρ := by
  unfold EnergyData.zw
  apply sum_congr rfl
  intro r _
  change X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1,r.2) •
      (activeData X s A).ζ r =
    X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1,r.2) •
      (X.quad s.B s.q s.V).ζ r
  by_cases h : X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1,r.2) = 0
  · simp [h]
  · rw [hz r ((M_far X s hc h (t := 1)).1 (by norm_num; exact hf))]

private theorem nz_eq (hc : X.T.IsCoarse X.g X.T')
    (hz : ∀ r : Fin 2 × X.T'.bondsIn s.B,
      ¬ X.Near s.m 1 (outPlace X r.2.val) →
      (activeData X s A).ζ r = (X.quad s.B s.q s.V).ζ r)
    (ρ : (Fin 2 × X.T'.bondsIn s.B) ⊕ X.T'.plaquettesIn s.B)
    (hf : ¬ X.Near s.m 2 (coarseRowPlace X (Sum.map (Prod.map id Subtype.val) Subtype.val ρ))) :
    (activeData X s A).Nζ ρ = (X.quad s.B s.q s.V).Nζ ρ := by
  unfold EnergyData.Nζ
  apply sum_congr rfl
  intro r _
  change X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1,r.2) •
      (activeData X s A).ζ r =
    X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1,r.2) •
      (X.quad s.B s.q s.V).ζ r
  by_cases h : X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1,r.2) = 0
  · simp [h]
  · rw [hz r ((N_far X s hc h (t := 1)).1 (by norm_num; exact hf))]

private theorem fine_F (hc : X.T.IsCoarse X.g X.T') (hc₀ : 0 ≤ X.S.c₀)
    (hz : ∀ r : Fin 2 × X.T'.bondsIn s.B,
      ¬ X.Near s.m 1 (outPlace X r.2.val) →
      (activeData X s A).ζ r = (X.quad s.B s.q s.V).ζ r)
    (e : X.edges s.B) (hshort : ‖X.T.diff s.q e‖ ≤ X.u)
    (hm : X.T.mask X.S.rStar X.u s.q e = 1)
    (hf : ¬ X.Near s.m 5 (X.T.bondPlace e)) :
    (activeData X s A).F e = ∑ i : Fin 2, ‖X.phys s.B s.q s.V (Sum.inl (i,e))‖ ^ 2 / 2 := by
  let D := activeData X s A
  let Q := X.quad s.B s.q s.V
  have hzw (i : Fin 2) : D.zw (Sum.inl (i,e)) = Q.zw (Sum.inl (i,e)) :=
    zw_eq X s A hc hz _ (fun h => hf (near_mono X s (by norm_num) _ h))
  have hx (i : Fin 2) : D.X (i,e) = Q.X (i,e) := rfl
  have hp (i : Fin 2) :
      X.phys s.B s.q s.V (Sum.inl (i,e)) = D.X (i,e) - D.zw (Sum.inl (i,e)) := by
    simp [StepOn.phys, e.property, hx i, hzw i, Q]
  change D.F e = _
  rw [EnergyData.F]
  simp_rw [hp, norm_sub_sq_real, real_inner_comm (D.X _) (D.zw _)]
  have hsur : surrogate D.c₀ D.d D.u ‖D.grad e‖ = D.c₀ * ‖D.grad e‖ ^ 2 / 2 :=
    ite_eq_left hshort
  have hm' : D.mask e = 1 := hm
  rw [hsur, hm', one_mul]
  have hx0 : ‖D.X (0,e)‖ ^ 2 = D.c₀ * ‖D.grad e‖ ^ 2 := by
    rw [EnergyData.X, ite_eq_left rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (show 0 ≤ D.c₀ from hc₀)]
  simp only [Fin.sum_univ_two, hx0]
  ring

private theorem block_B (hc : X.T.IsCoarse X.g X.T')
    (hz : ∀ r : Fin 2 × X.T'.bondsIn s.B,
      ¬ X.Near s.m 1 (outPlace X r.2.val) →
      (activeData X s A).ζ r = (X.quad s.B s.q s.V).ζ r)
    (Y : s.B) (hA : A Y = none)
    (hf : ¬ X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y))) :
    (activeData X s A).B Y = ‖X.phys s.B s.q s.V (Sum.inr Y)‖ ^ 2 / 2 := by
  have hzw := zw_eq X s A hc hz (Sum.inr Y) (fun h => hf (near_mono X s (by norm_num) _ h))
  have ho : (activeData X s A).obs Y = (X.quad s.B s.q s.V).obs Y := by
    simp [activeData, StepOn.quad, StepOn.energyIn, StepOn.chosen, hA]
  rw [EnergyData.B, hzw, ho]
  simp [StepOn.phys, Y.property]

private theorem bond_U (hc : X.T.IsCoarse X.g X.T')
    (hz : ∀ r : Fin 2 × X.T'.bondsIn s.B,
      ¬ X.Near s.m 1 (outPlace X r.2.val) →
      (activeData X s A).ζ r = (X.quad s.B s.q s.V).ζ r)
    (hA : ∀ Y : s.B, ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift Y)) → A Y = none)
    (f : X.T'.bondsIn s.B) (hf : ¬ X.Near s.m 5 (outPlace X f.val)) :
    (activeData X s A).U f = (X.quad s.B s.q s.V).U f := by
  let D := activeData X s A
  let Q := X.quad s.B s.q s.V
  unfold EnergyData.U
  apply sum_congr rfl
  intro i _
  rw [hz (i,f) (fun h => hf (near_mono X s (by norm_num) _ h))]
  have hobs : (∑ Y, D.isoM (Sum.inr Y) (i,f) • D.obs Y) =
      ∑ Y, Q.isoM (Sum.inr Y) (i,f) • Q.obs Y := by
    apply sum_congr rfl
    intro Y _
    change X.ker.isoM (Sum.inr Y.val) (i,f.val) • D.obs Y =
      X.ker.isoM (Sum.inr Y.val) (i,f.val) • Q.obs Y
    by_cases h : X.ker.isoM (Sum.inr Y.val) (i,f.val) = 0
    · simp [h]
    · have ha := hA Y ((M_far X s hc h (t := 4)).2 (by norm_num; exact hf))
      simp [D, Q, activeData, StepOn.quad, StepOn.energyIn, StepOn.chosen, ha]
  change inner ℝ (Q.ζ (i,f)) (_ + (∑ Y, D.isoM (Sum.inr Y) (i,f) • D.obs Y) - _) = _
  rw [hobs]
  rfl

private theorem bond_Z (hc : X.T.IsCoarse X.g X.T')
    (hz : ∀ r : Fin 2 × X.T'.bondsIn s.B,
      ¬ X.Near s.m 1 (outPlace X r.2.val) →
      (activeData X s A).ζ r = (X.quad s.B s.q s.V).ζ r)
    (f : X.T'.bondsIn s.B) (hf : ¬ X.Near s.m 5 (outPlace X f.val)) :
    (activeData X s A).Z f = (X.quad s.B s.q s.V).Z f := by
  let D := activeData X s A
  let Q := X.quad s.B s.q s.V
  unfold EnergyData.Z
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hz (i,f) (fun h => hf (near_mono X s (by norm_num) _ h))]
  have hM : (∑ ρ, D.isoM ρ (i,f) • D.zw ρ) =
      ∑ ρ, Q.isoM ρ (i,f) • Q.zw ρ := by
    apply sum_congr rfl
    intro ρ _
    let r := Sum.map (Prod.map id Subtype.val) Subtype.val ρ
    change X.ker.isoM r (i,f.val) • D.zw ρ = X.ker.isoM r (i,f.val) • Q.zw ρ
    by_cases h : X.ker.isoM r (i,f.val) = 0
    · simp [h]
    · rw [zw_eq X s A hc hz ρ (fun hn =>
        ((M_far X s hc h (t := 4)).2 (by norm_num; exact hf)) (near_mono X s (by norm_num) _ hn))]
  have hN : (∑ ρ, D.isoN ρ (i,f) • D.Nζ ρ) =
      ∑ ρ, Q.isoN ρ (i,f) • Q.Nζ ρ := by
    apply sum_congr rfl
    intro ρ _
    let r := Sum.map (Prod.map id Subtype.val) Subtype.val ρ
    change X.ker.isoN r (i,f.val) • D.Nζ ρ = X.ker.isoN r (i,f.val) • Q.Nζ ρ
    by_cases h : X.ker.isoN r (i,f.val) = 0
    · simp [h]
    · rw [nz_eq X s A hc hz ρ (fun hn =>
        ((N_far X s hc h (t := 4)).2 (by norm_num; exact hf)) (near_mono X s (by norm_num) _ hn))]
  rw [hM, hN]


private theorem bond_branch [Fintype G'] (hc : X.T.IsCoarse X.g X.T')
    (hreg : s.B = Finset.univ) (ht : X.IsTested s Finset.univ)
    (hz : ∀ r : Fin 2 × X.T'.bondsIn s.B,
      ¬ X.Near s.m 1 (outPlace X r.2.val) →
      (activeData X s A).ζ r = (X.quad s.B s.q s.V).ζ r)
    (hA : ∀ Y : s.B, ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift Y)) → A Y = none)
    (f : X.T'.bondsIn s.B) (hf : ¬ X.Near s.m 5 (outPlace X f.val)) :
    (activeData X s A).C f + (activeData X s A).U f + (activeData X s A).Z f +
      (∑ i, (activeData X s A).N (Sum.inl (i,f))) =
      (X.quad s.B s.q s.V).U f + (X.quad s.B s.q s.V).Z f +
        ∑ i, (X.quad s.B s.q s.V).N (Sum.inl (i,f)) := by
  let D := activeData X s A
  let Q := X.quad s.B s.q s.V
  have hshort : ¬ X.u' < ‖X.T'.diff s.V f‖ := fun h =>
    output_unmarked X s (t := 5) (by norm_num) hf
      ((ht _ (hreg ▸ f.property)).2 h)
  have hC : D.C f = 0 := by
    unfold EnergyData.C
    have hl : ¬ D.Long f := fun h => hshort h.2
    exact ite_eq_right hl
  have hN (i : Fin 2) : D.N (Sum.inl (i,f)) = Q.N (Sum.inl (i,f)) := by
    have hnear : ¬ X.Near s.m 2 (outPlace X f.val) :=
      fun h => hf (near_mono X s (t := 2) (t' := 5) (by norm_num) _ h)
    have hn := nz_eq X s A hc hz (Sum.inl (i,f)) hnear
    exact congrArg (fun z : Amb n => ‖z‖ ^ 2 / 2) hn
  change D.C f + D.U f + D.Z f + (∑ i, D.N (Sum.inl (i,f))) = _
  rw [hC, zero_add, bond_U X s A hc hz hA f hf, bond_Z X s A hc hz f hf]
  simp_rw [hN]
  rfl

theorem branch_equalities [Fintype G] [Fintype G']
    (hc₀ : 0 ≤ X.S.c₀) (hu : 0 < X.u) (hu' : 0 < X.u') (hR : 0 < X.S.rStar)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : X.S.rStar * Real.log (2 / X.u) ≤ X.M)
    (hM' : (X.g.side : ℝ) * (X.S.rStar * Real.log (2 / X.u')) ≤ X.M)
    (he : X.edges s.B = Finset.univ) {act : Finset (EdgeOf G)}
    (hact : X.IsActive s act A)
    (hA : ∀ Y : s.B, ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift Y)) → A Y = none) :
    (∀ e : X.edges s.B, ¬ X.Near s.m 5 (X.T.bondPlace e) →
      (activeData X s A).F e = ∑ i : Fin 2, ‖X.phys s.B s.q s.V (Sum.inl (i,e))‖ ^ 2 / 2) ∧
    (∀ Y : s.B, ¬ X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)) →
      (activeData X s A).B Y = ‖X.phys s.B s.q s.V (Sum.inr Y)‖ ^ 2 / 2) ∧
    (∀ f : X.T'.bondsIn s.B,
      ¬ X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2)) →
      (activeData X s A).C f + (activeData X s A).U f + (activeData X s A).Z f +
        (∑ i, (activeData X s A).N (Sum.inl (i,f))) =
      (X.quad s.B s.q s.V).U f + (X.quad s.B s.q s.V).Z f +
        ∑ i, (X.quad s.B s.q s.V).N (Sum.inl (i,f))) ∧
    (∀ Y : X.T'.plaquettesIn s.B,
      ¬ X.Near s.m 5 (X.g.plaquettePlace (X.T'.lift Y)) →
      (activeData X s A).N (Sum.inr Y) = (X.quad s.B s.q s.V).N (Sum.inr Y)) := by
  have hz := zeta_eq X s A hu' hR hg hc hM' hact.region hact.outs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e hf
    have hshort := fine_short X s hu hact.tests e.property
      (fine_unmarked X s (by norm_num) hf)
    exact fine_F X s A hc hc₀ hz e (hshort.trans (by linarith))
      (fine_mask X s hu hR hM he hact.tests e hf) hf
  · intro Y hf
    exact block_B X s A hc hz Y (hA Y (fun h => hf (near_mono X s (by norm_num) _ h))) hf
  · exact bond_branch X s A hc hact.region hact.outs hz hA
  · intro Y hf
    have hnear : ¬ X.Near s.m 2 (X.g.plaquettePlace (X.T'.lift Y)) :=
      fun h => hf (near_mono X s (t := 2) (t' := 5) (by norm_num) _ h)
    have hn := nz_eq X s A hc hz (Sum.inr Y) hnear
    exact congrArg (fun z : Amb n => ‖z‖ ^ 2 / 2) hn

end SigmaModel.KineticExponentIdentity


