module

public import SigmaModel.Proofs.Exp.Invariant.MeasurableFields

/-!
# WeightInvariant: measurability of the energy and the affine fields (L1749–L1750)
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.ExpInvariant

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')

section Energy

variable (B : Finset G') (clip : Bool) {q : Ω → Config G n} {V : Ω → Config G' n}
    {a : Ω → G' → Amb n}

local notation "D" => (fun p => X.energyIn B clip (q p) (V p) (a p))

@[fun_prop] theorem measurable_energy_X (hq : Measurable q) (r : Fin 2 × X.edges B) :
    Measurable (fun p => (D p).X r) := by
  unfold EnergyData.X
  by_cases hr : r.1 = 0
  · simp only [hr, ite_true, StepOn.energyIn]
    fun_prop
  · simp only [hr, ite_false, StepOn.energyIn]
    exact Finset.measurable_sum _ fun f _ =>
      (measurable_const (a := X.ker.root r.2 f)).smul (measurable_diff X.T hq f)

@[fun_prop] theorem measurable_energy_X' (hV : Measurable V) (r : Fin 2 × X.T'.bondsIn B) :
    Measurable (fun p => (D p).X' r) := by
  unfold EnergyData.X'
  by_cases hr : r.1 = 0
  · simp only [hr, ite_true, StepOn.energyIn]
    fun_prop
  · simp only [hr, ite_false, StepOn.energyIn]
    exact Finset.measurable_sum _ fun f _ =>
      (measurable_const (a := X.ker.root' r.2 f)).smul (measurable_diff X.T' hV f)

@[fun_prop] theorem measurable_energy_obs (hV : Measurable V) (ha : Measurable a) (Y : B) :
    Measurable (fun p => (D p).obs Y) :=
  (measurable_spin hV Y).sub ((measurable_pi_apply _).comp ha)

theorem measurable_energy_long (hV : Measurable V) (f : X.T'.bondsIn B) :
    MeasurableSet {p | (D p).Long f} := by
  cases clip
  · simp [EnergyData.Long, StepOn.energyIn]
  · simpa [EnergyData.Long, StepOn.energyIn] using
      measurableSet_lt (measurable_const (a := X.u')) (measurable_diff X.T' hV f).norm

@[fun_prop] theorem measurable_energy_zeta (hV : Measurable V)
    (r : Fin 2 × X.T'.bondsIn B) : Measurable (fun p => (D p).ζ r) := by
  classical
  unfold EnergyData.ζ
  by_cases hr : r.1 = 0
  · simp only [hr, ite_true]
    refine Measurable.smul (f := fun _ : Ω => √X.S.c₀) measurable_const ?_
    apply Measurable.ite (measurable_energy_long X B clip (q := q) (a := a) hV r.2)
    · simp only [StepOn.energyIn]
      fun_prop
    · exact measurable_diff X.T' hV r.2
  · simp only [hr, ite_false]
    refine Measurable.smul (f := fun p => (D p).mask' r.2) ?_
      (measurable_energy_X' X B clip (q := q) (a := a) hV r)
    cases clip
    · exact measurable_const
    · exact measurable_mask X.T' X.S.rStar X.u' hV r.2

private theorem measurable_isoM (r : (Fin 2 × X.edges B) ⊕ B)
    (f : Fin 2 × X.T'.bondsIn B) : Measurable (fun p => (D p).isoM r f) := by
  exact measurable_const (a :=
    X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val r) (f.1, f.2))

private theorem measurable_isoN (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B)
    (f : Fin 2 × X.T'.bondsIn B) : Measurable (fun p => (D p).isoN r f) := by
  exact measurable_const (a :=
    X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val r) (f.1, f.2))

@[fun_prop] theorem measurable_energy_zw (hV : Measurable V)
    (r : (Fin 2 × X.edges B) ⊕ B) : Measurable (fun p => (D p).zw r) := by
  unfold EnergyData.zw
  exact Finset.measurable_sum _ fun f _ =>
    (measurable_isoM X B clip (q := q) (V := V) (a := a) r f).smul
      (measurable_energy_zeta X B clip (q := q) (a := a) hV f)

@[fun_prop] theorem measurable_energy_Nz (hV : Measurable V)
    (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) :
    Measurable (fun p => (D p).Nζ r) := by
  unfold EnergyData.Nζ
  exact Finset.measurable_sum _ fun f _ =>
    (measurable_isoN X B clip (q := q) (V := V) (a := a) r f).smul
      (measurable_energy_zeta X B clip (q := q) (a := a) hV f)

theorem measurable_surrogate (c d u : ℝ) {z : Ω → ℝ} (hz : Measurable z) :
    Measurable (fun p => surrogate c d u (z p)) := by
  unfold surrogate
  exact Measurable.ite (measurableSet_le hz measurable_const) (by fun_prop) (by fun_prop)

theorem measurable_energy_F (hq : Measurable q) (hV : Measurable V)
    (e : X.edges B) : Measurable (fun p => (D p).F e) := by
  unfold EnergyData.F
  apply Measurable.add
  · apply Measurable.sub
    · apply Measurable.add
      · exact measurable_surrogate _ _ _ (measurable_diff X.T hq e).norm
      · exact (measurable_mask X.T X.S.rStar X.u hq e).mul
          (((measurable_energy_X X B clip (V := V) (a := a) hq (1,e)).norm.pow_const 2).div_const 2)
    · exact Finset.measurable_sum _ fun i _ =>
        measurable_inner (measurable_energy_zw X B clip (q := q) (a := a) hV _)
          (measurable_energy_X X B clip (V := V) (a := a) hq _)
  · exact (Finset.measurable_sum _ fun i _ =>
      (measurable_energy_zw X B clip (q := q) (a := a) hV
        (Sum.inl (i,e))).norm.pow_const 2).div_const 2

theorem measurable_energy_B (hV : Measurable V) (ha : Measurable a) (Y : B) :
    Measurable (fun p => (D p).B Y) := by
  unfold EnergyData.B
  exact (((measurable_energy_obs X B clip (q := q) hV ha Y).sub
    (measurable_energy_zw X B clip (q := q) (a := a) hV _)).norm.pow_const 2).div_const 2

theorem measurable_energy_C (hV : Measurable V) (f : X.T'.bondsIn B) :
    Measurable (fun p => (D p).C f) := by
  unfold EnergyData.C
  apply Measurable.ite (measurable_energy_long X B clip (q := q) (a := a) hV f) _
    measurable_const
  simp only [StepOn.energyIn]
  fun_prop

theorem measurable_energy_N (hV : Measurable V)
    (r : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) :
    Measurable (fun p => (D p).N r) :=
  ((measurable_energy_Nz X B clip (q := q) (a := a) hV r).norm.pow_const 2).div_const 2

theorem measurable_energy_U (hq : Measurable q) (hV : Measurable V) (ha : Measurable a)
    (f : X.T'.bondsIn B) : Measurable (fun p => (D p).U f) := by
  unfold EnergyData.U
  apply Finset.measurable_sum
  intro i _
  apply measurable_inner (measurable_energy_zeta X B clip (q := q) (a := a) hV _)
  apply Measurable.sub _ (measurable_energy_X' X B clip (q := q) (a := a) hV _)
  apply Measurable.add
  · exact Finset.measurable_sum _ fun r _ =>
      (measurable_isoM X B clip (q := q) (V := V) (a := a) (Sum.inl r) (i,f)).smul
      (measurable_energy_X X B clip (V := V) (a := a) hq r)
  · exact Finset.measurable_sum _ fun Y _ =>
      (measurable_isoM X B clip (q := q) (V := V) (a := a) (Sum.inr Y) (i,f)).smul
      (measurable_energy_obs X B clip (q := q) hV ha Y)

theorem measurable_energy_Z (hV : Measurable V) (f : X.T'.bondsIn B) :
    Measurable (fun p => (D p).Z f) := by
  unfold EnergyData.Z
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  apply measurable_inner (measurable_energy_zeta X B clip (q := q) (a := a) hV _)
  apply Measurable.sub
  · apply Measurable.sub (measurable_energy_zeta X B clip (q := q) (a := a) hV _)
    exact Finset.measurable_sum _ fun r _ =>
      (measurable_isoM X B clip (q := q) (V := V) (a := a) r (i,f)).smul
      (measurable_energy_zw X B clip (q := q) (a := a) hV r)
  · exact Finset.measurable_sum _ fun r _ =>
      (measurable_isoN X B clip (q := q) (V := V) (a := a) r (i,f)).smul
      (measurable_energy_Nz X B clip (q := q) (a := a) hV r)

end Energy

variable {V : Ω → Config G' n} {q : Ω → Config G n}
variable (B : Finset G') (m : Finset (Mark G G'))

@[fun_prop] theorem measurable_phys (hq : Measurable q) (hV : Measurable V)
    (r : RowOf G ⊕ G') : Measurable (fun p => X.phys B (q p) (V p) r) := by
  classical
  let a (p : Ω) := X.chosen (fun _ => none) (q p)
  have ha : Measurable a := Measurable.of_eval fun Y => measurable_chosen X _ hq Y
  rcases r with ⟨i,e⟩ | Y
  · by_cases he : e ∈ X.edges B
    · simp only [StepOn.phys, he, dite_true, StepOn.quad]
      exact (measurable_energy_X X B false (V := V) (a := a) hq _).sub
        (measurable_energy_zw X B false (q := q) (a := a) hV _)
    · simp [StepOn.phys, he]
  · by_cases he : Y ∈ B
    · simp only [StepOn.phys, he, dite_true, StepOn.quad]
      exact (measurable_energy_obs X B false (q := q) hV ha _).sub
        (measurable_energy_zw X B false (q := q) (a := a) hV _)
    · simp [StepOn.phys, he]

@[fun_prop] theorem measurable_affine (hq : Measurable q) (hV : Measurable V)
    (r : RowOf G ⊕ G') : Measurable (fun p => X.affine ⟨B,m,V p,q p⟩ r) := by
  unfold StepOn.affine
  dsimp only
  apply Measurable.add
  · exact measurable_phys X B (Measurable.of_eval fun x =>
      measurable_parent X hV x) hV r
  · apply Finset.measurable_sum
    intro x _
    exact (measurable_const.mul (measurable_cutA X (measurable_turnSq X hV hq x))).smul
      (measurable_coord X hV hq x)

@[fun_prop] theorem measurable_mu (hq : Measurable q) (hV : Measurable V) (x : G) :
    Measurable (fun p => X.mu ⟨B,m,V p,q p⟩ x) := by
  classical
  by_cases hx : x ∈ X.free B m
  · simp only [StepOn.mu, hx, dite_true, tangentMean]
    apply Measurable.neg
    apply measurable_tang ((measurable_subtype_coe).comp (measurable_parent X hV x))
    refine Finset.measurable_sum (Finset.univ : Finset (X.free B m)) ?_
    intro y _
    refine Measurable.const_smul ?_ (X.matC B m ⟨x,hx⟩ y)
    apply measurable_tang ((measurable_subtype_coe).comp (measurable_parent X hV y))
    exact Finset.measurable_sum (Finset.univ : Finset (X.rows B m)) fun r _ =>
      (measurable_affine X B m hq hV r).const_smul (X.matD B m r y)
  · simp [StepOn.mu, hx]

@[fun_prop] theorem measurable_affineAt (hq : Measurable q) (hV : Measurable V)
    {z : Ω → G → Amb n} (hz : Measurable z) (r : RowOf G ⊕ G') :
    Measurable (fun p => X.affineAt ⟨B,m,V p,q p⟩ (z p) r) := by
  have hm : Measurable (fun p => ∑ x ∈ X.free B m, X.rowK r x • z p x) :=
    Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp hz).const_smul (X.rowK r x)
  exact hm.add (measurable_affine X B m hq hV r)

end SigmaModel.ExpInvariant


