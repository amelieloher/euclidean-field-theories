module

public import SigmaModel.Proofs.Step.Exact.EnergyRows
public import SigmaModel.Proofs.Step.Exact.EnergySeries
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! The affine coefficient of the coarse quadratic energy is one (L1964). -/

public section

namespace SigmaModel.ExactMatch

open Classical FormalContraction ObsFold ObsEnergy ObsTorus

private theorem bond_sum (I : FormalInput Lattice Lattice) (hT : I.coarse = Periods.plane)
    (F : RowOf Lattice → Gram Lattice Lattice) :
    gramSum (fun r => I.bondWeight 0 r • F r) =
      (1/2 : ℝ) • ∑ p : Fin 2 × Fin 2,
        (F (p.1,(0,p.2)) + F (p.1,(-unitStep p.2,p.2))) := by
  classical
  ext m
  let e : (Fin 2 × Fin 2) × Lattice ≃ RowOf Lattice :=
    ⟨fun p => (p.1.1,(p.2,p.1.2)), fun r => ((r.1,r.2.2),r.2.1),
      fun _ => rfl, fun _ => rfl⟩
  let f (r : RowOf Lattice) := I.bondWeight 0 r * MvPowerSeries.coeff m (F r)
  have h (p : Fin 2 × Fin 2) (x : Lattice) : f (e (p,x)) =
      ((if x = 0 then (1/2 : ℝ) else 0) +
        if x = -unitStep p.2 then (1/2 : ℝ) else 0) * MvPowerSeries.coeff m (F (e (p,x))) := by
    simp only [f, e, Equiv.coe_fn_mk, FormalInput.bondWeight, coarseEndWeight, hT,
      Periods.tip, Periods.step, Periods.plane, AddMonoidHom.id_apply]
    have he : x + unitStep p.2 = 0 ↔ x = -unitStep p.2 := by rw [eq_neg_iff_add_eq_zero]
    by_cases h0 : x = 0 <;> by_cases h1 : x = -unitStep p.2 <;>
      simp [he, h0, h1]
    all_goals split_ifs <;> norm_num
  have hsum (p : Fin 2 × Fin 2) : Summable (fun x => f (e (p,x))) := by
    apply summable_of_ne_finset_zero (s := {0,-unitStep p.2})
    intro x hx
    have hne : x ≠ 0 ∧ x ≠ -unitStep p.2 := by simpa using hx
    simp [h, hne.1, hne.2]
  have hs : Summable (f ∘ e) := (summable_prod_of_nonneg
    (f := fun p : (Fin 2 × Fin 2) × Lattice => |f (e p)|) (fun _ => abs_nonneg _)).mpr
      ⟨fun p => (hsum p).abs, Summable.of_finite⟩ |>.of_abs
  simp only [coeff_gramSum, MvPowerSeries.coeff_smul, map_sum, map_add]
  change (∑' r, f r) = _
  rw [← e.tsum_eq]
  change (∑' p, (f ∘ e) p) = _
  rw [hs.tsum_prod, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [tsum_eq_sum (s := {0,-unitStep p.2})]
  · have hp : (0 : Lattice) ≠ -unitStep p.2 := by
      intro he
      have he' : unitStep p.2 = 0 := by simpa using (congrArg Neg.neg he).symm
      have hh := unit_length p.2
      rw [he'] at hh
      simp [euclNorm] at hh
    rw [Finset.sum_pair hp]
    simp only [Function.comp_apply, h, ite_true, hp, Ne.symm hp, ite_false, add_zero, zero_add]
    simp only [e, Equiv.coe_fn_mk, mul_add]
  · intro x hx
    have hne : x ≠ 0 ∧ x ≠ -unitStep p.2 := by simpa using hx
    simp [Function.comp_apply, h, hne.1, hne.2]

theorem plane_energy_facts {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') (n : ℕ) (a : PolyCoef) :
    let I := formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
    affineCoef (I.energyCoef 2) = 1 ∧ OuterHom 1 (I.energyCoef 2) ∧
      OuterHom 2 (I.energyCoef 4) ∧ ∀ j ∈ ({0,1,3,5} : Finset ℕ), I.energyCoef j = 0 := by
  let I := formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
  let D := rowKer unitStep 𝒞.c₀ (edgeKer ε')
  have he : I.rows' = D := by
    change rowKer Periods.plane.step 𝒞.c₀ (O.fold Periods.plane Periods.plane).root' = D
    rw [StepOps.fold_plane, h.regular.step.2.2.2.2]
    rfl
  have hB := h.regular.bounded.root'
  rw [h.regular.step.2.2.2.2] at hB
  have hE : AbsBound (edgeKer ε') := AbsBound.of_weighted h.valid.c_pos.le
    (fun _ _ => Real.sqrt_nonneg _) hB
  have hBnonneg : 0 ≤ 𝒞.B := h.valid.B_pos.le
  have hw (r : RowOf Lattice) : RowSummable (latticeWeight 0) (D r) :=
    row_weighted h.valid.c_pos hBnonneg hB r
  have hm (r : RowOf Lattice) : ∑' Y, I.rows' r Y = 0 := by
    rw [he]
    exact row_mass hE r
  refine ⟨?_, energy_hom I hm⟩
  rw [energy_two I hm, he, bond_sum I rfl, affine_smul, affine_smul]
  let W := polyLegWeight 0
  let F (p : Fin 2 × Fin 2) := dotSeries (D (p.1,(0,p.2))) (D (p.1,(0,p.2)))
  let G (p : Fin 2 × Fin 2) :=
    dotSeries (D (p.1,(-unitStep p.2,p.2))) (D (p.1,(-unitStep p.2,p.2)))
  have hF (p : Fin 2 × Fin 2) := norm_dot W (polyLegWeight_pos _) (hw _) (hw _)
    (f := D (p.1,(0,p.2))) (g := D (p.1,(0,p.2)))
  have hG (p : Fin 2 × Fin 2) := norm_dot W (polyLegWeight_pos _) (hw _) (hw _)
    (f := D (p.1,(-unitStep p.2,p.2))) (g := D (p.1,(-unitStep p.2,p.2)))
  change (1/2 : ℝ) * ((1/2 : ℝ) * affineCoef (∑ p, (F p + G p))) = 1
  rw [affine_norm_sum (by norm_num : 0 ≤ (0 : ℝ)) Finset.univ
    (fun p _ => norm_add (hF p) (hG p))]
  have hmom (p : Fin 2 × Fin 2) (i : Fin 2) :
      moment (D (p.1,(-unitStep p.2,p.2))) i = moment (D (p.1,(0,p.2))) i := by
    have hh : D (p.1,(-unitStep p.2,p.2)) =
        fun y => D (p.1,(0,p.2)) (y - -unitStep p.2) :=
      funext fun y => row_translation _ _ _ _ _ _
    rw [hh, moment_translate (hw _) (row_mass hE _) _ _]
  have hval (p : Fin 2 × Fin 2) :
      affineCoef (F p + G p) = 2 *
        ((moment (D (p.1,(0,p.2))) 0)^2 + (moment (D (p.1,(0,p.2))) 1)^2) := by
    rw [affine_norm_add (by norm_num : 0 ≤ (0 : ℝ)) (hF p) (hG p)]
    rw [affine_dotSeries (by norm_num : 0 ≤ (0 : ℝ)) (hw _) (hw _),
      affine_dotSeries (by norm_num : 0 ≤ (0 : ℝ)) (hw _) (hw _), hmom p 0, hmom p 1]
    ring
  change (1/2 : ℝ) * ((1/2 : ℝ) * ∑ p, affineCoef (F p + G p)) = 1
  rw [Finset.sum_congr rfl (fun p _ => hval p), ← Finset.mul_sum]
  have hc₀ : 0 ≤ 𝒞.c₀ := by linarith [h.valid.d_pos, h.valid.d_lt]
  have htrace := row_trace_normalized hc₀ h.regular.form' h.regular.root'
    hE (fun i μ => hw (i,(0,μ)))
  linarith

end SigmaModel.ExactMatch
