module

public import SigmaModel.Proofs.Drift.TorusMatch.EnergyPath
import all SigmaModel.Proofs.Drift.TorusMatch.Approximation
import all SigmaModel.Proofs.Drift.TorusMatch.SpatialMatch
import SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Step.LowExpansion.OriginSupports
import all SigmaModel.Proofs.Drift.TorusMatch.PeriodicFields
import SigmaModel.Proofs.Step.FormalBounds.Assembly
import SigmaModel.Proofs.Step.FormalBounds.Parts

/-!
# Exact folding of kinetic Taylor coefficients, L2219–2224 and L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter ObsTorus ObsTorus.PeriodQuotient LowExpansionAux
open FormalContraction FormalBoundsEstimates
open scoped Topology

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
variable {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
variable {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ}
variable {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}

private theorem energy_cut_comparison
    (hO : O.IsAdapted 𝒞 g sym κ C ε ε') (hsym : sym.Nonempty)
    (n : ℕ) :
    ∃ q E c : ℝ, 0 < q ∧ 0 < E ∧ 0 < c ∧
      ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (T : Periods A) (T' : Periods B),
        T.IsCoarse g T' → ∀ R : ℝ, 0 ≤ R → ∀ y : B, ∀ j ≤ 6,
        let I := formalInput n 𝒞.c₀ sym g O 0 T T'
        let J := formalInput n 𝒞.c₀ sym g (cutOps g Periods.plane Periods.plane O R) 0 T T'
        (PowerSeries.coeff j (I.energyAt y)).NormLe (anchorWeight g T T' q y) E ∧
        (PowerSeries.coeff j (I.energyAt y - J.energyAt y)).NormLe
          (anchorWeight g T T' q y) (E*Real.exp (-c*R)) := by
  obtain ⟨r,D,hr,hD⟩ := StepSymmetry.regular_small hO
  let B := max 1 D
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hS := bound_mono_ops hD (le_max_right 1 D)
  obtain ⟨q,K,hq,hK,hbound⟩ := FormalBounds.proof n g.side 𝒞.c₀ (r/2) B
    (fun _ => 1) (by positivity) (fun _ => by norm_num)
  let E := K*B
  refine ⟨q,E,r/2,hq,mul_pos hK hB,by positivity,?_⟩
  intro A B' _ _ T T' hTT' R hR y j hj
  let O' := cutOps g Periods.plane Periods.plane O R
  let δ := Real.exp (-(r/2)*R)*B
  have hInv := regular_foldInvariant hO.valid hO.regular T T' hTT'
  have hInv' := cutOps_invariant hO.regular.grid.lawful T T' hTT' hInv R
  have hf := fold_smallOn hO.regular.grid.lawful T T' hTT' hInv hr.le hS
  have hf' := fold_smallOn hO.regular.grid.lawful T T' hTT' hInv' hr.le (cutOps_small hS R)
  have hd := folded_cut_tail hO.regular.grid.lawful T T' hTT' hInv hr.le hS R
  have hbox := box_mono (box_zero (fun _ => (1:ℝ))) (fun _ _ => hB.le)
  have h := hbound g sym hO.regular.grid.lawful rfl hsym A B' T T' hTT' (O.fold T T') 0
    (smallOn_rate hf (by linarith : r/2 ≤ r)) hbox
  have h' := h.2.2 (O'.fold T T') 0 δ (by positivity)
    (smallOn_rate hf' (by linarith : r/2 ≤ r)) hbox hd (by
      rw [sub_self]
      exact box_mono (box_zero _) (fun _ _ => by positivity)) y
  refine ⟨normLe_mono ((h.2.1 y).2.2.2.2.1 j hj) ?_,?_⟩
  · exact le_mul_of_one_le_right hK.le (le_max_left _ _)
  · rw [show E*Real.exp (-(r/2)*R) = K*δ by dsimp [E,δ]; ring]
    exact h'.2.2.2.2 j hj

private theorem cut_energy_fold (hO : O.IsAdapted 𝒞 g sym κ C ε ε')
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U) (n : ℕ)
    (φ : Leg X Y → Amb n) (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (.out y)) = 0)
    (y : Lattice) (j : ℕ) (hj : j ≤ 6) (i : ℕ) :
    let P := fineSites T U hO.regular.grid.lawful hTU
    let Q := coarseSites U
    let I' : FormalInput Lattice Lattice :=
      ⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O i,𝒞.c₀,sym,0⟩
    let J' := formalInput n 𝒞.c₀ sym g (cutOps g Periods.plane Periods.plane O i) 0 T U
    (PowerSeries.coeff j (I'.energyAt y)).eval (pullLegs P Q φ) =
      (PowerSeries.coeff j (J'.energyAt (U.proj y))).eval φ := by
  let P := fineSites T U hO.regular.grid.lawful hTU
  let Q := coarseSites U
  let I' (i : ℕ) : FormalInput Lattice Lattice :=
    ⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O i,𝒞.c₀,sym,0⟩
  let J' (i : ℕ) := formalInput n 𝒞.c₀ sym g
    (cutOps g Periods.plane Periods.plane O i) 0 T U
  change (PowerSeries.coeff j ((I' i).energyAt y)).eval (pullLegs P Q φ) =
    (PowerSeries.coeff j ((J' i).energyAt (U.proj y))).eval φ
  obtain ⟨r,B,hr,hB⟩ := StepSymmetry.regular_small hO
  have hInv := regular_foldInvariant hO.valid hO.regular T U hTU
  let O' := cutOps g Periods.plane Periods.plane O i
  have hD := input_fold_data g hO.regular.grid.lawful O' n 𝒞.c₀ sym 0 T U hTU
    (cutOps_invariant hO.regular.grid.lawful T U hTU hInv i) hr.le (cutOps_small hB i)
  have hW := origin_fold_data g hO.regular.grid.lawful O' n 𝒞.c₀ sym 0 T U hTU
  have hi := path_energy_taylor_of_stencils (I' i) (pullLegs P Q φ)
    (cut_field_stencils g hO.regular.grid.lawful O n 𝒞.c₀ sym 0 i)
    (bond_weight_finite _) he (fun y => ht (Q.proj y)) y
  have hj' := path_energy_taylor (J' i) φ he ht (U.proj y)
  have hp : pathEnergy (I' i) (pullLegs P Q φ) y =
      pathEnergy (J' i) φ (U.proj y) := funext fun t => (path_energy_fold hD hW φ y t).symm
  rw [(hi.coeff j (by omega)).2,(hj'.coeff j (by omega)).2,hp]

private theorem approximation_unique {a b : ℝ} {f g E : ℕ → ℝ}
    (hlim : Tendsto E atTop (𝓝 0)) (h₁ : ∀ i, |a-f i| ≤ E i)
    (h₂ : ∀ i, |b-g i| ≤ E i) (he : ∀ i, f i = g i) : a = b := by
  have hzero : Tendsto (fun _ : ℕ => |a-b|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) _ (by simpa only [add_zero] using hlim.add hlim)
    intro i
    have h := h₁ i
    rw [he i] at h
    exact (abs_sub_le _ (g i) _).trans (add_le_add h (by simpa only [abs_sub_comm] using h₂ i))
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hzero tendsto_const_nhds).symm)

/-- All retained energy coefficients fold exactly on bounded common readouts. -/
theorem regular_energy_fold (hO : O.IsAdapted 𝒞 g sym κ C ε ε') (hsym : sym.Nonempty)
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U) (n : ℕ)
    (φ : Leg X Y → Amb n) (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
    (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (.out y)) = 0)
    (hφ : ∀ l, ‖φ l‖ ≤ 1) (y : Lattice) (j : ℕ) (hj : j ≤ 6) :
    let P := fineSites T U hO.regular.grid.lawful hTU
    let Q := coarseSites U
    let I := formalInput n 𝒞.c₀ sym g O 0 Periods.plane Periods.plane
    let J := formalInput n 𝒞.c₀ sym g O 0 T U
    (PowerSeries.coeff j (I.energyAt y)).eval (pullLegs P Q φ) =
      (PowerSeries.coeff j (J.energyAt (U.proj y))).eval φ := by
  let P := fineSites T U hO.regular.grid.lawful hTU
  let Q := coarseSites U
  let I := formalInput n 𝒞.c₀ sym g O 0 Periods.plane Periods.plane
  let J := formalInput n 𝒞.c₀ sym g O 0 T U
  let I' (i : ℕ) : FormalInput Lattice Lattice :=
    ⟨n,g,Periods.plane,Periods.plane,cutOps g Periods.plane Periods.plane O i,𝒞.c₀,sym,0⟩
  let J' (i : ℕ) := formalInput n 𝒞.c₀ sym g
    (cutOps g Periods.plane Periods.plane O i) 0 T U
  obtain ⟨q,E,c,hq,hE,hc,hcut⟩ := energy_cut_comparison hO hsym n
  have hlim : Tendsto (fun i : ℕ => E*Real.exp (-c*i)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa using h.const_mul E
  have hi (i : ℕ) := hcut Lattice Lattice Periods.plane Periods.plane
    (plane_coarse g) i (by positivity) y j hj
  have hj' (i : ℕ) := hcut X Y T U hTU i (by positivity) (U.proj y) j hj
  have hi' (i : ℕ) : |(PowerSeries.coeff j (I.energyAt y)).eval (pullLegs P Q φ) -
      (PowerSeries.coeff j ((I' i).energyAt y)).eval (pullLegs P Q φ)| ≤
      E*Real.exp (-c*i) := by
    have h := hi i
    dsimp only at h
    rw [map_sub] at h
    rw [input_plane_eq n 𝒞.c₀ sym g (cutOps g Periods.plane Periods.plane O i) 0] at h
    apply cutoff_eval_bound (I := I) hq.le hq.le y h.1 h.2
    intro l
    cases l <;> exact hφ _
  have hj'' (i : ℕ) : |(PowerSeries.coeff j (J.energyAt (U.proj y))).eval φ -
      (PowerSeries.coeff j ((J' i).energyAt (U.proj y))).eval φ| ≤ E*Real.exp (-c*i) := by
    have h := hj' i
    dsimp only at h
    rw [map_sub] at h
    exact cutoff_eval_bound (I := J) hq.le hq.le _ h.1 h.2 _ hφ
  exact approximation_unique hlim hi' hj'' (cut_energy_fold hO T U hTU n φ he ht y j hj)

end SigmaModel.DriftTorusMatch


