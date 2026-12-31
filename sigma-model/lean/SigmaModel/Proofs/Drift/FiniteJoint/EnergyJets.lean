module

public import SigmaModel.Proofs.Drift.FiniteJoint.Fold
public import SigmaModel.Proofs.Drift.FiniteJoint.Chart
public import SigmaModel.Proofs.Drift.FiniteJoint.Phase
import all SigmaModel.Proofs.Drift.FiniteJoint.Ray
import SigmaModel.Proofs.Drift.MapContraction.MatchJets
import SigmaModel.Proofs.Drift.Ward.Energy
import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# Identification of the radial energy jet for DriftFiniteJointLaplace,
L2190–2191 and L2217.
-/

public section

namespace SigmaModel.DriftFiniteJoint

open Filter
open scoped Topology Matrix

private theorem chartEnergy_smooth {X : Type} [AddCommGroup X] [Fintype X] {d : ℕ}
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) (t : ℝ) :
    ContDiffAt ℝ ⊤ (fun v : X → Amb d =>
      driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (v x)) t) 0 := by
  let E (j : Fin 3) := DriftWard.gramEnergyCoeff P Finset.univ κ a j ∘
    (DriftWard.chartGram (d := d))
  let f (v : X → Amb d) := ∑ j : Fin 3, t ^ j.val * E j v
  have hf : ContDiffAt ℝ ⊤ f 0 := by
    apply ContDiffAt.sum
    intro j _
    exact contDiffAt_const.mul ((DriftWard.gramEnergyCoeff_smooth P _ κ a j).contDiffAt.comp 0
      (DriftWard.chartGram_smooth (by intro x; simp)))
  apply hf.congr_of_eventuallyEq
  filter_upwards [DriftWard.eventually_small_field (d := d) (X := X)] with v hv
  rw [DriftWard.formalEnergy_gram_coeffs P _ κ a ha]
  simp_rw [DriftWard.chartSpin_val (hv _), DriftWard.ambient_inner_chart]
  rfl

theorem radialEnergy_coeff {d s : ℕ} [NeZero s] {F : FormClass}
    {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (u : Site s s → Amb d) (t : ℝ) (j : Fin 3) :
    let k := 2 * j.val + 2
    let f := fun v : Site s s → Amb d =>
      driftFormalEnergy (Periods.square s s) Finset.univ κ a
        (fun x => driftChartSpin (v x)) t
    ((driftDerivative (m := k) f).diag u) / (k.factorial : ℝ) =
      driftFiniteCoeff j.val (radialEnergy (Periods.square s s) κ a u t) := by
  intro k f
  have hf : ContDiffAt ℝ k f 0 :=
    (chartEnergy_smooth (Periods.square s s) κ a ha t).of_le le_top
  rw [derivative_diag, ← ray_derivative hf u]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [Finset.prod_const_one, smul_eq_mul, one_mul]
  have he : (fun g : ℝ => f (g • u)) =ᶠ[𝓝 0]
      (fun g => g ^ 2 * radialEnergy (Periods.square s s) κ a u t (g ^ 2)) := by
    have h (x : Site s s) :
        ∀ᶠ g : ℝ in 𝓝 0, g ^ 2 * ‖u x‖ ^ 2 ≤ 1 / 4 := by
      have hc : Continuous (fun g : ℝ => g ^ 2 * ‖u x‖ ^ 2) := by fun_prop
      exact (hc.continuousAt.eventually_lt continuousAt_const
        (by norm_num : (0 : ℝ) ^ 2 * ‖u x‖ ^ 2 < 1 / 4)).mono fun _ hg => hg.le
    filter_upwards [Filter.eventually_all.mpr h] with g hg
    exact radialEnergy_chart hκ ha u t g hg
  rw [he.iteratedDeriv_eq k]
  exact radial_jet _ (radialEnergy_smooth _ κ a u t) j

private theorem entry_two_diag {d : ℕ} {X : Type} [Fintype X]
    (T : DriftTensors d X) (u : X → Amb d) :
    (T.entry 2).diag u = 2 * driftFiniteQuadratic (Matrix.of T.K) u := by
  unfold DriftTensor.diag driftFiniteQuadratic
  rw [← (finTwoArrowEquiv X).symm.sum_comp]
  simp only [Fintype.sum_prod_type, DriftTensors.entry, Matrix.of_apply]
  have hs (x y : X) : (finTwoArrowEquiv X).symm (x,y) = ![x,y] := rfl
  simp only [hs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem leading_kinetic {d s : ℕ} [NeZero s] (hd : 0 < d) (hs : 3 ≤ s)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {h : ℝ} {T : DriftSeries d Lattice} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet Finset.univ κ a T) :
    Matrix.of ((T.eval 0).fold (Periods.square s s)).K = DriftTorus.kinetic s κ := by
  let K := Matrix.of ((T.eval 0).fold (Periods.square s s)).K
  let K₀ := DriftTorus.kinetic s κ
  have hq (u : Site s s → Amb d) : driftFiniteQuadratic K u = driftFiniteQuadratic K₀ u := by
    have he (I : Fin 2 → Site s s) :
        ((T.eval 0).fold (Periods.square s s)).entry 2 I (fun i => u (I i)) =
          driftDerivative (fun v : Site s s → Amb d => driftFormalEnergy
            (Periods.square s s) Finset.univ κ a (fun x => driftChartSpin (v x)) 0)
            I (fun i => u (I i)) := by
      simpa only [iteratedDeriv_zero] using hjet s hs 2 (.inl rfl) I
        (fun i => u (I i)) 0 (by decide)
    have hs' := Finset.sum_congr (s₁ := Finset.univ) rfl fun I _ => he I
    change (((T.eval 0).fold (Periods.square s s)).entry 2).diag u =
      (driftDerivative (m := 2) (fun v : Site s s → Amb d => driftFormalEnergy
        (Periods.square s s) Finset.univ κ a (fun x => driftChartSpin (v x)) 0)).diag u at hs'
    have hc := radialEnergy_coeff hκ ha u 0 0
    norm_num [driftFiniteCoeff, iteratedDeriv_zero] at hc
    rw [radialEnergy_origin hκ a u, ← hs', entry_two_diag] at hc
    change 2 * driftFiniteQuadratic K u / 2 = driftFiniteQuadratic K₀ u at hc
    linarith
  have hk : ∀ x y, K x y = K y x := fun x y =>
    (scalar_fold_symmetric hh hT (Periods.square s s) 0).apply y x
  have hk₀ : ∀ x y, K₀ x y = K₀ y x := fun x y =>
    LiftChartBounds.fold_conv_symmetric (Periods.square s s) (FreeStep.even_of_turn hκ.turn) x y
  let w : Fin 2 → Amb d := fun _ => EuclideanSpace.single ⟨0,hd⟩ 1
  have hw : inner ℝ (w 0) (w 1) = 1 := by
    change inner ℝ (w 0) (w 0) = 1
    simp [w]
  apply Matrix.ext
  intro x y
  have he := congrArg (fun f : (Site s s → Amb d) → ℝ => driftDerivative f ![x,y] w)
    (funext hq)
  unfold driftFiniteQuadratic at he
  rw [DriftMapFold.quadratic_entry K hk, DriftMapFold.quadratic_entry K₀ hk₀, hw,
    mul_one, mul_one] at he
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using he

private theorem chartEnergy_entry_polynomial {X : Type} [AddCommGroup X] [Fintype X]
    [DecidableEq X] {d m : ℕ} (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (I : Fin m → X) (w : Fin m → Amb d) (t : ℝ) :
    driftDerivative (fun v : X → Amb d => driftFormalEnergy P Finset.univ κ a
      (fun x => driftChartSpin (v x)) t) I w =
      ∑ i : Fin 3, t ^ i.val * driftDerivative
        (DriftWard.gramEnergyCoeff P Finset.univ κ a i ∘ DriftWard.chartGram) I w := by
  let E (j : Fin 3) := DriftWard.gramEnergyCoeff P Finset.univ κ a j ∘
    (DriftWard.chartGram (d := d))
  have hE (j : Fin 3) : ContDiffAt ℝ m (E j) 0 :=
    (DriftWard.gramEnergyCoeff_smooth P _ κ a j).contDiffAt.comp 0
      (DriftWard.chartGram_smooth (by intro x; simp))
  have he : (fun v : X → Amb d => driftFormalEnergy P Finset.univ κ a
      (fun x => driftChartSpin (v x)) t) =ᶠ[𝓝 0]
      (fun v => ∑ j : Fin 3, t ^ j.val * E j v) := by
    filter_upwards [DriftWard.eventually_small_field (d := d) (X := X)] with v hv
    rw [DriftWard.formalEnergy_gram_coeffs P _ κ a ha]
    simp_rw [DriftWard.chartSpin_val (hv _), DriftWard.ambient_inner_chart]
    rfl
  unfold driftDerivative
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun j _ => contDiffAt_const.mul (hE j)), sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change iteratedFDeriv ℝ m (fun z => t ^ j.val • E j z) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' (hE j)]
  rfl

private noncomputable def radialSlice {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (j : Fin 3)
    (w : ℝ) : ℝ :=
  (if j = 0 then DriftTorus.kineticGram (foldKernel P.lift P.proj (convKer κ)) (scaledGram u w)
    else 0) +
    ∑ p ∈ polyOrders.filter (fun p => 1 + p.1 - p.2 = j.val), w ^ (p.2 - 1) *
      ∑ o, DriftTorus.anchorPoly P Finset.univ a p o
        (DriftTorus.scaledTangentGram o w (scaledGram u w))

private theorem radialSlice_smooth {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (j : Fin 3) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (radialSlice P κ a u j) := by
  have hg (x y : X) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w => scaledGram u w x y) :=
    DriftFinite.scaledChord_smooth.comp (show ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun w : ℝ => ((u x, u y), w)) by fun_prop)
  have hgram : ContDiff ℝ (↑(⊤ : ℕ∞)) (scaledGram u) :=
    contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => hg x y
  unfold radialSlice
  apply ContDiff.add
  · by_cases hj : j = 0
    · simp only [hj, ite_true]
      exact (DriftTorus.kineticGram_smooth _).comp hgram
    · simp only [hj, ite_false]
      exact contDiff_const
  · apply ContDiff.sum
    intro p _
    apply ContDiff.mul (contDiff_id.pow _)
    apply ContDiff.sum
    intro o _
    apply (DriftTorus.anchorPoly_smooth P Finset.univ a p o).comp
    refine contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => ?_
    unfold DriftTorus.scaledTangentGram
    exact (((hg x y).sub (hg o x)).sub (hg o y)).sub
      ((contDiff_id.mul (hg o x)).mul (hg o y))

private theorem radialEnergy_slices {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (t w : ℝ) :
    radialEnergy P κ a u t w = ∑ j : Fin 3, t ^ j.val * radialSlice P κ a u j w := by
  unfold radialEnergy radialSlice
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, polyOrders]
  norm_num [Finset.filter_insert, Finset.filter_singleton]
  ring

private theorem radialEnergy_time_coeff {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (t : ℝ) (k : ℕ) :
    driftFiniteCoeff k (radialEnergy P κ a u t) =
      ∑ j : Fin 3, t ^ j.val * driftFiniteCoeff k (radialSlice P κ a u j) := by
  unfold driftFiniteCoeff
  have he : radialEnergy P κ a u t =
      fun w => ∑ j : Fin 3, t ^ j.val * radialSlice P κ a u j w :=
    funext (radialEnergy_slices P κ a u t)
  rw [he, iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_const_mul_field, Finset.sum_div, mul_div_assoc]
  · intro j _
    exact contDiffAt_const.mul ((radialSlice_smooth P κ a u j).contDiffAt.of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))

private theorem radialSlice_jet {d s : ℕ} [NeZero s] {F : FormClass}
    {κ : Lattice → ℝ} (hκ : IsForm F κ) (hs : 3 ≤ s)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet Finset.univ κ a T) (u : Site s s → Amb d)
    (k j : Fin 3) (hkj : k.val + j.val ≤ 2) :
    let P := Periods.square s s
    let m := 2 * k.val + 2
    driftFiniteCoeff k.val (radialSlice P κ a u j) =
      driftFiniteCoeff j.val (fun t => (((T.eval t).fold P).entry m).diag u) /
        (m.factorial : ℝ) := by
  intro P m
  have hm : m = 2 ∨ m = 4 ∨ m = 6 := by fin_cases k <;> decide
  have hj : j.val < 4 - m / 2 := by dsimp [m]; omega
  have ht (t : ℝ) : (∑ i : Fin 3, t ^ i.val *
      driftFiniteCoeff k.val (radialSlice P κ a u i)) =
        (driftDerivative (m := m) (fun v : Site s s → Amb d =>
          driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (v x)) t)).diag u /
          (m.factorial : ℝ) := by
    rw [← radialEnergy_time_coeff]
    exact (radialEnergy_coeff hκ ha u t k).symm
  have he : (fun t : ℝ => ∑ i : Fin 3, t ^ i.val *
      driftFiniteCoeff k.val (radialSlice P κ a u i)) =
      fun t => (driftDerivative (m := m) (fun v : Site s s → Amb d =>
        driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (v x)) t)).diag u /
        (m.factorial : ℝ) := funext ht
  have hd := congrArg (fun f : ℝ → ℝ => iteratedDeriv j.val f 0) he
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul] at hd
  rw [DriftMapContraction.quadratic_jet] at hd
  rw [show (![driftFiniteCoeff k.val (radialSlice P κ a u 0),
      driftFiniteCoeff k.val (radialSlice P κ a u 1),
      driftFiniteCoeff k.val (radialSlice P κ a u 2)] : Fin 3 → ℝ) j =
      driftFiniteCoeff k.val (radialSlice P κ a u j) by fin_cases j <;> rfl] at hd
  rw [iteratedDeriv_div_const] at hd
  have hmatch : iteratedDeriv j.val (fun t =>
        (driftDerivative (m := m) (fun v : Site s s → Amb d => driftFormalEnergy P
          Finset.univ κ a (fun x => driftChartSpin (v x)) t)).diag u) 0 =
      iteratedDeriv j.val (fun t => (((T.eval t).fold P).entry m).diag u) 0 := by
    unfold DriftTensor.diag
    rw [iteratedDeriv_fun_sum, iteratedDeriv_fun_sum]
    · exact Finset.sum_congr rfl fun I _ => (hjet s hs m hm I (fun i => u (I i)) j.val hj).symm
    · intro I _
      have hsm (m' : ℕ) (hm' : m' = 2 ∨ m' = 4 ∨ m' = 6)
          (I' : Fin m' → Site s s) (w : Fin m' → Amb d) :
          ContDiffAt ℝ j.val (fun t => ((T.eval t).fold P).entry m' I' w) 0 := by
        rcases hm' with rfl | rfl | rfl
        · simp only [DriftTensors.entry, scalar_fold_eval hh hT]
          fun_prop
        · simp only [DriftTensors.entry, quartic_fold_eval hh hT]
          fun_prop
        · change ContDiffAt ℝ j.val (fun _ : ℝ => driftFoldTensor P T.G I' w) 0
          exact contDiffAt_const
      exact hsm m hm I (fun i => u (I i))
    · intro I _
      simp_rw [chartEnergy_entry_polynomial P κ a ha]
      fun_prop
  rw [hmatch] at hd
  change driftFiniteCoeff k.val (radialSlice P κ a u j) =
    iteratedDeriv j.val (fun t => (((T.eval t).fold P).entry m).diag u) 0 /
      (j.val.factorial : ℝ) / (m.factorial : ℝ)
  have hn : (j.val.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn, (show (m.factorial : ℝ) ≠ 0 by positivity)] at hd ⊢
  nlinarith only [hd]

private theorem power_mul_jet_vanish (f : ℝ → ℝ) (m n : ℕ) (hm : n < m)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    iteratedDeriv n (fun g => g ^ m * f g) 0 = 0 := by
  have hp : ContDiffAt ℝ n (fun g : ℝ => g ^ m) 0 := contDiffAt_id.pow m
  rw [iteratedDeriv_fun_mul hp (hf.contDiffAt.of_le
    (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hne : i ≠ m := by omega
  rw [iteratedDeriv_fun_pow_zero]
  simp [hne]

private theorem weighted_time_coeff (f : Fin 3 → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (f i)) (n : Fin 3) :
    driftFiniteCoeff n.val (fun t => ∑ j : Fin 3, t ^ j.val * f j t) =
      ∑ j : Fin 3, if j.val ≤ n.val then driftFiniteCoeff (n.val-j.val) (f j) else 0 := by
  unfold driftFiniteCoeff
  rw [iteratedDeriv_fun_sum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ n.val
    · rw [ite_eq_left hj, power_mul_jet _ _ _ hj (hf j)]
      have hn : (n.val.factorial : ℝ) ≠ 0 := by positivity
      have hnj : ((n.val - j.val).factorial : ℝ) ≠ 0 := by positivity
      have hc := Nat.choose_mul_factorial_mul_factorial hj
      have hc' : (n.val.choose j.val : ℝ) * j.val.factorial *
          (n.val - j.val).factorial = n.val.factorial := by exact_mod_cast hc
      field_simp
      rw [mul_assoc _ (iteratedDeriv _ _ _) _, mul_comm (iteratedDeriv _ _ _) _,
        ← mul_assoc, hc', mul_comm]
    · rw [ite_eq_right hj, power_mul_jet_vanish _ _ _ (lt_of_not_ge hj)
        (hf j), zero_div]
  · intro j _
    exact (contDiffAt_id.pow _).mul ((hf j).contDiffAt.of_le
      (by exact_mod_cast (le_top : (n.val : ℕ∞) ≤ ⊤)))

private theorem radialSlice_combined {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (u : X → Amb d) (n : Fin 3) :
    driftFiniteCoeff n.val (scaledEnergy P κ a u 1) =
      ∑ j : Fin 3, if j.val ≤ n.val then driftFiniteCoeff (n.val-j.val)
        (radialSlice P κ a u j) else 0 := by
  have he : scaledEnergy P κ a u 1 =
      fun t => ∑ j : Fin 3, t ^ j.val * radialSlice P κ a u j t := by
    funext t
    rw [← radialEnergy_eq_scaled, one_mul, radialEnergy_slices]
  rw [he, weighted_time_coeff _ (radialSlice_smooth P κ a u)]


theorem scaledEnergy_coeff {d s : ℕ} [NeZero s] {F : FormClass}
    {κ : Lattice → ℝ} (hκ : IsForm F κ) (hs : 3 ≤ s)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet Finset.univ κ a T) (u : Site s s → Amb d) (n : Fin 3) :
    driftFiniteCoeff n.val (scaledEnergy (Periods.square s s) κ a u 1) =
      driftFiniteCoeff n.val (fun t =>
        driftFiniteEnergyAction ((T.eval t).fold (Periods.square s s)) t u) := by
  let P := Periods.square s s
  let f (k : Fin 3) (t : ℝ) := (((T.eval t).fold P).entry (2*k.val+2)).diag u /
    ((2*k.val+2).factorial : ℝ)
  have hf (k : Fin 3) : ContDiff ℝ (↑(⊤ : ℕ∞)) (f k) := by
    unfold f DriftTensor.diag
    apply ContDiff.div_const
    apply ContDiff.sum
    intro I _
    fin_cases k
    · simp only [DriftTensors.entry,
        scalar_fold_eval hh hT]
      fun_prop
    · simp only [Nat.reduceMul, Nat.reduceAdd, DriftTensors.entry,
        quartic_fold_eval hh hT]
      fun_prop
    · change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : ℝ => driftFoldTensor P T.G I
        (fun i => u (I i)))
      exact contDiff_const
  have he : (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) =
      fun t => ∑ k : Fin 3, t ^ k.val * f k t := by
    funext t
    unfold driftFiniteEnergyAction f
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      one_mul, Nat.reduceMul, Nat.reduceAdd, mul_zero, zero_add]
    rw [entry_two_diag]
    simp only [DriftTensors.entry]
    norm_num
    ring
  rw [radialSlice_combined, he, weighted_time_coeff f hf]
  have hj (k j : Fin 3) (hkj : k.val + j.val ≤ 2) :
      driftFiniteCoeff k.val (radialSlice P κ a u j) =
        driftFiniteCoeff j.val (f k) := by
    rw [radialSlice_jet hκ hs ha hh hT hjet u k j hkj]
    unfold f driftFiniteCoeff
    rw [iteratedDeriv_div_const]
    ring
  have h00 := hj 0 0 (by decide)
  have h10 := hj 1 0 (by decide)
  have h01 := hj 0 1 (by decide)
  have h20 := hj 2 0 (by decide)
  have h11 := hj 1 1 (by decide)
  have h02 := hj 0 2 (by decide)
  norm_num at h00 h10 h01 h20 h11 h02
  fin_cases n
  · norm_num [Fin.sum_univ_three]
    exact h00
  · norm_num [Fin.sum_univ_three]
    rw [h10, h01]
    ring
  · norm_num [Fin.sum_univ_three]
    rw [h20, h11, h02]
    ring

end SigmaModel.DriftFiniteJoint
