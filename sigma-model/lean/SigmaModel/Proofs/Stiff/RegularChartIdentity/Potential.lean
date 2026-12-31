module

public import SigmaModel.Proofs.Stiff.RegularChartIdentity.Chart
import SigmaModel.Proofs.Stiff.RatioEstimate.Pole

/-!
# The energy in the common pole chart for `RegularChartIdentity` (P2:L2709–2713, L2728–2735)

`potential U Q (u, v)` is the incoming energy of the fine field `driftChart ∘ u` plus the
normalized discrepancy of its observation from the coarse field `driftChart ∘ v`. When the rows
of `Q` have sum one it is smooth at the pole, even, and its second derivative is
`∑ K ⟨u, u⟩ + ∑ ‖v - Q u‖²`.
-/

public section

open Filter SigmaModel.DriftWard SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.ReferenceJetStep (transverse poleEnergy contDiffAt_poleEnergy poleEnergy_even
  driftChart_deriv contDiffAt_driftChart)
open scoped Topology Nat

namespace SigmaModel.RegularChartIdentity

/-- A derivative along a line through the origin. -/
theorem iteratedDeriv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (p : E) {m : ℕ}
    (hG : ContDiffAt ℝ m G 0) :
    iteratedDeriv m (fun s : ℝ => G (s • p)) 0 = iteratedFDeriv ℝ m G 0 (fun _ => p) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight p
  have hL : L 0 = 0 := map_zero _
  have h := DriftWard.iterated_linear_precomp L (f := G) (x := 0) (j := m) (by rwa [hL])
  rw [iteratedDeriv_eq_iteratedFDeriv, show (fun s : ℝ => G (s • p)) = G ∘ L from rfl, h, hL,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  simp [L]

/-- The second derivative of half a square at a zero. -/
theorem iteratedDeriv_two_half_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {e : ℝ → F} (he : ContDiffAt ℝ 2 e 0) (h0 : e 0 = 0) :
    iteratedDeriv 2 (fun s => ‖e s‖ ^ 2 / 2) 0 = ‖deriv e 0‖ ^ 2 := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ e s :=
    (he.eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp)
  have h1 : deriv (fun s => ‖e s‖ ^ 2 / 2) =ᶠ[𝓝 0] fun s => inner ℝ (e s) (deriv e s) := by
    filter_upwards [hev] with s hs
    have h := (hs.hasDerivAt.norm_sq.div_const 2).deriv
    rw [h]
    ring
  have h2 : DifferentiableAt ℝ (deriv e) 0 := by
    have h := ((he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const (1 : ℝ))
    simpa only [fderiv_apply_one_eq_deriv] using h
  have h3 := (hev.self_of_nhds.hasDerivAt.inner ℝ h2.hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, h3, h0, inner_zero_left, zero_add,
    real_inner_self_eq_norm_sq]

private theorem deriv_driftChart_smul {d : ℕ} (w : Amb d) :
    HasDerivAt (fun s : ℝ => driftChart (s • w)) (transverse d w) 0 := by
  have h := driftChart_deriv (u := (0 : Amb d)) (by simp) w
  simpa only [zero_add, inner_zero_left, zero_div, zero_smul, sub_zero] using h

private theorem contDiffAt_driftChart_smul {d : ℕ} (w : Amb d) (n : ℕ) :
    ContDiffAt ℝ n (fun s : ℝ => driftChart (s • w)) 0 := by
  have h : ContDiffAt ℝ n driftChart ((fun s : ℝ => s • w) 0) :=
    contDiffAt_driftChart (by simp)
  have hl : ContDiffAt ℝ n (fun s : ℝ => s • w) 0 := contDiffAt_id.smul contDiffAt_const
  exact ContDiffAt.comp (g := driftChart) (f := fun s : ℝ => s • w) (0 : ℝ) h hl

section Discrepancy

variable {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y] (Q : Matrix Y X ℝ)

theorem discrepancy_neg (u : X → Amb d) (v : Y → Amb d) :
    driftChartDiscrepancy Q (-u) (-v) = driftChartDiscrepancy Q u v := by
  set R := (ℝ ∙ pole d).reflection with hR
  have hchart (w : Amb d) : driftChart (-w) = R (driftChart w) := by
    have hi : inner ℝ (pole d) (driftChart w) = √(1 - ‖w‖ ^ 2) := by
      rw [driftChart_pole, inner_add_right, inner_pole_tr, real_inner_smul_right,
        inner_pole_pole, mul_one, add_zero]
    rw [hR, Submodule.reflection_singleton_apply, hi, norm_pole, driftChart_pole (-w),
      driftChart_pole w, norm_neg, map_neg]
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  unfold driftChartDiscrepancy
  refine congrArg (· / 2) (Finset.sum_congr rfl fun y _ => ?_)
  have ha : ∑ x, Q y x • driftChart ((-u) x) = R (∑ x, Q y x • driftChart (u x)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Pi.neg_apply, hchart, map_smul]
  dsimp only
  rw [ha, Pi.neg_apply, hchart, R.norm_map, ← map_smul R, ← map_sub, R.norm_map]

variable (hQ : ∀ y, ∑ x, Q y x = 1)
include hQ

omit [Fintype Y] in
theorem mean_zero (y : Y) :
    ∑ x, Q y x • driftChart ((0 : X → Amb d) x) = pole d := by
  have h : driftChart (0 : Amb d) = pole d := by simp [driftChart_pole]
  simp only [Pi.zero_apply, h]
  rw [← Finset.sum_smul, hQ, one_smul]

theorem contDiffAt_discrepancy (n : ℕ) :
    ContDiffAt ℝ n
      (fun p : (X → Amb d) × (Y → Amb d) => driftChartDiscrepancy Q p.1 p.2) 0 := by
  have hv (y : Y) : ContDiffAt ℝ n
      (fun p : (X → Amb d) × (Y → Amb d) => driftChart (p.2 y)) 0 :=
    (contDiffAt_driftChart (u := (0 : Amb d)) (by simp)).comp
      (0 : (X → Amb d) × (Y → Amb d))
      (f := fun p : (X → Amb d) × (Y → Amb d) => p.2 y)
      (contDiffAt_pi.1 contDiffAt_snd y)
  have hu (x : X) : ContDiffAt ℝ n
      (fun p : (X → Amb d) × (Y → Amb d) => driftChart (p.1 x)) 0 :=
    (contDiffAt_driftChart (u := (0 : Amb d)) (by simp)).comp
      (0 : (X → Amb d) × (Y → Amb d))
      (f := fun p : (X → Amb d) × (Y → Amb d) => p.1 x)
      (contDiffAt_pi.1 contDiffAt_fst x)
  have ha (y : Y) : ContDiffAt ℝ n
      (fun p : (X → Amb d) × (Y → Amb d) => ∑ x, Q y x • driftChart (p.1 x)) 0 :=
    ContDiffAt.sum fun x _ => (hu x).const_smul (Q y x)
  have ha0 (y : Y) : ∑ x, Q y x • driftChart ((0 : (X → Amb d) × (Y → Amb d)).1 x) ≠ 0 := by
    rw [Prod.fst_zero, mean_zero Q hQ, ← norm_ne_zero_iff, norm_pole]
    exact one_ne_zero
  refine ContDiffAt.div_const (ContDiffAt.sum fun y _ => ?_) 2
  exact ((hv y).sub ((((ha y).norm ℝ (ha0 y)).inv
    (norm_ne_zero_iff.2 (ha0 y))).smul (ha y))).norm_sq ℝ

theorem discrepancy_second (u : X → Amb d) (v : Y → Amb d) :
    iteratedDeriv 2 (fun s : ℝ => driftChartDiscrepancy Q (s • u) (s • v)) 0 =
      ∑ y, ‖v y - ∑ x, Q y x • u x‖ ^ 2 := by
  set a : Y → ℝ → Amb (d + 1) := fun y s => ∑ x, Q y x • driftChart (s • u x) with ha
  set e : Y → ℝ → Amb (d + 1) := fun y s => driftChart (s • v y) - ‖a y s‖⁻¹ • a y s with he
  have ha0 (y : Y) : a y 0 = pole d := by
    have h := mean_zero Q hQ (d := d) y
    simpa only [ha, zero_smul, Pi.zero_apply] using h
  have hne (y : Y) : a y 0 ≠ 0 := by
    rw [ha0, ← norm_ne_zero_iff, norm_pole]
    exact one_ne_zero
  have has (y : Y) : ContDiffAt ℝ 2 (a y) 0 :=
    ContDiffAt.sum fun x _ => (contDiffAt_driftChart_smul (u x) 2).const_smul (Q y x)
  have hes (y : Y) : ContDiffAt ℝ 2 (e y) 0 :=
    (contDiffAt_driftChart_smul (v y) 2).sub
      ((((has y).norm ℝ (hne y)).inv (norm_ne_zero_iff.2 (hne y))).smul (has y))
  have he0 (y : Y) : e y 0 = 0 := by
    have h : driftChart (0 : Amb d) = pole d := by simp [driftChart_pole]
    simp only [he, zero_smul, ha0, norm_pole, inv_one, one_smul, h, sub_self]
  have hed (y : Y) : deriv (e y) 0 = transverse d (v y - ∑ x, Q y x • u x) := by
    have had : HasDerivAt (a y) (transverse d (∑ x, Q y x • u x)) 0 := by
      rw [map_sum]
      simp only [map_smul]
      exact HasDerivAt.fun_sum fun x _ => (deriv_driftChart_smul (u x)).const_smul (Q y x)
    have hn : HasDerivAt (fun s => ‖a y s‖⁻¹) 0 0 := by
      have h1 := had.norm_sq
      rw [ha0, inner_pole_tr, mul_zero] at h1
      have h2 := h1.sqrt (by rw [ha0, norm_pole]; norm_num)
      simp only [Real.sqrt_sq (norm_nonneg _), zero_div] at h2
      have h3 := h2.inv (norm_ne_zero_iff.2 (hne y))
      exact h3.congr_deriv (by rw [neg_zero, zero_div])
    have h := (deriv_driftChart_smul (v y)).sub (hn.smul had)
    refine h.deriv.trans ?_
    rw [ha0, norm_pole, inv_one, one_smul, zero_smul, add_zero, map_sub]
  have hsum : (fun s : ℝ => driftChartDiscrepancy Q (s • u) (s • v)) =
      fun s => ∑ y, ‖e y s‖ ^ 2 / 2 := by
    funext s
    simp only [driftChartDiscrepancy, Finset.sum_div, he, ha, Pi.smul_apply]
  rw [hsum, iteratedDeriv_fun_sum fun y _ => ((hes y).norm_sq ℝ).div_const 2]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [iteratedDeriv_two_half_norm_sq (hes y) (he0 y), hed,
    ReferenceJetStep.norm_transverse]

end Discrepancy

/-! ## The joint potential -/

/-- The energy and the discrepancy in the common chart. -/
@[expose] noncomputable def potential {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (U : Config X (d + 1) → ℝ) (Q : Matrix Y X ℝ) (p : (X → Amb d) × (Y → Amb d)) : ℝ :=
  poleEnergy U p.1 + driftChartDiscrepancy Q p.1 p.2

section Potential

variable {d s : ℕ} [NeZero s] {Y : Type} [Fintype Y] {τ : ℝ}
  {U : Config (Site s s) (d + 1) → ℝ} {Q : Matrix Y (Site s s) ℝ} (hτ : 0 < τ)
  (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
  (hQ : ∀ y, ∑ x, Q y x = 1)

include hτ hU in
private theorem contDiffAt_first (n : ℕ) :
    ContDiffAt ℝ n (fun p : (Site s s → Amb d) × (Y → Amb d) => poleEnergy U p.1) 0 :=
  (contDiffAt_poleEnergy hτ hU n).comp (0 : (Site s s → Amb d) × (Y → Amb d))
    (f := Prod.fst) contDiffAt_fst

include hτ hU hQ in
theorem contDiffAt_potential (n : ℕ) : ContDiffAt ℝ n (potential U Q (d := d)) 0 :=
  (contDiffAt_first hτ hU n).add (contDiffAt_discrepancy Q hQ n)

include hτ in
theorem potential_even
    (hrot : ∀ a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1), ∀ q ∈ chart τ, U (rotConfig a q) = U q) :
    (fun p => potential U Q (-p)) =ᶠ[𝓝 0] potential U Q := by
  have h : Tendsto (fun p : (Site s s → Amb d) × (Y → Amb d) => p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto 0
  filter_upwards [h.eventually (poleEnergy_even hτ hrot)] with p hp
  simp only [potential, Prod.fst_neg, Prod.snd_neg, hp, discrepancy_neg]

include hτ hU hQ in
/-- A diagonal derivative of the potential splits into the energy and the discrepancy. -/
theorem potential_iterated (m : ℕ) (p : (Site s s → Amb d) × (Y → Amb d)) :
    iteratedFDeriv ℝ m (potential U Q) 0 (fun _ => p) =
      iteratedFDeriv ℝ m (poleEnergy U) 0 (fun _ => p.1) + driftChartTerm m Q p.1 p.2 * m ! := by
  have hsplit : potential U Q (d := d) =
      (fun p : (Site s s → Amb d) × (Y → Amb d) => poleEnergy U p.1) +
        fun p => driftChartDiscrepancy Q p.1 p.2 := rfl
  have hdisc := contDiffAt_discrepancy (d := d) Q hQ m
  rw [hsplit, iteratedFDeriv_add_apply (contDiffAt_first hτ hU m) hdisc, add_apply]
  congr 1
  · let L := ContinuousLinearMap.fst ℝ (Site s s → Amb d) (Y → Amb d)
    have h := DriftWard.iterated_linear_precomp L (f := poleEnergy U) (x := 0) (j := m)
      (by rw [map_zero]; exact contDiffAt_poleEnergy hτ hU m)
    rw [show (fun p : (Site s s → Amb d) × (Y → Amb d) => poleEnergy U p.1) = poleEnergy U ∘ L
      from rfl, h, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rfl
  · rw [driftChartTerm, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)),
      ← iteratedDeriv_line p hdisc, iteratedDeriv_eq_iteratedFDeriv]
    rfl

/-- The diagonal of a pole jet tensor is the diagonal derivative. -/
theorem diag_poleJet (m : ℕ) (u : Site s s → Amb d) :
    DriftTensor.diag (poleJet U : DriftTensor d (Site s s) m) u =
      iteratedFDeriv ℝ m (poleEnergy U) 0 (fun _ => u) := by
  have hsum : (fun _ : Fin m => u) =
      fun _ : Fin m => ∑ x, (Pi.single x (u x) : Site s s → Amb d) :=
    funext fun _ => (Finset.univ_sum_single u).symm
  rw [hsum, ContinuousMultilinearMap.map_sum]
  rfl

include hτ hU hQ in
/-- The second derivative at the pole. -/
theorem potential_second {K : Matrix (Site s s) (Site s s) ℝ} (hK : IsScalarHessian U K)
    (p : (Site s s → Amb d) × (Y → Amb d)) :
    iteratedFDeriv ℝ 2 (potential U Q) 0 (fun _ => p) =
      (∑ x, ∑ y, K x y * inner ℝ (p.1 x) (p.1 y)) +
        ∑ y, ‖p.2 y - ∑ x, Q y x • p.1 x‖ ^ 2 := by
  rw [potential_iterated hτ hU hQ]
  congr 1
  · have hsum : (fun _ : Fin 2 => p.1) =
        fun _ : Fin 2 => ∑ x, (Pi.single x (p.1 x) : Site s s → Amb d) :=
      funext fun _ => (Finset.univ_sum_single p.1).symm
    have hterm (I : Fin 2 → Site s s) :
        iteratedFDeriv ℝ 2 (poleEnergy U) 0 (fun i => Pi.single (I i) (p.1 (I i))) =
          K (I 0) (I 1) * inner ℝ (p.1 (I 0)) (p.1 (I 1)) :=
      ReferenceRatioEstimate.poleJet_hessian hK I fun i => p.1 (I i)
    rw [hsum, ContinuousMultilinearMap.map_sum]
    simp only [hterm]
    rw [← (finTwoArrowEquiv (Site s s)).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  · rw [driftChartTerm, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero 2)),
      ← discrepancy_second Q hQ p.1 p.2, iteratedDeriv_eq_iteratedFDeriv]

end Potential

end SigmaModel.RegularChartIdentity
