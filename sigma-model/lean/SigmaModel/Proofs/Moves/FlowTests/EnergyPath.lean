module

public import SigmaModel.Proofs.Moves.TerminalSelectors.FlowEnergy
public import SigmaModel.Proofs.Moves.InitialFlow.Taylor

/-!
# A regular energy along the projected flow (CompactRegularFlowTests)

P2:L1594. For short times the path stays in the chart and the first three time derivatives of the
energy are bounded in terms of the number of moved spins. The scalar Taylor bounds of the flows.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace SigmaModel.CompactTerminalSelectors Set

namespace SigmaModel.CompactRegularFlowTests

variable {n R : ℕ} [NeZero R]

/-- The times for which the derivatives of the energies are controlled. -/
@[expose] def times (τ : ℝ) : Set ℝ := Ioo (-(τ / 16)) (τ / 16)

private theorem spin_smooth (η : ℝ) (z q : Sph n) :
    ContDiff ℝ 3 (fun t => projectedFlow η t z q) := by
  unfold projectedFlow
  have h : ContDiff ℝ 3 (fun t : ℝ => η * t) := contDiff_const.mul contDiff_id
  refine ContDiff.smul (ContDiff.inv (h.cosh.add (contDiff_const.mul h.sinh)) fun t => ?_)
    (contDiff_const.add (((contDiff_const.mul h.cosh).add h.sinh).smul contDiff_const))
  exact (MovesInitialSelectors.flow_den_pos (η * t) z q).ne'

omit [NeZero R] in
/-- A spin which is not moved keeps its value. -/
theorem flowConfig_still (η : Site R R → ℝ) (z : Sph n) (q : Config (Site R R) n) (t : ℝ)
    {x : Site R R} (h : η x = 0) : flowConfig η z q t x = q x := by
  apply Subtype.ext
  change projectedFlow (η x) t z (q x) = _
  rw [h]
  simp [projectedFlow]

omit [NeZero R] in
theorem flowConfig_dist (η : Site R R → ℝ) (hη : ∀ x, |η x| ≤ 1) (z : Sph n)
    (q : Config (Site R R) n) (t : ℝ) (x : Site R R) :
    ‖(flowConfig η z q t x : Amb n) - q x‖ ≤ 2 * |t| := by
  refine (flow_disp (η x) z (q x) t).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [hη x]) (abs_nonneg _)

omit [NeZero R] in
/-- The chart is kept for short times when the touched chords start small. -/
theorem flow_chart {τ : ℝ} (hτ : 0 < τ) (S : Finset (Site R R)) (η : Site R R → ℝ)
    (hη : ∀ x, |η x| ≤ 1) (h0 : ∀ x ∉ S, η x = 0) (z : Sph n) (q : Config (Site R R) n)
    (hq : q ∈ chart τ) (hS : ∀ e : Bond R, e.1 ∈ S ∨ e.tip ∈ S → chord q e ≤ τ / 8)
    {t : ℝ} (ht : t ∈ times τ) : flowConfig η z q t ∈ chart τ := by
  intro e
  by_cases he : e.1 ∈ S ∨ e.tip ∈ S
  · have h1 := flowConfig_dist η hη z q t e.1
    have h2 := flowConfig_dist η hη z q t e.tip
    have h3 := hS e he
    have ht' : |t| ≤ τ / 16 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have h4 : chord (flowConfig η z q t) e ≤
        ‖(flowConfig η z q t e.1 : Amb n) - q e.1‖ + chord q e +
          ‖(flowConfig η z q t e.tip : Amb n) - q e.tip‖ := by
      unfold chord
      rw [norm_sub_rev (flowConfig η z q t e.tip : Amb n)]
      have hs : (flowConfig η z q t e.1 : Amb n) - flowConfig η z q t e.tip =
          ((flowConfig η z q t e.1 : Amb n) - q e.1) + ((q e.1 : Amb n) - q e.tip) +
            ((q e.tip : Amb n) - flowConfig η z q t e.tip) := by abel
      rw [hs]
      exact norm_add₃_le
    linarith
  · rw [not_or] at he
    have h : chord (flowConfig η z q t) e = chord q e := by
      unfold chord
      rw [flowConfig_still η z q t (h0 _ he.1), flowConfig_still η z q t (h0 _ he.2)]
    rw [h]
    exact hq e

omit [NeZero R] in
private theorem jet_bounds (S : Finset (Site R R)) (η : Site R R → ℝ) (hη : ∀ x, |η x| ≤ 1)
    (z : Sph n) (q : Config (Site R R) n) (t : ℝ) (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun t (x : S) => projectedFlow (η x) t z (q x)) t‖ ≤ 4 ^ i := by
  have hs : ContDiff ℝ 3 (fun t (x : S) => projectedFlow (η x) t z (q x)) :=
    contDiff_pi.mpr fun x => spin_smooth _ _ _
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Amb n) x
    ).iteratedFDeriv_comp_left (hs.contDiffAt (x := t)) (i := i) (by exact_mod_cast hi3)
  have h' := congrArg (fun L => L v) h
  change iteratedFDeriv ℝ i (fun t => projectedFlow (η x) t z (q x)) t v =
    (iteratedFDeriv ℝ i (fun t (x : S) => projectedFlow (η x) t z (q x)) t v) x at h'
  rw [← h']
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_mul_of_nonneg_right (flow_jets (hη x) z (q x) t i hi hi3)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The bound of the derivatives along the flow of `m` spins. -/
@[expose] def jetBound (m : ℕ) (C : ℝ) : ℝ := 384 * (((m : ℝ) + 1) ^ 3 * C)

/-- A regular energy along the projected flow has three bounded derivatives. -/
theorem energy_flow_jets {τ C c : ℝ} {G : Config (Site R R) n → ℝ}
    (hG : IsRegularEnergy τ C c G) (hC : 0 ≤ C) (hc : 0 ≤ c) (hτ : 0 < τ)
    (S : Finset (Site R R)) (η : Site R R → ℝ) (hη : ∀ x, |η x| ≤ 1)
    (h0 : ∀ x ∉ S, η x = 0) (z : Sph n) (q : Config (Site R R) n) (hq : q ∈ chart τ)
    (hS : ∀ e : Bond R, e.1 ∈ S ∨ e.tip ∈ S → chord q e ≤ τ / 8) :
    ∃ f1 f2 f3 : ℝ → ℝ, ∀ t ∈ times τ,
      HasDerivAt (fun t => G (flowConfig η z q t)) (f1 t) t ∧
      HasDerivAt f1 (f2 t) t ∧ HasDerivAt f2 (f3 t) t ∧
      |f1 t| ≤ jetBound S.card C ∧ |f2 t| ≤ jetBound S.card C ∧
      |f3 t| ≤ jetBound S.card C := by
  set w : Site R R → Amb n := fun x => (q x : Amb n) with hw
  set γ : ℝ → S → Amb n := fun t x => projectedFlow (η x) t z (q x) with hγ
  have hγs : ContDiff ℝ 3 γ := contDiff_pi.mpr fun x => spin_smooth _ _ _
  have hext (t : ℝ) : extendOn S w (γ t) = fun x => (flowConfig η z q t x : Amb n) := by
    funext x
    unfold extendOn
    split
    · rfl
    · rename_i hx
      rw [flowConfig_still η z q t (h0 x hx)]
  have hmem : ∀ t ∈ times τ, ∃ q' : Config (Site R R) n, q' ∈ chart τ ∧
      extendOn S w (γ t) = fun x => (q' x : Amb n) := fun t ht =>
    ⟨flowConfig η z q t, flow_chart hτ S η hη h0 z q hq hS ht, hext t⟩
  obtain ⟨hsm, hbound⟩ := path_jets hG hC hc S w (J := times τ) isOpen_Ioo (N := 3) le_rfl
    hγs.contDiffOn hmem (K := 4) (fun t _ i hi hi3 => jet_bounds S η hη z q t i hi hi3)
  set f := restricted G S w ∘ γ with hf
  have he : (fun t => G (flowConfig η z q t)) = f := by
    funext t
    rw [hf, Function.comp_apply, restricted, hext,
      CompactLocalCentres.normalizedExtension_coe]
  rw [he]
  have hat (t : ℝ) (ht : t ∈ times τ) : ContDiffAt ℝ 3 f t :=
    hsm.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hdiff (k : ℕ) (hk : k < 3) (t : ℝ) (ht : t ∈ times τ) :
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
    rw [iteratedDeriv_succ]
    refine DifferentiableAt.hasDerivAt ?_
    have h := (hat t ht).differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast hk)
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt.comp t h
  have hsize (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) (t : ℝ) (ht : t ∈ times τ) :
      |iteratedDeriv k f t| ≤ jetBound S.card C := by
    have h := hbound t ht k hk hk3
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
    refine h.trans ?_
    have h6 : (k.factorial : ℝ) ≤ 6 := by
      exact_mod_cast (Nat.factorial_le hk3).trans_eq (by decide)
    have h64 : (4 : ℝ) ^ k ≤ 64 :=
      (pow_le_pow_right₀ (by norm_num) hk3).trans_eq (by norm_num)
    have hA : 0 ≤ ((S.card : ℝ) + 1) ^ 3 * C := by positivity
    unfold jetBound
    calc _ ≤ 6 * (((S.card : ℝ) + 1) ^ 3 * C) * 64 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h6 hA) h64 (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨iteratedDeriv 1 f, iteratedDeriv 2 f, iteratedDeriv 3 f, fun t ht => ?_⟩
  have d0 := hdiff 0 (by norm_num) t ht
  rw [iteratedDeriv_zero] at d0
  exact ⟨d0, hdiff 1 (by norm_num) t ht, hdiff 2 (by norm_num) t ht,
    hsize 1 le_rfl (by norm_num) t ht, hsize 2 (by norm_num) (by norm_num) t ht,
    hsize 3 (by norm_num) le_rfl t ht⟩

/-! ### Scalar Taylor bounds -/

theorem lip_of_deriv {f f1 : ℝ → ℝ} {T L t : ℝ} (h : ∀ s ∈ Icc 0 T, HasDerivAt f (f1 s) s)
    (hL : ∀ s ∈ Icc 0 T, |f1 s| ≤ L) (ht : t ∈ Icc 0 T) : |f t - f 0| ≤ L * t := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) (f := f) (f' := f1)
    (s := Icc 0 T) (fun x hx => (h x hx).hasDerivWithinAt) hL (convex_Icc _ _)
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rwa [sub_zero, Real.norm_of_nonneg ht.1, Real.norm_eq_abs] at hh

theorem taylor_upper {f f1 f2 : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) {T c t : ℝ}
    (hT : Icc 0 T ⊆ J) (h : ∀ s ∈ J, HasDerivAt f (f1 s) s)
    (h1 : ∀ s ∈ J, HasDerivAt f1 (f2 s) s) (hc : ∀ s ∈ Icc 0 T, f2 s ≤ c)
    (ht : t ∈ Icc 0 T) : f t - f 0 ≤ f1 0 * t + c / 2 * t ^ 2 := by
  have he (x : ℝ) (hx : x ∈ J) : deriv f =ᶠ[nhds x] f1 := by
    filter_upwards [hJ.mem_nhds hx] with y hy
    exact (h y hy).deriv
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hh := CompactInitialFlowTests.quadratic_upper_of_deriv2_le (f := f) (a := 0) (b := T)
    (c := c) (fun x hx => (h x (hT hx)).differentiableAt)
    (fun x hx => (h1 x (hT hx)).differentiableAt.congr_of_eventuallyEq (he x (hT hx)))
    (fun x hx => by
      have hx' : x ∈ Icc 0 T := interior_subset hx
      rw [(he x (hT hx')).deriv_eq, (h1 x (hT hx')).deriv]
      exact hc x hx') ht
  rwa [(h 0 (hT h0)).deriv, sub_zero] at hh

end SigmaModel.CompactRegularFlowTests
