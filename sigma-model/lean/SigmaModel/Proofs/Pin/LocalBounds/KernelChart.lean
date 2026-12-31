module

public import SigmaModel.Proofs.Pin.LocalBounds.Coordinates
public import SigmaModel.Proofs.Lift.Gluing.CutoffDerivative
public import SigmaModel.Proofs.Lift.OneSmooth.Germ
public import SigmaModel.Proofs.Spin.Rough.Clip
public import SigmaModel.Proofs.Lift.SourceExpansion.StepChart

/-! The chart and stationary cutoff at the receiving site, L4539–L4543.
The good-patch monotonicity argument is adapted from Lift/Gluing/RowGlue.lean
of this repository. -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open LiftEdge LiftOneProof LiftOneSmoothProof LiftUncutSmoothProof Tools ObsTorus
open Bg Filter
open scoped Matrix RealInnerProductSpace Topology

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i)

/-- Monotonicity of a good patch under decreasing its set of blocks. -/
theorem good_mono (X : TorusChain) (g : StepGrid) (b b' : ℝ) (i : ℕ)
    (S S' : Finset (X.Grp (i + 1))) (hSS : S' ⊆ S) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (hs : 0 ≤ Real.log b)
    (hgood : X.LiftGood g b b' i S q V) : X.LiftGood g b b' i S' q V := by
  classical
  have hsites : X.liftBlockSites g i S' ⊆ X.liftBlockSites g i S := by
    intro x hx
    simp only [TorusChain.liftBlockSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hSS hx
  intro e
  have h := hgood e
  rcases e with e | e | x <;> simp only [TorusChain.liftPatchChords] at h ⊢
  · split_ifs with he
    · simpa only [he, hsites he.1, hsites he.2, and_self, ite_true] using h
    · exact hs
  · split_ifs with he
    · simpa only [he, hSS he.1, hSS he.2, and_self, ite_true] using h
    · exact hs
  · split_ifs with he
    · simpa only [he, hsites he, ite_true] using h
    · exact hs

omit [NeZero L] in
theorem cutoff_one (x : X.Grp i) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x (H.s^25)) q V) :
    X.liftCutoff D.grid D.strength D.nextStrength i x q V = 1 := by
  have hsub : patch D X i x ⊆ X.liftBlocks D.grid i x (H.s^25) := by
    classical
    intro z hz
    simp only [patch, TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans (pow_le_pow_right₀ (by linarith [H.log]) (by decide))
  have hgood := good_mono X D.grid D.strength D.nextStrength i _ _ hsub q V
    (by linarith [H.log]) hg
  have hb : Real.exp 1 ≤ D.strength := (Real.le_log_iff_exp_le H.strength_pos).mp
    (by linarith [H.log])
  have hb' : 0 ≤ D.nextStrength := by linarith [H.strength_pos,H.next]
  exact ((LiftChords.proof X D.grid D.strength D.nextStrength 1 i x hb hb').2.2 q V).2.2.2.1 hgood

namespace Receiver

variable {H : Patch D X i} (R : Receiver H)

noncomputable abbrev joint := Sum.elim R.q R.V

noncomputable abbrev completed := copyConfig D X i R.x (joint R)

noncomputable abbrev common := ambientCoords D R.pole (ambientConfig (completed R))

theorem completed_input : (completed R) ∘ Sum.inl = R.Q :=
  copyConfig_input D X i R.x (joint R)

theorem completed_output : (completed R) ∘ Sum.inr = R.W :=
  copyConfig_output D X i R.x (joint R)

theorem common_output_small : ‖(common R).1‖ ≤ H.s^17 := by
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hV (j : AuxCoarse D) :
      Real.sqrt D.strength * ‖(R.W j : Amb n) - R.pole‖ ≤ H.s^17 := by
    classical
    unfold LiftEdge.Receiver.W completeV
    split_ifs with hj
    · have h := R.output_path 0 le_rfl _ hj
      have hh := LiftChordProof.parentDist_lower X H.lawful i H.period.1
        R.x (pull D X i R.x j)
      rw [H.side_eq] at hh
      have hpatch : X.liftParentDist D.grid i R.x (pull D X i R.x j) ≤ H.s^14 := by
        simpa [patch, TorusChain.liftBlocks] using hj
      let d := H.U.dist (H.T.blockOf D.grid H.U R.x) (pull D X i R.x j)
      have hd' : d ≤ H.s^14 + 1 := by
        change d * (L : ℝ) ≤ _ at hh
        have hdiv : (d-1) * (L : ℝ) ≤ H.s^14 := by linarith
        by_cases hpos : 0 ≤ d-1
        · nlinarith [mul_le_mul_of_nonneg_left H.side hpos]
        · linarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 14]
      have hW : 0 ≤ R.weight 0 := (R.weight_one 0).trans' zero_le_one
      have hWs : R.weight 0 ≤ H.s := min_le_left _ _
      simp only [zero_mul, Real.exp_zero, mul_one] at h
      refine h.trans ?_
      change 8 * (2+d) * R.weight 0 ≤ H.s^17
      have hpow : 1 ≤ H.s^14 := one_le_pow₀ hs
      calc
        _ ≤ 32*H.s^14*H.s :=
          mul_le_mul (by linarith : 8*(2+d) ≤ 32*H.s^14) hWs hW (by positivity)
        _ ≤ H.s^2*H.s^14*H.s := by
          have h₂ : 32 ≤ H.s^2 := by nlinarith [H.log]
          gcongr
        _ = _ := by ring
    · change Real.sqrt D.strength * ‖(R.pole : Amb n) - R.pole‖ ≤ _
      simp only [sub_self, norm_zero, mul_zero]
      exact pow_nonneg (by linarith [H.log]) _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖((spinNoise D.strength)⁻¹ • Bg.spinProj (R.pole : Amb n)
    ((completed R) (Sum.inr j.1) : Amb n) : Amb n) j.2‖ ≤ _
  have he : (completed R) (Sum.inr j.1) = R.W j.1 :=
    congrFun (completed_output R) j.1
  rw [he]
  have hh : ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (R.pole : Amb n)
      (R.W j.1 : Amb n)‖ ≤ H.s^17 := by
    simpa only [spinNoise, inv_inv, LocScore.chartCoord] using
      (chartCoord_norm_le_chord D.strength R.pole (R.W j.1)).trans (hV j.1)
  exact (PiLp.norm_apply_le _ _).trans hh

theorem common_input_small : ‖(common R).2‖ ≤ 2*H.s := by
  have hg : spinNoise D.strength ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 H.strength_pos).ne'
  change ‖ambientInput D R.pole (ambientConfig (completed R))‖ ≤ _
  rw [input_readback D R.pole (completed R) hg, (completed_input R), (completed_output R)]
  apply (pi_norm_le_iff_of_nonneg (by positivity [H.log])).mpr
  intro j
  let z := D.chart.coordinates R.Q R.W
  let O := D.chart.commonFrame R.pole R.W
  have h := LiftVelocity.coordinatesAt_frame_transpose D.chart R.pole R.W z j.1
  have hanti : -1 < inner ℝ (R.W (D.chart.parent j.1) : Amb n) (R.pole : Amb n) := by
    rw [real_inner_comm]
    linarith [R.output_positive (D.chart.parent j.1)]
  have hh := (ShortestRotation.proof n (R.W (D.chart.parent j.1)) R.pole hanti).1
  change |(Oᵀ *ᵥ z) j| ≤ _
  calc
    _ ≤ ‖LiftFlat.coordinatesAt (Oᵀ *ᵥ z) j.1‖ := PiLp.norm_apply_le _ _
    _ = ‖LiftFlat.coordinatesAt z j.1‖ := by rw [h, hh]
    _ ≤ 2*H.s := by
      change ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (R.W (D.chart.parent j.1) : Amb n)
        (R.Q j.1 : Amb n)‖ ≤ _
      simpa only [spinNoise, inv_inv, LocScore.chartCoord] using
        (chartCoord_norm_le_chord D.strength (R.W (D.chart.parent j.1)) (R.Q j.1)).trans
          (R.complete_parent_small j.1)

theorem common_interior : (common R) ∈ interior (D.commonBox 55) := by
  have hs : 1 < H.s := by linarith [H.log]
  let S : Set D.CommonCoords := {p | ‖p.1‖ < H.s^45 ∧ ‖p.2‖ < H.s^55}
  have hS : IsOpen S :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hsub : S ⊆ D.commonBox 55 := by
    intro p hp
    have h : ‖p.1‖ < H.s^45 ∧ ‖p.2‖ < H.s^55 := hp
    exact ⟨h.1.le, by simpa only [Real.rpow_ofNat] using h.2.le⟩
  apply interior_mono hsub
  rw [hS.interior_eq]
  refine ⟨(common_output_small R).trans_lt (pow_lt_pow_right₀ hs (by decide)), ?_⟩
  exact (common_input_small R).trans_lt (lt_of_le_of_lt (by nlinarith [H.log] :
    2*H.s ≤ H.s^2) (pow_lt_pow_right₀ hs (by decide)))

/-- The fixed pole of the receiving completion can be retained in a neighbourhood
of the actual configuration. -/
theorem read_eventually :
    ∀ᶠ p in 𝓝 (joint R),
      D.commonRead R.pole (ambientCoords D R.pole
        (copyLin D X i R.x (ambientConfig p))) =
          (completeQ D X i R.x (p ∘ Sum.inl) (p ∘ Sum.inr),
            completeV D X i R.x (p ∘ Sum.inr)) := by
  have hb : Real.exp 1 ≤ D.strength := (Real.le_log_iff_exp_le H.strength_pos).mp
    (by linarith [H.log])
  have hb' : 0 ≤ D.nextStrength := by linarith [H.next,H.strength_pos]
  let χ (p : Config (Sites X i) n) := ambientCutoff D X i R.x (ambientConfig p)
  have hχ : χ (joint R) ≠ 0 := by
    dsimp only [χ]
    rw [cutoff_trace D X i H.strength_pos.le hb']
    exact R.support
  have hχc : Continuous χ :=
    ((cutoff_smooth D X i R.x).continuous).comp LocDerivative.ambientConfig_continuous
  have hV : ∀ᶠ p in 𝓝 (joint R), ∀ j : AuxCoarse D,
      0 < inner ℝ (R.pole : Amb n) (copyConfig D X i R.x p (Sum.inr j) : Amb n) := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : Continuous (fun p : Config (Sites X i) n =>
        inner ℝ (R.pole : Amb n) (copyConfig D X i R.x p (Sum.inr j) : Amb n)) :=
      continuous_const.inner (continuous_subtype_val.comp
        ((continuous_apply (Sum.inr j)).comp (copyConfig_continuous D X i R.x)))
    have hh := congrFun (completed_output R) j
    have hh' : 0 < inner ℝ (R.pole : Amb n)
        (copyConfig D X i R.x (joint R) (Sum.inr j) : Amb n) := by
      change 0 < inner ℝ (R.pole : Amb n) ((completed R ∘ Sum.inr) j : Amb n)
      rw [hh]
      exact R.output_positive j
    exact hc.continuousAt.eventually (lt_mem_nhds hh')
  filter_upwards [hχc.continuousAt.eventually_ne hχ, hV] with p hp hVp
  have hχp : X.liftCutoff D.grid D.strength D.nextStrength i R.x
      (p ∘ Sum.inl) (p ∘ Sum.inr) ≠ 0 := by
    simpa only [χ, cutoff_trace D X i H.strength_pos.le hb'] using hp
  let R' : LiftEdge.Receiver H := ⟨R.x, p ∘ Sum.inl, p ∘ Sum.inr, hχp⟩
  rw [copyLin_trace]
  have hinput := copyConfig_input D X i R.x p
  have houtput := copyConfig_output D X i R.x p
  rw [← hinput, ← houtput]
  apply commonRead_ambient D R.pole _ hb hVp
  · intro x
    change 0 < inner ℝ ((copyConfig D X i R.x p ∘ Sum.inr) (D.chart.parent x) : Amb n)
      ((copyConfig D X i R.x p ∘ Sum.inl) x : Amb n)
    rw [hinput, houtput]
    exact R'.parent_positive x
  · intro x
    have h := chartCoord_norm_le_chord D.strength (R'.W (D.chart.parent x)) (R'.Q x)
    have hs : 1 ≤ H.s := by linarith [H.log]
    have hsize : 2*H.s ≤ H.s^60 :=
      (by nlinarith [H.log] : 2*H.s ≤ H.s^2).trans (pow_le_pow_right₀ hs (by decide))
    have hh := h.trans ((R'.complete_parent_small x).trans hsize)
    have hq : copyConfig D X i R.x p (Sum.inl x) = R'.Q x := congrFun hinput x
    have hV' : copyConfig D X i R.x p (Sum.inr (D.chart.parent x)) =
      R'.W (D.chart.parent x) := congrFun houtput _
    simpa only [hq, hV', spinNoise, inv_inv, LocScore.chartCoord] using hh

/-- Joint tangent direction of a site rotation. -/
noncomputable def rotationDir (a : LiftLabel (Sites X i) n) :
    Sites X i → Amb n :=
  open Classical in Pi.single a.1 (Bg.planeGenerator a.2 (joint R a.1))

omit [NeZero L] in
theorem rotationDir_support (a : LiftLabel (Sites X i) n) (j : Sites X i)
    (hj : j ≠ a.1) : rotationDir R a j = 0 := by
  classical
  simp [rotationDir, Pi.single_eq_of_ne hj]

omit [NeZero L] in
theorem rotationDir_norm (a : LiftLabel (Sites X i) n) : ‖rotationDir R a‖ ≤ 1 := by
  classical
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro j
  by_cases hj : j = a.1
  · subst j
    simp only [rotationDir, Pi.single_eq_same]
    have hn : ‖(joint R a.1 : Amb n)‖ = 1 := by simp
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [hn, mul_one]; exact LiftSource.plane_norm_le _)
  · simp [rotationDir, Pi.single_eq_of_ne hj]

/-- Directional derivative of the common coordinates after copying the actual rotation. -/
noncomputable def commonDir (a : LiftLabel (Sites X i) n) : D.CommonCoords :=
  fderiv ℝ (ambientCoords D R.pole) (ambientConfig (completed R))
    (copyLin D X i R.x (rotationDir R a))

theorem common_curve_hasDerivAt (a : LiftLabel (Sites X i) n) :
    HasDerivAt (fun t : ℝ => ambientCoords D R.pole
      (copyLin D X i R.x (ambientConfig (LocScore.siteCurve a.1
        (Bg.planeGenerator a.2) (joint R) t)))) (commonDir R a) 0 := by
  classical
  let γ := LocScore.siteCurve a.1 (Bg.planeGenerator a.2) (joint R)
  have hγ : HasDerivAt (fun t => ambientConfig (γ t)) (rotationDir R a) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have h := LocScore.hasDerivAt_siteCurve a.1 (Bg.Harmonics.plane_skew a.2) (joint R) j
    by_cases hj : j = a.1
    · subst j
      simpa only [γ, rotationDir, Pi.single_eq_same, ite_true, eq_self, ambientConfig] using h
    · simpa only [γ, rotationDir, Pi.single_eq_of_ne hj, ite_eq_right hj, ambientConfig] using h
  have hγ0 : γ 0 = joint R := LocScore.siteCurve_zero _ (Bg.Harmonics.plane_skew _) _
  have hcopy := (copyLin D X i R.x).hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : copyLin D X i R.x (ambientConfig (γ 0)) = ambientConfig (completed R) := by
    rw [hγ0, copyLin_trace]
  have hanti (j : AuxCoarse D) : 0 < inner ℝ (R.pole : Amb n)
      ((completed R) (Sum.inr j) : Amb n) := by
    change 0 < inner ℝ (R.pole : Amb n) (((completed R) ∘ Sum.inr) j : Amb n)
    rw [completed_output]
    exact R.output_positive j
  have hdf := ((ambientCoords_smooth D R.pole (completed R) hanti).differentiableAt
    (by simp)).hasFDerivAt
  rw [← he] at hdf
  simpa only [Function.comp_def, commonDir, he, γ] using hdf.comp_hasDerivAt 0 hcopy

noncomputable def commonCorrection (τ η : Bg.RotPlane n) (j : AuxCoarse D) :
    D.CommonCoords → ℝ :=
  fun p => D.uncutCorrection (D.commonRead R.pole p).1 (D.commonRead R.pole p).2
      (auxAnchor D X i R.x,τ) (j,η)

open Classical in
theorem kernel_deriv (τ : Bg.RotPlane n) (b : LiftLabel (X.Grp (i+1)) n)
    (a : LiftLabel (Sites X i) n)
    (hχ : X.liftCutoff D.grid D.strength D.nextStrength i R.x R.q R.V = 1)
    (hd : ∀ j, DifferentiableAt ℝ (commonCorrection R τ b.2 j) (common R)) :
    liftBasisDeriv a (fun p => D.kernel X i (p ∘ Sum.inl) (p ∘ Sum.inr) (R.x,τ) b)
      (joint R) =
      ∑ j, if pull D X i R.x j = b.1 then
        fderiv ℝ (commonCorrection R τ b.2 j) (common R) (commonDir R a) else 0 := by
  let γ := LocScore.siteCurve a.1 (Bg.planeGenerator a.2) (joint R)
  let P t := ambientCoords D R.pole (copyLin D X i R.x (ambientConfig (γ t)))
  let χ t := X.liftCutoff D.grid D.strength D.nextStrength i R.x
    (γ t ∘ Sum.inl) (γ t ∘ Sum.inr)
  let f t := ∑ j, if pull D X i R.x j = b.1 then
    commonCorrection R τ b.2 j (P t) else 0
  let F j := commonCorrection R τ b.2 j
  let d := ∑ j, if pull D X i R.x j = b.1 then
    fderiv ℝ (F j) (common R) (commonDir R a) else 0
  have hγ0 : γ 0 = joint R := LocScore.siteCurve_zero _ (Bg.Harmonics.plane_skew _) _
  have hP0 : P 0 = common R := by
    dsimp only [P]
    rw [hγ0, copyLin_trace]
  have hP : HasDerivAt P (commonDir R a) 0 := common_curve_hasDerivAt R a
  have hχ0 : χ 0 = 1 := by
    change X.liftCutoff D.grid D.strength D.nextStrength i R.x
      (γ 0 ∘ Sum.inl) (γ 0 ∘ Sum.inr) = 1
    rw [hγ0]
    exact hχ
  have hf : HasDerivAt f d 0 := by
    unfold f d
    apply HasDerivAt.fun_sum
    intro j _
    by_cases hj : pull D X i R.x j = b.1
    · simp only [hj, ite_true]
      have h := (hd j).hasFDerivAt
      rw [← hP0] at h
      simpa only [Function.comp_def, hP0, F] using h.comp_hasDerivAt 0 hP
    · simp only [hj, ite_false]
      exact hasDerivAt_const _ _
  have hb : Real.exp 1 ≤ D.strength := (Real.le_log_iff_exp_le H.strength_pos).mp
    (by linarith [H.log])
  have hb' : 0 ≤ D.nextStrength := by linarith [H.next,H.strength_pos]
  have hγder : DifferentiableAt ℝ (fun t => ambientConfig (γ t)) 0 := by
    apply (hasDerivAt_pi.mpr (fun j => LocScore.hasDerivAt_siteCurve a.1
      (Bg.Harmonics.plane_skew a.2) (joint R) j)).differentiableAt
  have hχdiff : DifferentiableAt ℝ χ 0 := by
    have hh := (cutoff_smooth D X i R.x).differentiable (by simp)
    have he := (hh _).comp 0 hγder
    simpa only [Function.comp_def, cutoff_trace D X i H.strength_pos.le hb', χ] using he
  have hmax : IsLocalMax χ 0 := Filter.Eventually.of_forall fun t => by
    rw [hχ0]
    exact ((LiftChords.proof X D.grid D.strength D.nextStrength 1 i R.x hb hb').2.2
      (γ t ∘ Sum.inl) (γ t ∘ Sum.inr)).2.2.1
  have hχder : HasDerivAt χ 0 0 := hχdiff.hasDerivAt.congr_deriv hmax.deriv_eq_zero
  have hmain : HasDerivAt (fun t => prediction D X i (R.x,τ) b + χ t * f t) d 0 := by
    have h := (hasDerivAt_const 0 (prediction D X i (R.x,τ) b)).add (hχder.mul hf)
    change HasDerivAt (fun t => prediction D X i (R.x,τ) b + χ t * f t)
      (0 + (0 * f 0 + χ 0 * d)) 0 at h
    simpa only [hχ0, zero_mul, one_mul, zero_add] using h
  have hγcont : ContinuousAt γ 0 :=
    (SpinRough.siteCurve_continuous_time _ (Bg.Harmonics.plane_skew _) _).continuousAt
  have hnear := read_eventually R
  rw [← hγ0] at hnear
  have he : (fun t => D.kernel X i (γ t ∘ Sum.inl) (γ t ∘ Sum.inr) (R.x,τ) b)
      =ᶠ[𝓝 0] fun t => prediction D X i (R.x,τ) b + χ t * f t := by
    filter_upwards [hγcont.tendsto.eventually hnear] with t ht
    rw [kernel_formula]
    rw [copied_input, copied_output]
    simp only [χ, f, commonCorrection, P, ht]
  exact LocScore.wordDeriv_singleton _ _ _ _ (hmain.congr_of_eventuallyEq he)

end Receiver

end SigmaModel.PinLocalBoundsAux


