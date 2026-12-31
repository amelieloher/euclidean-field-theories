module

public import SigmaModel.Defs.Hist.Jets
public import SigmaModel.Proofs.Compact.LocalCentres.Radial
import SigmaModel.Proofs.Prob.MixedJets.Nonnegative

/-!
# Derivatives of configurations along curves

First jets on a joint chart are derivatives along curves of configurations.
Taylor's inequality for a nonnegative function on the sphere product gives
`|D a|² ≤ 2 K a` (P2:L2110–2114). Used by `HistoryBirthScore` (P2:L2110–2128).
-/

public section

open SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.HistoryBirthScore

variable {X Y : Type} {n : ℕ}

/-- The ambient coordinates of a joint configuration. -/
@[expose] def amb (r : State X Y n) : X ⊕ Y → Amb n := fun y => (joinState r y : Amb n)

theorem normalizedExtension_amb {E : Type*} [Zero E] (f : State X Y n → E)
    (r : State X Y n) : normalizedExtension (f ∘ splitState) (amb r) = f r :=
  CompactLocalCentres.normalizedExtension_coe (f ∘ splitState) (joinState r)

theorem norm_amb (r : State X Y n) (y : X ⊕ Y) : ‖amb r y‖ = 1 := by
  have h := (joinState r y).property
  rwa [Metric.mem_sphere, dist_zero_right] at h

theorem continuous_splitState :
    Continuous (splitState : Config (X ⊕ Y) n → Config X n × Config Y n) :=
  (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
    (continuous_pi fun y => continuous_apply (Sum.inr y))

theorem amb_mem {D : Set (State X Y n)} {r : State X Y n} (hr : r ∈ D) :
    amb r ∈ ambientChart (splitState ⁻¹' D) :=
  CompactLocalCentres.ambientChart_coe _ (joinState r)
    (show splitState (joinState r) ∈ D from hr)

variable [Fintype X] [Fintype Y]

theorem isOpen_split {D : Set (State X Y n)} (hD : IsOpen D) :
    IsOpen (ambientChart (splitState ⁻¹' D)) :=
  CompactLocalCentres.isOpen_ambientChart _ (hD.preimage continuous_splitState)

theorem differentiableAt_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State X Y n → E} {D : Set (State X Y n)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (f ∘ splitState))
      (ambientChart (splitState ⁻¹' D)))
    {r : State X Y n} (hr : r ∈ D) :
    DifferentiableAt ℝ (normalizedExtension (f ∘ splitState)) (amb r) :=
  (hf.contDiffAt ((isOpen_split hD).mem_nhds (amb_mem hr))).differentiableAt (by simp)

/-- The chain rule for a smooth function of a curve of configurations. -/
theorem hasDerivAt_comp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State X Y n → E} {D : Set (State X Y n)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (f ∘ splitState))
      (ambientChart (splitState ⁻¹' D)))
    {γ : ℝ → State X Y n} {W : X ⊕ Y → Amb n}
    (hγ : HasDerivAt (fun t => amb (γ t)) W 0) (hr : γ 0 ∈ D) :
    HasDerivAt (fun t => f (γ t))
      (fderiv ℝ (normalizedExtension (f ∘ splitState)) (amb (γ 0)) W) 0 := by
  have h := (differentiableAt_ext hD hf hr).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (normalizedExtension_amb f (γ t)).symm)

/-- The curve obtained by moving one spin of `r` in the direction `v` and normalizing. -/
@[expose] noncomputable def curve [DecidableEq X] [DecidableEq Y] (r : State X Y n)
    (z : X ⊕ Y) (v : Amb n) (t : ℝ) : State X Y n := by
  classical
  exact splitState fun y =>
    if h : amb r y + t • (Pi.single z v : X ⊕ Y → Amb n) y ≠ 0 then unitSpin _ h
    else joinState r y

variable [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] in
theorem joinState_curve (r : State X Y n) (z : X ⊕ Y) (v : Amb n) (t : ℝ) (y : X ⊕ Y) :
    joinState (curve r z v t) y =
      if h : amb r y + t • (Pi.single z v : X ⊕ Y → Amb n) y ≠ 0 then unitSpin _ h
      else joinState r y := by
  cases y <;> rfl

omit [Fintype X] [Fintype Y] in
theorem joinState_curve_of_ne (r : State X Y n) {z y : X ⊕ Y} (h : y ≠ z) (v : Amb n)
    (t : ℝ) : joinState (curve r z v t) y = joinState r y := by
  have h0 : amb r y + t • (Pi.single z v : X ⊕ Y → Amb n) y = amb r y := by
    simp [Pi.single_eq_of_ne h]
  have hne : amb r y ≠ 0 := by
    intro hh
    have := norm_amb r y
    simp [hh] at this
  rw [joinState_curve, dite_eq_left (show amb r y + t • (Pi.single z v : X ⊕ Y → Amb n) y ≠ 0
    by rw [h0]; exact hne)]
  apply Subtype.ext
  change hat (amb r y + t • (Pi.single z v : X ⊕ Y → Amb n) y) = amb r y
  rw [h0]
  simp [hat, norm_amb]

omit [Fintype X] [Fintype Y] in
theorem curve_zero (r : State X Y n) (z : X ⊕ Y) (v : Amb n) : curve r z v 0 = r := by
  have h : joinState (curve r z v 0) = joinState r := by
    funext y
    have hne : amb r y + (0 : ℝ) • (Pi.single z v : X ⊕ Y → Amb n) y ≠ 0 := by
      intro hh
      have := norm_amb r y
      rw [zero_smul, add_zero] at hh
      simp [hh] at this
    rw [joinState_curve, dite_eq_left hne]
    apply Subtype.ext
    change hat (amb r y + (0 : ℝ) • (Pi.single z v : X ⊕ Y → Amb n) y) = amb r y
    simp [hat, norm_amb]
  exact congrArg splitState h

/-- Near zero the ambient line is read at the curve. -/
theorem eventually_ext_line {E : Type*} [Zero E] (f : State X Y n → E) (r : State X Y n)
    (z : X ⊕ Y) (v : Amb n) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      normalizedExtension (f ∘ splitState)
        (amb r + t • (Pi.single z v : X ⊕ Y → Amb n)) = f (curve r z v t) := by
  classical
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y,
      (amb r + t • (Pi.single z v : X ⊕ Y → Amb n)) y ≠ 0 := by
    rw [Filter.eventually_all]
    intro y
    have hc : ContinuousAt
        (fun t : ℝ => (amb r + t • (Pi.single z v : X ⊕ Y → Amb n)) y) 0 := by
      have : Continuous
          (fun t : ℝ => (amb r + t • (Pi.single z v : X ⊕ Y → Amb n)) y) := by
        simp only [Pi.add_apply, Pi.smul_apply]
        fun_prop
      exact this.continuousAt
    refine hc.eventually_ne ?_
    intro hh
    have := norm_amb r y
    simp only [zero_smul, add_zero] at hh
    simp [hh] at this
  filter_upwards [hne] with t ht
  rw [normalizedExtension, dite_eq_left ht]
  change f _ = f _
  congr 1
  apply congrArg splitState
  funext y
  rw [dite_eq_left (show amb r y + t • (Pi.single z v : X ⊕ Y → Amb n) y ≠ 0 from ht y)]
  rfl

/-- A first jet is the derivative along the curve. -/
theorem hasDerivAt_jet {f : State X Y n → ℝ} {r : State X Y n}
    (hf : DifferentiableAt ℝ (normalizedExtension (f ∘ splitState)) (amb r))
    (z : X ⊕ Y) (v : Amb n) :
    HasDerivAt (fun t => f (curve r z v t)) (jointJet f r ![z] ![v]) 0 := by
  have hj : jointJet f r ![z] ![v] =
      fderiv ℝ (normalizedExtension (f ∘ splitState)) (amb r)
        (Pi.single z v : X ⊕ Y → Amb n) := by
    simp [jointJet, jet, iteratedFDeriv_one_apply]
    rfl
  have hl : HasDerivAt (fun t : ℝ => amb r + t • (Pi.single z v : X ⊕ Y → Amb n))
      (Pi.single z v : X ⊕ Y → Amb n) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single z v : X ⊕ Y → Amb n)).const_add
      (amb r)
  have h0 : amb r + (0 : ℝ) • (Pi.single z v : X ⊕ Y → Amb n) = amb r := by simp
  have hd := hf.hasFDerivAt
  rw [← h0] at hd
  have h := hd.comp_hasDerivAt (0 : ℝ) hl
  rw [h0, ← hj] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ext_line f r z v] with t ht
  exact ht.symm

omit [Fintype X] [Fintype Y] in
/-- The curve has a tangent of norm at most the norm of the direction. -/
theorem hasDerivAt_amb_curve (r : State X Y n) (z : X ⊕ Y) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    ∃ W : X ⊕ Y → Amb n, HasDerivAt (fun t => amb (curve r z v t)) W 0 ∧ ∀ y, ‖W y‖ ≤ 1 := by
  classical
  let u : X ⊕ Y → Amb n := Pi.single z v
  let W : X ⊕ Y → Amb n := fun y => u y - inner ℝ (amb r y) (u y) • amb r y
  have hu : ∀ y, ‖u y‖ ≤ 1 := by
    intro y
    by_cases h : y = z
    · subst y
      simpa [u] using hv
    · simp [u, Pi.single_eq_of_ne h]
  refine ⟨W, ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro y
    have hq := norm_amb r y
    have hl : HasDerivAt (fun t : ℝ => amb r y + t • u y) (u y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u y)).const_add (amb r y)
    have hsq := hl.norm_sq
    simp only [zero_smul, add_zero] at hsq
    have hn : HasDerivAt (fun t : ℝ => ‖amb r y + t • u y‖) (inner ℝ (amb r y) (u y)) 0 := by
      have h1 := hsq.sqrt (by simp [hq])
      simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero, hq, one_pow,
        Real.sqrt_one, mul_one] at h1
      exact h1.congr_deriv (by ring)
    have hi := hn.inv (by simp [hq])
    simp only [zero_smul, add_zero, hq, one_pow, div_one] at hi
    have hm := hi.smul hl
    simp only [Pi.inv_apply, zero_smul, add_zero, hq, inv_one, one_smul] at hm
    have hm' : HasDerivAt (fun t : ℝ => ‖amb r y + t • u y‖⁻¹ • (amb r y + t • u y))
        (W y) 0 := by
      refine hm.congr_deriv ?_
      simp only [W, neg_smul, sub_eq_add_neg]
    refine hm'.congr_of_eventuallyEq ?_
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), amb r y + t • u y ≠ 0 := by
      refine hl.continuousAt.eventually_ne ?_
      intro hh
      simp only [zero_smul, add_zero] at hh
      simp [hh] at hq
    filter_upwards [hne] with t ht
    change (joinState (curve r z v t) y : Amb n) = _
    rw [joinState_curve, dite_eq_left (show amb r y + t • (Pi.single z v : X ⊕ Y → Amb n) y ≠ 0
      from ht)]
    rfl
  · intro y
    have hq := norm_amb r y
    have h2 : ‖W y‖ ^ 2 = ‖u y‖ ^ 2 - (inner ℝ (amb r y) (u y)) ^ 2 := by
      simp only [W]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hq, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_comm (amb r y)]
      ring
    have h3 : ‖W y‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg (u y)) (hu y) 2
      nlinarith [sq_nonneg (inner ℝ (amb r y) (u y))]
    nlinarith [norm_nonneg (W y)]

/-- Radial directions do not change a normalized extension. -/
theorem fderiv_ext_radial {f : State X Y n → ℝ} (r : State X Y n) (z : X ⊕ Y) (c : ℝ)
    (hf : DifferentiableAt ℝ (normalizedExtension (f ∘ splitState)) (amb r)) :
    fderiv ℝ (normalizedExtension (f ∘ splitState)) (amb r) (Pi.single z (c • amb r z)) = 0 := by
  classical
  let e : X ⊕ Y → Amb n := Pi.single z (c • amb r z)
  have hl : HasDerivAt (fun t : ℝ => amb r + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (amb r)
  have h0 : amb r + (0 : ℝ) • e = amb r := by simp
  have hd := hf.hasFDerivAt
  rw [← h0] at hd
  have h := hd.comp_hasDerivAt (0 : ℝ) hl
  rw [h0] at h
  have hconst : HasDerivAt (normalizedExtension (f ∘ splitState) ∘
      fun t : ℝ => amb r + t • e) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (normalizedExtension (f ∘ splitState) (amb r))
      ).congr_of_eventuallyEq ?_
    have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t * c := by
      have hc : ContinuousAt (fun t : ℝ => 1 + t * c) 0 := by fun_prop
      exact continuousAt_const.eventually_lt hc (by simp)
    filter_upwards [hpos] with t ht
    let a : X ⊕ Y → ℝ := fun y => if y = z then 1 + t * c else 1
    have ha : amb r + t • e = fun y => a y • amb r y := by
      funext y
      by_cases hy : y = z
      · subst y
        simp [e, a, add_smul, smul_smul]
      · simp [e, a, hy]
    change normalizedExtension (f ∘ splitState) (amb r + t • e) = _
    rw [ha]
    refine CompactLocalCentres.normalizedExtension_pos_scale _ _ _ fun y => ?_
    dsimp [a]
    split
    · exact ht
    · exact one_pos
  exact h.unique hconst

/-- Taylor's inequality for a nonnegative function (P2:L2110–2114). -/
theorem sq_jet_le {f : State X Y n → ℝ} (hf : SmoothOn f Set.univ) (h0 : ∀ r, 0 ≤ f r)
    (K : ℝ) (hK : 0 ≤ K)
    (h2 : ∀ r (I : Fin 2 → X ⊕ Y) v, (∀ i, ‖v i‖ ≤ 1) → |jointJet f r I v| ≤ K)
    (r : State X Y n) (z : X ⊕ Y) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    (jointJet f r ![z] ![v]) ^ 2 ≤ 2 * K * f r := by
  classical
  set F := normalizedExtension (f ∘ splitState) with hF
  have hq := norm_amb r z
  let w : Amb n := v - inner ℝ (amb r z) v • amb r z
  have hinner : inner ℝ (amb r z) w = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq]
    ring
  have hw : ‖w‖ ≤ 1 := by
    have h1 : ‖w‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ (amb r z) v) ^ 2 := by
      simp only [w]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hq, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_comm (amb r z)]
      ring
    have := pow_le_pow_left₀ (norm_nonneg v) hv 2
    nlinarith [sq_nonneg (inner ℝ (amb r z) v), norm_nonneg w]
  let e : X ⊕ Y → Amb n := Pi.single z w
  let p : ℝ → X ⊕ Y → Amb n := fun t => amb r + t • e
  have hp : ∀ t y, 1 ≤ ‖p t y‖ := by
    intro t y
    by_cases hy : y = z
    · rw [hy]
      have h1 : ‖p t z‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
        simp only [p, e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
        rw [norm_add_sq_real, real_inner_smul_right, hinner, hq, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        ring
      nlinarith [norm_nonneg (p t z), mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖)]
    · simp [p, e, hy, norm_amb]
  have hmem : ∀ t, p t ∈ ambientChart (splitState ⁻¹' (Set.univ : Set (State X Y n))) := by
    intro t
    refine ⟨fun y hh => ?_, trivial⟩
    have := hp t y
    rw [hh, norm_zero] at this
    linarith
  have hopen := isOpen_split (X := X) (Y := Y) (n := n) isOpen_univ
  have hcd : ∀ t, ContDiffAt ℝ (⊤ : ℕ∞) F (p t) := fun t =>
    hf.contDiffAt (hopen.mem_nhds (hmem t))
  have hline : ∀ t, HasDerivAt p e t := by
    intro t
    exact (((hasDerivAt_id t).smul_const e).const_add (amb r)).congr_deriv (one_smul ℝ e)
  let a : ℝ → ℝ := F ∘ p
  have ha : ContDiff ℝ 2 a := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hpc : ContDiffAt ℝ 2 p t := by
      have : ContDiff ℝ 2 p := by
        dsimp only [p]
        fun_prop
      exact this.contDiffAt
    exact ((hcd t).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp t hpc
  have ha0 : ∀ t, 0 ≤ a t := by
    intro t
    have : ∀ y, p t y ≠ 0 := (hmem t).1
    change 0 ≤ normalizedExtension (f ∘ splitState) (p t)
    rw [normalizedExtension, dite_eq_left this]
    exact h0 _
  have hd1 : ∀ t, HasDerivAt a (fderiv ℝ F (p t) e) t := fun t =>
    ((hcd t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hd2 : ∀ t, |deriv (deriv a) t| ≤ K := by
    intro t
    have hda : deriv a = fun t => fderiv ℝ F (p t) e := funext fun s => (hd1 s).deriv
    have hdF : DifferentiableAt ℝ (fderiv ℝ F) (p t) := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) (p t) :=
        (hcd t).fderiv_right (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      exact h1.differentiableAt (by simp)
    have h3 : HasDerivAt (fun s => fderiv ℝ F (p s) e) (fderiv ℝ (fderiv ℝ F) (p t) e e) t := by
      have := (hdF.hasFDerivAt.comp_hasDerivAt t (hline t)).clm_apply (hasDerivAt_const t e)
      simpa using this
    rw [hda, h3.deriv]
    have h4 : fderiv ℝ (fderiv ℝ F) (p t) e e = iteratedFDeriv ℝ 2 F (p t) ![e, e] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [h4]
    obtain ⟨q, -, hq'⟩ := CompactLocalCentres.iteratedFDeriv_normalizedExtension_at
      (f ∘ splitState) (splitState ⁻¹' Set.univ) (isOpen_univ.preimage continuous_splitState)
      hf (p t) (hmem t) 2
    rw [hF, hq', ContinuousMultilinearMap.compContinuousLinearMap_apply]
    let w' : Amb n := ‖p t z‖⁻¹ • w
    have hw' : ‖w'‖ ≤ 1 := by
      simp only [w', norm_smul, norm_inv, norm_norm]
      have := hp t z
      calc ‖p t z‖⁻¹ * ‖w‖ ≤ 1 * 1 :=
            mul_le_mul (inv_le_one_of_one_le₀ this) hw (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hs : CompactLocalCentres.scaleSites (fun x => ‖p t x‖⁻¹) e = Pi.single z w' := by
      funext y
      by_cases hy : y = z
      · subst y
        simp [e, w']
      · simp [e, hy]
    have h5 := h2 (splitState q) ![z, z] ![w', w'] (by
      intro i
      fin_cases i <;> exact hw')
    refine le_trans (le_of_eq ?_) h5
    have hqq : joinState (splitState q) = q := by
      funext y
      cases y <;> rfl
    unfold jointJet jet
    rw [hqq]
    congr 2
    funext i
    fin_cases i <;> simpa using hs
  have key := ProbNonnegativeJet.proof a K hK ha ha0 hd2 0
  have hp0 : p 0 = amb r := by simp [p]
  have hFr : DifferentiableAt ℝ F (amb r) := hp0 ▸ (hcd 0).differentiableAt (by simp)
  have ha00 : a 0 = f r := by
    change F (p 0) = f r
    rw [hp0]
    exact normalizedExtension_amb f r
  have hjet : jointJet f r ![z] ![v] = deriv a 0 := by
    rw [(hd1 0).deriv, hp0]
    have h1 : jointJet f r ![z] ![v] = fderiv ℝ F (amb r) (Pi.single z v) := by
      simp [jointJet, jet, iteratedFDeriv_one_apply, hF]
      rfl
    have h2 : (Pi.single z v : X ⊕ Y → Amb n) =
        e + Pi.single z (inner ℝ (amb r z) v • amb r z) := by
      simp only [e, ← Pi.single_add, w, sub_add_cancel]
    have h3 := fderiv_ext_radial (f := f) r z (inner ℝ (amb r z) v) hFr
    rw [h1, h2, map_add, h3, add_zero]
  rw [hjet, ← ha00, ← sq_abs]
  exact key

end SigmaModel.HistoryBirthScore
