module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Frame
import SigmaModel.Proofs.Compact.Minimum.Chart

/-!
# `RegularJetEstimate`: the two charts give the same potential

P2:L2708–2714. Near zero the potential in the moving frame is the pole chart potential after the
change of the fine variables. Its term of degree two is that of the pole chart at the predicted
field plus the fluctuation, and it splits into a completed square.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred Filter Set
open scoped Topology Matrix

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The data of one step which the Gaussian identity uses. -/
structure StepData (D : ConditionalData g d) : Prop where
  τpos : 0 < D.tests.τ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
    (ambientChart (chart D.tests.τ))
  rot : ∀ a : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
    D.incoming.U (rotConfig a q) = D.incoming.U q
  hess : IsScalarHessian D.incoming.U D.incoming.K
  qsum : ∀ y, ∑ x, g.Q D.φ y x = 1
  precision : ∃ c B a : ℝ, D.Precision c B a
  pos : D.stiffness.PosDef
  inv : D.stiffness⁻¹ = D.covariance

variable {D : ConditionalData g d} (h : StepData D)
include h

theorem StepData.psum (x : g.X) : ∑ Y, g.P D.φ D.incoming.K x Y = 1 := by
  obtain ⟨c, B, a, hP⟩ := h.precision
  exact hP.2.2.2.2.1 x

/-- The conditions near zero under which both forms of the potential are read. -/
theorem eventually_good :
    ∀ᶠ p in 𝓝 (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)),
      (∀ Y, ‖p.1 Y‖ < 1) ∧
      (∀ x, ‖fieldEquiv g.X d p.2 x‖ < 1 ∧
        ‖fieldEquiv g.X d p.2 x‖ / D.tests.τ < 1/32) ∧
      (∀ x, (∑ Y, g.P D.φ D.incoming.K x Y • driftChart (p.1 Y)) ≠ 0 ∧
        1 + inner ℝ (pole d) (frameT D p.1 x) ≠ 0 ∧ 0 < mSpin D p x 0) := by
  have hv (Y : g.Y) : Continuous fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => p.1 Y :=
    (continuous_apply Y).comp continuous_fst
  have hz (x : g.X) :
      Continuous fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => fieldEquiv g.X d p.2 x :=
    (continuous_apply x).comp ((fieldEquiv g.X d).continuous.comp continuous_snd)
  have hz0 (x : g.X) :
      fieldEquiv g.X d (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)).2 x = 0 := by
    rw [Prod.snd_zero, map_zero]
    rfl
  refine (eventually_all.mpr fun Y => ?_).and ((eventually_all.mpr fun x => ?_).and
    (eventually_all.mpr fun x => ?_))
  · refine ((hv Y).norm.tendsto 0).eventually_lt_const ?_
    simp
  · have h1 := (hz x).norm.tendsto 0
    have h2 := h1.div_const D.tests.τ
    rw [hz0, norm_zero] at h1 h2
    rw [zero_div] at h2
    exact (h1.eventually_lt_const one_pos).and (h2.eventually_lt_const (by norm_num))
  · have hT := (contDiffAt_frameT D h.psum x).continuousAt.tendsto
    have hm := (contDiffAt_mSpin D h.psum x).continuousAt.tendsto
    rw [Prod.fst_zero, frameT_zero D h.psum] at hT
    rw [mSpin_zero D h.psum] at hm
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · have hc : Continuous fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) =>
          ∑ Y, g.P D.φ D.incoming.K x Y • driftChart (p.1 Y) := by
        refine continuous_finsetSum _ fun Y _ => ?_
        have h1 : Continuous fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => driftChart (p.1 Y) :=
          continuous_driftChart.comp (hv Y)
        exact h1.const_smul (g.P D.φ D.incoming.K x Y)
      refine (hc.tendsto 0).eventually_ne ?_
      simp only [Prod.fst_zero, Pi.zero_apply, driftChart_zero]
      change ∑ Y, g.P D.φ D.incoming.K x Y • pole d ≠ 0
      rw [← Finset.sum_smul, h.psum, one_smul]
      exact pole_ne_zero
    · refine ((tendsto_const_nhds (x := pole d)).inner hT |>.const_add 1).eventually_ne ?_
      rw [real_inner_self_eq_norm_sq, norm_pole]
      norm_num
    · have h1 := ((PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) 0).tendsto _).comp hm
      refine h1.eventually_const_lt ?_
      change (0:ℝ) < (EuclideanSpace.single (0 : Fin (d+1)) (1 : ℝ)) 0
      simp

/-- Near zero the potential of the moving frame is the pole chart potential. -/
theorem framePot_eventuallyEq :
    framePot D =ᶠ[𝓝 0] fun p => chartPot D (frameMap D p) := by
  obtain ⟨c, B, a, hP⟩ := h.precision
  filter_upwards [eventually_good h] with p hp
  obtain ⟨hv, hz, hm⟩ := hp
  set V := spinV (g := g) p.1 with hVdef
  have hV (Y : g.Y) : (V Y : Amb (d+1)) = driftChart (p.1 Y) := spinV_coe (hv Y).le
  have hT (x : g.X) : D.pred V x = frameT D p.1 x := by
    change hat (g.predict D.φ D.incoming.K V x) = _
    unfold Grid.predict frameT
    exact congrArg hat (Finset.sum_congr rfl fun Y _ => by rw [hV])
  have hTn (x : g.X) : ‖frameT D p.1 x‖ = 1 := by
    have h1 := (hm x).1
    unfold frameT hat
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
  have hcut (x : g.X) : cutCoord D.trunc D.tests.τ (euclidSite p.2 x) =
      fieldEquiv g.X d p.2 x := by
    have h1 : euclidSite p.2 x = fieldEquiv g.X d p.2 x := rfl
    unfold cutCoord
    rw [h1, D.trunc.one _ (hz x).2.le, one_smul]
  have hq (x : g.X) : D.q V (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) V) p.2 x =
      mSpin D p x := by
    change Real.sqrt (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite p.2 x)‖^2) • D.pred V x +
      transport (D.pred (fun _ => poleSpin d) x) (D.pred V x)
        (poleFrame d g.X x (cutCoord D.trunc D.tests.τ (euclidSite p.2 x))) = _
    rw [hcut, pred_pole D hP, hT]
    rfl
  have hmn (x : g.X) : ‖mSpin D p x‖ = 1 := by
    have h1 : mSpin D p x =
        poleRot d (frameT D p.1 x) (driftChart (fieldEquiv g.X d p.2 x)) :=
      (poleRot_driftChart (hTn x) (hm x).2.1 _).symm
    rw [h1, (poleRot d _).norm_map, norm_driftChart (hz x).1.le]
  have hm0 (x : g.X) : mSpin D p x ≠ 0 := by
    intro h0
    have h1 := hmn x
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  set q : Config g.X (d+1) := fun x => unitSpin (mSpin D p x) (hm0 x) with hqdef
  have hqm (x : g.X) : (q x : Amb (d+1)) = mSpin D p x := by
    change hat (mSpin D p x) = _
    rw [hat, hmn, inv_one, one_smul]
  have hcore : framePot D p = D.incoming.U q + g.Wzero D.φ q V := by
    have h1 : D.poleW p.1 p.2 =
        D.W V (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) V) p.2 := by
      unfold ConditionalData.poleW normalizedExtension
      rw [dite_eq_left (fun Y => driftChart_ne_zero (p.1 Y))]
      rfl
    have h2 : (fun x => cutCoord D.trunc D.tests.τ (euclidSite p.2 x)) =
        fun x => euclidSite p.2 x := by
      funext x
      rw [hcut]
      rfl
    have h3 : normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q V)
        (D.q V (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) V) p.2) =
        D.incoming.U q + g.Wzero D.φ q V := by
      rw [show D.q V (D.localFrame (fun _ => poleSpin d) (poleFrame d g.X) V) p.2 =
        fun x => (q x : Amb (d+1)) from funext fun x => (hq x).trans (hqm x).symm]
      exact normalizedExtension_spin (fun q => D.incoming.U q + g.Wzero D.φ q V) q
    have h4 : ∀ x, cutCoord D.trunc D.tests.τ (euclidSite p.2 x) = euclidSite p.2 x :=
      congrFun h2
    unfold framePot ConditionalData.poleCore
    rw [h1]
    unfold ConditionalData.W
    simp only [h3, h4]
    ring
  have hchart : chartField (fun x => polePart d (mSpin D p x)) =
      fun x => (q x : Amb (d+1)) := by
    funext x
    rw [hqm]
    exact driftChart_polePart (hmn x) (hm x).2.2
  have hf : fieldEquiv g.X d (frameMap D p).2 = fun x => polePart d (mSpin D p x) :=
    (fieldEquiv g.X d).apply_symm_apply _
  rw [hcore]
  unfold chartPot poleEnergyAt
  rw [hf, hchart, normalizedExtension_spin]
  refine congrArg (D.incoming.U q + ·) ?_
  unfold Grid.Wzero driftChartDiscrepancy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Grid.noiseChord Grid.mean
  have h1 : ∀ x, driftChart (polePart d (mSpin D p x)) = (q x : Amb (d+1)) := congrFun hchart
  simp only [h1, hV]
  rfl

theorem framePot_zero : framePot D 0 = chartPot D 0 := by
  rw [(framePot_eventuallyEq h).self_of_nhds]
  change chartPot D (frameMap D 0) = _
  rw [frameMap_zero D h.psum]

theorem contDiffAt_framePot : ContDiffAt ℝ (⊤ : ℕ∞) (framePot D) 0 := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (framePot_eventuallyEq h)
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (chartPot D) (frameMap D 0) := by
    rw [frameMap_zero D h.psum]
    exact contDiffAt_chartPot D h.τpos h.smooth h.qsum
  exact h1.comp 0 (contDiffAt_frameMap D h.psum)

theorem framePot_neg :
    ∀ᶠ p in 𝓝 (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)), framePot D (-p) = framePot D p := by
  have h1 : Tendsto (frameMap D) (𝓝 0) (𝓝 0) := by
    have := (contDiffAt_frameMap D h.psum).continuousAt.tendsto
    rwa [frameMap_zero D h.psum] at this
  have h2 : Tendsto (fun p : (g.Y → Amb d) × (g.X × Fin d → ℝ) => -p) (𝓝 0) (𝓝 0) := by
    have := (continuous_neg (G := (g.Y → Amb d) × (g.X × Fin d → ℝ))).tendsto 0
    rwa [neg_zero] at this
  have h3 := framePot_eventuallyEq h
  filter_upwards [h3, h2.eventually h3,
    h1.eventually (chartPot_neg D h.τpos h.rot)] with p hp hn he
  rw [hn, hp, frameMap_neg]
  exact he

/-- The quadratic terms of the two forms. -/
theorem taylorTerm_two_framePot (p : (g.Y → Amb d) × (g.X × Fin d → ℝ)) :
    taylorTerm (framePot D) 2 p = taylorTerm (chartPot D) 2 (p.1, shiftW D p.1 + p.2) := by
  have hline : HasDerivAt (fun r : ℝ => r • p) p 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const p
  have h1 := tendsto_taylorTerm_curve (contDiffAt_framePot h) (framePot_neg h) hline
    (zero_smul ℝ p)
  have h2 := tendsto_taylorTerm_curve (contDiffAt_chartPot D h.τpos h.smooth h.qsum)
    (chartPot_neg D h.τpos h.rot) (hasDerivAt_frameMap D h.psum p)
    (by rw [zero_smul, frameMap_zero D h.psum])
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have h3 : Tendsto (fun r : ℝ => r • p) (𝓝[>] 0) (𝓝 0) := by
    have h4 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (tendsto_id (x := 𝓝 (0:ℝ)))).smul_const p
    rwa [zero_smul] at h4
  filter_upwards [h3.eventually (framePot_eventuallyEq h)] with r hr
  rw [hr, framePot_zero h]

omit h in
/-- The Hessian of the incoming energy at the pole, as a form. -/
theorem taylorTerm_two_poleEnergyAt (h : StepData D) (u : g.X → Amb d) :
    taylorTerm (poleEnergyAt D) 2 u =
      (∑ x, ∑ x', D.incoming.K x x' * inner ℝ (u x) (u x')) / 2 := by
  set B := fderiv ℝ (fderiv ℝ (poleEnergyAt D)) 0 with hB
  have h1 : iteratedFDeriv ℝ 2 (poleEnergyAt D) 0 (fun _ => u) = B u u :=
    iteratedFDeriv_two_apply _ _ _
  have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (fun _ : g.X => (poleSpin d : Amb (d+1))) := by
    have hopen : IsOpen (ambientChart (chart (R := g.fine) (n := d+1) D.tests.τ)) :=
      CompactMinimumTools.isOpen_ambientChart (CompactMinimumTools.isOpen_chart _)
    have h0 := (eventually_chartField_mem D h.τpos).self_of_nhds
    rw [chartField_zero] at h0
    exact h.smooth.contDiffAt (hopen.mem_nhds h0)
  have ht (a : Amb d) : poleEmbed d a ∈ Bg.SpinTangent (poleSpin d) := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_pole_embed a
  have h2 (x x' : g.X) (a b : Amb d) :
      B (Pi.single x a) (Pi.single x' b) = D.incoming.K x x' * inner ℝ a b := by
    have h3 : B (Pi.single x a) (Pi.single x' b) = poleJet D.incoming.U ![x, x'] ![a, b] := by
      have h4 : poleJet D.incoming.U ![x, x'] ![a, b] =
          iteratedFDeriv ℝ 2 (poleEnergyAt D) 0
            (fun i => Pi.single (![x, x'] i) (![a, b] i)) := rfl
      rw [h4, iteratedFDeriv_two_apply]
      rfl
    rw [h3, poleJet_two _ hsm]
    have h5 := h.hess (poleSpin d) x x' ⟨poleEmbed d a, ht a⟩ ⟨poleEmbed d b, ht b⟩
    rw [h5]
    exact congrArg _ ((poleEmbed d).inner_map_map a b)
  have h6 : B u u = ∑ x, ∑ x', B (Pi.single x (u x)) (Pi.single x' (u x')) := by
    have hu : ∑ x, Pi.single x (u x) = u := Finset.univ_sum_single u
    calc B u u = B (∑ x, Pi.single x (u x)) (∑ x, Pi.single x (u x)) := by rw [hu]
      _ = _ := by
        rw [map_sum B (fun x => Pi.single x (u x)) Finset.univ, sum_apply]
        exact Finset.sum_congr rfl fun x _ =>
          map_sum (B (Pi.single x (u x))) (fun x' => Pi.single x' (u x')) Finset.univ
  unfold taylorTerm
  rw [h1, h6, Nat.factorial_two, Nat.cast_ofNat]
  exact congrArg (· / 2) (Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun x' _ => h2 x x' _ _)

end SigmaModel.RegularJetEstimate
