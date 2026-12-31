module

public import SigmaModel.Proofs.Pin.GoodPatch.Context

/-! First-order gluing of the cut lift on the good patch, L4551 and L4555. -/

public section

open Filter
open scoped Matrix RealInnerProductSpace Topology
namespace SigmaModel.PinGoodPatch.GoodPatch

open LiftGluingProof LiftGluingTools Tools ObsTorus LocScore SpinRough

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (P : GoodPatch D X i)

theorem weak_good (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V) :
    ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s :=
  fun e => (hg e).trans (by linarith [P.H.log])

theorem weak_input (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (a : LiftLabel (X.Grp i) n) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) (siteCurve a.1 (Bg.planeGenerator a.2) q t) V e ≤ 2 * P.H.s := by
  have hc := (siteCurve_continuous_time a.1 (Bg.Harmonics.plane_skew a.2) q).prodMk
    (continuous_const (y := V))
  have hz : (siteCurve a.1 (Bg.planeGenerator a.2) q 0, V) = (q, V) := by
    rw [siteCurve_zero a.1 (Bg.Harmonics.plane_skew a.2) q]
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
  rw [hz] at ht
  exact ht.eventually (eventually_weak_good X D.grid D.strength D.nextStrength i
    (goodBlocks P.H P.x) (by linarith [P.H.log]) q V hg)

theorem weak_output (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (a : LiftLabel (X.Grp (i + 1)) n) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q (siteCurve a.1 (Bg.planeGenerator a.2) V t) e ≤ 2 * P.H.s := by
  have hc := (continuous_const (y := q)).prodMk
    (siteCurve_continuous_time a.1 (Bg.Harmonics.plane_skew a.2) V)
  have hz : (q, siteCurve a.1 (Bg.planeGenerator a.2) V 0) = (q, V) := by
    rw [siteCurve_zero a.1 (Bg.Harmonics.plane_skew a.2) V]
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
  rw [hz] at ht
  exact ht.eventually (eventually_weak_good X D.grid D.strength D.nextStrength i
    (goodBlocks P.H P.x) (by linarith [P.H.log]) q V hg)

theorem cutoff_one {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V) :
    X.liftCutoff D.grid D.strength D.nextStrength i (P.realSite v) q V = 1 := by
  let S := X.liftBlocks D.grid i (P.realSite v) (P.H.s ^ 14)
  have hS : S ⊆ goodBlocks P.H P.x := by
    intro Z hZ
    apply local_subset P.H P.x _ (P.near_row hv)
    have hZ' : X.liftParentDist D.grid i (P.realSite v) Z ≤ P.H.s ^ 14 := by
      simpa only [S, TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
        using hZ
    simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hZ'.trans (P.H.pow_mono 14 20 (by decide))
  exact cutoff_eq_one X D.grid D.strength D.nextStrength i S (by linarith [P.H.log])
    q V (patch_chords_mono D.grid D.strength D.nextStrength _ S hS q V _ (by linarith [P.H.log]) hg)

theorem kernel_value {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep P.H)
    {v w : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (τ η : Bg.RotPlane n) :
    D.kernel X i q V (P.realSite v, τ) (P.realCoarse w, η) =
      D.uncut (P.Q q V) (P.W V) (P.H.A.proj v, τ) (P.H.B.proj w, η) := by
  rw [P.kernel_glue hreg hform hcov hRange hv hw q V (P.weak_good q V hg),
    P.cutoff_one hv q V hg, one_mul]
  rfl

/-- Every fine argument of an active uncut column has a short representative. -/
theorem source_input_rep {w : Lattice} (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18)
    (y : (liftAux L D.strength).Grp 0)
    (hy : (liftAux L D.strength).liftParentDist D.grid 0 y (P.H.B.proj w) ≤ P.H.s ^ 11) :
    ∃ r, P.H.A.proj r = y ∧ euclNorm r ≤ P.H.s ^ 19 := by
  obtain ⟨v, hv, hd⟩ := parentDist_witness (liftAux L D.strength) D.grid 0
    P.H.auxCoarse y (P.H.B.proj w) w rfl
  refine ⟨D.grid.mat *ᵥ w + v, hv, ?_⟩
  have h := euclNorm_add_le (D.grid.mat *ᵥ w) v
  rw [norm_mat P.H.lawful, P.H.side] at h
  have hv' := P.H.near_norm (by decide : 1 ≤ 11) (hd.trans_le hy)
  exact h.trans ((show (L : ℝ) * euclNorm w + euclNorm v ≤ 34 * P.H.s ^ 18 by
    linarith [P.H.pow_mono 11 18 (by decide)]).trans
    (P.H.pow_mul_le 34 (by linarith [P.wide]) 18))

/-- Every coarse argument of an active uncut column has a short representative. -/
theorem source_output_rep {w : Lattice} (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18)
    (y : (liftAux L D.strength).Grp 1)
    (hy : (L : ℝ) * P.H.B.dist y (P.H.B.proj w) ≤ P.H.s ^ 11) :
    ∃ r, P.H.B.proj r = y ∧ (L : ℝ) * euclNorm r ≤ 64 * P.H.s ^ 18 := by
  obtain ⟨d, hd, he⟩ := ObsTorus.exists_shortest P.H.B (P.H.B.proj w) y
  rw [dist_symm] at he
  have hn : (L : ℝ) * euclNorm d ≤ P.H.s ^ 11 := by rw [he]; exact hy
  refine ⟨w + d, ?_, ?_⟩
  · rw [map_add, hd]; abel
  · have h := mul_le_mul_of_nonneg_left (euclNorm_add_le w d) (by positivity : (0 : ℝ) ≤ L)
    rw [mul_add] at h
    linarith [P.H.pow_mono 11 18 (by decide), pow_nonneg (by linarith [P.wide] : 0 ≤ P.H.s) 18]

/-- Rotating an input spin commutes with gluing the first derivative of a lift coefficient. -/
theorem kernel_input_deriv {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep P.H)
    {v w r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18) (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (τ η ζ : Bg.RotPlane n) :
    liftBasisDeriv (P.realSite r, ζ) (fun u =>
      D.kernel X i u V (P.realSite v, τ) (P.realCoarse w, η)) q =
    liftBasisDeriv (P.H.A.proj r, ζ) (fun u =>
      D.uncut u (P.W V) (P.H.A.proj v, τ) (P.H.B.proj w, η)) (P.Q q V) := by
  let a := (P.realSite r, ζ)
  let a' := (P.H.A.proj r, ζ)
  let C := fun u => D.uncutCorrection u (P.W V) (P.H.A.proj v, τ) (P.H.B.proj w, η)
  let C₀ := fun u => C (P.Q u V)
  let χ := fun u => X.liftCutoff D.grid D.strength D.nextStrength i (P.realSite v) u V
  let K := D.chartPrediction (P.Q q V) (P.W V) (P.H.A.proj v, τ) (P.H.B.proj w, η)
  calc
    _ = liftBasisDeriv a (fun u => χ u * C₀ u) q := by
      apply basisDeriv_congr (c := K)
      filter_upwards [P.weak_input q V hg a] with t ht
      rw [P.kernel_glue hreg hform hcov hRange hv hw _ V ht τ η]
      change K + _ = _ + K
      rw [add_comm]
    _ = liftBasisDeriv a C₀ q := by
      apply basisDeriv_mul_cutoff
      · exact cutoff_curve_differentiable X D.grid D.strength D.nextStrength i
          (P.realSite v) a q V (by linarith [P.H.log])
      · exact P.cutoff_one hv q V hg
      · intro u
        exact cutoff_le_one X D.grid D.strength D.nextStrength i _ (by linarith [P.H.log]) u V
    _ = liftBasisDeriv a' C (P.Q q V) := by
      apply basisDeriv_congr (c := 0)
      filter_upwards [] with t
      rw [add_zero]
      apply (hRange (P.H.B.proj w, η) (P.H.A.proj v, τ)).2 (V P.Y) _ _ _ _
        (P.common_coherent q V (P.weak_good q V hg)).1
        (P.common_coherent q V (P.weak_good q V hg)).1
      · intro y hy
        obtain ⟨z, hz, hz'⟩ := P.source_input_rep hw y hy
        rw [← hz]
        exact P.input_rotation_read q V r z
          (hr.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18)) hz' ζ t
      · intro _ _
        rfl
    _ = _ := by
      symm
      apply basisDeriv_congr (c := K)
      filter_upwards [] with t
      change K + _ = _ + K
      rw [add_comm]

theorem output_rotation_read (V : Config (X.Grp (i + 1)) n) (w z : Lattice)
    (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18)
    (hz : (L : ℝ) * euclNorm z ≤ 64 * P.H.s ^ 18)
    (ζ : Bg.RotPlane n) (t : ℝ) :
    P.W (siteCurve (P.realCoarse w) (Bg.planeGenerator ζ) V t) (P.H.B.proj z) =
      siteCurve (P.H.B.proj w) (Bg.planeGenerator ζ) (P.W V) t (P.H.B.proj z) := by
  classical
  have hw' : (L : ℝ) * euclNorm w ≤ 64 * P.H.s ^ 18 :=
    hw.trans (by gcongr; norm_num)
  have h := P.H.readOutput P.Y (siteCurve (P.realCoarse w) (Bg.planeGenerator ζ) V t)
    z (P.coarse_small_row hz)
  change P.W _ (P.H.B.proj z) = siteCurve _ _ _ _ (P.realCoarse z) at h
  rw [h]
  have hread := P.H.readOutput P.Y V z (P.coarse_small_row hz)
  change P.W V (P.H.B.proj z) = V (P.realCoarse z) at hread
  have hiff : P.realCoarse z = P.realCoarse w ↔ P.H.B.proj z = P.H.B.proj w := by
    constructor
    · intro h
      rw [P.coarse_rep_inj hz hw' h]
    · intro h
      have h₁ : P.H.B.lift (P.H.B.proj z) = z := by
        apply square_lift_proj
        simpa [PatchContext.B, towerSide] using P.H.coarse_rep_small (P.coarse_small_row hz)
      have h₂ : P.H.B.lift (P.H.B.proj w) = w := by
        apply square_lift_proj
        simpa [PatchContext.B, towerSide] using P.H.coarse_rep_small (P.coarse_small_row hw')
      rw [← h₁, h, h₂]
  apply Subtype.ext
  rw [siteCurve_apply _ (Bg.Harmonics.plane_skew ζ),
    siteCurve_apply _ (Bg.Harmonics.plane_skew ζ)]
  by_cases hzw : P.H.B.proj z = P.H.B.proj w
  · have hwread := P.H.readOutput P.Y V w (P.coarse_small_row hw')
    change P.W V (P.H.B.proj w) = V (P.realCoarse w) at hwread
    simp only [hiff.mpr hzw, hzw, ite_true, hwread]
  · simp only [hzw, ite_false, hread, mt hiff.mp hzw]

/-- The common output chart lies strictly inside its coherence domain on the good event. -/
theorem common_output_strict (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (j : (liftAux L D.strength).Grp 1) :
    ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (V P.Y : Amb n) (P.W V j : Amb n)‖ <
      P.H.s ^ 45 := by
  have h : Real.sqrt D.strength * ‖(P.W V j : Amb n) - V P.Y‖ ≤ P.H.s ^ 27 := by
    change Real.sqrt D.strength * ‖(liftCompleteOutput D X i P.Y
      (liftGluingBlocks D X i P.Y) V j : Amb n) - V P.Y‖ ≤ _
    unfold liftCompleteOutput
    dsimp only
    split_ifs with hj
    · apply output_small P.H P.x q V P.strength_pos P.next (P.weak_good q V hg)
      have hh : (L : ℝ) * P.H.U.dist
          (P.H.U.proj (P.H.U.lift P.Y + P.H.B.lift j)) P.Y ≤ P.H.s ^ 20 := by
        simpa only [liftGluingBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      rw [dist_symm]
      exact hh.trans (P.H.pow_mono 20 24 (by decide))
    · simp only [sub_self, norm_zero, mul_zero]
      exact pow_nonneg (by linarith [P.H.log]) _
  have hp : P.H.s ^ 27 < P.H.s ^ 45 :=
    pow_lt_pow_right₀ (by linarith [P.H.log]) (by decide)
  exact (by simpa only [spinNoise, inv_inv, LocScore.chartCoord] using
    (chartCoord_norm_le_chord D.strength (V P.Y) (P.W V j)).trans_lt (h.trans_lt hp))

/-- Positive hemisphere and a strict tangent-coordinate bound persist on continuous curves. -/
theorem eventually_coherent_spin (e W : ℝ → Sph n) (b R : ℝ)
    (he : Continuous (fun t => (e t : Amb n))) (hW : Continuous (fun t => (W t : Amb n)))
    (hpos : 0 < inner ℝ (e 0 : Amb n) (W 0 : Amb n))
    (hbound : ‖(spinNoise b)⁻¹ • Bg.spinProj (e 0 : Amb n) (W 0 : Amb n)‖ < R) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < inner ℝ (e t : Amb n) (W t : Amb n) ∧
      ‖(spinNoise b)⁻¹ • Bg.spinProj (e t : Amb n) (W t : Amb n)‖ ≤ R := by
  let f : ℝ → ℝ := fun t => inner ℝ (e t : Amb n) (W t : Amb n)
  let g : ℝ → ℝ := fun t => ‖(spinNoise b)⁻¹ • Bg.spinProj (e t : Amb n) (W t : Amb n)‖
  have hf : Continuous f := he.inner hW
  have hs : Continuous (fun t : ℝ => f t • (e t : Amb n)) := hf.smul he
  have hp : Continuous (fun t : ℝ => (W t : Amb n) - f t • (e t : Amb n)) := hW.sub hs
  have hsm : Continuous (fun t : ℝ => (spinNoise b)⁻¹ •
      ((W t : Amb n) - f t • (e t : Amb n))) :=
    (continuous_const (y := (spinNoise b)⁻¹)).smul hp
  have hg : Continuous g := hsm.norm
  have h₁ : {t : ℝ | 0 < f t} ∈ 𝓝 0 := (isOpen_lt continuous_const hf).mem_nhds hpos
  have h₂ : {t : ℝ | g t < R} ∈ 𝓝 0 := (isOpen_lt hg continuous_const).mem_nhds hbound
  filter_upwards [h₁, h₂] with t h₁ h₂
  exact ⟨h₁, (show g t < R from h₂).le⟩

/-- Coherence persists under a single auxiliary output rotation, with the possibly rotating
central pole of the corresponding actual configuration. -/
theorem coherent_output_curve (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (w : Lattice) (ζ : Bg.RotPlane n) :
    ∀ᶠ t : ℝ in 𝓝 0, D.chart.IsCoherent
      (siteCurve (P.realCoarse w) (Bg.planeGenerator ζ) V t P.Y)
      (siteCurve (P.H.B.proj w) (Bg.planeGenerator ζ) (P.W V) t) := by
  let e := fun t : ℝ => siteCurve (P.realCoarse w) (Bg.planeGenerator ζ) V t P.Y
  let W := fun t : ℝ => siteCurve (P.H.B.proj w) (Bg.planeGenerator ζ) (P.W V) t
  have he : Continuous (fun t => (e t : Amb n)) :=
    continuous_subtype_val.comp ((continuous_apply P.Y).comp
      (siteCurve_continuous_time _ (Bg.Harmonics.plane_skew ζ) _))
  have hW (j : (liftAux L D.strength).Grp 1) : Continuous (fun t => (W t j : Amb n)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp
      (siteCurve_continuous_time _ (Bg.Harmonics.plane_skew ζ) _))
  have he0 : e 0 = V P.Y := by dsimp [e]; rw [siteCurve_zero _ (Bg.Harmonics.plane_skew ζ)]
  have hW0 : W 0 = P.W V := siteCurve_zero _ (Bg.Harmonics.plane_skew ζ) _
  have hm (j : (liftAux L D.strength).Grp 1) : ∀ᶠ t : ℝ in 𝓝 0,
      0 < inner ℝ (e t : Amb n) (W t j : Amb n) ∧
      ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (e t : Amb n) (W t j : Amb n)‖ ≤ P.H.s ^ 45 := by
    apply eventually_coherent_spin e (fun t => W t j) D.strength (P.H.s ^ 45) he (hW j)
    · rw [he0, hW0]
      exact ((P.common_coherent q V (P.weak_good q V hg)).1 j).1
    · rw [he0, hW0]
      exact P.common_output_strict q V hg j
  exact Filter.eventually_all.mpr hm

/-- Rotating an output spin commutes with gluing the first derivative of a lift coefficient. -/
theorem kernel_output_deriv {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep P.H)
    {v w r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18)
    (hr : (L : ℝ) * euclNorm r ≤ 32 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (τ η ζ : Bg.RotPlane n) :
    liftBasisDeriv (P.realCoarse r, ζ) (fun U =>
      D.kernel X i q U (P.realSite v, τ) (P.realCoarse w, η)) V =
    liftBasisDeriv (P.H.B.proj r, ζ) (fun U =>
      D.uncut (P.Q q V) U (P.H.A.proj v, τ) (P.H.B.proj w, η)) (P.W V) := by
  let a := (P.realCoarse r, ζ)
  let a' := (P.H.B.proj r, ζ)
  let C := fun U => D.uncutCorrection (P.Q q V) U (P.H.A.proj v, τ) (P.H.B.proj w, η)
  let C₀ := fun U => D.uncutCorrection (P.Q q U) (P.W U)
    (P.H.A.proj v, τ) (P.H.B.proj w, η)
  let χ := fun U => X.liftCutoff D.grid D.strength D.nextStrength i (P.realSite v) q U
  let K := D.chartPrediction (P.Q q V) (P.W V) (P.H.A.proj v, τ) (P.H.B.proj w, η)
  calc
    _ = liftBasisDeriv a (fun U => χ U * C₀ U) V := by
      apply basisDeriv_congr (c := K)
      filter_upwards [P.weak_output q V hg a] with t ht
      rw [P.kernel_glue hreg hform hcov hRange hv hw q _ ht τ η]
      change K + _ = _ + K
      rw [add_comm]
    _ = liftBasisDeriv a C₀ V := by
      apply basisDeriv_mul_cutoff
      · exact cutoff_output_deriv X D.grid D.strength D.nextStrength i _ (by linarith [P.H.log])
          q V a
      · exact P.cutoff_one hv q V hg
      · intro U
        exact cutoff_le_one X D.grid D.strength D.nextStrength i _ (by linarith [P.H.log]) q U
    _ = liftBasisDeriv a' C (P.W V) := by
      apply basisDeriv_congr (c := 0)
      filter_upwards [P.weak_output q V hg a, P.coherent_output_curve q V hg r ζ] with t ht hc
      rw [add_zero]
      let Vt := siteCurve a.1 (Bg.planeGenerator ζ) V t
      apply (hRange (P.H.B.proj w, η) (P.H.A.proj v, τ)).2 (Vt P.Y) _ _ _ _
        (P.common_coherent q Vt ht).1 hc
      · intro y hy
        obtain ⟨z, hz, hz'⟩ := P.source_input_rep hw y hy
        rw [← hz]
        exact (P.H.readInput P.Y q Vt z hz').trans (P.H.readInput P.Y q V z hz').symm
      · intro y hy
        obtain ⟨z, hz, hz'⟩ := P.source_output_rep hw y hy
        rw [← hz]
        exact P.output_rotation_read V r z hr hz' ζ t
    _ = _ := by
      symm
      apply basisDeriv_congr (c := K)
      filter_upwards [] with t
      change K + _ = _ + K
      rw [add_comm]

end SigmaModel.PinGoodPatch.GoodPatch


