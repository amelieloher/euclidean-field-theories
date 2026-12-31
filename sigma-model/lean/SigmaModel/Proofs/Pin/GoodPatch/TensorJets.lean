module

public import SigmaModel.Proofs.Pin.GoodPatch.Tensor
public import SigmaModel.Proofs.Pin.GoodPatch.KernelJets

/-! First-index tensor derivatives on the common completion, L4551–L4557. -/

public section

open Filter
open scoped Matrix Topology RealInnerProductSpace
namespace SigmaModel.PinGoodPatch.GoodPatch

open LiftGluingProof LiftGluingTools Tools ObsTorus LocScore SpinRough

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (P : GoodPatch D X i)

theorem central_parent_bound (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (y : AuxFine D) :
    ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (P.W V (D.chart.parent y) : Amb n)
      (P.Q q V y : Amb n)‖ ≤ P.H.s := by
  have h := parent_chord_bound D X i P.Y q V P.H.lawful P.H.coarse
    (by linarith [P.H.log])
    (patch_chords_mono D.grid D.strength D.nextStrength _ _ (common_subset P.H P.x)
      q V _ (by linarith [P.H.log]) hg) y
  dsimp only at h
  exact (by simpa only [LocScore.chartCoord, spinNoise, inv_inv] using
    (chartCoord_norm_le_chord D.strength (P.W V (D.chart.parent y)) (P.Q q V y)).trans h)

theorem coherent_input_curve (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (a : LiftLabel (AuxFine D) n) :
    ∀ᶠ t : ℝ in 𝓝 0, LiftCoherentPair D (V P.Y)
      (siteCurve a.1 (Bg.planeGenerator a.2) (P.Q q V) t) (P.W V) := by
  let Q := siteCurve a.1 (Bg.planeGenerator a.2) (P.Q q V)
  have hQ0 : Q 0 = P.Q q V := siteCurve_zero _ (Bg.Harmonics.plane_skew a.2) _
  have hc := P.common_coherent q V (P.weak_good q V hg)
  have hm (j : AuxFine D) : ∀ᶠ t : ℝ in 𝓝 0,
      0 < inner ℝ (P.W V (D.chart.parent j) : Amb n) (Q t j : Amb n) ∧
      ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (P.W V (D.chart.parent j) : Amb n)
        (Q t j : Amb n)‖ ≤ P.H.s ^ 50 := by
    apply eventually_coherent_spin (fun _ => P.W V (D.chart.parent j)) (fun t => Q t j)
      D.strength (P.H.s ^ 50) continuous_const
    · exact continuous_subtype_val.comp ((continuous_apply j).comp
        (siteCurve_continuous_time _ (Bg.Harmonics.plane_skew a.2) _))
    · rw [hQ0]
      exact hc.2.1 j
    · rw [hQ0]
      exact (P.central_parent_bound q V hg j).trans_lt
        (by simpa only [pow_one] using
          (pow_lt_pow_right₀ (by linarith [P.H.log] : 1 < P.H.s) (by decide : 1 < 50)))
  filter_upwards [Filter.eventually_all.mpr hm] with t ht
  refine ⟨hc.1, fun j => (ht j).1, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖((spinNoise D.strength)⁻¹ • Bg.spinProj (P.W V (D.chart.parent j.1) : Amb n)
    (Q t j.1 : Amb n) : Amb n) j.2‖ ≤ _
  exact (PiLp.norm_apply_le _ _).trans ((ht j.1).2.trans
    ((P.H.pow_mono 50 60 (by decide)).trans (by
      linarith [pow_nonneg (by linarith [P.H.log] : 0 ≤ P.H.s) 60])))

theorem tensor_cutoff_one {v r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V) :
    D.pinCutoff X i (P.realSite v) (P.realSite r) (P.H.s ^ 20) P.H.s (2 * P.H.s) q V = 1 := by
  classical
  have hS : P.tensorPatch v r ⊆ goodBlocks P.H P.x := by
    intro Z hZ
    rcases Finset.mem_union.mp hZ with h | h
    · exact local_subset P.H P.x _ (P.near_row hv) h
    · exact local_subset P.H P.x _ (P.near_row hr) h
  exact cutoff_eq_one X D.grid D.strength D.nextStrength i (P.tensorPatch v r)
    (by linarith [P.H.log]) q V
    (patch_chords_mono D.grid D.strength D.nextStrength _ _ hS q V _ (by linarith [P.H.log]) hg)

theorem tensor_value (order : ℕ) (hLocal : TensorLocal (D := D) order)
    {v r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18) (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (S : PinSource Lattice n) (hS : P.SourceSmall S) (τ η : Bg.RotPlane n) :
    D.pinLocalTensor order X i q V (P.realSource S) (P.realSite v, τ) (P.realSite r, η) =
      D.pinUncutTensor order (P.Q q V) (P.W V) (P.auxSource S)
        (P.H.A.proj v, τ) (P.H.A.proj r, η) := by
  rw [P.tensor_glue order hLocal hv hr q V (P.weak_good q V hg) S hS,
    P.tensor_cutoff_one hv hr q V hg, one_mul]

/-- The first-index rotation derivative of the tensor agrees with its central completion. -/
theorem tensor_deriv (order : ℕ) (hLocal : TensorLocal (D := D) order)
    {v r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18) (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (S : PinSource Lattice n) (hS : P.SourceSmall S) (τ η : Bg.RotPlane n) :
    liftBasisDeriv (P.realSite v, τ) (fun u =>
      D.pinLocalTensor order X i u V (P.realSource S) (P.realSite v, τ) (P.realSite r, η)) q =
    liftBasisDeriv (P.H.A.proj v, τ) (fun u =>
      D.pinUncutTensor order u (P.W V) (P.auxSource S)
        (P.H.A.proj v, τ) (P.H.A.proj r, η)) (P.Q q V) := by
  let a := (P.realSite v, τ)
  let a' := (P.H.A.proj v, τ)
  let C := fun u => D.pinUncutTensor order u (P.W V) (P.auxSource S)
    (P.H.A.proj v, τ) (P.H.A.proj r, η)
  let C₀ := fun u => C (P.Q u V)
  let χ := fun u => D.pinCutoff X i (P.realSite v) (P.realSite r)
    (P.H.s ^ 20) P.H.s (2 * P.H.s) u V
  calc
    _ = liftBasisDeriv a (fun u => χ u * C₀ u) q := by
      apply basisDeriv_congr (c := 0)
      filter_upwards [P.weak_input q V hg a] with t ht
      rw [add_zero]
      exact P.tensor_glue order hLocal hv hr _ V ht S hS τ η
    _ = liftBasisDeriv a C₀ q := by
      apply basisDeriv_mul_cutoff
      · exact cutoff_input_deriv X D.grid D.strength D.nextStrength i
          (P.tensorPatch v r) (by linarith [P.H.log]) q V a
      · exact P.tensor_cutoff_one hv hr q V hg
      · intro u
        exact cutoff_le_one X D.grid D.strength D.nextStrength i (P.tensorPatch v r)
          (by linarith [P.H.log]) u V
    _ = _ := by
      apply basisDeriv_congr (c := 0)
      filter_upwards [P.weak_input q V hg a, P.coherent_input_curve q V hg a'] with t ht hc
      rw [add_zero]
      let qt := siteCurve a.1 (Bg.planeGenerator τ) q t
      let Q't := siteCurve a'.1 (Bg.planeGenerator τ) (P.Q q V) t
      have h := (hLocal (P.auxSource S) a' (P.H.A.proj r, η)).2 0 (V P.Y) (V P.Y)
        Q't (P.Q qt V) (P.W V) (P.W V) hc (P.common_coherent qt V ht)
      have hzero : P.H.A.proj (D.grid.mat *ᵥ P.H.B.lift 0) = 0 := by
        have h0 : P.H.B.lift (P.H.B.proj 0) = 0 := by
          apply square_lift_proj
          simp [euclNorm, towerSide, NeZero.pos (liftAuxSide D.strength)]
        rw [map_zero] at h0
        rw [h0, Matrix.mulVec_zero, map_zero]
      change (∀ u, P.H.A.dist a'.1 u ≤ P.H.s ^ 13 →
        P.Q qt V (u + P.H.A.proj (D.grid.mat *ᵥ P.H.B.lift 0)) = Q't u) → _ at h
      have hq (u : AuxFine D) (hu : P.H.A.dist a'.1 u ≤ P.H.s ^ 13) :
          P.Q qt V u = Q't u := by
        obtain ⟨d, hd, he⟩ := ObsTorus.exists_shortest P.H.A a'.1 u
        let z := v+d
        have hz : P.H.A.proj z = u := by
          rw [map_add, hd]
          change a'.1 + (u - a'.1) = u
          abel
        have hz' : euclNorm z ≤ P.H.s ^ 19 :=
          (euclNorm_add_le v d).trans ((show euclNorm v + euclNorm d ≤ 5 * P.H.s ^ 18 by
            linarith [P.H.pow_mono 13 18 (by decide)]).trans
              (P.H.pow_mul_le 5 (by linarith [P.H.log]) 18))
        rw [← hz]
        exact P.input_rotation_read q V v z
          (hv.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18)) hz' τ t
      have hh := h (fun u hu => by rw [hzero, add_zero]; exact hq u hu) (by simp)
      have hshift : pinSourceShift 0 (P.auxSource S) = P.auxSource S := by
        rcases P.auxSource S with a | ⟨a,b⟩ <;> simp [pinSourceShift]
      simpa only [hzero, add_zero, hshift] using hh

end SigmaModel.PinGoodPatch.GoodPatch
