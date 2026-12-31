module

public import SigmaModel.Proofs.Lift.Uncut.Readback
public import SigmaModel.Proofs.Lift.OneSmooth.Completion
public import SigmaModel.Proofs.Pin.LocalBounds.Completion

/-! Common-coordinate first derivatives for PinLocalBounds, L4495–L4502.
The derivative estimate sharpens Lift/Uncut/PhysicalCoordinates.lean of this repository
by retaining the inverse noise factor. -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open Bg LiftFlatScore LiftUncutSmoothProof LiftFlat
open scoped Matrix RealInnerProductSpace

theorem ambientCoords_jets_sharp (n r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L),
      ∀ (e : Sph n) (p : Config (JointSite D) n),
      (∀ j : Coarse D, 0 ≤ inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n)) →
      LiftFlatScore.JetAt r (ambientCoords D e) (ambientConfig p) (K*(spinNoise D.strength)⁻¹) := by
  obtain ⟨B, hB, hj⟩ := physicalInput_jets n r
  let K := r.factorial * B
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hB
  refine ⟨K, hK, ?_⟩
  intro L _ D e p hanti
  let g := (spinNoise D.strength)⁻¹
  have hg0 : 0 ≤ g := inv_nonneg.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hg : ‖g‖ = g := Real.norm_of_nonneg hg0
  have hproj (i : Fin n) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      change ‖v i‖ ≤ ‖v‖
      exact PiLp.norm_apply_le v i
  have hout := SpinAuxPotential.jet_pi (show 0 ≤ K*(spinNoise D.strength)⁻¹ by positivity)
    fun i : OutputCoord D =>
      (((site_jet r (ambientConfig p) (Sum.inr i.1) (by simp [ambientConfig])).map
        (projection e)).smul g).map (EuclideanSpace.proj i.2) |>.mono (by
          calc
            _ ≤ 1 * (‖g‖ * (1 * 1)) := by
              gcongr
              · exact hproj _
              · exact projection_norm e
            _ ≤ K*(spinNoise D.strength)⁻¹ := by
              rw [mul_one, mul_one, one_mul]
              exact hg.le.trans (le_mul_of_one_le_left hg0 hK))
  have hin := SpinAuxPotential.jet_pi (show 0 ≤ K*(spinNoise D.strength)⁻¹ by positivity)
    fun i : InputCoord D => by
      let hp := spinTriple D e i.1 (ambientConfig p)
      have hpos : 0 ≤ inner ℝ hp.2.1 hp.1 := by
        rw [real_inner_comm]
        exact hanti (D.chart.parent i.1)
      have h := (triple_jet D e i.1 r p).comp (hj hp (by simp [hp,spinTriple])
        (by simp [hp,spinTriple,ambientConfig]) (by simp [hp,spinTriple,ambientConfig]) hpos)
      rw [max_self, one_pow, mul_one] at h
      exact ((h.smul g).map (EuclideanSpace.proj i.2)).mono (by
        calc
          _ ≤ 1 * (g*K) := by gcongr; all_goals first | exact hproj _ | exact hg.le
          _ = _ := by ring)
  have hout' : LiftFlatScore.JetAt r (ambientOutput D e) (ambientConfig p)
      (K*(spinNoise D.strength)⁻¹) := hout
  have hin' : LiftFlatScore.JetAt r (ambientInput D e) (ambientConfig p)
      (K*(spinNoise D.strength)⁻¹) := hin
  unfold ambientCoords
  simpa only [max_self] using hout'.pair hin'

section Direction

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def coordLinear : D.InputCoord ⊕ D.OutputCoord → D.CommonCoords →L[ℝ] ℝ
  | .inl j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  | .inr j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)

theorem coordLinear_norm (j : D.InputCoord ⊕ D.OutputCoord) : ‖coordLinear D j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  rcases j with j | j
  · exact (norm_le_pi_norm v.2 j).trans (norm_snd_le v)
  · exact (norm_le_pi_norm v.1 j).trans (norm_fst_le v)

theorem coord_direction_zero (e : Sph n) (p : Config (JointSite D) n)
    (hanti : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n))
    (v : AmbientPair D) (j : D.InputCoord ⊕ D.OutputCoord)
    (hz : match j with
      | .inl i => v (Sum.inl i.1) = 0 ∧ v (Sum.inr (D.chart.parent i.1)) = 0
      | .inr i => v (Sum.inr i.1) = 0) :
    coordLinear D j (fderiv ℝ (ambientCoords D e) (ambientConfig p) v) = 0 := by
  let u := ambientConfig p
  let f := ambientCoords D e
  let L := coordLinear D j
  have hline : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    have h := (hasDerivAt_const (0:ℝ) u).add ((hasDerivAt_id 0).smul_const v)
    change HasDerivAt (fun t : ℝ => u + t • v) (0 + (1:ℝ) • v) 0 at h
    simpa only [one_smul, zero_add] using h
  have hdf : HasFDerivAt f (fderiv ℝ f u) (u + (0:ℝ) • v) := by
    simpa using ((ambientCoords_smooth D e p hanti).differentiableAt
      (by simp)).hasFDerivAt
  have hcomp := hdf.comp_hasDerivAt 0 hline
  have h := L.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hconst : (fun t : ℝ => L (f (u + t • v))) = fun _ => L (f u) := by
    funext t
    rcases j with j | j
    · obtain ⟨h₁,h₂⟩ := hz
      change ambientInput D e (u+t•v) j = ambientInput D e u j
      simp only [ambientInput, spinTriple, Pi.add_apply, Pi.smul_apply, h₁, h₂, smul_zero,
        add_zero]
    · change ambientOutput D e (u+t•v) j = ambientOutput D e u j
      simp only [ambientOutput, Pi.add_apply, Pi.smul_apply, hz, smul_zero, add_zero]
  change HasDerivAt (fun t : ℝ => L (f (u + t • v))) _ 0 at h
  rw [hconst] at h
  exact h.unique (hasDerivAt_const 0 (L (f u)))

end Direction

section CopyGeometry

open LiftEdge LiftOneProof LiftOneSmoothProof Tools ObsTorus

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i)

/- Explicit copy map, as in Lift/OneSmooth/Completion.lean. Its application
formula is needed for direction support. -/
noncomputable def copyOutputSite (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) (j : AuxCoarse D) : Sites X i :=
  open Classical in
  if pull D X i x j ∈ patch D X i x then Sum.inr (pull D X i x j)
  else Sum.inr ((X.per (i+1)).proj (LiftOneProof.anchor D X i x))

noncomputable def copySite (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) : JointSite D → Sites X i :=
  open Classical in fun
  | .inr j => copyOutputSite D X i x j
  | .inl j =>
    if (X.per i).blockOf D.grid (X.per (i+1)) (pullFine D X i x j) ∈ patch D X i x
    then Sum.inl (pullFine D X i x j)
    else copyOutputSite D X i x (D.chart.parent j)

noncomputable def copyLin (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) : (Sites X i → Amb n) →L[ℝ] (JointSite D → Amb n) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sites X i => Amb n) (copySite D X i x j)

theorem copyLin_norm (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) : ‖copyLin D X i x‖ ≤ 1 := by
  apply ContinuousLinearMap.norm_pi_le_of_le _ zero_le_one
  intro j
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [ContinuousLinearMap.proj_apply, one_mul] using
      norm_le_pi_norm u (copySite D X i x j)

def actualParent (z : Sites X i) : X.Grp (i+1) :=
  match z with
  | .inl x => H.T.blockOf D.grid H.U x
  | .inr y => y

noncomputable def auxParent (z : JointSite D) : AuxCoarse D :=
  match z with
  | .inl x => D.chart.parent x
  | .inr y => y

private theorem output_copy_dist (x : X.Grp i) (j : AuxCoarse D) :
    H.U.dist (H.T.blockOf D.grid H.U x)
      (actualParent H (copyOutputSite D X i x j)) ≤ H.B.dist 0 j := by
  classical
  unfold copyOutputSite
  split
  · exact H.pull_dist x j
  · change H.U.dist (H.T.blockOf D.grid H.U x)
      (H.U.proj (LiftOneProof.anchor D X i x)) ≤ _
    change H.U.dist (H.T.blockOf D.grid H.U x) (H.T.blockOf D.grid H.U x) ≤ _
    have h := ObsTorus.dist_le H.U (x := H.T.blockOf D.grid H.U x)
      (y := H.T.blockOf D.grid H.U x) (z := 0) (by simp)
    exact h.trans (by simpa [euclNorm] using dist_nonneg H.B 0 j)

theorem copied_dist (x : X.Grp i) (j : JointSite D) :
    H.U.dist (H.T.blockOf D.grid H.U x)
      (actualParent H (copySite D X i x j)) ≤ H.B.dist 0 (auxParent (D := D) j) := by
  classical
  cases j with
  | inr j => exact output_copy_dist H x j
  | inl j =>
    simp only [copySite]
    split
    · change H.U.dist (H.T.blockOf D.grid H.U x)
        (H.T.blockOf D.grid H.U (pullFine D X i x j)) ≤ H.B.dist 0 (D.chart.parent j)
      rw [LiftOneProof.parent_pull D X i H.lawful H.period]
      exact H.pull_dist x _
    · exact output_copy_dist H x _

noncomputable def argumentParent (j : D.InputCoord ⊕ D.OutputCoord) : AuxCoarse D :=
  match j with
  | .inl j => D.chart.parent j.1
  | .inr j => j.1

noncomputable def argumentDist (j : D.InputCoord ⊕ D.OutputCoord)
    (Y : AuxCoarse D) : ℝ :=
  match j with
  | .inl j => (liftAux L D.strength).liftParentDist D.grid 0 j.1 Y
  | .inr j => L * H.B.dist j.1 Y

theorem argumentDist_nonneg (j : D.InputCoord ⊕ D.OutputCoord) (Y : AuxCoarse D) :
    0 ≤ argumentDist H j Y := by
  cases j
  · exact parentDist_nonneg _ _ _ _ _
  · exact mul_nonneg (Nat.cast_nonneg _) (dist_nonneg _ _ _)

theorem argumentDist_le (j : D.InputCoord ⊕ D.OutputCoord) (Y : AuxCoarse D) :
    H.B.dist (argumentParent (D := D) j) Y ≤ argumentDist H j Y + L := by
  cases j with
  | inl j =>
    have hh := LiftChordProof.parentDist_lower (liftAux L D.strength) H.lawful 0
      H.auxCoarse j.1 Y
    rw [H.side_eq] at hh
    change H.B.dist (D.chart.parent j.1) Y * L ≤ _ at hh
    change H.B.dist (D.chart.parent j.1) Y ≤ _
    have hd := dist_nonneg H.B (D.chart.parent j.1) Y
    exact (show H.B.dist (D.chart.parent j.1) Y ≤
      H.B.dist (D.chart.parent j.1) Y * L from le_mul_of_one_le_right hd H.side).trans
      (by exact hh)
  | inr j =>
    change H.B.dist j.1 Y ≤ L * H.B.dist j.1 Y + L
    exact (le_mul_of_one_le_left (dist_nonneg _ _ _) H.side).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem argument_weight (a : ℝ) (j : D.InputCoord ⊕ D.OutputCoord) (Y : AuxCoarse D) :
    D.polyWeight a Y j = Real.exp (a * argumentDist H j Y) := by
  rcases j with j | j
  · rfl
  · simp only [LiftStepData.polyWeight, Sum.elim_inr, argumentDist]
    rw [mul_assoc]

/-- If copying a single-site direction affects a common coordinate, its actual
coarse site is no farther than the auxiliary parent of that coordinate. -/
theorem copied_direction_support (x : X.Grp i) (z : Sites X i) (v : Sites X i → Amb n)
    (hv : ∀ j ≠ z, v j = 0) (e : Sph n) (p : Config (JointSite D) n)
    (hanti : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n))
    (j : D.InputCoord ⊕ D.OutputCoord)
    (h : coordLinear D j
      (fderiv ℝ (ambientCoords D e) (ambientConfig p) (copyLin D X i x v)) ≠ 0) :
    H.U.dist (H.T.blockOf D.grid H.U x) (actualParent H z) ≤
      H.B.dist 0 (argumentParent (D := D) j) := by
  classical
  by_contra! hfar
  apply h
  apply coord_direction_zero D e p hanti
  cases j with
  | inl j =>
    constructor
    · change v (copySite D X i x (.inl j.1)) = 0
      apply hv
      intro he
      have hh := copied_dist H x (.inl j.1)
      rw [he] at hh
      exact (not_le_of_gt hfar) hh
    · change v (copySite D X i x (.inr (D.chart.parent j.1))) = 0
      apply hv
      intro he
      have hh := copied_dist H x (.inr (D.chart.parent j.1))
      rw [he] at hh
      exact (not_le_of_gt hfar) hh
  | inr j =>
    change v (copySite D X i x (.inr j.1)) = 0
    apply hv
    intro he
    have hh := copied_dist H x (.inr j.1)
    rw [he] at hh
    exact (not_le_of_gt hfar) hh

/-- The copied coordinate derivative, divided by its exponential argument weight,
retains decay in the actual differentiation site. -/
theorem weighted_direction (x : X.Grp i) (z : Sites X i) (v : Sites X i → Amb n)
    (hv : ∀ j ≠ z, v j = 0) (hnv : ‖v‖ ≤ 1)
    (e : Sph n) (p : Config (JointSite D) n)
    (hanti : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n))
    (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hj : LiftFlatScore.JetAt 1 (ambientCoords D e) (ambientConfig p)
      (K * (spinNoise D.strength)⁻¹))
    (Y : AuxCoarse D) (j : D.InputCoord ⊕ D.OutputCoord) :
    |coordLinear D j
      (fderiv ℝ (ambientCoords D e) (ambientConfig p) (copyLin D X i x v))| ≤
      (K * (spinNoise D.strength)⁻¹ *
        Real.exp (a/2 * (H.B.dist 0 Y + L -
          H.U.dist (H.T.blockOf D.grid H.U x) (actualParent H z)))) *
      D.polyWeight a Y j := by
  let V := fderiv ℝ (ambientCoords D e) (ambientConfig p) (copyLin D X i x v)
  have hg : 0 ≤ (spinNoise D.strength)⁻¹ :=
    inv_nonneg.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hbound : |coordLinear D j V| ≤ K * (spinNoise D.strength)⁻¹ := by
    have hf := hj.2 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hf
    have hcopy : ‖copyLin D X i x v‖ ≤ 1 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa only [one_mul] using mul_le_mul (copyLin_norm D X i x) hnv
          (norm_nonneg v) (zero_le_one : (0:ℝ) ≤ 1))
    have hV : ‖V‖ ≤ K * (spinNoise D.strength)⁻¹ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_right (mul_nonneg hK hg) hcopy |>.trans'
          (mul_le_mul_of_nonneg_right hf (norm_nonneg _)))
    exact (ContinuousLinearMap.le_opNorm (coordLinear D j) V).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (coordLinear_norm D j)).trans hV)
  by_cases hzero : coordLinear D j V = 0
  · rw [hzero, abs_zero, argument_weight H]
    positivity
  have hd := copied_direction_support H x z v hv e p hanti j hzero
  have htri := dist_triangle H.B 0 Y (argumentParent (D := D) j)
  rw [dist_symm H.B Y (argumentParent (D := D) j)] at htri
  have harg := argumentDist_le H j Y
  have hd0 := argumentDist_nonneg H j Y
  have he : 0 ≤ a/2 * (H.B.dist 0 Y + L -
      H.U.dist (H.T.blockOf D.grid H.U x) (actualParent H z)) + a * argumentDist H j Y := by
    have hh : 0 ≤ H.B.dist 0 Y + L + argumentDist H j Y -
        H.U.dist (H.T.blockOf D.grid H.U x) (actualParent H z) := by
      linarith only [hd, htri, harg]
    nlinarith only [mul_nonneg (show 0 ≤ a/2 by positivity) hh,
      mul_nonneg (show 0 ≤ a/2 by positivity) hd0]
  change |coordLinear D j V| ≤ _
  refine hbound.trans ?_
  rw [argument_weight H, mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_right (mul_nonneg hK hg) (Real.one_le_exp he)

noncomputable def copyConfig (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) (q : Config (Sites X i) n) : Config (JointSite D) n :=
  q ∘ copySite D X i x

theorem copyConfig_output (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) (q : Config (Sites X i) n) :
    copyConfig D X i x q ∘ Sum.inr = completeV D X i x (q ∘ Sum.inr) := by
  classical
  funext j
  simp only [copyConfig, copySite, copyOutputSite, completeV, Function.comp_apply]
  split <;> rfl

theorem copyConfig_input (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) (q : Config (Sites X i) n) :
    copyConfig D X i x q ∘ Sum.inl = completeQ D X i x (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  classical
  funext j
  simp only [copyConfig, copySite, completeQ, Function.comp_apply]
  split
  · rfl
  · unfold copyOutputSite completeV
    split <;> rfl

theorem copyConfig_continuous (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) : Continuous (copyConfig D X i x) :=
  continuous_pi fun j => continuous_apply (copySite D X i x j)

theorem copyLin_trace (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x : X.Grp i) (q : Config (Sites X i) n) :
    copyLin D X i x (ambientConfig q) = ambientConfig (copyConfig D X i x q) := by
  funext j
  rfl

end CopyGeometry

section Readback

open LiftOneProof

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem commonRead_ambient (e : Sph n) (q : Config (JointSite D) n)
    (hb : Real.exp 1 ≤ D.strength)
    (hV : ∀ j : AuxCoarse D, 0 < inner ℝ (e : Amb n) (q (Sum.inr j) : Amb n))
    (hq : ∀ x : AuxFine D, 0 < inner ℝ (q (Sum.inr (D.chart.parent x)) : Amb n)
      (q (Sum.inl x) : Amb n))
    (hsize : ∀ x : AuxFine D, ‖(spinNoise D.strength)⁻¹ •
      Bg.spinProj (q (Sum.inr (D.chart.parent x)) : Amb n) (q (Sum.inl x) : Amb n)‖ ≤
        Real.log D.strength ^ 60) :
    D.commonRead e (ambientCoords D e (ambientConfig q)) = (q ∘ Sum.inl, q ∘ Sum.inr) := by
  have hg : spinNoise D.strength ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr ((Real.exp_pos _).trans_le hb)).ne'
  unfold LiftStepData.commonRead
  change (D.chart.read (D.chart.outputAt e (ambientOutput D e (ambientConfig q)))
      (D.chart.commonFrame e (D.chart.outputAt e (ambientOutput D e (ambientConfig q))) *ᵥ
        ambientInput D e (ambientConfig q)),
      D.chart.outputAt e (ambientOutput D e (ambientConfig q))) = _
  rw [output_readback D e q hg hV, input_readback D e q hg,
    LiftVelocity.frame_mul_transpose D.chart e (q ∘ Sum.inr)
      (fun x => (by norm_num : (-1:ℝ) < 0).trans (hV _))]
  congr 1
  exact LiftChartReadout.proof D.chart hb (q ∘ Sum.inl) (q ∘ Sum.inr)
    (fun x => ⟨hq x, hsize x⟩)

end Readback

end SigmaModel.PinLocalBoundsAux



