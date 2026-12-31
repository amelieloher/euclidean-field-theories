module

public import SigmaModel.Statements.Drift.FiniteParts
import SigmaModel.Proofs.Drift.FiniteJoint.Expansion
import SigmaModel.Proofs.Drift.FiniteJoint.GaussianChange
import SigmaModel.Proofs.Drift.FiniteJoint.Gaussian
import SigmaModel.Proofs.Drift.FiniteJoint.EnergyJets
import SigmaModel.Proofs.Drift.TorusIntegrals.Coercivity
import SigmaModel.Proofs.Drift.TorusIntegrals.Cutoff
import SigmaModel.Proofs.Drift.FiniteJoint.Precision
import SigmaModel.Proofs.Drift.FiniteJoint.Grid
import SigmaModel.Proofs.Drift.FiniteJoint.Fold
import SigmaModel.Proofs.Drift.PlaneMap.Grid
import SigmaModel.Proofs.Drift.FiniteSide.Grid
import all SigmaModel.Proofs.Drift.Finite.PartitionGaussian

/-!
# DriftFiniteJointLaplace, L2204–2218 and L2472–2475

The joint integral is pinned at one output. Completion of the square
gives the fixed product Gaussian specified in the statement.
-/

public section

open MeasureTheory Filter Asymptotics
open scoped Matrix Kronecker Topology

namespace SigmaModel

open DriftFiniteJoint DriftTorus DriftMeanCoordinates

noncomputable section

namespace DriftFiniteJoint

private theorem fixed_joint_coefficients {d s : ℕ} [NeZero s] {Y : Type} [Fintype Y] [DecidableEq Y]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (hs : 3 ≤ s)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C₀ : ℝ} (ha : CoefBound a σ C₀)
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (hjet : IsDriftEnergyJet Finset.univ κ a T) (hd : 0 < d)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (j : Y) :
    let P := Periods.square s s
    let V := fun t => (T.eval t).fold P
    let K := Matrix.of (V 0).K
    let H := K + Qᵀ * Q
    let C := H⁻¹
    let S := 1 - Q * C * Qᵀ
    let μ := driftFiniteGaussian d (Bg.pinnedMatrix S j)⁻¹
    let ν := driftFiniteGaussian d C
    let W := fun k (z : FreeOutput Y j d × ((Site s s × Fin d) → ℝ)) =>
      let v := unpin z.1
      let u := fun x => predict (C * Qᵀ) v x + WithLp.toLp 2 (fun i => z.2 (x,i))
      driftFiniteCoeff k (fun t => driftFiniteJointAction Q (V t) t u v)
    let B := driftFiniteLogCoeffs (μ.prod ν) (W 1) (W 2)
    let U := driftFormalEnergy (n := d+1) P Finset.univ κ a
    H.PosDef ∧ (Bg.pinnedMatrix S j).PosDef ∧
    ∀ χ, IsDriftCutoff U χ →
      Integrable (W 1) (μ.prod ν) ∧ Integrable (fun z => W 1 z ^ 2) (μ.prod ν) ∧
      Integrable (W 2) (μ.prod ν) ∧
      ∃ c, DriftExpansion (fun t => Real.log (driftPartition U χ t) +
        (Fintype.card Y : ℝ) * Real.log (driftFiniteNormalizer d t))
          ((d : ℝ) * ((s : ℝ)^2 + (Fintype.card Y : ℝ) - 1) / 2) c B.1 B.2 := by
  intro P V K H C S μ ν W B U
  have hK : K = kinetic s κ := leading_kinetic hd hs hκ ha hh hT hjet
  obtain ⟨hH,hS⟩ := positive_precisions hκ j Q hQ
  change (kinetic s κ + Qᵀ * Q).PosDef at hH
  have hH' : H.PosDef := by simp only [H, hK]; exact hH
  have hS' : (Bg.pinnedMatrix S j).PosDef := by simp only [S, C, H, hK]; exact hS
  refine ⟨hH',hS', fun χ hχ => ?_⟩
  let E := JointField (Site s s) Y j d
  let Fphase := jointPhase (o := j) (d := d) P κ a Q
  let p (z : E) := Real.exp (-(-scaledExponent Fphase 0 z))
  let A (z : E) := laplaceScale z ^ 4 * iteratedDeriv 1 (fun w => Fphase (laplaceBase z,w)) 0
  let D (z : E) := laplaceScale z ^ 6 * (iteratedDeriv 2 (fun w => Fphase (laplaceBase z,w)) 0 / 2)
  let l := (Module.finrank ℝ E : ℝ) / 2
  obtain ⟨hAi,hDi,hAAi,M,hM,hp,hExp⟩ :=
    joint_partition_expansion hκ ha Q hQ hQ₀ 0 j hχ
  change Integrable (fun z => A z * p z) volume at hAi
  change Integrable (fun z => D z * p z) volume at hDi
  change Integrable (fun z => A z^2 * p z) volume at hAAi
  change 0 < ∫ z, p z at hp
  let L := jointCoordinateEquiv j d (C * Qᵀ)
  obtain ⟨c,hc,hint,hintg⟩ := jointCoordinate_volume j d (C * Qᵀ)
  let A₀ := Bg.pinnedMatrix S j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  let B₀ := H ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  let p₀ (z : FreeOutput Y j d × ((Site s s × Fin d) → ℝ)) :=
    Real.exp (-(z.1 ⬝ᵥ (A₀ *ᵥ z.1)) / 2 - (z.2 ⬝ᵥ (B₀ *ᵥ z.2)) / 2)
  have hA₀ : A₀.PosDef := hS'.kronecker Matrix.PosDef.one
  have hB₀ : B₀.PosDef := hH'.kronecker Matrix.PosDef.one
  obtain ⟨k,hk,hden⟩ := product_gaussian_density hA₀ hB₀
  have hμ : μ = Bg.gaussianCoords 0 A₀⁻¹ := by
    unfold μ driftFiniteGaussian A₀
    rw [Matrix.inv_kronecker, inv_one]
  have hν : ν = Bg.gaussianCoords 0 B₀⁻¹ := by
    unfold ν driftFiniteGaussian B₀ C
    rw [Matrix.inv_kronecker, inv_one]
  rw [← hμ, ← hν] at hden
  have hpm : Measurable p₀ := by unfold p₀ dotProduct Matrix.mulVec; fun_prop
  have hp₀ (z : _) : 0 ≤ p₀ z := Real.exp_nonneg _
  let : IsProbabilityMeasure μ := by unfold μ driftFiniteGaussian Bg.gaussianCoords; infer_instance
  let : IsProbabilityMeasure ν := by unfold ν driftFiniteGaussian Bg.gaussianCoords; infer_instance
  obtain ⟨hnorm, hmoment, hmomentI⟩ :=
    gaussian_density_integral volume (μ.prod ν) hk hpm hp₀ hden
  have hpL (z : _) : p (L z) = p₀ z := by
    unfold p p₀
    simp only [neg_neg]
    congr 1
    have h := jointPhase_zero hκ a Q hQ (L z)
    rw [jointCoordinate_fine, jointCoordinate_coarse, ← hK] at h
    have hq := joint_quadratic_split j d K Q hH' z
    dsimp only at hq
    change -scaledExponent Fphase 0 (L z) = _ at h
    rw [hq] at h
    linarith
  have hcoef (z : _) : A (L z) = -W 1 z ∧ D (L z) = -W 2 z := by
    have h := jointPhase_coefficients hκ hs ha hh hT hjet Q hQ (L z)
    let w (k : ℕ) := driftFiniteCoeff k (fun t =>
      driftFiniteJointAction Q (V t) t (fineTangent (L z)) (coarseTangent (L z)))
    change A (L z) = -w 1 ∧ D (L z) = -w 2 at h
    have hw (k : ℕ) : w k = W k z := by
      unfold w W
      have hf := jointCoordinate_fine j d (C * Qᵀ) z
      have hv := jointCoordinate_coarse j d (C * Qᵀ) z
      change fineTangent (L z) = _ at hf
      change coarseTangent (L z) = _ at hv
      rw [hf,hv]
    rw [hw,hw] at h
    exact h
  have hI₁ : Integrable (W 1) (μ.prod ν) := by
    apply hmomentI
    have h := (hintg (fun z => A z * p z) hAi).neg
    refine h.congr (ae_of_all _ fun z => ?_)
    change -(A (L z) * p (L z)) = W 1 z * p₀ z
    rw [hpL, (hcoef z).1]
    ring
  have hI₂ : Integrable (W 2) (μ.prod ν) := by
    apply hmomentI
    have h := (hintg (fun z => D z * p z) hDi).neg
    refine h.congr (ae_of_all _ fun z => ?_)
    change -(D (L z) * p (L z)) = W 2 z * p₀ z
    rw [hpL, (hcoef z).2]
    ring
  have hI₁₂ : Integrable (fun z => W 1 z ^ 2) (μ.prod ν) := by
    apply hmomentI
    refine (hintg (fun z => A z^2 * p z) hAAi).congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [hpL, (hcoef z).1, neg_sq]
  refine ⟨hI₁,hI₁₂,hI₂,?_⟩
  have hZ : (∫ z : E, p z) = c * k⁻¹ := by
    rw [hint p]
    change c * (∫ z, p (L z)) = _
    simp_rw [hpL]
    rw [hnorm]
  have hA : (∫ z : E, A z*p z) = c*k⁻¹ * (-(∫ z, W 1 z ∂μ.prod ν)) := by
    rw [hint (fun z => A z * p z)]
    change c * (∫ z, A (L z) * p (L z)) = _
    simp_rw [hpL, fun z => (hcoef z).1, hmoment]
    rw [integral_neg]
    ring
  have hD : (∫ z : E, (D z + A z^2/2)*p z) =
      c*k⁻¹ * (-(∫ z, W 2 z ∂μ.prod ν) + (∫ z, W 1 z ^ 2 ∂μ.prod ν)/2) := by
    rw [hint (fun z => (D z + A z^2/2) * p z)]
    change c * (∫ z, (D (L z) + A (L z)^2/2) * p (L z)) = _
    simp_rw [hpL, fun z => (hcoef z).1, fun z => (hcoef z).2, neg_sq, hmoment]
    have hn : Integrable (fun z => -W 2 z) (μ.prod ν) := hI₂.neg
    have hsum := integral_add hn (hI₁₂.div_const 2)
    change _ = _ at hsum
    change c * (k⁻¹ * (∫ z : FreeOutput Y j d × ((Site s s × Fin d) → ℝ),
      (-W 2 z + W 1 z^2/2) ∂μ.prod ν)) = _
    rw [hsum, integral_neg, integral_div]
    ring
  let Z (t : ℝ) := driftPartition U χ t * driftFiniteNormalizer d t ^ Fintype.card Y
  let zz := M * (∫ z : E, p z)
  let aa := M * (∫ z : E, A z*p z)
  let bb := M * (∫ z : E, (D z + A z^2/2)*p z)
  have hzz : 0 < zz := mul_pos hM hp
  have hE : (fun t => Z t / t ^ l - (zz + t*aa + t^2*bb)) =O[𝓝[>] 0] (fun t => t^3) := hExp
  have hlog := DriftFinite.scaled_log_expansion hzz hE
  have hZpos := (Bg.LaplaceLog.proof (fun t => Z t / t^l) zz aa bb hzz hE).1
  have he : (fun t => Real.log (Z t)) =ᶠ[𝓝[>] 0]
      (fun t => Real.log (driftPartition U χ t) +
        (Fintype.card Y : ℝ) * Real.log (driftFiniteNormalizer d t)) := by
    filter_upwards [hZpos, self_mem_nhdsWithin] with t ht ht'
    have htpos : 0 < t := ht'
    have hZ₀ : Z t ≠ 0 := by
      intro hz
      rw [hz, zero_div] at ht
      exact lt_irrefl _ ht
    unfold Z at hZ₀ ⊢
    have h₁ : driftPartition U χ t ≠ 0 := fun h => hZ₀ (by rw [h, zero_mul])
    have h₂ : driftFiniteNormalizer d t ^ Fintype.card Y ≠ 0 := fun h => hZ₀ (by rw [h, mul_zero])
    rw [Real.log_mul h₁ h₂, Real.log_pow]
  have hl : l = (d : ℝ) * ((s : ℝ)^2 + (Fintype.card Y : ℝ)-1) / 2 := by
    unfold l E JointField
    rw [pinned_field_dim, Fintype.card_sum]
    have hcard : 1 ≤ Fintype.card (Site s s) + Fintype.card Y := by
      have h := Fintype.card_pos (α := Site s s)
      omega
    simp only [Nat.cast_mul, Site, Fintype.card_prod, ZMod.card, Nat.add_sub_cancel]
    have hcard' : 1 ≤ s*s + Fintype.card Y := by
      simpa [Site, Fintype.card_prod, ZMod.card, pow_two] using hcard
    rw [Nat.cast_sub hcard', Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  have haa : aa / zz = B.1 := by
    unfold aa zz
    rw [hA,hZ,mul_div_mul_left _ _ hM.ne', mul_div_cancel_left₀ _ (mul_pos hc (inv_pos.mpr hk)).ne']
    rfl
  have hbb : bb / zz - (aa / zz)^2/2 = B.2 := by
    rw [haa]
    unfold bb zz
    rw [hD,hZ,mul_div_mul_left _ _ hM.ne', mul_div_cancel_left₀ _ (mul_pos hc (inv_pos.mpr hk)).ne']
    unfold B driftFiniteLogCoeffs
    dsimp only
    ring
  rw [hbb, haa, hl] at hlog
  refine ⟨Real.log zz, ?_⟩
  unfold DriftExpansion at hlog ⊢
  refine hlog.congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with t ht
  rw [ht]

end DriftFiniteJoint

theorem DriftFiniteJointLaplace.proof : DriftFiniteJointLaplace.Stmt := by
  intro d hd φ hφ F
  refine ⟨1, one_pos, fun h hh hh₀ => ⟨8, le_rfl, ?_⟩⟩
  intro L _ hL hdy σ C₀ κ a hκ ha T hT hjet s _ hs
  dsimp only
  let P := Periods.square (L*s) (L*s)
  let P' := Periods.square s s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
  have hsL : 3 ≤ L*s := hs.trans (by simpa using Nat.mul_le_mul_right s (by omega : 1 ≤ L))
  obtain ⟨A,hg⟩ := DriftFiniteSide.ordinary_grid_regular hφ hL
  have hQ := DriftPlaneMap.average_matrix_row_sum hg P P'
  have hQ₀ := average_nonneg hg P P'
  refine ⟨hQ, scalar_fold_symmetric hh hT P, quartic_fold_multilinear hh hT P,
    sextic_fold_multilinear hh hT P, scalar_fold_smooth hh hT P,
    quartic_fold_smooth hh hT P, sextic_fold_smooth T P, ?_⟩
  obtain ⟨hH,hS,hrest⟩ := fixed_joint_coefficients hκ hsL ha hh hT hjet (by omega : 0 < d)
    Q hQ hQ₀ (0 : Site s s)
  obtain ⟨c₀,δ,hc₀,hδ,hco⟩ :=
    DriftTorus.energy_pinned_zero_coercive (n := d+1) hκ a ha (0 : Site (L*s) (L*s))
  obtain ⟨χ,hχ⟩ := DriftTorus.cutoff_exists_of_pinned (0 : Site (L*s) (L*s)) hc₀ hδ hco
  obtain ⟨hi₁,hi₂,hi₃,_⟩ := hrest χ hχ
  refine ⟨hH,hS, hi₁, hi₂, hi₃, ?_⟩
  intro χ' hχ'
  obtain ⟨_,_,_,c,hc⟩ := hrest χ' hχ'
  refine ⟨c, ?_⟩
  have hcard : (Fintype.card (Site s s) : ℝ) = (s : ℝ)^2 := by
    simp [Site, Fintype.card_prod, ZMod.card, pow_two]
  rw [hcard] at hc
  exact hc

end

end SigmaModel
