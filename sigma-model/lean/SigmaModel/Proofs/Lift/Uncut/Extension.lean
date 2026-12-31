module

public import SigmaModel.Proofs.Lift.Uncut.Readback
public import SigmaModel.Proofs.Lift.Uncut.Columns

/-! Ambient extension of the uncut coefficient, L3995 and L4011–L4016. -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore LiftFlat LiftFlatProof LiftVelocity LiftPushforward Filter
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L]

@[expose] def ambientUncut (D : LiftStepData n L) (e : Sph n)
    (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n) (u : AmbientPair D) : ℝ :=
  liftPlaneKernel (LiftUncut.pred D) x α + spinNoise D.strength *
    ∑ j : Fin n, ambientColumn D e x j u * commonVelocity D e α (ambientCoords D e u) (x.1,j)

open Classical in
structure RawReady (D : LiftStepData n L) : Prop where
  chart : ChartReady D
  posDef : ∀ V : Config (Coarse D) n, (LiftUncut.cov D V).PosDef
  polynomial : ∀ V : Config (Coarse D) n, HasPolynomialJets (D.chart.perturbation V) ∧
    ∀ α : LiftLabel (Coarse D) n, HasPolynomialJets (LiftUncut.source D V (Pi.single α 1))

private theorem chartScale (D : LiftStepData n L) (hr : ChartReady D) :
    ChartScale D.chart := by
  refine ⟨by change 1 < Real.log D.strength; linarith [hr.log_ge], noise_pos hr, ?_⟩
  have ht := hr.scale_small
  have hδ : (8*(n+2:ℝ))⁻¹ ≤ (16:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  change 2 * spinNoise D.strength * Real.log D.strength^60 < 1/2
  change spinNoise D.strength * Real.log D.strength^60 < _ at ht
  have hh := ht.trans_le hδ
  norm_num at hh
  linarith

/-- The ambient expression agrees with the uncut coefficient on the open positive
hemispheres, whether or not the radial clipping is active. -/
theorem ambientUncut_trace (D : LiftStepData n L) (hr : RawReady D) (e : Sph n)
    (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n)
    (p : Config (JointSite D) n)
    (hV : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n))
    (hq : ∀ x : Fine D, 0 < inner ℝ (p (Sum.inr (D.chart.parent x)) : Amb n)
      (p (Sum.inl x) : Amb n)) :
    ambientUncut D e x α (ambientConfig p) = D.uncut (p ∘ Sum.inl) (p ∘ Sum.inr) x α := by
  classical
  let q := p ∘ Sum.inl
  let V := p ∘ Sum.inr
  let g := spinNoise D.strength
  let w := ambientOutput D e (ambientConfig p)
  let z := ambientInput D e (ambientConfig p)
  let R := D.chart.commonFrame e V
  let rawz := D.chart.coordinates q V
  let a := LiftUncut.velocity D V (Pi.single α 1) rawz
  have hg : 0 < g := noise_pos hr.chart
  have hread : D.chart.outputAt e w = V := output_readback D e p hg.ne' hV
  have hz : z = Rᵀ *ᵥ rawz := input_readback D e p hg.ne'
  have hanti (i : Fine D) : -1 < inner ℝ (e : Amb n) (V (D.chart.parent i) : Amb n) :=
    lt_trans (by norm_num) (hV _)
  have hzback : R *ᵥ z = rawz := by
    rw [hz]
    exact LiftVelocity.frame_mul_transpose D.chart e V hanti rawz
  have hvel : commonVelocity D e α (w,z) = Rᵀ *ᵥ a := by
    rw [hz]
    exact velocity_frame D e V w α rawz hread hanti (hr.posDef V)
      (hr.polynomial V).1 ((hr.polynomial V).2 α)
  obtain ⟨hu, hv⟩ := positive_physical D e p hV hq
  have hwphys j : g • coordinatesAt w j = spinProj (e : Amb n) (V j : Amb n) :=
    output_physical D e (ambientConfig p) j hg.ne'
  have hzphys i : g • coordinatesAt z i = physicalInput (spinTriple D e i (ambientConfig p)) :=
    input_physical D e (ambientConfig p) i hg.ne'
  have hwu j : ‖g • coordinatesAt w j‖ < 1 := by rw [hwphys]; exact hu j
  have hzv i : ‖g • coordinatesAt z i‖ < 1 := by rw [hzphys]; exact hv i
  have hgraph (i : Fine D) : D.chart.openRead V rawz i = q i :=
    coordinates_graph D.chart V (chartScale D hr.chart) q i (hq i)
  have hsmall : |g| * ‖spinProj (e : Amb n) (coordinatesAt w (D.chart.parent x.1))‖ < 1 :=
    (mul_le_mul_of_nonneg_left (LiftFlatProof.projection_norm e _) (abs_nonneg g)).trans_lt
      (by simpa only [norm_smul, Real.norm_eq_abs] using hwu (D.chart.parent x.1))
  have hpoint := LiftVelocity.openRead_frame D.chart e w z x.1 hsmall
  rw [hread] at hpoint
  change D.chart.openRead V (R *ᵥ z) x.1 = _ at hpoint
  rw [hzback, hgraph] at hpoint
  have hpush := LiftVelocity.openRead_rotation D.chart e w z a x.1 x.2
    (fun i => hwu _) (hzv x.1) (fun i => by rw [hread]; exact hanti i)
  dsimp only at hpush
  rw [hread] at hpush
  change liftPlaneCoord x.2 (spinGenerator (commonPoint _) (-(fderiv ℝ
    (fun y => D.chart.openRead V y x.1) (R *ᵥ z) a))) = _ at hpush
  rw [hzback, ← hpoint, ← hvel] at hpush
  have hstrength : spinNoise D.chart.strength = g := rfl
  rw [hstrength] at hpush
  simp only [hwphys, hzphys] at hpush
  unfold ambientUncut LiftStepData.uncut
  change liftPlaneKernel (LiftUncut.pred D) x α + g *
      (∑ j : Fin n, ambientColumn D e x j (ambientConfig p) *
        commonVelocity D e α (w,z) (x.1,j)) =
    liftPlaneKernel (LiftUncut.pred D) x α + liftPlaneCoord x.2
      (spinGenerator (q x.1) (-(fderiv ℝ (fun y => D.chart.openRead V y x.1) rawz a)))
  rw [hpush]
  rfl

/-- A local smooth extension at every coherent pair. -/
theorem ambientUncut_smooth (D : LiftStepData n L) (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ}
    {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hl : D.IsLocal φ A F σpoly Bpoly d Cjet) (hupper : D.upper = C)
    (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n)
    (p : Config (JointSite D) n) (hp : LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e x α) (ambientConfig p) := by
  have hV j := (hp.1 j).1
  obtain ⟨hu, hv⟩ := coherent_physical_small D e p hr hp
  have hcoord := ambientCoords_smooth D e p hV
  have hvel := velocity_smooth hn φ A F σpoly Bpoly d c C hc hcC Cjet D hr hl hupper
    hspec e α (ambientCoords D e (ambientConfig p))
    (small_norm_lt_radius D hr (output_norm D e p hr hp.1))
  have hcomp := hvel.comp (ambientConfig p) hcoord
  have hcol j := ambientColumn_smooth D e x j p
    (by rw [real_inner_comm]; exact lt_trans (by norm_num) (hV _))
    ((hu _).trans_lt (by norm_num)) ((hv _).trans_lt (by norm_num))
  unfold ambientUncut
  exact contDiffAt_const.add (contDiffAt_const.mul
    (ContDiffAt.sum fun j _ => (hcol j).mul (contDiffAt_pi.mp hcomp (x.1,j))))

theorem ambientUncut_eventually (D : LiftStepData n L) (hr : RawReady D) (e : Sph n)
    (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n)
    (p : Config (JointSite D) n) (hp : LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    ∀ᶠ v in 𝓝 p, ambientUncut D e x α (ambientConfig v) =
      D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x α := by
  have hsite (i : JointSite D) :
      Continuous (fun v : Config (JointSite D) n => (v i : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hV (j : Coarse D) : ∀ᶠ v in 𝓝 p, 0 < inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n) :=
    (continuous_const.inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hp.1 j).1)
  have hq (i : Fine D) : ∀ᶠ v in 𝓝 p,
      0 < inner ℝ (v (Sum.inr (D.chart.parent i)) : Amb n) (v (Sum.inl i) : Amb n) :=
    ((hsite _).inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hp.2.1 i))
  filter_upwards [Filter.eventually_all.mpr hV, Filter.eventually_all.mpr hq] with v hV' hq'
  exact ambientUncut_trace D hr e x α v hV' hq'

end

end SigmaModel.LiftUncutSmoothProof
