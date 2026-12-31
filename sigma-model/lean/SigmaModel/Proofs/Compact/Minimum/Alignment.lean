module

public import SigmaModel.Proofs.Compact.Minimum.AlignmentSmall
public import SigmaModel.Proofs.Compact.Minimum.SpinJets

/-!
# First derivative of the minimum at alignment, P2:L1051.

The root derivative vanishes by the zero forcing differential and the
invertibility of the scalar Hessian.
-/

public section

open scoped ENat Matrix Topology

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {b τ r E : ℝ} {I : Incoming g n}

theorem implicitHessian_action {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ)
    (u : (X → ℝ) × (Y → ℝ)) (v : X → ℝ) :
    implicitHessian F u *ᵥ v = fderiv ℝ F u (v, 0) := by
  have he : (v, (0 : Y → ℝ)) =
      ∑ i : X, v i • (Pi.single i (1 : ℝ), (0 : Y → ℝ)) := by
    ext j
    · simp [Prod.fst_sum, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [he, map_sum]
  funext x
  simp only [Matrix.mulVec, dotProduct, implicitHessian, Matrix.of_apply,
    implicitPartial, iteratedFDeriv_one_apply, Function.comp_apply, implicitDirection,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem root_derivative_at_constant (F : FamilyData g φ b τ I r E)
    (P : ParameterSetup g φ τ r I) (A : AlignmentSetup g φ I)
    {M c : ℝ} (G : MinimumGridData g φ b τ I r E M c)
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root (parameterDomain g τ))
    (hn : 0 < n) (e : Sph n) :
    F.root (flattenArray (fun _ : g.Y => (e : Amb n))) = 0 ∧
    fderiv ℝ F.root (flattenArray (fun _ : g.Y => (e : Amb n))) = 0 := by
  let V : Config g.Y n := fun _ => e
  let p := flattenArray (fun Y => (V Y : Amb n))
  have hV : V ∈ chart (8 * τ) := by
    intro f
    simp [V, chord, P.τ_pos]
  have hp := parameter_encode_mem g τ V hV
  let f := jointForce g φ I.K I.U b
  have hz : F.root p = 0 := by
    symm
    exact (family_root_property F P p hp).2.2 0 (by
      simp [Metric.mem_closedBall, P.r_pos.le]) (force_at_constant F P A e)
  have hrootD : DifferentiableAt ℝ F.root p :=
    ((hs p hp).contDiffAt ((parameterDomain_open g τ).mem_nhds hp)).differentiableAt (by simp)
  have hfD : DifferentiableAt ℝ f (0, p) := by
    have hF := family_force_smooth F P
    have hmem : ((0 : FineArray g n), p) ∈
        Metric.ball 0 (2 * r) ×ˢ parameterDomain g τ :=
      ⟨by simp [Metric.mem_ball, P.r_pos], hp⟩
    exact ((hF _ hmem).contDiffAt ((Metric.isOpen_ball.prod
      (parameterDomain_open g τ)).mem_nhds hmem)).differentiableAt (by simp)
  have hFd : HasFDerivAt (fun p => f (0, p)) 0 p :=
    force_derivative_at_constant F P A hn e
  have hconst : (fun p => f (F.root p, p)) =ᶠ[𝓝 p] (fun _ => (0 : FineArray g n)) := by
    filter_upwards [(parameterDomain_open g τ).mem_nhds hp] with w hw
    exact (family_root_property F P w hw).2.1
  have h₁ : HasFDerivAt (fun p => f (F.root p, p))
      (0 : CoarseArray g n →L[ℝ] FineArray g n) p :=
    (hasFDerivAt_const (0 : FineArray g n) p).congr_of_eventuallyEq hconst
  have hfD' : DifferentiableAt ℝ f (F.root p, p) := by rw [hz]; exact hfD
  have h₂ := HasFDerivAt.comp (f := fun w : CoarseArray g n => (F.root w, w)) p
    hfD'.hasFDerivAt (hrootD.hasFDerivAt.prodMk (hasFDerivAt_id p))
  have h₃ := HasFDerivAt.comp (f := fun w : CoarseArray g n => ((0 : FineArray g n), w)) p
    hfD.hasFDerivAt ((hasFDerivAt_const (0 : FineArray g n) p).prodMk (hasFDerivAt_id p))
  have hunit : IsUnit (implicitHessian f (0, p)) := by
    rw [← hz]
    exact (family_root_inverse F P G p hp).1
  refine ⟨hz, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hh₂ := congrArg (fun L : CoarseArray g n →L[ℝ] FineArray g n => L v)
    (h₂.fderiv.symm.trans h₁.fderiv)
  have hh₃ := congrArg (fun L : CoarseArray g n →L[ℝ] FineArray g n => L v)
    (h₃.fderiv.symm.trans hFd.fderiv)
  change fderiv ℝ f (F.root p, p) (fderiv ℝ F.root p v, v) = 0 at hh₂
  rw [hz] at hh₂
  change fderiv ℝ f (0, p) (0, v) = 0 at hh₃
  have hzero : fderiv ℝ f (0, p) (fderiv ℝ F.root p v, 0) = 0 := by
    have he : (fderiv ℝ F.root p v, (0 : CoarseArray g n)) =
        (fderiv ℝ F.root p v, v) - (0, v) := by simp
    rw [he, map_sub, hh₂, hh₃, sub_self]
  change fderiv ℝ F.root p v = 0
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  rw [Matrix.mulVec_zero, implicitHessian_action, hzero]

theorem readout_derivative_at_constant (F : FamilyData g φ b τ I r E)
    (P : ParameterSetup g φ τ r I) (A : AlignmentSetup g φ I)
    {M c : ℝ} (G : MinimumGridData g φ b τ I r E M c)
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root (parameterDomain g τ))
    (hn : 0 < n) (e : Sph n) (x : g.X) :
    fderiv ℝ (F.readout x) (flattenArray (fun _ : g.Y => (e : Amb n))) =
      fderiv ℝ (fun p => pole g φ I.K p x) (flattenArray (fun _ : g.Y => (e : Amb n))) := by
  let V : Config g.Y n := fun _ => e
  let p := flattenArray (fun Y => (V Y : Amb n))
  have hV : V ∈ chart (8 * τ) := by
    intro f
    simp [V, chord, P.τ_pos]
  have hp := parameter_encode_mem g τ V hV
  obtain ⟨hz, hD⟩ := root_derivative_at_constant F P A G hs hn e
  obtain ⟨J, _, _⟩ := family_jointPoint F P 0 p hp (by
    simp [Metric.mem_closedBall, P.r_pos.le])
  have hP (Y : g.Y) : ambientArray p Y ≠ 0 := by
    intro he
    have h := (J.input_norm Y).1
    norm_num [he] at h
  have hx : predicted g φ I.K p x ≠ 0 := by
    intro he
    have h := J.predict_norm x
    norm_num [he] at h
  have hgraph : DifferentiableAt ℝ (fun u : JointArray g n => graphRead g φ I.K u x) (0, p) :=
    (graphRead_smooth g φ I.K (0, p) hP x hx (by simp [tangentPart])).differentiableAt (by simp)
  have hrootD : DifferentiableAt ℝ F.root p :=
    ((hs p hp).contDiffAt ((parameterDomain_open g τ).mem_nhds hp)).differentiableAt (by simp)
  change F.root p = 0 at hz
  change fderiv ℝ F.root p = 0 at hD
  have hgraph' : DifferentiableAt ℝ (fun u : JointArray g n => graphRead g φ I.K u x)
      (F.root p, p) := by rw [hz]; exact hgraph
  have h₁ := HasFDerivAt.comp (f := fun w : CoarseArray g n => (F.root w, w)) p
    hgraph'.hasFDerivAt (hrootD.hasFDerivAt.prodMk (hasFDerivAt_id p))
  have h₂ := HasFDerivAt.comp (f := fun w : CoarseArray g n => ((0 : FineArray g n), w)) p
    hgraph.hasFDerivAt ((hasFDerivAt_const (0 : FineArray g n) p).prodMk (hasFDerivAt_id p))
  have he : (fun w : CoarseArray g n => graphRead g φ I.K (0, w) x) =
      fun w : CoarseArray g n => pole g φ I.K w x := by
    funext w
    simp [graphRead, tangentPart]
  change fderiv ℝ ((fun u : JointArray g n => graphRead g φ I.K u x) ∘
    fun p => (F.root p, p)) p = _
  rw [h₁.fderiv, ← he]
  change _ = fderiv ℝ ((fun u : JointArray g n => graphRead g φ I.K u x) ∘
    fun p => (0, p)) p
  rw [h₂.fderiv, hD, hz]

theorem alignment_jet (F : FamilyData g φ b τ I r E) (P : ParameterSetup g φ τ r I)
    (A : AlignmentSetup g φ I) {M c : ℝ} (G : MinimumGridData g φ b τ I r E M c)
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root (parameterDomain g τ))
    (hn : 0 < n) (e : Sph n) (x : g.X) (Y : g.Y) (v : Amb n) :
    jet (fun V => (F.Sstar V x : Amb n)) (fun _ => e) ![Y] ![v] =
      jet (fun V => g.T φ I.K V x) (fun _ => e) ![Y] ![v] := by
  let V : Config g.Y n := fun _ => e
  let w : g.Y → Amb n := fun _ => e
  let p := flattenArray w
  have hV : V ∈ chart (8 * τ) := by
    intro f
    simp [V, chord, P.τ_pos]
  have hp := parameter_encode_mem g τ V hV
  have hEq : normalizedExtension (fun V => (F.Sstar V x : Amb n)) =ᶠ[𝓝 w]
      F.readout x ∘ flattenArray := by
    filter_upwards [flattenArray.continuous.continuousAt.eventually
      ((parameterDomain_open g τ).mem_nhds hp)] with w hw
    exact F.normalized_read w hw x
  have hEq' : normalizedExtension (fun V => g.T φ I.K V x) =ᶠ[𝓝 w]
      (fun p => pole g φ I.K p x) ∘ flattenArray := by
    filter_upwards [flattenArray.continuous.continuousAt.eventually
      ((parameterDomain_open g τ).mem_nhds hp)] with w hw
    have hne : ∀ Y, w Y ≠ 0 := fun Y => by
      simpa using parameter_nonzero g τ (flattenArray w) hw Y
    rw [normalizedExtension_apply _ _ hne, Function.comp_apply]
    exact (pole_eq g φ I.K (flattenArray w) _ (fun Y => by
      rw [inputSpin, ambient_flatten]; rfl) x).symm
  have h₁ := (readout_smooth F P hs x p hp).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have h₂ : ContDiffAt ℝ 1 (fun p => pole g φ I.K p x) p := by
    have hp' (Y : g.Y) : ambientArray p Y ≠ 0 := parameter_nonzero g τ p hp Y
    have hpred : predicted g φ I.K p x ≠ 0 := by
      rw [inputSpin_eq g φ I.K p V (fun Y => by rw [inputSpin, ambient_flatten, hat_coe])]
      intro he
      have h := (P.domain V hV).1 x
      norm_num [he] at h
    exact (pole_smooth g φ I.K p hp' x hpred).of_le (by simp)
  unfold jet
  rw [(hEq.iteratedFDeriv ℝ 1).eq_of_nhds, (hEq'.iteratedFDeriv ℝ 1).eq_of_nhds,
    iteratedFDeriv_comp_linear_at (flattenArray (X := g.Y) (n := n)) (F.readout x) w 1 h₁
      (fun j => Pi.single (![Y] j) (![v] j)),
    iteratedFDeriv_comp_linear_at (flattenArray (X := g.Y) (n := n)) (fun p => pole g φ I.K p x)
      w 1 h₂ (fun j => Pi.single (![Y] j) (![v] j)),
    iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
  exact congrArg (fun L : CoarseArray g n →L[ℝ] Amb n => L (flattenArray (Pi.single Y v)))
    (readout_derivative_at_constant F P A G hs hn e x)

end

end SigmaModel.CompactMinimumTools
