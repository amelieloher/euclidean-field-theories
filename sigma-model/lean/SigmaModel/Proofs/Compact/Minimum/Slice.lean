module

public import SigmaModel.Proofs.Compact.Minimum.Joint
public import SigmaModel.Proofs.Compact.Minimum.Fixed
public import SigmaModel.Proofs.Compact.Minimum.ForceDeriv
public import SigmaModel.Proofs.Compact.Minimum.Root

/-!
# Relating the parameterized force to each fixed tangent problem, P2:L1053.
-/

public section

open scoped ENat Topology

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem slice_fderiv (f : ((X → ℝ) × (Y → ℝ)) → ℝ) (z : X → ℝ) (p : Y → ℝ)
    (hf : DifferentiableAt ℝ f (z, p)) (h : X → ℝ) :
    fderiv ℝ (fun z => f (z, p)) z h = fderiv ℝ f (z, p) (h, 0) := by
  have hs : HasFDerivAt (fun z : X → ℝ => (z, p))
      (ContinuousLinearMap.inl ℝ (X → ℝ) (Y → ℝ)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const p z)
  change fderiv ℝ (f ∘ fun z => (z, p)) z h = _
  rw [(hf.hasFDerivAt.comp z hs).fderiv]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem slice_hessian (f : ((X → ℝ) × (Y → ℝ)) → ℝ) (z : X → ℝ) (p : Y → ℝ)
    (hf : ContDiffAt ℝ 2 f (z, p)) (h k : X → ℝ) :
    iteratedFDeriv ℝ 2 (fun z => f (z, p)) z ![h, k] =
      iteratedFDeriv ℝ 2 f (z, p) ![(h, 0), (k, 0)] := by
  let j := ContinuousLinearMap.inl ℝ (X → ℝ) (Y → ℝ)
  have hs : HasFDerivAt (fun z : X → ℝ => (z, p)) j z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const p z)
  have hloc : ∀ᶠ w : X → ℝ in 𝓝 z, DifferentiableAt ℝ f (w, p) := by
    filter_upwards [hs.continuousAt.eventually (hf.eventually (by norm_num))] with w hw
    exact hw.differentiableAt (by norm_num)
  have he : (fun w => fderiv ℝ (fun w => f (w, p)) w k) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ f (w, p) (k, 0)) := by
    filter_upwards [hloc] with w hw
    exact slice_fderiv f w p hw k
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder := ((ContinuousLinearMap.apply ℝ ℝ (k, 0)).hasFDerivAt.comp z
    (hd.hasFDerivAt.comp z hs)).congr_of_eventuallyEq he
  have hsmooth : ContDiffAt ℝ 2 (fun z => f (z, p)) z :=
    hf.comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hd' := (hsmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv := ((ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp z hd'.hasFDerivAt).fderiv
  have hEq := congrArg (fun L : (X → ℝ) →L[ℝ] ℝ => L h) (hv.symm.trans hder.fderiv)
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, j,
    ContinuousLinearMap.inl_apply] using hEq

variable {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (I : Incoming g n) (b : ℝ)

theorem jointEnergy_slice_eventually (p : CoarseArray g n) (V : Config g.Y n)
    (T : Config g.X n) (hV : ∀ Y, inputSpin g p Y = (V Y : Amb n))
    (hT : ∀ x, pole g φ I.K p x = (T x : Amb n))
    (z : FineArray g n) (hz : ∀ x, ‖tangentArray T z x‖ < 1) :
    (fun v => jointEnergy g φ I.K I.U b (v, p)) =ᶠ[𝓝 z]
      fixedEnergy T (g.W φ b I.U V) := by
  have hnear : ∀ᶠ v : FineArray g n in 𝓝 z, ∀ x, ‖tangentArray T v x‖ < 1 := by
    apply Filter.eventually_all.mpr
    intro x
    exact (((continuous_apply x).comp (tangentArray T).continuous).norm.continuousAt.eventually_lt
      continuousAt_const (hz x))
  filter_upwards [hnear] with v hv
  let q : Config g.X n := fun x => ⟨movingChart (tangentArray T v) x, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact SpinOutput.norm_graph (T x) _ (hv x).le⟩
  rw [jointEnergy_eq g φ I.K I.U b (v, p) V T hV hT q (fun _ => rfl)]
  simp [fixedEnergy, normalTerm, hT, normalMap_apply]

theorem jointForce_eq_fixed (p : CoarseArray g n) (V : Config g.Y n)
    (T : Config g.X n) (hV : ∀ Y, inputSpin g p Y = (V Y : Amb n))
    (hT : ∀ x, pole g φ I.K p x = (T x : Amb n))
    (z : FineArray g n) (hz : ∀ x, ‖tangentArray T z x‖ < 1)
    (hs : DifferentiableAt ℝ (jointEnergy g φ I.K I.U b) (z, p)) :
    jointForce g φ I.K I.U b (z, p) = scalarForce (fixedEnergy T (g.W φ b I.U V)) z := by
  funext i
  rw [jointForce, ← slice_fderiv _ z p hs, scalarForce]
  rw [(jointEnergy_slice_eventually g φ I b p V T hV hT z hz).fderiv_eq]

theorem jointHessian_eq_fixed (p : CoarseArray g n) (V : Config g.Y n)
    (T : Config g.X n) (hV : ∀ Y, inputSpin g p Y = (V Y : Amb n))
    (hT : ∀ x, pole g φ I.K p x = (T x : Amb n))
    (z : FineArray g n) (hz : ∀ x, ‖tangentArray T z x‖ < 1)
    (hs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jointEnergy g φ I.K I.U b) (z, p))
    (i j : g.X × Fin n) :
    implicitHessian (jointForce g φ I.K I.U b) (z, p) i j =
      iteratedFDeriv ℝ 2 (fixedEnergy T (g.W φ b I.U V)) z ![Pi.single j 1, Pi.single i 1] := by
  unfold implicitHessian implicitPartial
  change iteratedFDeriv ℝ 1 (jointForce g φ I.K I.U b) (z, p)
    (fun _ => (Pi.single j 1, 0)) i = _
  have h := coordinateForce_deriv (jointEnergy g φ I.K I.U b)
    (fun i : g.X × Fin n => (Pi.single i 1, 0)) hs 1 (fun _ => (Pi.single j 1, 0)) i
  have he : (Fin.snoc (fun _ : Fin 1 => (Pi.single j 1, 0)) (Pi.single i 1, 0) :
      Fin 2 → JointArray g n) = ![(Pi.single j 1, 0), (Pi.single i 1, 0)] := by
    funext k
    fin_cases k <;> rfl
  rw [he] at h
  unfold jointForce
  rw [h, ← slice_hessian _ z p (hs.of_le (by simp))]
  rw [((jointEnergy_slice_eventually g φ I b p V T hV hT z hz).iteratedFDeriv ℝ 2).eq_of_nhds]

end

end SigmaModel.CompactMinimumTools
