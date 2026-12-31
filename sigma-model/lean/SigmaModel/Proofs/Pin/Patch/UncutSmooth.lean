module

public import SigmaModel.Proofs.Pin.Patch.PushSmooth

/-! PinPatchTensor, L4411, L4485 and L4526: the uncut tensor admits a smooth
ambient germ at every coherent pair. -/

public section

namespace SigmaModel.PinPatch

open Bg LiftFlatScore LiftUncutSmoothProof Filter
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

theorem uncut_tensor_germ (H : AnalyticData D) (e : Sph n) (J : ℕ)
    (S : PinSource (Coarse D) n) (x y : LiftLabel (Fine D) n)
    (p : Config (JointSite D) n)
    (hc : LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    ∃ G : AmbientPair D → ℝ, ContDiffAt ℝ (⊤ : ENat) G (ambientConfig p) ∧
      ∀ᶠ v in 𝓝 p, G (ambientConfig v) =
        D.pinUncutTensor J (v ∘ Sum.inl) (v ∘ Sum.inr) S x y := by
  classical
  let u₀ := ambientConfig p
  let V₀ := p ∘ Sum.inr
  let w₀ := ambientOutput D e u₀
  let z₀ := rawCoordinates D u₀
  have he : outputTrace D e V₀ = w₀ := by
    rw [outputTrace_eq e (p ∘ Sum.inl) V₀]
    have hp' : Sum.elim (p ∘ Sum.inl) V₀ = p := by
      funext j
      cases j <;> rfl
    rw [hp']
  obtain ⟨U,K,hU,hK,hw₀,hUK,hdom,hi,hbound⟩ := output_neighbourhood H e V₀ hc.1
  let O : OutputWindow D e := ⟨U,K,hU,hK,hUK,hdom,hi,hbound⟩
  have hp : (w₀,z₀).1 ∈ O.openSet := by
    change w₀ ∈ U
    rwa [← he]
  have hInv := chartInverse_smooth H e O J S (w₀,z₀) hp
  let I := fun u => D.pinChartInverse J (D.chart.outputAt e (ambientOutput D e u)) S
    (rawCoordinates D u)
  have hg : 0 < spinNoise D.strength := noise_pos H.ready
  have hcoords : ContDiffAt ℝ (⊤ : ENat)
      (fun u => (ambientOutput D e u, rawCoordinates D u)) u₀ := by
    have h := ambientCoords_smooth D e p (fun j => (hc.1 j).1)
    exact h.fst.prodMk (rawCoordinates_smooth D).contDiffAt
  have hI : ContDiffAt ℝ (⊤ : ENat) I u₀ := by
    change ContDiffAt ℝ (⊤ : ENat)
      ((fun p : D.CommonCoords => D.pinChartInverse J (D.chart.outputAt e p.1) S p.2) ∘
        (fun u => (ambientOutput D e u, rawCoordinates D u))) u₀
    exact hInv.comp u₀ hcoords
  let P := fun u : AmbientPair D => Matrix.of (fun a j => ambientPush D a j u)
  let G := fun u => liftTensor (P u) (I u) x y
  refine ⟨G, ?_, ?_⟩
  · have hPush (a : LiftLabel (Fine D) n) (j : D.InputCoord) :
        ContDiffAt ℝ (⊤ : ENat) (fun u => P u a j) u₀ :=
      ambientPush_smooth D H e a j p hc
    have hentry (i j : D.InputCoord) := contDiffAt_pi.mp (contDiffAt_pi.mp hI i) j
    unfold G liftTensor
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ =>
      (hPush x i).mul (hentry i j)).mul (hPush y j)
  · have hsite (j : JointSite D) : Continuous (fun v : Config (JointSite D) n => (v j : Amb n)) :=
      continuous_subtype_val.comp (continuous_apply j)
    have hV (j : Coarse D) : ∀ᶠ v in 𝓝 p, 0 < inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n) :=
      (continuous_const.inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hc.1 j).1)
    filter_upwards [eventually_all.mpr hV] with v hv
    have hVread := output_readback D e v hg.ne' hv
    have hPtrace : P (ambientConfig v) = pushMatrix (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      ext a j
      exact ambientPush_trace D a j v
    unfold G I
    rw [hPtrace, hVread, rawCoordinates_trace]
    unfold LiftStepData.pinUncutTensor
    rfl

end

end SigmaModel.PinPatch
