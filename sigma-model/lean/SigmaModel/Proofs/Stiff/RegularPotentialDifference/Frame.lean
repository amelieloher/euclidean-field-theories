module

public import SigmaModel.Defs.Stiff.Locality
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Stiff.Convexity.Blocks
public import SigmaModel.Proofs.Stiff.FrameTransport.Transport

/-! # Moving frame jets in RegularPotentialDifference (P2:L2681–2687). -/

public section

open Filter Set SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.RegularPotentialDifference

noncomputable section

variable {g : Grid} {d : ℕ}

abbrev Coarse (g : Grid) (d : ℕ) := g.Y → Amb (d+1)
abbrev Joint (g : Grid) (d : ℕ) := Coarse g d × EuclidCoords g.X d

structure Endpoint (D : ConditionalData g d) where
  V : Config g.Y (d+1)
  E : Frame d g.X
  frame : Stiff.IsFrame (D.pred V) E

variable {D : ConditionalData g d} (T : Endpoint D)

@[expose] def base : Coarse g d := fun y => (T.V y : Amb (d+1))

@[expose] def direction (k : g.X ⊕ g.Y) (v : Amb d × Amb (d+1)) : Joint g d :=
  match k with
  | .inl x => (0, ConditionalConvexity.insL x v.1)
  | .inr y => (Pi.single y v.2, 0)

theorem conditionalJet_shift {m : ℕ} (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)) :
    conditionalJet F T.V z I v =
      iteratedFDeriv ℝ m
        (fun p : Joint g d => normalizedExtension (fun W => F W (z + p.2)) (base T + p.1))
        0 (fun i => direction (I i) (v i)) := by
  let H := fun p : Joint g d => normalizedExtension (fun W => F W p.2) p.1
  change _ = iteratedFDeriv ℝ m (fun p => H ((base T, z) + p)) 0 _
  rw [iteratedFDeriv_comp_add_left, add_zero]
  unfold conditionalJet
  congr 1
  funext i
  cases I i with
  | inr y => rfl
  | inl x =>
    change (0, fun c : g.X × Fin d => if c.1 = x then (v i).1 c.2 else 0) =
      (0, ConditionalConvexity.insL x (v i).1)
    exact congrArg (Prod.mk (0 : Coarse g d))
      (funext fun c => (ConditionalConvexity.insL_apply x (v i).1 c).symm)

/-- Radial normalization close to a coarse base field. -/
theorem eventually_nonzero :
    ∀ᶠ w : Coarse g d in 𝓝 (base T), ∀ y, w y ≠ 0 := by
  rw [eventually_all]
  intro y
  exact (continuous_apply y).continuousAt.eventually_ne
    (CompactMinimumTools.spin_ne_zero (T.V y))

section Transport
variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]

private def transportOp (e : E →L[ℝ] F) (p f : F) : E →L[ℝ] F :=
  e - ((ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip
    ((1 + inner ℝ p f)⁻¹ • (p+f))).comp ((innerSL ℝ f).comp e)

private theorem transportOp_smooth (e : E →L[ℝ] F) (p : F) {w : P} {f : P → F}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f w) (hd : 1 + inner ℝ p (f w) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun s => transportOp e p (f s)) w := by
  let L := (ContinuousLinearMap.compL ℝ E F ℝ).flip e
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (innerSL ℝ (f s)).comp e) w :=
    L.contDiff.contDiffAt.comp w ((innerSL ℝ (E := F)).contDiff.contDiffAt.comp w hf)
  have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (1 + inner ℝ p (f s))⁻¹ • (p + f s)) w :=
    ((contDiffAt_const.add (contDiffAt_const.inner ℝ hf)).inv hd).smul (contDiffAt_const.add hf)
  let B : F →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ E ℝ F).comp
    (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip
  have hBL : ContDiff ℝ (⊤ : ℕ∞) (B : F → ((E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] F)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F)
      (F := (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] F) B
  have hB : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun s => B ((1 + inner ℝ p (f s))⁻¹ • (p + f s))) w :=
    hBL.contDiffAt.comp w hv
  exact contDiffAt_const.sub (hB.clm_apply hs)

end Transport

private theorem transportOp_apply (e : Amb d →L[ℝ] Amb (d+1)) (p f : Amb (d+1)) (u : Amb d) :
    transportOp e p f u = transport p f (e u) := by
  simp only [transportOp, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    innerSL_apply_apply, transport, div_eq_mul_inv, mul_smul]

/-- The transported frame as a continuous linear map on the fine tangent coordinates. -/
def frameMap (x : g.X) (W : Config g.Y (d+1)) : Amb d →L[ℝ] Amb (d+1) :=
  transportOp (T.frame x).2.1.choose.toContinuousLinearMap (D.pred T.V x) (D.pred W x)

theorem frameMap_apply (x : g.X) (W : Config g.Y (d+1)) (u : Amb d) :
    frameMap T x W u = D.localFrame T.V T.E W x u := by
  rw [frameMap, transportOp_apply, ConditionalData.localFrame]
  exact congrArg (transport (D.pred T.V x) (D.pred W x))
    (congrFun (T.frame x).2.1.choose_spec u).symm

theorem frameMap_base (x : g.X) (u : Amb d) : frameMap T x T.V u = T.E x u := by
  rw [frameMap_apply, ConditionalData.localFrame, transport, (T.frame x).2.2, zero_div,
    zero_smul, sub_zero]

@[expose] def predAmbient (x : g.X) : Coarse g d → Amb (d+1) :=
  normalizedExtension (fun W => D.pred W x)

private def rawPred (x : g.X) (w : Coarse g d) : Amb (d+1) :=
  ∑ y, g.P D.φ D.incoming.K x y • hat (w y)

private theorem rawPred_smooth (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rawPred (D := D) x) (base T) :=
  by
    apply ContDiffAt.sum
    intro y _
    let l : Coarse g d →L[ℝ] Amb (d+1) := ContinuousLinearMap.proj y
    have h : ContDiffAt ℝ (⊤ : ℕ∞) hat (l (base T)) :=
      CompactMinimumTools.hat_contDiffAt (CompactMinimumTools.spin_ne_zero (T.V y))
    exact (h.comp (base T) l.contDiff.contDiffAt).const_smul _

private theorem rawPred_ne (x : g.X) : rawPred (D := D) x (base T) ≠ 0 := by
  have he : rawPred (D := D) x (base T) = g.predict D.φ D.incoming.K T.V x := by
    simp only [rawPred, base, CompactMinimumTools.hat_coe, Grid.predict]
  rw [he]
  intro hz
  have h := (T.frame x).1
  change ‖hat (g.predict D.φ D.incoming.K T.V x)‖ = 1 at h
  simp [hz, hat] at h

theorem predAmbient_smooth (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (predAmbient (D := D) x) (base T) := by
  refine ((CompactMinimumTools.hat_contDiffAt (rawPred_ne T x)).comp _
    (rawPred_smooth T x)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_nonzero T] with w hw
  rw [predAmbient, normalizedExtension, dite_eq_left hw]
  rfl

theorem eventually_pred_norm (x : g.X) :
    ∀ᶠ w in 𝓝 (base T), ‖predAmbient (D := D) x w‖ = 1 := by
  filter_upwards [eventually_nonzero T,
    (rawPred_smooth T x).continuousAt.eventually_ne (rawPred_ne T x)] with w hw hn
  rw [predAmbient, normalizedExtension, dite_eq_left hw]
  change ‖hat (rawPred (D := D) x w)‖ = 1
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem eventually_transport_ne (x : g.X) :
    ∀ᶠ w in 𝓝 (base T), 1 + inner ℝ (D.pred T.V x) (predAmbient (D := D) x w) ≠ 0 := by
  have h : ContinuousAt (fun w => 1 + inner ℝ (D.pred T.V x) (predAmbient (D := D) x w))
      (base T) := continuousAt_const.add
    (continuousAt_const.inner (𝕜 := ℝ) (predAmbient_smooth T x).continuousAt)
  apply h.eventually_ne
  change 1 + inner ℝ (D.pred T.V x)
    (normalizedExtension (fun W => D.pred W x) (fun y => (T.V y : Amb (d+1)))) ≠ 0
  rw [CompactMinimumTools.normalizedExtension_coe, real_inner_self_eq_norm_sq,
    (T.frame x).1]
  norm_num

def ambientFrame (x : g.X) : Coarse g d → (Amb d →L[ℝ] Amb (d+1)) :=
  normalizedExtension (frameMap T x)

theorem ambientFrame_apply (x : g.X) (u : Amb d) :
    (fun w => ambientFrame T x w u) =
      normalizedExtension (fun W => D.localFrame T.V T.E W x u) := by
  funext w
  unfold ambientFrame normalizedExtension
  split <;> simp [frameMap_apply]

theorem ambientFrame_smooth (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ambientFrame T x) (base T) := by
  refine (transportOp_smooth (T.frame x).2.1.choose.toContinuousLinearMap (D.pred T.V x)
    (predAmbient_smooth T x) (eventually_transport_ne T x).self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [eventually_nonzero T] with w hw
  rw [ambientFrame, predAmbient, normalizedExtension, dite_eq_left hw,
    normalizedExtension, dite_eq_left hw]
  rfl

/-- On each small frame chart the diagonal precision term is independent of the field. -/
theorem eventually_ambientFrame_inner (x : g.X) :
    ∀ᶠ w in 𝓝 (base T), ∀ u v,
      inner ℝ (ambientFrame T x w u) (ambientFrame T x w v) = inner ℝ u v := by
  filter_upwards [eventually_nonzero T, eventually_pred_norm T x,
    eventually_transport_ne T x] with w hw hn ht u v
  rw [predAmbient, normalizedExtension, dite_eq_left hw] at hn ht
  have hf (a : Amb d) : ambientFrame T x w a =
      transport (D.pred T.V x) (D.pred (fun y => unitSpin (w y) (hw y)) x) (T.E x a) := by
    change (fun w => ambientFrame T x w a) w = _
    rw [ambientFrame_apply, normalizedExtension, dite_eq_left hw]
    rfl
  rw [hf, hf]
  obtain ⟨e, he⟩ := (T.frame x).2.1
  rw [ConditionalFrameTransport.inner_transport_transport (T.frame x).1 hn ht
    ((T.frame x).2.2 u) ((T.frame x).2.2 v), he, e.inner_map_map]

end
end SigmaModel.RegularPotentialDifference




