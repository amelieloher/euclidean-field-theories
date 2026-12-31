module

public import SigmaModel.Proofs.Exp.BondTerms.OtherKernel
public import SigmaModel.Proofs.Exp.BondTerms.PlaneDefect

/-!
# Linear cancellation of the other quadratic terms (L1407–L1411)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsFold ObsTorus

variable {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure FieldApprox (f f' : I → E) (D e : ℝ) : Prop where
  full : ∀ i, ‖f i‖ ≤ D
  cut : ∀ i, ‖f' i‖ ≤ D
  error : ∀ i, ‖f' i - f i‖ ≤ e

theorem FieldApprox.apply {A A' : J → I → ℝ} {R t D e : ℝ} {f f' : I → E}
    (h : FieldApprox f f' D e) (hA : CutBound A A' R t)
    (hD : 0 ≤ D) (he : 0 ≤ e) :
    FieldApprox (action A f) (action A' f') (R * D) (R * e + R * t * D) :=
  ⟨fun i => action_le hA.full hD h.full i, fun i => action_le hA.cut hD h.cut i,
    fun i => action_approx hA.cut hA.full hA.error he hD h.error h.full
      (fun j => (h.cut j).trans (by linarith)) i⟩

theorem planeD_approx {R R' : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    {a t c₀ d : ℝ} (hR : CutBound R R' a t) (ha : 0 ≤ a) (ht : 0 ≤ t) (hd : 0 ≤ d)
    {v : Lattice → E} (hv : ∀ x, ‖v x‖ ≤ d) :
    FieldApprox (planeD c₀ R v) (planeD c₀ R' v) (2 * (1 + √c₀ + a) * d) (2 * a * t * d) :=
  ⟨planeD_le hR.full ha hd hv, planeD_le hR.cut ha hd hv, fun r =>
    (planeD_error hR.full hR.cut hR.error (mul_nonneg ha ht) hd hv r).trans_eq (by ring)⟩

@[expose] noncomputable def planeZ (O : StepOps Lattice Lattice) (c₀ : ℝ)
    (v : Lattice → E) (r : RowOf Lattice) : E :=
  let F := planeD c₀ O.root' v
  F r - action (kerT O.isoM) (action O.isoM F) r -
    action (kerT O.isoN) (action O.isoN F) r

theorem isometry_field {O : StepOps Lattice Lattice} {c₀ d : ℝ}
    (hex : O.IsExact unitStep unitStep c₀) (hM : AbsBound O.isoM) (hN : AbsBound O.isoN)
    (hD : 0 ≤ d) {f : RowOf Lattice → E} (hf : ∀ r, ‖f r‖ ≤ d)
    (r : RowOf Lattice) :
    action (kerT O.isoM) (action O.isoM f) r +
      action (kerT O.isoN) (action O.isoN f) r = f r := by
  rw [action_comp hM.transpose hM hD hf, action_comp hN.transpose hN hD hf]
  obtain ⟨b, _, _, _, hb⟩ := (hM.transpose.mul hM).2
  obtain ⟨c, _, _, _, hc⟩ := (hN.transpose.mul hN).2
  have hb' : RowLe (kerMul (kerT O.isoM) O.isoM) b := by
    simpa only [RowLe, zero_mul, Real.exp_zero, one_mul] using hb.1
  have hc' : RowLe (kerMul (kerT O.isoN) O.isoN) c := by
    simpa only [RowLe, zero_mul, Real.exp_zero, one_mul] using hc.1
  rw [← action_add_kernel f hb' hc' hD hf]
  have he : (fun r t => kerMul (kerT O.isoM) O.isoM r t +
      kerMul (kerT O.isoN) O.isoN r t) = kerOne :=
    funext fun r => funext (hex.isometry r)
  rw [he, action_one]

theorem planeZ_le {O O' : StepOps Lattice Lattice} {R t c₀ d : ℝ}
    (h : OtherCutBounds O O' R t) (hex : O.IsExact unitStep unitStep c₀)
    (hM : AbsBound O.isoM) (hN : AbsBound O.isoN)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (hd : 0 ≤ d)
    {v : Lattice → E} (hv : ∀ x, ‖v x‖ ≤ d) (r : RowOf Lattice) :
    ‖planeZ O' c₀ v r‖ ≤
      (2 * R + 2 * R ^ 2 * (2 * R + 4 * (1 + √c₀ + R))) * t * d := by
  let D := 2 * (1 + √c₀ + R) * d
  let e := 2 * R * t * d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  let F := planeD c₀ O.root' v
  let F' := planeD c₀ O'.root' v
  have hF : FieldApprox F F' D e := planeD_approx h.root' hR ht hd hv
  have hm := (hF.apply h.M hD he).apply h.Mt (by positivity) (by positivity)
  have hn := (hF.apply h.N hD he).apply h.Nt (by positivity) (by positivity)
  have heq := isometry_field hex hM hN hD hF.full r
  let M₀ := action (kerT O.isoM) (action O.isoM F) r
  let M₁ := action (kerT O'.isoM) (action O'.isoM F') r
  let N₀ := action (kerT O.isoN) (action O.isoN F) r
  let N₁ := action (kerT O'.isoN) (action O'.isoN F') r
  change M₀ + N₀ = F r at heq
  change ‖F' r - M₁ - N₁‖ ≤ _
  have heq' : F' r - M₁ - N₁ = (F' r - F r) - (M₁ - M₀) - (N₁ - N₀) := by
    rw [← heq]
    abel
  rw [heq']
  calc
    _ ≤ ‖F' r - F r‖ + ‖M₁ - M₀‖ + ‖N₁ - N₀‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ e + (R * (R * e + R * t * D) + R * t * (R * D)) +
        (R * (R * e + R * t * D) + R * t * (R * D)) :=
      add_le_add (add_le_add (hF.error r) (hm.error r)) (hn.error r)
    _ = _ := by dsimp [D, e]; ring

end SigmaModel.BondTerms
