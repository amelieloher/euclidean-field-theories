module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
import KPZ.Proofs.Sec09a.Room.Fields
import KPZ.Proofs.Sec09a.Room.Vertex
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Common.GaussianKernels

/-!
# Exterior scores and their bounds

An outer piece and its neighbour are viewed from the fixed endpoint towards
the middle cut. The negative quadratic terms bound their combined score
(Step 3 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Room

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The free height viewed in the forward or reverse direction. -/
@[expose] public noncomputable def orientedFree (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (rev : Bool) (a b : ℝ) (x y : Plane) (ω : Ω) : ℝ :=
  if rev then freeHeight η d v ξ a b y x ω else freeHeight η d v ξ a b x y ω

/-- The oriented height is continuous in the two spatial endpoints. -/
public theorem orientedFree_continuous (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (rev : Bool) {a b : ℝ} (hab : a + 2 ≤ b) (ω : Ω) :
    Continuous (fun z : Plane × Plane => orientedFree η d v ξ rev a b z.1 z.2 ω) := by
  have hc := freeHeight_continuous (η := η) hξ hd hv hab ω
  cases rev
  · simpa only [orientedFree, Bool.false_eq_true, ite_false] using hc
  · have hs : Continuous (Prod.swap : Plane × Plane → Plane × Plane) := continuous_swap
    change Continuous ((fun z : Plane × Plane => freeHeight η d v ξ a b z.1 z.2 ω) ∘ Prod.swap)
    exact hc.comp hs

/-- An exterior score on one side at a specified middle endpoint. -/
@[expose] public noncomputable def sideScore (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (rev : Bool) (a b u w : ℝ) (x : Plane) (ω : Ω) : ℝ :=
  ⨆ z : Plane, orientedFree η d v ξ rev a b 0 z ω + orientedFree η d v ξ rev u w z x ω

private theorem orientedFree_bound {rev : Bool} {a b : ℝ} (hab : a < b)
    {K V : ℝ} (hK : 0 ≤ K) {ω : Ω}
    (h : ∀ x y, twoEndedHeight η d v ξ a b x y ω ≤ V + K * Real.log (2 + ‖x‖ + ‖y‖))
    (x y : Plane) : orientedFree η d v ξ rev a b x y ω ≤
      V + K * (2 + ‖x‖ + ‖y‖) + Real.log (2 * Real.pi * (b - a))⁻¹ -
        ‖y - x‖ ^ 2 / (2 * (b - a)) := by
  have hlog : Real.log (2 + ‖x‖ + ‖y‖) ≤ 2 + ‖x‖ + ‖y‖ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have hc := mul_le_mul_of_nonneg_left hlog hK
  cases rev
  · simp only [orientedFree, Bool.false_eq_true, ite_false, freeHeight,
      KPZ.log_heatKernel_inv (sub_pos.mpr hab)]
    linarith only [h x y, hc]
  · simp only [orientedFree, ite_true, freeHeight, KPZ.log_heatKernel_inv (sub_pos.mpr hab)]
    rw [norm_sub_rev]
    have h' := h y x
    rw [add_right_comm (2 : ℝ) ‖y‖ ‖x‖] at h'
    linarith only [h', hc]

private theorem exterior_quad_bound {a b k l X Y : ℝ} (ha : 0 < a) (hb : 0 < b)
    :
    k * (2 + X) + l * (2 + 2 * X + Y) - X ^ 2 / (2 * a) - Y ^ 2 / (2 * b) ≤
      2 * (k + l) + a * (k + 2 * l) ^ 2 / 2 + b * l ^ 2 / 2 := by
  have h₁ : (k + 2 * l) * X - X ^ 2 / (2 * a) ≤ a * (k + 2 * l) ^ 2 / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hh := (div_nonneg (sq_nonneg (X - a * (k + 2 * l))) ha.le)
    field_simp [ha.ne'] at hh ⊢
    nlinarith only [hh]
  have h₂ : l * Y - Y ^ 2 / (2 * b) ≤ b * l ^ 2 / 2 := by
    have hh := (div_nonneg (sq_nonneg (Y - b * l)) hb.le)
    field_simp [hb.ne'] at hh ⊢
    nlinarith only [hh]
  linarith only [h₁, h₂]

/-- The two-piece exterior score has a uniform integrable upper envelope,
before either endpoint is optimized. -/
public theorem sideScore_envelope {Cw : ℝ} (hCw : 1 ≤ Cw)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hw : TwoSidedWindow Cw d v)
    {a b u w : ℝ} (hab : a + 2 ≤ b) (huw : u + 2 ≤ w) :
    ∃ V : Ω → ℝ, Integrable V P ∧ ∀ᵐ ω ∂P, ∀ rev x z,
      orientedFree η d v ξ rev a b 0 z ω + orientedFree η d v ξ rev u w z x ω ≤ V ω := by
  obtain ⟨K, hK, A, _, hAi, hA⟩ := shifted_vertex_envelope η hCw P ξ hξ hw hab
  obtain ⟨L, hL, B, _, hBi, hB⟩ := shifted_vertex_envelope η hCw P ξ hξ hw huw
  let c := Real.log (2 * Real.pi * (b - a))⁻¹ + Real.log (2 * Real.pi * (w - u))⁻¹ +
    (2 * (K + L) + (b - a) * (K + 2 * L) ^ 2 / 2 + (w - u) * L ^ 2 / 2)
  refine ⟨fun ω => A ω + B ω + c, (hAi.add hBi).add (integrable_const _), ?_⟩
  filter_upwards [hA, hB] with ω hA hB rev x z
  have h₁ := orientedFree_bound (rev := rev) (by linarith : a < b) hK hA 0 z
  have h₂ := orientedFree_bound (rev := rev) (by linarith : u < w) hL hB z x
  rw [norm_zero, add_zero, sub_zero] at h₁
  have hx : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
    have h := norm_add_le z (x - z)
    rwa [show z + (x - z) = x by abel] at h
  have hl := mul_le_mul_of_nonneg_left hx hL
  have hq := exterior_quad_bound (by linarith : 0 < b - a) (by linarith : 0 < w - u)
    (X := ‖z‖) (Y := ‖x - z‖) (k := K) (l := L)
  dsimp only [c]
  linarith only [h₁, h₂, hl, hq]

/-- The supremum of a continuous bounded function is unchanged on a
dense sequence. -/
public theorem ciSup_dense {X : Type} [TopologicalSpace X] {z : ℕ → X}
    (hz : DenseRange z) {F : X → ℝ} (hF : Continuous F)
    (hb : BddAbove (range F)) : (⨆ i, F (z i)) = ⨆ x, F x := by
  let : Nonempty X := ⟨z 0⟩
  have h : BddAbove (range fun i => F (z i)) :=
    hb.mono (range_comp_subset_range z F)
  refine le_antisymm (ciSup_le fun i => le_ciSup hb (z i)) (ciSup_le fun x => ?_)
  exact closure_minimal (forall_mem_range.mpr fun i => le_ciSup h i)
    (isClosed_le hF continuous_const) (hz x)

/-- A score evaluated at a deterministic terminal point has a version
measurable for any region containing the two active slabs. -/
public theorem regional_sideScore (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {a b u w : ℝ} (hab : a + 2 ≤ b) (huw : u + 2 ≤ w) {R : Set (ℝ × Plane)}
    (hR₁ : timeSlab (a + 1) (b - 1) ⊆ R) (hR₂ : timeSlab (u + 1) (w - 1) ⊆ R)
    (rev : Bool) (x : Plane)
    (hb : ∀ᵐ ω ∂P, BddAbove (range fun z =>
      orientedFree η d v ξ rev a b 0 z ω + orientedFree η d v ξ rev u w z x ω)) :
    ∃ F : Ω → ℝ, Measurable[noiseSigma ξ R] F ∧ F =ᵐ[P] sideScore η d v ξ rev a b u w x := by
  obtain ⟨G, hG, heG⟩ := regional_freeHeight (η := η) hξ hd hv hab hR₁
  obtain ⟨H, hH, heH⟩ := regional_freeHeight (η := η) hξ hd hv huw hR₂
  let z := denseSeq Plane
  let p (v : Plane) : Plane × Plane := if rev then (v, 0) else (0, v)
  let q (v : Plane) : Plane × Plane := if rev then (x, v) else (v, x)
  let S (y : Plane) (ω : Ω) :=
    orientedFree η d v ξ rev a b 0 y ω + orientedFree η d v ξ rev u w y x ω
  let F (ω : Ω) := ⨆ i, G (p (z i), ω) + H (q (z i), ω)
  refine ⟨F, ?_, ?_⟩
  · let : MeasurableSpace Ω := noiseSigma ξ R
    exact Measurable.iSup fun i =>
      (hG.comp (measurable_const.prodMk measurable_id)).add
        (hH.comp (measurable_const.prodMk measurable_id))
  · have he (i : ℕ) : ∀ᵐ ω ∂P, G (p (z i), ω) + H (q (z i), ω) = S (z i) ω := by
      have hp := heG (p (z i)).1 (p (z i)).2
      have hq := heH (q (z i)).1 (q (z i)).2
      filter_upwards [hp, hq] with ω hp hq
      cases rev <;> simpa only [p, q, S, orientedFree, Bool.false_eq_true, ite_false, ite_true]
        using congrArg₂ (· + ·) hp hq
    have hc (ω : Ω) : Continuous (fun v => S v ω) := by
      let f : Plane → Plane × Plane := fun y => (0, y)
      let g : Plane → Plane × Plane := fun y => (y, x)
      have hf : Continuous f := continuous_const.prodMk continuous_id
      have hg : Continuous g := continuous_id.prodMk continuous_const
      have ha := orientedFree_continuous (η := η) hξ.toIsWhiteNoise hd hv rev hab ω
      have hu := orientedFree_continuous (η := η) hξ.toIsWhiteNoise hd hv rev huw ω
      have h₀ : Continuous (fun y : Plane => orientedFree η d v ξ rev a b 0 y ω) := by
        change Continuous ((fun z : Plane × Plane => orientedFree η d v ξ rev a b z.1 z.2 ω) ∘ f)
        exact ha.comp hf
      have h₁ : Continuous (fun y : Plane => orientedFree η d v ξ rev u w y x ω) := by
        change Continuous ((fun z : Plane × Plane => orientedFree η d v ξ rev u w z.1 z.2 ω) ∘ g)
        exact hu.comp hg
      exact h₀.add h₁
    have hae : ∀ᵐ ω ∂P, ∀ i, G (p (z i), ω) + H (q (z i), ω) = S (z i) ω :=
      ae_all_iff.mpr he
    filter_upwards [hae, hb] with ω hω hB
    have h₁ : F ω = ⨆ i, S (z i) ω := congrArg iSup (funext hω)
    exact h₁.trans (ciSup_dense (denseRange_denseSeq Plane) (hc ω) hB)

end KPZ.Room
