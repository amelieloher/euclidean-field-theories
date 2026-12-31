module

public import YMFlow.M2.Proofs.LaplaceAsymp.Hyp3
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Taylor.Taylor35

/-!
# The hypotheses of the Laplace estimate (4): continuity and measurability
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Finset Metric MeasureTheory

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem continuousAt_logJ (G : HaarChart N) {X : Lie N} (hX : ‖X‖ < G.r) :
    ContinuousAt (fun X => Real.log (G.J X / G.J 0)) X := by
  have hm : X ∈ ball (0 : Lie N) G.r := mem_ball_zero_iff.2 hX
  have hc : ContinuousAt G.J X := (G.J_smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hm))
  have h0 : 0 < G.J 0 := G.J_pos 0 (mem_ball_self G.r_pos)
  exact (hc.div_const _).log (div_pos (G.J_pos X hm) h0).ne'

theorem continuousAt_sum' {ι X : Type} [TopologicalSpace X] (t : Finset ι) {f : ι → X → ℝ} {x : X}
    (h : ∀ i ∈ t, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i ∈ t, f i y) x :=
  tendsto_finsetSum t h

theorem continuous_coordE_apply {b : ℕ} {L : ℕ+} (f : FreeT b L) :
    Continuous fun z : EuclideanSpace ℝ (FreeT b L × LieIdx N) => Lib.SUChart.coordE (FreeT b L) N z f :=
  ((continuous_apply f.1).comp continuous_emb).congr fun z => emb_free z f

theorem isClosed_regionSs (b : ℕ) (L : ℕ+) (ε' s : ℝ) : IsClosed (regionSs b L N ε' s) := by
  have hc1 : ∀ f : FreeT b L, Continuous fun z : EuclideanSpace ℝ (FreeT b L × LieIdx N) =>
      s • Lib.SUChart.coordE (FreeT b L) N z f := fun f => (continuous_coordE_apply f).const_smul s
  have hc2 : ∀ f : FreeT b L, Continuous fun z : EuclideanSpace ℝ (FreeT b L × LieIdx N) =>
      absSU (expSU (s • Lib.SUChart.coordE (FreeT b L) N z f)) := fun f =>
    Lib.Misc.continuous_absSU.comp (Lib.SUChart.continuous_expSU.comp (hc1 f))
  have : regionSs b L N ε' s = ⋂ f : FreeT b L,
      ({z | ‖s • Lib.SUChart.coordE (FreeT b L) N z f‖ ≤ 2 * ε'} ∩ {z | absSU (expSU (s • Lib.SUChart.coordE (FreeT b L) N z f)) ≤ ε'}) := by
    ext z; simp [regionSs]
  rw [this]
  exact isClosed_iInter fun f => (isClosed_le (hc1 f).norm continuous_const).inter
    (isClosed_le (hc2 f) continuous_const)

/-- `z ↦ Y^s(emb z, B)` is continuous where `s emb z` and `s B` are small. -/
theorem continuousAt_Ys (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) {rF : ℝ}
    (hW : ∀ (h : Fin (q + 1)) (A : Field (Torus (K.fineSide Lc)) (Lie N)), ‖A‖ < rF →
      ContinuousAt (fun A => (W h).onTorus (expField A)) A)
    (hF : ∀ w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N), ‖w‖ < rF →
      ContinuousAt (Lib.Taylor.Fphi K (W 0) Lc) w)
    (s : ℝ) (B : Field (Torus Lc) (Lie N)) (z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N))
    (hz : ‖s • (emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ < rF) (hB : ‖s • B‖ < rF)
    (hJ : ‖s • (emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ < G.r) :
    ContinuousAt (fun z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) =>
      torusYs K W G s (emb z) B) z := by
  set g : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N) →
      Field (Torus (K.fineSide Lc)) (Lie N) := fun z => s • emb z with hg
  have hgc : Continuous g := continuous_emb.const_smul s
  have hP : ContinuousAt (fun z => torusPhi K (W 0) (expField (g z)) (expField (s • B))) z := by
    have h1 : ContinuousAt (Lib.Taylor.Fphi K (W 0) Lc ∘ fun z => (g z, s • B)) z :=
      ContinuousAt.comp (g := Lib.Taylor.Fphi K (W 0) Lc) (hF _ (by rw [Prod.norm_def]; exact max_lt hz hB))
        (hgc.prodMk continuous_const).continuousAt
    exact h1.congr (Filter.Eventually.of_forall fun x => (Lib.Taylor.torusPhi_eq_Fphi K (W 0) Lc _ _).symm)
  have hWs : ∀ h : Fin (q + 1), ContinuousAt (fun z => (W h).onTorus (expField (g z))) z := fun h =>
    ContinuousAt.comp (g := fun A => (W h).onTorus (expField A)) (hW h _ hz) hgc.continuousAt
  have hL : ∀ e : FreeT K.b (K.fineSide Lc), ContinuousAt (fun z => Real.log (G.J (g z e.1) / G.J 0)) z :=
    fun e => ContinuousAt.comp (g := fun X => Real.log (G.J X / G.J 0))
      (continuousAt_logJ G (lt_of_le_of_lt (norm_le_pi_norm (g z) e.1) hJ))
      ((continuous_apply e.1).comp hgc).continuousAt
  show ContinuousAt (fun z => s⁻¹ ^ 2 * torusPhi K (W 0) (expField (g z)) (expField (s • B)) +
      ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
        s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (expField (g z)) -
      ∑ e : FreeT K.b (K.fineSide Lc), Real.log (G.J (g z e.1) / G.J 0)) z
  exact ((continuousAt_const.mul hP).add (continuousAt_sum' _ fun h _ =>
    continuousAt_const.mul (hWs h))).sub (continuousAt_sum' _ fun e _ => hL e)

/-- The measurability clause of `LapHyp`. -/
theorem aesm_Ys (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) {rF ε₁ : ℝ}
    (hW : ∀ (h : Fin (q + 1)) (A : Field (Torus (K.fineSide Lc)) (Lie N)), ‖A‖ < rF →
      ContinuousAt (fun A => (W h).onTorus (expField A)) A)
    (hF : ∀ w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N), ‖w‖ < rF →
      ContinuousAt (Lib.Taylor.Fphi K (W 0) Lc) w)
    (hε₁ : 0 < ε₁) (hrF : 2 * ε₁ < rF) (hJ : 2 * ε₁ < G.r) (s : ℝ) (B : Field (Torus Lc) (Lie N))
    (hB : ‖s • B‖ < rF) :
    AEStronglyMeasurable ((regionSs K.b (K.fineSide Lc) N ε₁ s).indicator
      fun z => Real.exp (-torusYs K W G s (emb z) B)) volume := by
  have hm := (isClosed_regionSs K.b (K.fineSide Lc) ε₁ s (N := N)).measurableSet
  refine (aestronglyMeasurable_indicator_iff hm).2 (ContinuousOn.aestronglyMeasurable ?_ hm)
  intro z hz
  have hA : ‖s • (emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ ≤ 2 * ε₁ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun e => ?_
    by_cases he : inTreeT K.b e
    · simp only [Pi.smul_apply, emb_tree z e he, smul_zero, norm_zero]; linarith
    · have := (hz ⟨e, he⟩).1
      simpa only [Pi.smul_apply, emb_free z ⟨e, he⟩] using this
  exact (continuousAt_Ys K W G Lc hW hF s B z (by linarith) hB (by linarith)).neg.rexp.continuousWithinAt

/-- The continuity hypothesis of `Ieps_scaled`. -/
theorem continuousOn_integrandI (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) {rF ε₁ : ℝ}
    (hW : ∀ (h : Fin (q + 1)) (A : Field (Torus (K.fineSide Lc)) (Lie N)), ‖A‖ < rF →
      ContinuousAt (fun A => (W h).onTorus (expField A)) A)
    (hF : ∀ w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N), ‖w‖ < rF →
      ContinuousAt (Lib.Taylor.Fphi K (W 0) Lc) w)
    (hε₁ : 0 < ε₁) (hrF : 2 * ε₁ < rF) (β : ℝ) (B' : Field (Torus Lc) (Lie N)) (hB : ‖B'‖ < rF) :
    ContinuousOn (fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
      Lib.Critical.integrandI K W β (expField B') (expField A)) {A | ∀ e, ‖A e‖ ≤ 2 * ε₁} := by
  intro A hA
  have hAn : ‖A‖ < rF := lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by linarith)).2 hA) hrF
  have hP : ContinuousAt (fun A => torusPhi K (W 0) (expField A) (expField B')) A := by
    have h1 : ContinuousAt (Lib.Taylor.Fphi K (W 0) Lc ∘ fun A => (A, B')) A :=
      ContinuousAt.comp (g := Lib.Taylor.Fphi K (W 0) Lc) (hF _ (by rw [Prod.norm_def]; exact max_lt hAn hB))
        (continuous_id.prodMk continuous_const).continuousAt
    exact h1.congr (Filter.Eventually.of_forall fun x => (Lib.Taylor.torusPhi_eq_Fphi K (W 0) Lc _ _).symm)
  have h : ContinuousAt (fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
      Real.exp (-(β * torusPhi K (W 0) (expField A) (expField B')) -
        ∑ h ∈ univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
          β ^ ((1 : ℝ) - h) * (W h).onTorus (expField A))) A :=
    ((continuousAt_const.mul hP).neg.sub (continuousAt_sum' _ fun h _ =>
      continuousAt_const.mul (hW h A hAn))).rexp
  exact h.continuousWithinAt

end YMFlow.M2.Proofs.LaplaceAsymp
