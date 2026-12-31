/-
Uses OpenAI's YM library (Apache License 2.0, commit 3456e5e7).
The exponential conjugation proof follows YM/RG08/Quarry/Ephemeral.lean.
-/
import YMFlowBridge.Statements.Local
import YM.Gauge.Chart

/-!
# Proof of T4.4b

Fix the route gauge of the chart centre. It acts linearly on chart increments
through the adjoint, and covariance gives a constant endpoint factor.
-/

namespace Bridge.T4_4b

open YM YM.Lattice YM.RG YM.Wilson
open scoped ContDiff Matrix.Norms.Frobenius

variable {G : Gauge}

private abbrev D (G : Gauge) (S : Finset (Edge Cover)) := S → G.Color

private noncomputable def rotate {S : Finset (Edge Cover)} (g : Cover → G.El) (v : D G S) : D G S :=
  fun e => G.adjoint (g e.val.1) (v e)

private theorem rotate_smooth {S : Finset (Edge Cover)} (g : Cover → G.El) :
    ContDiff ℝ ∞ (rotate (S := S) g) := by
  apply contDiff_pi.mpr
  intro e
  exact ((G.adjoint (g e.val.1)).toContinuousLinearMap.contDiff).comp (contDiff_apply ℝ G.Color e)

private theorem rotate_zero {S : Finset (Edge Cover)} (g : Cover → G.El) :
    rotate (S := S) g 0 = 0 := by
  funext e
  exact (G.adjoint (g e.val.1)).map_zero

private theorem exp_adjoint (u : G.El) (x : G.Color) :
    G.lieExp (G.adjoint u x) = u * G.lieExp x * u⁻¹ := by
  apply G.mat_injective
  rw [G.mat_lieExp, G.mat_mul, G.mat_mul, G.mat_adjoint, G.exp_conjugate, G.mat_lieExp, G.mat_inv]
  rfl

private theorem gauge_chart (g : Cover → G.El) (U : CoverConfig G)
    (S : Finset (Edge Cover)) (v : D G S) :
    gauge g (coverChart id S U v) = coverChart id S (gauge g U) (rotate g v) := by
  funext e
  by_cases he : e ∈ S
  · simp only [coverChart, id_eq, Lattice.gauge, dif_pos he, rotate, exp_adjoint]
    group
  · simp only [coverChart, id_eq, Lattice.gauge, dif_neg he]

private theorem smooth_at (C : KernelChoices) (P : Patch) (hP : P.Branches C G)
    (h41 : T4_1.Stmt) (i : Axis) (U : CoverConfig G)
    (hW : ContDiffAt ℝ ∞ (coverChart (coverPredMat C P i) (boxLinks P i) (routeFixed U)) 0) :
    ContDiffAt ℝ ∞ (coverChart (coverPredMat C P i) (boxLinks P i) U) 0 := by
  let g := routeGauge U
  have hg : g 0 = 1 := by simp [g, routeGauge, travel]
  have hc : ContDiffAt ℝ ∞
      (fun v => coverChart (coverPredMat C P i) (boxLinks P i) (routeFixed U) (rotate g v)) 0 := by
    have hh := hW
    rw [← rotate_zero (S := boxLinks P i) g] at hh
    exact hh.comp 0 (rotate_smooth g).contDiffAt
  have heq (v : D G (boxLinks P i)) :
      coverPred₀ C P i (coverChart id (boxLinks P i) U v) =
        coverPred₀ C P i (coverChart id (boxLinks P i) (routeFixed U) (rotate g v)) *
          g (bondShift P i) := by
    have h := ((h41 C P hP i).1 g (coverChart id (boxLinks P i) U v)
      (defaultTag P) (defaultTag P) P.center).1
    change coverPred₀ C P i (gauge g (coverChart id (boxLinks P i) U v)) =
      g 0 * coverPred₀ C P i (coverChart id (boxLinks P i) U v) * (g (bondShift P i))⁻¹ at h
    rw [gauge_chart, hg, one_mul] at h
    change coverPred₀ C P i (coverChart id (boxLinks P i) (routeFixed U) (rotate g v)) = _ at h
    rw [h, inv_mul_cancel_right]
  apply contDiffAt_pi.mpr
  intro a
  apply contDiffAt_pi.mpr
  intro b
  simp only [coverChart, coverPredMat, id_eq] at heq ⊢
  simp only [heq, G.mat_mul, Matrix.mul_apply]
  apply ContDiffAt.sum
  intro k _
  exact ((contDiffAt_pi.mp (contDiffAt_pi.mp hc a) k)).mul contDiffAt_const

theorem proof (h41 : T4_1.Stmt) (h42 : T4_2.Stmt) (h43 : T4_3.Stmt)
    (_h44a : T4_4a.Stmt) : T4_4b.Stmt := by
  intro G C P hP
  have axisThreshold (i : Axis) : ∃ δ > 0, NativeSmoothOn (G := G) C P i δ := by
    obtain ⟨CB, hCB⟩ := h42 G P i
    obtain ⟨s, hs, _, hSmooth⟩ := h43 C P hP i
    let M := max CB 0 + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (le_max_right CB 0) zero_lt_one
    have hCM : CB < M := (le_max_left CB 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    let δ := s / M
    have hδ : 0 < δ := div_pos hs hM
    have hsmall : CB * δ < s := calc
      CB * δ < M * δ := mul_lt_mul_of_pos_right hCM hδ
      _ = s := by rw [mul_comm]; exact div_mul_cancel₀ s hM.ne'
    refine ⟨δ, hδ, fun U hU => smooth_at C P hP h41 i U (hSmooth _ ?_)⟩
    exact fun e he => (hCB δ hδ.le U (fun p hp => (hU p hp).le) e he).trans_lt hsmall
  choose δ hδ hsmooth using axisThreshold
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ i, hδ i, fun j U hU => hsmooth j U ?_⟩
  exact fun p hp => (hU p hp).trans_le (hi j (Finset.mem_univ j))

end Bridge.T4_4b
