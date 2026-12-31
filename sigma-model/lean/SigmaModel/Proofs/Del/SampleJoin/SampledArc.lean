module

public import SigmaModel.Proofs.Del.SampleJoin.Arc
public import SigmaModel.Proofs.Del.SampleJoin.SampleGeometry

/-!
# Sampling the smooth pieces for DelSampleJoin

Exact nodal replacement preserves the common exterior, and the continuum speed
gives a bound for the lengths of the sampled arcs, P2:L4505–4507 and P2:L4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

noncomputable section

variable {X : Type*} {n : ℕ} [DecidableEq X]

def patchSample (P : Finset X) (q : Config X n) (u : X → Amb n)
    (hu : ∀ x ∈ P, ‖u x‖ = 1) : Config X n :=
  fun x => if hx : x ∈ P then ⟨u x, Metric.mem_sphere.2 (by rw [dist_zero_right, hu x hx])⟩
    else q x

theorem patchSample_apply {P : Finset X} {q : Config X n} {u : X → Amb n}
    {hu : ∀ x ∈ P, ‖u x‖ = 1} {x : X} (hx : x ∈ P) :
    (patchSample P q u hu x : Amb n) = u x := by
  rw [patchSample, dite_eq_left hx]

theorem patchSample_apply_off {P : Finset X} {q : Config X n} {u : X → Amb n}
    {hu : ∀ x ∈ P, ‖u x‖ = 1} {x : X} (hx : x ∉ P) :
    patchSample P q u hu x = q x := by
  rw [patchSample, dite_eq_right hx]

section Arc

variable {R : ℕ} [NeZero R]

/-- If the exterior is fixed in the path parameter, only the speeds at the replaced
nodes enter the arc length. -/
theorem compactArc_patchSample {t : Tests} {P A : Finset (Site R R)}
    (hAP : A ⊆ P) {E : Spins R 3 → ℝ} {height δ K : ℝ} (hK : 0 ≤ K)
    {q : Spins R 3} {u : ℝ → Site R R → Amb 3}
    (hu : ∀ a : ℝ, ∀ x ∈ A, ‖u a x‖ = 1)
    (hpath : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      marginAt t P δ (patchSample A q (u a) (hu a)) ∧
        E (patchSample A q (u a) (hu a)) ≤ height)
    (hspeed : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A,
      ‖u a x - u b x‖ ≤ K * |a - b|) :
    compactArc t P E height δ (Real.pi / 2 * (K + 1))
      (patchSample A q (u 0) (hu 0)) (patchSample A q (u 1) (hu 1)) := by
  apply compactArc_of_chordSpeed (by linarith : 0 < K + 1)
    (v := fun a => patchSample A q (u a) (hu a))
  · intro a ha
    refine ⟨fun x hx => ?_, hpath a ha⟩
    have h : x ∉ A := fun h => hx (hAP h)
    rw [patchSample_apply_off h, patchSample_apply_off h]
  · intro a ha b hb x
    by_cases hx : x ∈ A
    · rw [patchSample_apply hx, patchSample_apply hx]
      exact (hspeed a ha b hb x hx).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    · rw [patchSample_apply_off hx, patchSample_apply_off hx, sub_self, norm_zero]
      positivity

/-- The only new chords of a sampled patch occur on bonds that meet the patch.
There both nodes read the smooth field, with a one-mesh displacement. -/
theorem patchSample_chordWindow {h rad B U : ℝ} (hh : 0 < h)
    {o : Site R R} {A : Finset (Site R R)} {n₀ n₁ n : ℕ}
    (hA : A ⊆ ball o n₀) (hW : n₀ + 1 ≤ n₁) (hR : 2 * (n + 1) < R)
    (hrad : 2 * h * n₁ < rad + 2)
    {q : Spins R 3} {u : JoinContField} {hu : ∀ x ∈ A, ‖u (nodePoint h o x)‖ = 1}
    (hq : chordWindow o n U q) (hv : JoinContRegular rad u)
    (hB : ∀ x ∈ joinContRegion rad, ‖fderiv ℝ u x‖ ≤ B)
    (hread : ∀ x ∈ ball o n₁,
      (patchSample A q (fun x => u (nodePoint h o x)) hu x : Amb 3) = u (nodePoint h o x)) :
    chordWindow o n (max U (B * h)) (patchSample A q (fun x => u (nodePoint h o x)) hu) := by
  intro e he
  by_cases ha : e.1 ∈ A ∨ e.tip ∈ A
  · have hxy : e.1 ∈ ball o n₁ ∧ e.tip ∈ ball o n₁ := by
      simp only [JoinCutoff.mem_ball_iff]
      have hed := JoinCutoff.radius_step o e.1 e.2
      change joinRadius o e.tip ≤ joinRadius o e.1 + 1 ∧
        joinRadius o e.1 ≤ joinRadius o e.tip + 1 at hed
      rcases ha with hx | hy
      · have h := (JoinCutoff.mem_ball_iff _ _ _).mp (hA hx)
        omega
      · have h := (JoinCutoff.mem_ball_iff _ _ _).mp (hA hy)
        omega
    have hmem {x : Site R R} (hx : x ∈ ball o n₁) : nodePoint h o x ∈ joinContRegion rad :=
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact
        (norm_nodePoint_le_of_mem_ball hh.le hx).trans_lt hrad)
    have hd (x : E2) (hx : x ∈ joinContRegion rad) : DifferentiableAt ℝ u x :=
      ((hv.1 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
    have hm := (convex_ball (0 : E2) (rad + 2)).norm_image_sub_le_of_norm_fderiv_le
      hd hB (hmem hxy.2) (hmem hxy.1)
    have hl : ‖nodePoint h o e.1 - nodePoint h o e.tip‖ = h := by
      rw [norm_sub_rev]
      change ‖nodePoint h o (e.1 + step R R e.2) - nodePoint h o e.1‖ = h
      rw [nodePoint_step he hR, norm_smul, Real.norm_of_nonneg hh.le]
      simp
    rw [hl] at hm
    rw [chord, hread _ hxy.1, hread _ hxy.2]
    exact hm.trans (le_max_right _ _)
  · push Not at ha
    rw [chord, patchSample_apply_off ha.1, patchSample_apply_off ha.2]
    exact (hq e he).trans (le_max_left _ _)

end Arc
end
end SigmaModel.DelSampleJoin


