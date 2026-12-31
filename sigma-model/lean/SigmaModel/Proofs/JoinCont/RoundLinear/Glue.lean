module

public import SigmaModel.Defs.JoinCont.Interior
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gluing moving disk profiles into a field, for `JoinContRoundLinear` (P2:L4146–4152)

A field which agrees on disjoint closed disks of radius `b` with profiles `q i 0`, and families
`q i s` which equal the north pole from radius `a < b` on. The glued field adds the difference
`q i s - q i 0` around each centre; no case distinction at the disk boundaries is needed. The
energy density splits into the old one plus the changes of the profile densities. The last lemma
turns a jointly `C²` family into a `JoinContHomotopy`.
-/

public section

open Set Metric Filter
open scoped Topology

namespace SigmaModel.JoinContRoundLinear

noncomputable section

/-- A translation of the source commutes with the energy density. -/
theorem density_comp_sub (f : E2 → Amb 3) (z x : E2) :
    insertionEnergyDensity (fun y => f (y - z)) x = insertionEnergyDensity f (x - z) := by
  unfold insertionEnergyDensity
  rw [fderiv_comp_sub]

/-- The energy density only depends on the germ of the field. -/
theorem density_congr {f g : E2 → Amb 3} {x : E2} (h : f =ᶠ[𝓝 x] g) :
    insertionEnergyDensity f x = insertionEnergyDensity g x := by
  unfold insertionEnergyDensity
  rw [h.fderiv_eq]

/-- A profile which is constant from radius `a` on has no energy density beyond `a`. -/
theorem density_eq_zero_of_far {f : E2 → Amb 3} {c : Amb 3} {a : ℝ}
    (h : ∀ y : E2, a ≤ ‖y‖ → f y = c) {y : E2} (hy : a < ‖y‖) :
    insertionEnergyDensity f y = 0 := by
  have he : f =ᶠ[𝓝 y] fun _ => c := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hy] with w hw
      using h w hw.le
  rw [density_congr he]
  simp [insertionEnergyDensity]

/-- The energy density of a `C²` field on an open set is continuous there. -/
theorem continuousOn_density {f : E2 → Amb 3} {s : Set E2} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) : ContinuousOn (insertionEnergyDensity f) s := by
  have hd : ContinuousOn (fderiv ℝ f) s := hf.continuousOn_fderiv_of_isOpen hs (by norm_num)
  unfold insertionEnergyDensity
  exact (continuousOn_finsetSum _ fun i _ =>
    (hd.clm_apply continuousOn_const).norm.pow 2).div_const 2

/-- Disjoint disks in a field, with the families of profiles which are to replace them. -/
structure Patch {m : ℕ} (z : Fin m → E2) (q : Fin m → ℝ → E2 → Amb 3) (v : JoinContField)
    (a b : ℝ) : Prop where
  lt : a < b
  disj : ∀ i j, i ≠ j → Disjoint (closedBall (z i) b) (closedBall (z j) b)
  far : ∀ i s (y : E2), a ≤ ‖y‖ → q i s y = joinNorth
  base : ∀ i, ∀ x ∈ closedBall (z i) b, v x = q i 0 (x - z i)

/-- The field with the profile on the `i`-th disk replaced by `q i s`. -/
@[expose] def glue {m : ℕ} (z : Fin m → E2) (q : Fin m → ℝ → E2 → Amb 3) (v : JoinContField)
    (s : ℝ) : JoinContField :=
  fun x => v x + ∑ i, (q i s (x - z i) - q i 0 (x - z i))

variable {m : ℕ} {z : Fin m → E2} {q : Fin m → ℝ → E2 → Amb 3} {v : JoinContField} {a b : ℝ}

theorem glue_zero : glue z q v 0 = v := by
  funext x
  simp [glue]

private theorem far_lt (h : Patch z q v a b) {i : Fin m} {x : E2}
    (hx : x ∉ closedBall (z i) b) : a < ‖x - z i‖ := by
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  exact h.lt.trans hx

private theorem sub_eq_zero_of_notMem (h : Patch z q v a b) {i : Fin m} {x : E2}
    (hx : x ∉ closedBall (z i) b) (s : ℝ) : q i s (x - z i) - q i 0 (x - z i) = 0 := by
  have ha := (far_lt h hx).le
  rw [h.far i s _ ha, h.far i 0 _ ha, sub_self]

theorem glue_of_mem (h : Patch z q v a b) (s : ℝ) {j : Fin m} {x : E2}
    (hx : x ∈ closedBall (z j) b) : glue z q v s x = q j s (x - z j) := by
  have hsum : ∑ i, (q i s (x - z i) - q i 0 (x - z i)) = q j s (x - z j) - q j 0 (x - z j) :=
    Finset.sum_eq_single j
      (fun i _ hi => sub_eq_zero_of_notMem h (disjoint_left.1 (h.disj j i hi.symm) hx) s)
      (by simp)
  rw [glue, hsum, h.base j x hx, add_sub_cancel]

theorem glue_of_notMem (h : Patch z q v a b) (s : ℝ) {x : E2}
    (hx : ∀ i, x ∉ closedBall (z i) b) : glue z q v s x = v x := by
  rw [glue, Finset.sum_eq_zero fun i _ => sub_eq_zero_of_notMem h (hx i) s, add_zero]

/-- The density of the glued field: the old one plus the changes of the profile densities. -/
theorem density_glue (h : Patch z q v a b) (s : ℝ) (x : E2) :
    insertionEnergyDensity (glue z q v s) x = insertionEnergyDensity v x +
      ∑ i, (insertionEnergyDensity (q i s) (x - z i) -
        insertionEnergyDensity (q i 0) (x - z i)) := by
  have hzero (i : Fin m) (t : ℝ) (hi : a < ‖x - z i‖) :
      insertionEnergyDensity (q i t) (x - z i) = 0 :=
    density_eq_zero_of_far (h.far i t) hi
  by_cases hc : ∃ j, dist x (z j) < (a + b) / 2
  · obtain ⟨j, hj⟩ := hc
    have hab := h.lt
    have hjb : x ∈ ball (z j) b := mem_ball.2 (by linarith)
    have hn : closedBall (z j) b ∈ 𝓝 x :=
      mem_of_superset (isOpen_ball.mem_nhds hjb) ball_subset_closedBall
    have h1 : glue z q v s =ᶠ[𝓝 x] fun y => q j s (y - z j) := by
      filter_upwards [hn] with y hy using glue_of_mem h s hy
    have h2 : v =ᶠ[𝓝 x] fun y => q j 0 (y - z j) := by
      filter_upwards [hn] with y hy using h.base j y hy
    have hsum : ∑ i, (insertionEnergyDensity (q i s) (x - z i) -
          insertionEnergyDensity (q i 0) (x - z i)) =
        insertionEnergyDensity (q j s) (x - z j) -
          insertionEnergyDensity (q j 0) (x - z j) := by
      refine Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)
      have hx := far_lt h (disjoint_left.1 (h.disj j i hi.symm) (ball_subset_closedBall hjb))
      rw [hzero i s hx, hzero i 0 hx, sub_self]
    rw [hsum, density_congr h1, density_congr h2, density_comp_sub, density_comp_sub,
      add_sub_cancel]
  · simp only [not_exists, not_lt] at hc
    have hab := h.lt
    have hfar (i : Fin m) : a < ‖x - z i‖ := by
      have := hc i
      rw [dist_eq_norm] at this
      linarith
    have h1 : glue z q v s =ᶠ[𝓝 x] v := by
      have hev : ∀ i, ∀ᶠ y in 𝓝 x, a < ‖y - z i‖ := fun i =>
        (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt (hfar i)
      filter_upwards [eventually_all.2 hev] with y hy
      rw [glue, Finset.sum_eq_zero fun i _ => by
        rw [h.far i s _ (hy i).le, h.far i 0 _ (hy i).le, sub_self], add_zero]
    rw [density_congr h1, Finset.sum_eq_zero fun i _ => by
      rw [hzero i s (hfar i), hzero i 0 (hfar i), sub_self], add_zero]

/-- A family which is jointly `C²` near `[0,1] × region`, has unit values and is stationary
beyond radius `ρ < R + 2` is a `JoinContHomotopy`. -/
theorem homotopy_of_contDiffAt {R H ρ : ℝ} {S : Set E2} {p : ℝ → JoinContField}
    (hat : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContRegion R,
      ContDiffAt ℝ 2 (fun tx : ℝ × E2 => p tx.1 tx.2) (t, x))
    (hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ joinContRegion R, ‖p t x‖ = 1) (hρ : ρ < R + 2)
    (hstat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, ρ < ‖x‖ → p s x = p t x)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (p t) (p 0) Sᶜ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, joinContEnergy (p t) (joinContDisk R) ≤ H) :
    JoinContHomotopy R S H (p 0) (p 1) p := by
  have hd : ContinuousOn (fderiv ℝ (fun tx : ℝ × E2 => p tx.1 tx.2))
      (Icc (0 : ℝ) 1 ×ˢ joinContRegion R) := fun tx htx =>
    ((hat tx.1 htx.1 tx.2 htx.2).continuousAt_fderiv (by norm_num)).continuousWithinAt
  refine ⟨rfl, rfl, fun t ht => ⟨⟨fun x hx => ?_, hunit t ht⟩, hout t ht, hE t ht⟩,
    fun tx htx => (hat tx.1 htx.1 tx.2 htx.2).continuousAt.continuousWithinAt, ?_, ?_⟩
  · exact ((hat t ht x hx).comp (f := fun y : E2 => (t, y)) x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · refine (hd.clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E2))).congr fun tx htx => ?_
    exact (((hat tx.1 htx.1 tx.2 htx.2).differentiableAt (by norm_num)).hasFDerivAt.comp
      (f := fun y : E2 => (tx.1, y)) tx.2 (hasFDerivAt_prodMk_right tx.1 tx.2)).fderiv
  · have hball : closedBall (0 : E2) ρ ⊆ joinContRegion R := closedBall_subset_ball hρ
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E2) ρ)
      ).exists_bound_of_continuousOn (hd.mono (prod_mono_right (s := Icc (0 : ℝ) 1) hball))
    refine ⟨max C 0, le_max_right _ _, fun s hs t ht x hx => ?_⟩
    by_cases h : ‖x‖ ≤ ρ
    swap
    · rw [hstat s hs t ht x (not_le.1 h), sub_self, norm_zero]
      positivity
    have hder : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun c => p c x)
        (fderiv ℝ (fun tx : ℝ × E2 => p tx.1 tx.2) (u, x) (1, 0)) (Icc 0 1) u := fun u hu =>
      (((hat u hu x hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        (f := fun c : ℝ => (c, x)) u
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))).hasDerivWithinAt
    have hb : ∀ u ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fun tx : ℝ × E2 => p tx.1 tx.2) (u, x) (1, 0)‖ ≤ max C 0 := fun u hu => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : ‖((1 : ℝ), (0 : E2))‖ = 1 := by simp [Prod.norm_def]
      rw [h1, mul_one]
      exact (hC (u, x) ⟨hu, by simpa using h⟩).trans (le_max_left _ _)
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb ht hs
    rwa [Real.norm_eq_abs] at this

end

end SigmaModel.JoinContRoundLinear
