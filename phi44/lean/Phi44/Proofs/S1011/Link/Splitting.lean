module

public import Phi44.Proofs.S1011.Link.Flow
public import Phi44.Proofs.S1011.Link.Invariance
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of position and momentum shears

The two shears have quadratic one-step error. Iterating their stability
bound gives convergence on a fixed time interval. The local argument uses
clipped vector fields only to get uniform stability estimates.
-/

public section

open Filter MeasureTheory Set Metric
open scoped NNReal ContDiff Topology

namespace Phi44.Proofs.Link

section Step

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One step of the drift followed by the kick. -/
@[expose] def splitStep (A : F → E) (B : E → F) (h : ℝ) (z : E × F) : E × F :=
  let x := z.1 + h • A z.2
  (x, z.2 + h • B x)

omit [NormedSpace ℝ F] in
private theorem dist_shear_le {A : F → E} {K : ℝ≥0} (hA : LipschitzWith K A)
    {h : ℝ} (hh : 0 ≤ h) (x y : E × F) :
    dist (x.1 + h • A x.2, x.2) (y.1 + h • A y.2, y.2) ≤
      Real.exp ((K : ℝ) * h) * dist x y := by
  have hx : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hp : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hAp := (hA.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hp K.coe_nonneg)
  have he : 1 + h * K ≤ Real.exp ((K : ℝ) * h) := by
    rw [mul_comm h]
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hpe : dist x y ≤ Real.exp ((K : ℝ) * h) * dist x y :=
    le_mul_of_one_le_left dist_nonneg (Real.one_le_exp (mul_nonneg K.coe_nonneg hh))
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, hp.trans hpe⟩
  calc
    _ ≤ dist x.1 y.1 + dist (h • A x.2) (h • A y.2) := dist_add_add_le _ _ _ _
    _ ≤ dist x y + h * ((K : ℝ) * dist x y) := by
      rw [dist_eq_norm (h • A x.2), ← smul_sub, norm_smul, Real.norm_of_nonneg hh, ← dist_eq_norm]
      exact add_le_add hx (mul_le_mul_of_nonneg_left hAp hh)
    _ = (1 + h * K) * dist x y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he dist_nonneg

private theorem dist_splitStep_le {A : F → E} {B : E → F} {KA KB : ℝ≥0}
    (hA : LipschitzWith KA A) (hB : LipschitzWith KB B) {h : ℝ} (hh : 0 ≤ h) (x y : E × F) :
    dist (splitStep A B h x) (splitStep A B h y) ≤
      Real.exp (((KA : ℝ) + KB) * h) * dist x y := by
  let d (z : E × F) := (z.1 + h • A z.2, z.2)
  have hb := dist_shear_le hB hh (d x).swap (d y).swap
  simp only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap] at hb
  have hb' : dist (splitStep A B h x) (splitStep A B h y) ≤
      Real.exp ((KB : ℝ) * h) * dist (d x) (d y) := by
    simpa only [splitStep, Prod.dist_eq, d, max_comm] using hb
  refine hb'.trans ((mul_le_mul_of_nonneg_left (dist_shear_le hA hh x y)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem split_defect {A : F → E} {B : E → F} {KA KB : ℝ≥0}
    (hA : LipschitzWith KA A) (hB : LipschitzWith KB B) {M : ℝ} (hM : 0 ≤ M)
    (bA : ∀ p, ‖A p‖ ≤ M) (bB : ∀ x, ‖B x‖ ≤ M)
    {γ : ℝ → E × F} {t u : ℝ} (htu : t ≤ u)
    (hγ : ∀ s ∈ Icc t u, HasDerivAt γ (A (γ s).2, B (γ s).1) s) :
    dist (splitStep A B (u - t) (γ t)) (γ u) ≤
      ((KA : ℝ) + KB + KB) * M * (u - t) ^ 2 := by
  let V (z : E × F) := (A z.2, B z.1)
  have hV : LipschitzWith (KA + KB) V := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hpa : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
    have hpb : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
    change dist (A x.2, B x.1) (A y.2, B y.1) ≤ _
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨(hA.dist_le_mul _ _).trans (mul_le_mul (by push_cast; exact le_add_of_nonneg_right KB.coe_nonneg)
      hpa dist_nonneg (by positivity)),
      (hB.dist_le_mul _ _).trans (mul_le_mul (by push_cast; exact le_add_of_nonneg_left KA.coe_nonneg)
        hpb dist_nonneg (by positivity))⟩
  have htpath (s : ℝ) (hs : s ∈ Icc t u) : ‖γ s - γ t‖ ≤ M * (s - t) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hγ r hr).hasDerivWithinAt)
      (fun r _ => max_le (bA _) (bB _)) s hs
  have heuler : dist (γ t + (u - t) • V (γ t)) (γ u) ≤
      ((KA : ℝ) + KB) * M * (u - t) ^ 2 := by
    let δ (s : ℝ) := γ s - (s - t) • V (γ t)
    have hδ (s : ℝ) (hs : s ∈ Icc t u) :
        HasDerivWithinAt δ (V (γ s) - V (γ t)) (Icc t u) s := by
      have hh := (hγ s hs).sub (((hasDerivAt_id' s).sub_const t).smul_const (V (γ t)))
      change HasDerivAt δ (V (γ s) - 1 • V (γ t)) s at hh
      rw [one_smul] at hh
      exact hh.hasDerivWithinAt
    have hder (s : ℝ) (hs : s ∈ Ico t u) :
        ‖V (γ s) - V (γ t)‖ ≤ (((KA : ℝ) + KB) * M * (u - t)) := by
      rw [← dist_eq_norm]
      have h := hV.dist_le_mul (γ s) (γ t)
      rw [dist_eq_norm (γ s), NNReal.coe_add] at h
      exact h.trans (by
        calc
          _ ≤ ((KA : ℝ) + KB) * (M * (s - t)) :=
            mul_le_mul_of_nonneg_left (htpath s (Ico_subset_Icc_self hs)) (by positivity)
          _ ≤ ((KA : ℝ) + KB) * (M * (u - t)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2.le _) hM) (by positivity)
          _ = _ := by ring)
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hδ hder u (right_mem_Icc.mpr htu)
    rw [dist_comm, dist_eq_norm]
    have he : γ u - (γ t + (u - t) • V (γ t)) = δ u - δ t := by
      simp only [δ, sub_self, zero_smul, sub_zero]
      abel
    rw [he]
    simpa only [pow_two, mul_assoc] using H
  have hstep : dist (splitStep A B (u - t) (γ t)) (γ t + (u - t) • V (γ t)) ≤
      (KB : ℝ) * M * (u - t) ^ 2 := by
    change dist ((γ t).1 + (u - t) • A (γ t).2,
        (γ t).2 + (u - t) • B ((γ t).1 + (u - t) • A (γ t).2))
      ((γ t).1 + (u - t) • A (γ t).2, (γ t).2 + (u - t) • B (γ t).1) ≤ _
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_add_left,
      dist_smul₀, Real.norm_of_nonneg (sub_nonneg.mpr htu)]
    have hb := hB.dist_le_mul ((γ t).1 + (u - t) • A (γ t).2) (γ t).1
    rw [dist_eq_norm ((γ t).1 + _), add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr htu)] at hb
    calc
      _ ≤ (u - t) * (KB * ((u - t) * ‖A (γ t).2‖)) :=
        mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr htu)
      _ ≤ (u - t) * (KB * ((u - t) * M)) := by gcongr; exact bA _
      _ = _ := by ring
  exact (dist_triangle _ _ _).trans ((add_le_add hstep heuler).trans_eq (by ring))

private theorem split_iterate_error {A : F → E} {B : E → F} {KA KB : ℝ≥0}
    (hA : LipschitzWith KA A) (hB : LipschitzWith KB B) {M : ℝ} (hM : 0 ≤ M)
    (bA : ∀ p, ‖A p‖ ≤ M) (bB : ∀ x, ‖B x‖ ≤ M)
    {γ : ℝ → E × F} {T h : ℝ} (hh : 0 ≤ h)
    (hγ : ∀ s ∈ Icc 0 T, HasDerivAt γ (A (γ s).2, B (γ s).1) s)
    (n : ℕ) (hn : (n : ℝ) * h ≤ T) :
    dist ((splitStep A B h)^[n] (γ 0)) (γ ((n : ℝ) * h)) ≤
      (n : ℝ) * ((((KA : ℝ) + KB + KB) * M) * h ^ 2) *
        Real.exp (((KA : ℝ) + KB) * ((n : ℝ) * h)) := by
  let K : ℝ := KA + KB
  let C : ℝ := (((KA : ℝ) + KB + KB) * M) * h ^ 2
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  change _ ≤ (n : ℝ) * C * Real.exp (K * ((n : ℝ) * h))
  induction n with
  | zero => simp
  | succ n ih =>
    let t := (n : ℝ) * h
    let u := ((n + 1 : ℕ) : ℝ) * h
    have hu : u = t + h := by unfold u t; push_cast; ring
    have ht : 0 ≤ t := by unfold t; positivity
    have htu : t ≤ u := by linarith only [hu, hh]
    have ih' := ih (htu.trans hn)
    have hγ' (s : ℝ) (hs : s ∈ Icc t u) :
        HasDerivAt γ (A (γ s).2, B (γ s).1) s :=
      hγ s ⟨ht.trans hs.1, hs.2.trans hn⟩
    have hd := split_defect hA hB hM bA bB htu hγ'
    have hsub : u - t = h := by linarith only [hu]
    rw [hsub] at hd
    change dist (splitStep A B h (γ t)) (γ u) ≤ C at hd
    let z := (splitStep A B h)^[n] (γ 0)
    rw [Function.iterate_succ_apply']
    change dist (splitStep A B h z) (γ u) ≤ ((n + 1 : ℕ) : ℝ) * C * Real.exp (K * u)
    calc
      _ ≤ dist (splitStep A B h z) (splitStep A B h (γ t)) + dist (splitStep A B h (γ t)) (γ u) :=
        dist_triangle _ _ _
      _ ≤ Real.exp (K * h) * dist z (γ t) + C :=
        add_le_add (dist_splitStep_le hA hB hh _ _) hd
      _ ≤ Real.exp (K * h) * ((n : ℝ) * C * Real.exp (K * t)) + C :=
        add_le_add (mul_le_mul_of_nonneg_left ih' (Real.exp_pos _).le) le_rfl
      _ = (n : ℝ) * C * Real.exp (K * u) + C := by
        rw [show K * u = K * h + K * t by rw [hu]; ring, Real.exp_add]
        ring
      _ ≤ (n : ℝ) * C * Real.exp (K * u) + C * Real.exp (K * u) := by
        refine add_le_add le_rfl (le_mul_of_one_le_right hC (Real.one_le_exp ?_))
        exact mul_nonneg hK (ht.trans htu)
      _ = _ := by push_cast; ring

end Step

/-- The unclipped shears converge to the endpoint of the trajectory. The exact path
is compact, and the clipped iterates stay within distance one of it for sufficiently
small time step. With a larger clipping radius all those iterates are unchanged. -/
theorem tendsto_splitStep {X : Type*} [Fintype X] {A B : (X → ℝ) → X → ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    {γ : ℝ → (X → ℝ) × (X → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ s ∈ Icc 0 T, HasDerivAt γ (A (γ s).2, B (γ s).1) s) :
    Tendsto (fun n : ℕ => (splitStep A B (T / (n + 1 : ℕ)))^[n + 1] (γ 0))
      atTop (𝓝 (γ T)) := by
  have hc : ContinuousOn γ (Icc 0 T) :=
    fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  obtain ⟨z, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hT⟩ hc.norm
  let R := ‖γ z‖ + 2
  have hR : 0 ≤ R := by unfold R; positivity
  let A' := A ∘ clipCoordinates R
  let B' := B ∘ clipCoordinates R
  obtain ⟨KA, MA, hKA, hMA⟩ := exists_bounded_lipschitz_clip hA hR
  obtain ⟨KB, MB, hKB, hMB⟩ := exists_bounded_lipschitz_clip hB hR
  let M : ℝ := max (MA : ℝ) MB
  let K : ℝ := KA + KB
  let C : ℝ := ((KA : ℝ) + KB + KB) * M
  let D : ℝ := T * C * Real.exp (K * T)
  have hM : 0 ≤ M := MA.coe_nonneg.trans (le_max_left _ _)
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have bA (x : X → ℝ) : ‖A' x‖ ≤ M := (hMA x).trans (le_max_left _ _)
  have bB (x : X → ℝ) : ‖B' x‖ ≤ M := (hMB x).trans (le_max_right _ _)
  have hclip (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt γ (A' (γ s).2, B' (γ s).1) s := by
    have hz := hmax hs
    have hz₁ : (γ s).1 ∈ closedBall 0 R := by
      rw [mem_closedBall_iff_norm, sub_zero]
      exact (le_max_left _ _).trans (hz.trans (by unfold R; linarith))
    have hz₂ : (γ s).2 ∈ closedBall 0 R := by
      rw [mem_closedBall_iff_norm, sub_zero]
      exact (le_max_right _ _).trans (hz.trans (by unfold R; linarith))
    simpa only [A', B', Function.comp_def, clipCoordinates_eq_self hz₁, clipCoordinates_eq_self hz₂]
      using hγ s hs
  let h (n : ℕ) := T / (n + 1 : ℕ)
  have hh (n : ℕ) : 0 ≤ h n := by unfold h; positivity
  have hnh (n : ℕ) : ((n + 1 : ℕ) : ℝ) * h n = T :=
    mul_div_cancel₀ _ (by positivity)
  have hgrid (n j : ℕ) (hj : j ≤ n + 1) : (j : ℝ) * h n ≤ T := by
    rw [← hnh n]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hh n)
  have herr (n j : ℕ) (hj : j ≤ n + 1) :
      dist ((splitStep A' B' (h n))^[j] (γ 0)) (γ ((j : ℝ) * h n)) ≤ D * h n := by
    have he := split_iterate_error hKA hKB hM bA bB (hh n) hclip j (hgrid n j hj)
    change _ ≤ (j : ℝ) * (C * (h n) ^ 2) * Real.exp (K * ((j : ℝ) * h n)) at he
    refine he.trans ?_
    calc
      _ = ((j : ℝ) * h n) * C * Real.exp (K * ((j : ℝ) * h n)) * h n := by ring
      _ ≤ D * h n := by
        unfold D
        gcongr
        · exact hgrid n j hj
        · exact hgrid n j hj
  have hsmall : Tendsto h atTop (𝓝 0) := by
    unfold h
    exact (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
  have hD : Tendsto (fun n => D * h n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hsmall
  have hMp : Tendsto (fun n => h n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hsmall.mul tendsto_const_nhds
  have hev : ∀ᶠ n in atTop, D * h n < 1 ∧ h n * M < 1 :=
    (hD.eventually (gt_mem_nhds zero_lt_one)).and (hMp.eventually (gt_mem_nhds zero_lt_one))
  have heq : ∀ᶠ n in atTop,
      (splitStep A B (h n))^[n + 1] (γ 0) = (splitStep A' B' (h n))^[n + 1] (γ 0) := by
    filter_upwards [hev] with n hn
    have step_eq (j : ℕ) (hj : j < n + 1) :
        splitStep A B (h n) ((splitStep A' B' (h n))^[j] (γ 0)) =
          splitStep A' B' (h n) ((splitStep A' B' (h n))^[j] (γ 0)) := by
      let q := (splitStep A' B' (h n))^[j] (γ 0)
      let s := (j : ℝ) * h n
      have hs : s ∈ Icc 0 T := ⟨mul_nonneg (by positivity) (hh n), hgrid n j hj.le⟩
      have hd : dist q (γ s) < 1 := (herr n j hj.le).trans_lt hn.1
      have hq : ‖q‖ < ‖γ z‖ + 1 := by
        calc
          _ ≤ dist q (γ s) + ‖γ s‖ := by
            rw [dist_eq_norm]
            simpa only [sub_add_cancel] using norm_add_le (q - γ s) (γ s)
          _ < 1 + ‖γ z‖ := add_lt_add_of_lt_of_le hd (hmax hs)
          _ = _ := add_comm _ _
      have hp : q.2 ∈ closedBall 0 R := by
        rw [mem_closedBall_iff_norm, sub_zero]
        exact (le_max_right _ _).trans (hq.le.trans (by unfold R; linarith))
      have hx : q.1 + h n • A' q.2 ∈ closedBall 0 R := by
        rw [mem_closedBall_iff_norm, sub_zero]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (hh n)]
        have h₁ : ‖q.1‖ < ‖γ z‖ + 1 := (le_max_left _ _).trans_lt hq
        have h₂ : h n * ‖A' q.2‖ ≤ h n * M := mul_le_mul_of_nonneg_left (bA _) (hh n)
        unfold R
        linarith only [h₁, h₂, hn.2]
      have hAp : A' q.2 = A q.2 := by simp only [A', Function.comp_def, clipCoordinates_eq_self hp]
      have hBx : B' (q.1 + h n • A' q.2) = B (q.1 + h n • A' q.2) := by
        simp only [B', Function.comp_def, clipCoordinates_eq_self hx]
      change splitStep A B (h n) q = splitStep A' B' (h n) q
      simp only [splitStep]
      rw [← hAp, hBx]
    have eq_iter (j : ℕ) (hj : j ≤ n + 1) :
        (splitStep A B (h n))^[j] (γ 0) = (splitStep A' B' (h n))^[j] (γ 0) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
        exact step_eq j (Nat.lt_of_succ_le hj)
    exact eq_iter _ le_rfl
  change Tendsto (fun n : ℕ => (splitStep A B (h n))^[n + 1] (γ 0)) atTop (𝓝 (γ T))
  refine Tendsto.congr' (heq.mono fun _ hx => hx.symm) ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hD
  have H := herr n (n + 1) le_rfl
  rwa [hnh] at H

/-- Each complete drift and kick step preserves the product Lebesgue measure. -/
theorem measurePreserving_splitStep {X : Type*} [Fintype X] {A B : (X → ℝ) → X → ℝ}
    (hA : Measurable A) (hB : Measurable B) (h : ℝ) :
    MeasurePreserving (splitStep A B h) ((volume : Measure (X → ℝ)).prod volume)
      (volume.prod volume) := by
  let μ : Measure (X → ℝ) := volume
  have hd := measurePreserving_drift μ μ (hA.const_smul h)
  have hk := measurePreserving_kick μ μ (hB.const_smul h)
  have H := hk.comp hd
  change MeasurePreserving
    ((fun p : (X → ℝ) × (X → ℝ) => (p.1, h • B p.1 + p.2)) ∘
      (fun p : (X → ℝ) × (X → ℝ) => (h • A p.2 + p.1, p.2))) _ _ at H
  have hh : splitStep A B h =
    ((fun p : (X → ℝ) × (X → ℝ) => (p.1, h • B p.1 + p.2)) ∘
      (fun p : (X → ℝ) × (X → ℝ) => (h • A p.2 + p.1, p.2))) := by
    funext p
    simp only [splitStep, Function.comp_def]
    rw [add_comm (h • A p.2) p.1, add_comm (h • B _) p.2]
  rw [hh]
  exact H

end Phi44.Proofs.Link
