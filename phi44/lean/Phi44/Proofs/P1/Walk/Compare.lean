module

public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.P1.Walk.CompareODE
import Phi44.Proofs.P1.Walk.Comparison
import Phi44.Proofs.P1.Walk.ProjectBox
import Phi44.Proofs.P1.Walk.Tail
import Phi44.Proofs.P1.Walk.WalkBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The torus–box comparison (e.compare), paper lines 4479–4482. -/

public section

open Set MeasureTheory

namespace Phi44.Proofs.Walk

private theorem torus_box_flux {L ρ n : ℕ} [NeZero L] (hL : 2 * ρ + 2 < L) (hn : n ≤ ρ)
    (w : Field) {m t : ℝ} (ht : 0 ≤ t) (hw₀ : ∀ x, 0 ≤ w x)
    (hw : ∀ x, w x ≤ Real.exp (m * t) * walkKernel t x) :
    exteriorFlux ((box ρ).filter (fun z => siteDistOne z 0 ≤ n) |>.image (toTorusSite L))
        (project L (box ρ) w) ≤
      Real.exp (m * t) * (8 * expTail t n) := by
  classical
  let S := (box ρ).filter (fun z => siteDistOne z 0 ≤ n)
  let T := S.image (toTorusSite L)
  let v := project L (box ρ) w
  have hi : InjOn (toTorusSite L) (box ρ : Set Site) := toTorusSite_injOn_box (by omega)
  change exteriorFlux T v ≤ _
  rw [exteriorFlux_eq, Finset.sum_image (fun _ hx _ hy he => hi
    (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he)]
  let B := S.filter (fun z => n ≤ siteDistOne z 0)
  have he z (hz : z ∈ S) :
      ∑ d, (if toTorusSite L z + torusStep L d ∉ T then v (toTorusSite L z) else 0) ≤
        if n ≤ siteDistOne z 0 then 8 * (Real.exp (m * t) * rawKernel t z) else 0 := by
    have hz' := (Finset.mem_filter.mp hz).1
    have hvz : v (toTorusSite L z) = w z := project_in L (box ρ) w hi z hz'
    by_cases h : n ≤ siteDistOne z 0
    · rw [ite_eq_left h]
      have hwalk : walkKernel t z ≤ rawKernel t z := by
        rw [walkKernel_eq_raw]
        exact mul_le_of_le_one_left (rawKernel_nonneg ht z) (Real.exp_le_one_iff.mpr (by linarith))
      calc
        _ ≤ ∑ _ : Direction, w z := by
          apply Finset.sum_le_sum
          intro d _
          rw [hvz]
          split
          · exact le_rfl
          · exact hw₀ z
        _ = 8 * w z := by simp [Direction]
        _ ≤ _ := by gcongr; exact (hw z).trans (mul_le_mul_of_nonneg_left hwalk (Real.exp_pos _).le)
    · rw [ite_eq_right h]
      apply (Finset.sum_eq_zero (fun d _ => ?_)).le
      apply ite_eq_right
      intro hout
      have hh := dist_add_step z d
      have hd : siteDistOne (z + step d) 0 ≤ n := by omega
      apply hout
      refine Finset.mem_image.mpr ⟨z + step d, Finset.mem_filter.mpr
        ⟨mem_box_of_dist_le hd hn, hd⟩, ?_⟩
      exact toTorusSite_add L z (step d)
  refine (Finset.sum_le_sum he).trans ?_
  have hB : ∑ z ∈ B, rawKernel t z ≤ expTail t n :=
    rawKernel_sum_le_tail ht B n (fun z hz => (Finset.mem_filter.mp hz).2)
  rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hB (Real.exp_pos (m * t)).le]

theorem compare (L : ℕ) [NeZero L] (ρ n : ℕ) (hL : 2 * ρ + 2 < L) (hn : n ≤ ρ)
    (lam lam' : ℝ) (V u : ℝ → TorusField L) (V' u' : ℝ → Field)
    (hV : ∀ x, Continuous fun t => V t x) (hlo : ∀ t x, lam ≤ V t x)
    (hu : IsTorusWalkSolution L V u)
    (hV' : ∀ x, Continuous fun t => V' t x) (hlo' : ∀ t x, lam' ≤ V' t x)
    (hu' : IsBoxWalkSolution ρ V' u') (t : ℝ) (ht : 0 ≤ t) :
    ∑ x : TorusSite L, |u t x - ∑ z ∈ box ρ, (if toTorusSite L z = x then u' t z else 0)| ≤
      Real.exp ((|lam| + |lam'|) * t) *
        ((∫ s in (0 : ℝ)..t, ∑ z ∈ (box ρ).filter (fun z => siteDistOne z 0 ≤ n),
            walkKernel s z * |V s (toTorusSite L z) - V' s z|) + 2 * expTail t n) := by
  classical
  let S := (box ρ).filter (fun z => siteDistOne z 0 ≤ n)
  let T := S.image (toTorusSite L)
  let B := (box ρ).image (toTorusSite L)
  let v := fun s => project L (box ρ) (u' s)
  let W := fun s x => if x ∈ B then project L (box ρ) (V' s) x else lam'
  let a := |lam| + |lam'|
  let du (s : ℝ) (x : TorusSite L) :=
    (∑ d, u s (x + torusStep L d)) - (8 + V s x) * u s x
  let dv := fun s => project L (box ρ) (fun x => latticeLaplacian (u' s) x - V' s x * u' s x)
  let F (s : ℝ) := ∑ x, discrepancy T (u s) (v s) x
  let p (s : ℝ) := ∑ z ∈ S, walkKernel s z * |V s (toTorusSite L z) - V' s z|
  let q (s : ℝ) := Real.exp (a * s) * (p s + 2 * (8 * expTail s n))
  have hi : InjOn (toTorusSite L) (box ρ : Set Site) := toTorusSite_injOn_box (by omega)
  have hT : T ⊆ B := Finset.image_subset_image (Finset.filter_subset _ _)
  have hB s (hs : 0 ≤ s) := (box_walkbound ρ lam' V' u' hV' hlo' hu' s hs).1
  have hv s (hs : 0 ≤ s) (x : TorusSite L) : 0 ≤ v s x :=
    Finset.sum_nonneg fun z _ => by
      split
      · exact (hB s hs z).1
      · exact le_rfl
  have hdU s (hs : 0 ≤ s) x : HasDerivWithinAt (fun r => u r x) (du s x) (Ici 0) s :=
    (hu.2 x s hs).congr_deriv (by rw [torus_lap_step]; dsimp [du]; ring)
  obtain ⟨hdV, hvle, hveq⟩ : (∀ s x, 0 ≤ s → HasDerivWithinAt (fun r => v r x) (dv s x) (Ici 0) s) ∧
      (∀ s x, 0 ≤ s → dv s x ≤ (∑ d, v s (x + torusStep L d)) - (8 + W s x) * v s x) ∧
      (∀ s x, x ∈ B → dv s x = (∑ d, v s (x + torusStep L d)) - (8 + W s x) * v s x) :=
    project_box_equation hL lam' V' u' hu' (fun s hs z => (hB s hs z).1)
  have hlowW s x : lam' ≤ W s x := by
    by_cases hx : x ∈ B
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      simp only [W, ite_eq_left hx, project_in L (box ρ) _ hi z hz]
      exact hlo' s z
    · simp [W, hx]
  have hsource s (hs : 0 ≤ s) :
      (∑ x ∈ T, |V s x - W s x| * v s x) ≤ Real.exp (a * s) * p s := by
    have hexp : Real.exp (|lam'| * s) ≤ Real.exp (a * s) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by dsimp [a]; linarith only [abs_nonneg lam]) hs
    rw [show (∑ x ∈ T, |V s x - W s x| * v s x) =
        ∑ z ∈ S, |V s (toTorusSite L z) - W s (toTorusSite L z)| * v s (toTorusSite L z) from
          Finset.sum_image (fun _ hx _ hy he => hi (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he)]
    simp only [p, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).1
    have hzB : toTorusSite L z ∈ B := Finset.mem_image_of_mem _ hz'
    simp only [W, v, ite_eq_left hzB, project_in L (box ρ) _ hi z hz']
    calc
      _ ≤ |V s (toTorusSite L z) - V' s z| * (Real.exp (a * s) * walkKernel s z) :=
        mul_le_mul_of_nonneg_left ((hB s hs z).2.trans
          (mul_le_mul_of_nonneg_right hexp (walkKernel_nonneg hs z))) (abs_nonneg _)
      _ = _ := by ring
  have hflux s (hs : 0 ≤ s) : exteriorFlux T (v s) ≤
      Real.exp (a * s) * (8 * expTail s n) := by
    have h := torus_box_flux hL hn (u' s) (m := |lam'|) hs (fun z => (hB s hs z).1)
      (fun z => (hB s hs z).2)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by dsimp [a]; linarith only [abs_nonneg lam]) hs
    · refine mul_nonneg (by norm_num) (tsum_nonneg fun k => ?_)
      split <;> positivity
  have hder s (hs : s ∈ Ici (0 : ℝ)) :
      ∃ D, HasDerivWithinAt F D (Ici s) s ∧ D ≤ a * F s + q s := by
    obtain ⟨D, hd, hD⟩ := discrepancy_deriv T u v du dv V W (a := a) hs
      (torus_nonneg L lam V u hlo hu hs) (hv s hs)
      (fun x => by dsimp [a]; linarith only [neg_le_abs lam, hlo s x, abs_nonneg lam'])
      (fun x => by dsimp [a]; linarith only [neg_le_abs lam', hlowW s x, abs_nonneg lam])
      (hdU s hs) (fun x => hdV s x hs) (fun _ => rfl) (fun x => hvle s x hs)
      (fun x hx => hveq s x (hT hx))
    refine ⟨D, hd, ?_⟩
    dsimp [q]
    linarith only [hD, hsource s hs, hflux s hs]
  have hcU x : ContinuousOn (fun s => u s x) (Ici 0) :=
    fun s hs => (hdU s hs x).continuousWithinAt
  have hcV x : ContinuousOn (fun s => v s x) (Ici 0) :=
    fun s hs => (hdV s x hs).continuousWithinAt
  have hc : ContinuousOn F (Ici 0) := by
    apply continuousOn_finsetSum
    intro x _
    by_cases hx : x ∈ T
    · simp only [discrepancy, ite_eq_left hx]
      exact ((hcU x).sub (hcV x)).abs
    · simp only [discrepancy, ite_eq_right hx]
      exact (hcU x).add (hcV x)
  have hp : Continuous p := by
    apply continuous_finsetSum
    intro z _
    exact (walkKernel_continuous z).mul ((hV (toTorusSite L z)).sub (hV' z)).abs
  have hq : Continuous q :=
    (Real.continuous_exp.comp (continuous_id.const_mul a)).mul
      (hp.add (((expTail_continuous n).const_mul 8).const_mul 2))
  have hinit : F 0 = 0 := by
    have hzero : (0 : TorusSite L) ∈ T :=
      Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨zero_mem_box ρ, by simp [dist_self]⟩,
        toTorusSite_zero L⟩
    have hv0 : v 0 = Pi.single 0 1 := by rw [show v 0 = project L (box ρ) (u' 0) from rfl, hu'.1,
      project_initial]
    simp only [F, hu.1, hv0, discrepancy, sub_self, abs_zero]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ T
    · simp [hx]
    · have hnx : x ≠ 0 := fun h => hx (h ▸ hzero)
      simp [hx, hnx]
  let d (s : ℝ) := if hs : s ∈ Ici (0 : ℝ) then (hder s hs).choose else 0
  have hd s (hs : 0 ≤ s) : HasDerivWithinAt F (d s) (Ici s) s ∧ d s ≤ a * F s + q s := by
    rw [show d s = (hder s hs).choose from dite_eq_left hs]
    exact (hder s hs).choose_spec
  have h := le_exp_mul_of_right_deriv ht hc hq.continuousOn (fun s hs => (hd s hs).1)
    (fun s hs => (hd s hs).2)
  have hcancel (s : ℝ) : Real.exp (-a * s) * q s = p s + 2 * (8 * expTail s n) := by
    simp only [q, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  simp_rw [hcancel, hinit, zero_add] at h
  rw [intervalIntegral.integral_add (hp.intervalIntegrable _ _)
      ((((expTail_continuous n).const_mul 8).const_mul 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_expTail] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (expTail_succ_le ht n) (by norm_num)))
    (Real.exp_pos _).le))
  apply Finset.sum_le_sum
  intro x _
  change |u t x - v t x| ≤ discrepancy T (u t) (v t) x
  by_cases hx : x ∈ T
  · simp [discrepancy, hx]
  · simpa [discrepancy, hx, abs_of_nonneg (torus_nonneg L lam V u hlo hu ht x),
      abs_of_nonneg (hv t ht x)] using abs_sub (u t x) (v t x)

end Phi44.Proofs.Walk
