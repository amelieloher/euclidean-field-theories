module

public import SigmaModel.Defs.Step.Over
public import SigmaModel.Proofs.Exp.LocalTerms.Supports
public import SigmaModel.Proofs.Loc.SiteSums.Geometry
public import SigmaModel.Proofs.Obs.Loads.Walk
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Anchored to site coefficient budgets for ChangeComponentBounds, L2079 and L2133–L2135. -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {G I : Type} [AddCommGroup G] (T : Periods G)

/-- Nonnegative majorants can be grouped along an arbitrary key projection. -/
theorem group_budget {J : Type} (k : I → J) (a : I → ℝ) (w : J → ℝ) (N : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ j, 1 ≤ w j)
    (hb : ∀ S : Finset I, ∑ i ∈ S, w (k i) * a i ≤ N) :
    Summable a ∧
      ∀ S : Finset J, ∑ j ∈ S, w j * (∑' i : {i // k i = j}, a i.1) ≤ N := by
  have hpos (i : I) : 0 ≤ w (k i) * a i :=
    mul_nonneg (zero_le_one.trans (hw _)) (ha _)
  have hs : Summable (fun i => w (k i) * a i) := summable_of_sum_le hpos hb
  have haS : Summable a := hs.of_nonneg_of_le ha fun i =>
    le_mul_of_one_le_left (ha i) (hw (k i))
  refine ⟨haS, fun S => ?_⟩
  have h := hs.hasSum.tsum_fiberwise k
  have he (j : J) : w j * (∑' i : {i // k i = j}, a i.1) =
      ∑' i : k ⁻¹' {j}, w (k i.1) * a i.1 := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [show k i.1 = j from i.property]
  simp only [he]
  exact (h.summable.sum_le_tsum _ fun _ _ => tsum_nonneg fun z => hpos z.val).trans
    (h.tsum_eq.trans_le (Real.tsum_le_of_sum_le hpos hb))

private theorem load_cost_summable :
    Summable (fun h : ℕ => (1 + (h : ℝ)) ^ 2 * Real.exp (-(h : ℝ))) := by
  have hr : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    norm_num
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (2 : ℝ)
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  convert (h0.add h1).add h2 using 1
  ext h
  rw [show -(h : ℝ) = (h : ℝ) * (-1) by ring, Real.exp_nat_mul]
  simp only [pow_zero, one_mul, pow_one]
  ring

/-- The absolute anchored budget at a rate one larger than the requested site rate
bounds the sum over all supports through a site. -/
theorem anchor_to_site {M : ℕ} (hM : 1 ≤ M) {s N : ℝ} (hN : 0 ≤ N)
    (b : G → Finset G → ℝ) (hb : ∀ o P, 0 ≤ b o P)
    (ha : ∀ o (S : Finset (Finset G)),
      ∑ P ∈ S, Real.exp ((s + 1) * T.load M P) * b o P ≤ N) :
    SiteLe T M s id (fun P => ∑ o ∈ P, b o P)
      (49 * (M : ℝ)^2 * N *
        (∑' h : ℕ, (1 + (h : ℝ))^2 * Real.exp (-(h : ℝ)))) := by
  classical
  intro y S hy
  let F := S.image (T.load M)
  let layer (h : ℕ) := S.filter (fun P => T.load M P = h)
  have h_layer (h : ℕ) :
      ∑ P ∈ layer h, Real.exp (s * T.load M P) * (∑ o ∈ P, b o P) ≤
        49 * (M : ℝ)^2 * N * ((1 + (h : ℝ))^2 * Real.exp (-(h : ℝ))) := by
    let B := ExpLocalTerms.graphBox T y (3 * (M * h))
    have hsub (P : Finset G) (hp : P ∈ layer h) : P ⊆ B := by
      intro o ho
      obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hp
      apply ExpLocalTerms.mem_graphBox T
      exact LocSiteSums.graphDist_le_of_load T
        (hh ▸ (ObsLoads.load_eligible hM P).1) hh (hy P hp) ho
    have hcard : (B.card : ℝ) ≤ 49 * (M : ℝ)^2 * (1 + (h : ℝ))^2 := by
      have h0 : (B.card : ℝ) ≤ (2 * (3 * ((M : ℝ) * h)) + 1)^2 := by
        exact_mod_cast ExpLocalTerms.graphBox_card T y (3 * (M * h))
      have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
      refine h0.trans ?_
      calc
        _ ≤ (7 * ((M : ℝ) * (1 + h)))^2 := by gcongr; nlinarith
        _ = _ := by ring
    have hprice (o : G) :
        ∑ P ∈ layer h, Real.exp (s * T.load M P) * b o P ≤
          Real.exp (-(h : ℝ)) * N := by
      have h := mul_le_mul_of_nonneg_left (ha o (layer h))
        (Real.exp_nonneg (-(h : ℝ)))
      rw [Finset.mul_sum] at h
      refine le_trans (le_of_eq ?_) h
      apply Finset.sum_congr rfl
      intro P hp
      rw [(Finset.mem_filter.mp hp).2, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    calc
      _ ≤ ∑ P ∈ layer h, ∑ o ∈ B, Real.exp (s * T.load M P) * b o P := by
        apply Finset.sum_le_sum
        intro P hp
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (hsub P hp)
          (fun o _ _ => mul_nonneg (Real.exp_nonneg _) (hb o P))
      _ = ∑ o ∈ B, ∑ P ∈ layer h, Real.exp (s * T.load M P) * b o P := Finset.sum_comm
      _ ≤ ∑ o ∈ B, Real.exp (-(h : ℝ)) * N := Finset.sum_le_sum fun o _ => hprice o
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc
          _ ≤ (49 * (M : ℝ)^2 * (1 + (h : ℝ))^2) * (Real.exp (-(h : ℝ)) * N) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
  change (∑ P ∈ S, Real.exp (s * T.load M P) * ∑ o ∈ P, b o P) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun P hp => Finset.mem_image_of_mem (T.load M) hp)
    (fun P => Real.exp (s * T.load M P) * ∑ o ∈ P, b o P)]
  calc
    _ ≤ ∑ h ∈ F, 49 * (M : ℝ)^2 * N *
        ((1 + (h : ℝ))^2 * Real.exp (-(h : ℝ))) := Finset.sum_le_sum fun h _ => h_layer h
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (load_cost_summable.sum_le_tsum _ fun h _ => by positivity) (by positivity)

end SigmaModel.ChangeBudget

