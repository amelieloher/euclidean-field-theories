module

public import SigmaModel.Statements.Cal.Smoothing
public import SigmaModel.Proofs.Cal.CancelRemainder.Path
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Stiff.ChainConditional

/-!
# Differentiate the recursion on the closed good patch, P2:L4890 and P2:L4944
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Cal Bg Set Filter
open scoped Topology RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid}

private theorem derivatives_eq_of_short {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Fin (s.J+1)} {x : s.LevelSite true i} {m : ℕ} {ε : ℝ}
    (hs : s.Valid) (F G : Level s true i → E) (q : Level s true i)
    (he : ∀ v, cancelGood i x m ε v → F v = G v)
    (hq : ∀ e : Bond (s.sideAt true i), e.1 ∈ ball x m → e.tip ∈ ball x m →
      chord q e < 3*ε) :
    letI := s.levelNeZero hs true i
    fderiv ℝ (normalizedExtension F) (ambientConfig q) =
      fderiv ℝ (normalizedExtension G) (ambientConfig q) := by
  have := s.levelNeZero hs true i
  let p := ambientConfig q
  have hne (z : s.LevelSite true i) : p z ≠ 0 := norm_ne_zero_iff.1 (by simp [p, ambientConfig])
  have hc (z : s.LevelSite true i) :
      ContinuousAt (fun v : s.LevelSite true i → Amb s.n => hat (v z)) p :=
    (CompactMinimumComparison.hat_smooth (hne z)).continuousAt.comp
      (f := fun v : s.LevelSite true i → Amb s.n => v z) (continuous_apply z).continuousAt
  have hnear : ∀ᶠ v in 𝓝 p, ∀ z, v z ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun z => (continuous_apply z).continuousAt.eventually_ne (hne z)
  have hclose : ∀ᶠ v : s.LevelSite true i → Amb s.n in 𝓝 p,
      ∀ e : Bond (s.sideAt true i), e.1 ∈ ball x m → e.tip ∈ ball x m →
        ‖hat (v e.1) - hat (v e.tip)‖ < 3*ε := by
    rw [Filter.eventually_all]
    intro e
    by_cases h : e.1 ∈ ball x m ∧ e.tip ∈ ball x m
    · have hb := ((hc e.1).sub (hc e.tip)).norm
      have hh : ‖hat (p e.1) - hat (p e.tip)‖ < 3*ε := by
        simpa [p, ambientConfig, hat, chord] using hq e h.1 h.2
      exact (hb.eventually (gt_mem_nhds hh)).mono fun _ h' _ _ => h'
    · exact Eventually.of_forall fun _ h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hnear, hclose] with v hnv hcv
  unfold normalizedExtension
  rw [dite_eq_left hnv, dite_eq_left hnv]
  exact he _ fun e h₁ h₂ => (hcv e h₁ h₂).le

/-- Agreement throughout a sufficiently short closed patch determines the first
derivative at its boundary as well as in its interior. -/
theorem derivatives_eq_on_good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Fin (s.J+1)} {x : s.LevelSite true i} {m : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hsmall : 100*m*ε ≤ 1)
    (F G : Level s true i → E) (q : Level s true i)
    (hgood : cancelGood i x m ε q) (he : ∀ v, cancelGood i x m ε v → F v = G v) :
    letI := s.levelNeZero hs true i
    ContDiffAt ℝ 1 (normalizedExtension F) (ambientConfig q) →
    ContDiffAt ℝ 1 (normalizedExtension G) (ambientConfig q) →
    fderiv ℝ (normalizedExtension F) (ambientConfig q) =
      fderiv ℝ (normalizedExtension G) (ambientConfig q) := by
  have := s.levelNeZero hs true i
  intro hF hG
  classical
  let e := (q x : Amb s.n)
  let P (t : ℝ) (z : s.LevelSite true i) :=
    if z ∈ ball x m then e + t • ((q z : Amb s.n) - e) else (q z : Amb s.n)
  have hP1 (z : s.LevelSite true i) : P 1 z = (q z : Amb s.n) := by
    by_cases hz : z ∈ ball x m <;> simp [P, hz, add_sub_cancel]
  have hcP (z : s.LevelSite true i) : Continuous (fun t => P t z) := by
    by_cases hz : z ∈ ball x m <;> simp only [P, hz, ite_true, ite_false] <;> fun_prop
  have hlow (t : ℝ) (ht : t ∈ Ioo 0 1) (z : s.LevelSite true i) :
      t + (1-t)/2 ≤ ‖P t z‖ := by
    by_cases hz : z ∈ ball x m
    · have hz' : (siteDist z x : ℝ) ≤ 2*m := by
        rw [Bg.PathGeometry.dist_comm]
        exact_mod_cast ChainConditional.siteDist_le_of_mem_ball hz
      have hb := CalCancelRemainder.norm_sub_centre_le (by positivity : 0 ≤ 3*ε) hgood hz
      have hsz : ‖(q z : Amb s.n) - e‖ ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ 3*ε)]
      have hsq := norm_sub_sq_real (q z : Amb s.n) e
      have he : ‖e‖ = 1 := norm_eq_of_mem_sphere (q x)
      rw [he, norm_eq_of_mem_sphere (q z), one_pow] at hsq
      have hd : 1/2 ≤ ⟪(q z : Amb s.n), e⟫ := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsz 2]
      have h := real_inner_le_norm (q z : Amb s.n) (P t z)
      have hform : P t z = (1-t) • e + t • (q z : Amb s.n) := by
        simp only [P, hz, ite_true]
        module
      rw [norm_eq_of_mem_sphere (q z), one_mul, hform, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (q z),
        one_pow] at h
      rw [hform]
      nlinarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.2 ht.2.le)]
    · simp [P, hz]
      linarith [ht.2]
  let N := fun t : ℝ => fun z => hat (P t z)
  have hN : Tendsto N (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (ambientConfig q)) := by
    apply tendsto_pi_nhds.mpr
    intro z
    have hp : P 1 z ≠ 0 := by rw [hP1]; exact norm_ne_zero_iff.1 (by simp)
    have hp' := (CompactMinimumComparison.hat_smooth hp).continuousAt.comp
      (f := fun t => P t z) (hcP z).continuousAt
    have hn : N 1 z = ambientConfig q z := by simp [N, hP1, hat, ambientConfig]
    rw [← hn]
    exact hp'.tendsto.mono_left nhdsWithin_le_nhds
  have hshort (t : ℝ) (ht : t ∈ Ioo 0 1) :
      ∃ v : Level s true i, ambientConfig v = N t ∧
        ∀ b : Bond (s.sideAt true i), b.1 ∈ ball x m → b.tip ∈ ball x m →
          chord v b < 3 * ε := by
    let r := t+(1-t)/2
    have hr : 0 < r := by dsimp [r]; linarith [ht.1]
    let v : Level s true i := fun z => unitSpin (P t z)
      (norm_pos_iff.1 (hr.trans_le (hlow t ht z)))
    refine ⟨v, rfl, fun b h₁ h₂ => ?_⟩
    have hv := CalCancelRemainder.mul_norm_normalize_sub_le (P t b.1) (P t b.tip)
      hr.le (hlow t ht _) (hlow t ht _)
    have hPdiff : P t b.1 - P t b.tip = t • ((q b.1 : Amb s.n) - q b.tip) := by
      simp only [P, h₁, h₂, ite_true]
      module
    change r * chord v b ≤ ‖P t b.1 - P t b.tip‖ at hv
    rw [hPdiff, norm_smul, Real.norm_of_nonneg ht.1.le] at hv
    have h := mul_le_mul_of_nonneg_left (hgood b h₁ h₂) ht.1.le
    have hr' : t < r := by dsimp [r]; linarith [ht.2]
    exact lt_of_mul_lt_mul_left ((hv.trans h).trans_lt
      (mul_lt_mul_of_pos_right hr' (by positivity : 0 < 3*ε))) hr.le
  have hEq : (fun t => fderiv ℝ (normalizedExtension F) (N t)) =ᶠ[𝓝[Ioo (0:ℝ) 1] 1]
      (fun t => fderiv ℝ (normalizedExtension G) (N t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨v, hv, hv'⟩ := hshort t ht
    rw [← hv]
    exact derivatives_eq_of_short (hs := hs) F G v he hv'
  have hne : NeBot (𝓝[Ioo (0:ℝ) 1] 1) := by
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    infer_instance
  exact tendsto_nhds_unique_of_eventuallyEq ((hF.continuousAt_fderiv one_ne_zero).tendsto.comp hN)
    ((hG.continuousAt_fderiv one_ne_zero).tendsto.comp hN) hEq

end SigmaModel.CalCancelContraction

