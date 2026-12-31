module

public import SigmaModel.Proofs.Euclid.Recursion.JetWords
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Mixed derivative bounds for RegularFamily (P2:L2635, P2:L2643). -/

public section

open Set Filter

namespace SigmaModel.RegularFamily

noncomputable section

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {d : ℕ}

local notation "P" => (κ → ℝ)
local notation "Z" => EuclidCoords ι d
local notation "I" => (κ ⊕ EuclidCoord ι d)

/-- A mixed coordinate derivative is bounded by the joint Fréchet derivative. -/
theorem mixed_le_iterated {U : Set P} {F : P → Z → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ))
    (J : List I) {t : P} (ht : t ∈ U) (z : Z) :
    |euclidMixed F J t z| ≤ ‖iteratedFDeriv ℝ J.length (Function.uncurry F) (t, z)‖ := by
  have hp : (t,z) ∈ U ×ˢ (univ : Set Z) := ⟨ht, trivial⟩
  have hs := hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds hp)
  change |Function.uncurry (euclidMixed F J) (t,z)| ≤ _
  rw [EuclidRecursion.mixed_word hU hF J hp]
  have he := EuclidRecursion.directionWord_ofFn_at J.length
    (fun i => EuclidRecursion.jetDirection (J.get i)) (Function.uncurry F) (t,z)
    (hs.of_le (by simp))
  have hmap : List.ofFn (fun i => EuclidRecursion.jetDirection (J.get i)) =
      J.map (EuclidRecursion.jetDirection (d := d)) := by
    change List.ofFn ((EuclidRecursion.jetDirection (d := d)) ∘ J.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hmap] at he
  rw [he, ← Real.norm_eq_abs]
  have hnorm (a : I) : ‖EuclidRecursion.jetDirection a‖ = 1 := by
    cases a <;> simp [EuclidRecursion.jetDirection, Prod.norm_def, Pi.norm_single]
  simpa only [hnorm, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ J.length (Function.uncurry F) (t,z)).le_opNorm
      (fun i => EuclidRecursion.jetDirection (J.get i))

private def siteL (x : ι) : Z →L[ℝ] Amb d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (x, k))

/-- Replace a site's coordinates outside the saturation radius by a fixed representative. -/
private def boundedRep (R : ℝ) (e : Amb d) (z : Z) : Z :=
  fun c => if R < ‖euclidSite z c.1‖ then e c.2 else z c

omit [Fintype ι] [DecidableEq ι] in
private theorem boundedRep_site (R : ℝ) (e : Amb d) (z : Z) (x : ι) :
    euclidSite (boundedRep R e z) x = if R < ‖euclidSite z x‖ then e else euclidSite z x := by
  ext i
  change (if R < ‖euclidSite z x‖ then e i else z (x,i)) = _
  split_ifs <;> rfl

omit [DecidableEq ι] in
private theorem boundedRep_mem {R : ℝ} (hR : 0 ≤ R) {e : Amb d}
    (he : ‖e‖ = R + 1) (z : Z) : boundedRep R e z ∈ Metric.closedBall (0 : Z) (R + 1) := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
  intro c
  unfold boundedRep
  split_ifs with h
  · exact (PiLp.norm_apply_le e c.2).trans_eq he
  · exact (PiLp.norm_apply_le (euclidSite z c.1) c.2).trans (by linarith [not_lt.mp h])

omit [DecidableEq κ] [DecidableEq ι] in
/-- Joint derivatives of a smooth function which becomes constant in each sufficiently large
site variable are bounded on compact parameter sets. -/
theorem saturated_iterated_bound {U K : Set P} {F : P → Z → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hd : 0 < d) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ univ))
    (hSat : ∀ t ∈ U, ∀ z w,
      (∀ x, euclidSite z x = euclidSite w x ∨
        (R < ‖euclidSite z x‖ ∧ R < ‖euclidSite w x‖)) → F t z = F t w)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ z,
      ‖iteratedFDeriv ℝ n (Function.uncurry F) (t,z)‖ ≤ C := by
  let e : Amb d := EuclideanSpace.single ⟨0, hd⟩ (R+1)
  have he : ‖e‖ = R+1 := by simp [e, abs_of_nonneg (show 0 ≤ R+1 by linarith)]
  have hs : ContinuousOn (iteratedFDeriv ℝ n (Function.uncurry F))
      (K ×ˢ Metric.closedBall (0 : Z) (R+1)) := by
    intro p hp
    exact ((hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      ⟨hKU hp.1, trivial⟩)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hs
  refine ⟨max 0 C, le_max_left _ _, fun t ht z => ?_⟩
  let w := boundedRep R e z
  have htz : ∀ᶠ p : P × Z in nhds 0, t + p.1 ∈ U :=
    ((continuous_const.add continuous_fst).tendsto (0 : P × Z)).eventually
      (hU.mem_nhds (show t + (0 : P × Z).1 ∈ U by simpa using hKU ht))
  have hfar : ∀ᶠ p : P × Z in nhds 0, ∀ x, R < ‖euclidSite z x‖ →
      R < ‖euclidSite (z + p.2) x‖ ∧ R < ‖euclidSite (w + p.2) x‖ := by
    rw [eventually_all]
    intro x
    by_cases hx : R < ‖euclidSite z x‖
    · have hcont (v : Z) :
          Continuous (fun p : P × Z => ‖euclidSite (v + p.2) x‖) :=
        ((siteL x).continuous.comp (continuous_const.add continuous_snd)).norm
      have hw : R < ‖euclidSite w x‖ := by
        rw [boundedRep_site, ite_eq_left hx, he]
        linarith
      have h1 := ((hcont z).tendsto 0).eventually (Ioi_mem_nhds (show
        R < ‖euclidSite (z + (0 : P × Z).2) x‖ by simpa using hx))
      have h2 := ((hcont w).tendsto 0).eventually (Ioi_mem_nhds (show
        R < ‖euclidSite (w + (0 : P × Z).2) x‖ by simpa using hw))
      filter_upwards [h1, h2] with p hp hq _
      exact ⟨hp, hq⟩
    · exact Eventually.of_forall fun _ h => (hx h).elim
  have hEq : (fun p : P × Z => Function.uncurry F ((t,z) + p)) =ᶠ[nhds 0]
      (fun p => Function.uncurry F ((t,w) + p)) := by
    filter_upwards [htz, hfar] with p hp hlarge
    refine hSat _ hp _ _ fun x => ?_
    by_cases hx : R < ‖euclidSite z x‖
    · exact Or.inr (hlarge x hx)
    · refine Or.inl ?_
      ext i
      change z (x,i) + p.2 (x,i) =
        (if R < ‖euclidSite z x‖ then e i else z (x,i)) + p.2 (x,i)
      rw [ite_eq_right hx]
  have h := (hEq.iteratedFDeriv ℝ n).eq_of_nhds
  rw [iteratedFDeriv_comp_add_left, iteratedFDeriv_comp_add_left, add_zero, add_zero] at h
  rw [h]
  exact (hC (t,w) ⟨ht, boundedRep_mem hR he z⟩).trans (le_max_right _ _)

omit [DecidableEq κ] in
/-- Smooth coefficients on a parameter neighborhood have a temperate extension on a smaller ball. -/
theorem extend_coefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set P} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (t : P) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall t (2*r) ⊆ U) :
    ∃ f' : P → E, f'.HasTemperateGrowth ∧ EqOn f' f (Metric.closedBall t r) := by
  let b : ContDiffBump t := ⟨r, 2*r, hr, by linarith⟩
  let f' := fun s => b s • f s
  have hsupport : HasCompactSupport f' :=
    b.hasCompactSupport.smul_right
  have hts : tsupport (b : P → ℝ) ⊆ U := by
    rwa [b.tsupport_eq]
  have hsm : ContDiff ℝ (⊤ : ℕ∞) f' := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    by_cases h : s ∈ U
    · exact b.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds h))
    · have hn : (tsupport (b : P → ℝ))ᶜ ∈ nhds s :=
        (show IsOpen (tsupport (b : P → ℝ))ᶜ from isClosed_closure.isOpen_compl).mem_nhds
          (fun hs => h (hts hs))
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hn] with x hx
      have hb : b x = 0 := by
        by_contra hbx
        exact hx (subset_closure hbx)
      simp [f', hb]
  refine ⟨f', hsupport.hasTemperateGrowth hsm, fun s hs => ?_⟩
  change b s • f s = f s
  rw [b.one_of_mem_closedBall hs, one_smul]

omit [DecidableEq κ] [DecidableEq ι] in
/-- A temperate extension controls joint derivatives on the interior of its parameter ball. -/
theorem joint_bounds_of_extension {F : P → Z → ℝ} {G : P × Z → ℝ}
    (hG : G.HasTemperateGrowth) (t : P) (r : ℝ)
    (heq : ∀ s ∈ Metric.ball t r, ∀ z, G (s,z) = F s z) (n : ℕ) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ s ∈ Metric.ball t r, ∀ z,
      ‖iteratedFDeriv ℝ n (Function.uncurry F) (s,z)‖ ≤ C * (1 + ‖z‖)^k := by
  obtain ⟨k, C, h⟩ := hG.2 n
  let A := 1 + ‖t‖ + max r 0
  refine ⟨max C 0 * A^k, k, by positivity, fun s hs z => ?_⟩
  have hE : Function.uncurry F =ᶠ[nhds (s,z)] G := by
    filter_upwards [(Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      (show (s,z) ∈ Metric.ball t r ×ˢ (univ : Set Z) from ⟨hs, trivial⟩)] with w hw
    exact (heq _ hw.1 _).symm
  rw [(hE.iteratedFDeriv ℝ n).eq_of_nhds]
  have hn : ‖s‖ ≤ ‖t‖ + max r 0 :=
    by
    have h := norm_add_le (s-t) t
    rw [sub_add_cancel, ← dist_eq_norm] at h
    linarith [(Metric.mem_ball.mp hs).le, le_max_left r 0]
  have hA : 1 ≤ A := by dsimp [A]; linarith [norm_nonneg t, le_max_right r 0]
  have hp : 1 + ‖(s,z)‖ ≤ A * (1 + ‖z‖) := by
    rw [Prod.norm_def]
    have hz : ‖z‖ ≤ A * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hA
    have hr : 0 ≤ max r 0 := le_max_right _ _
    dsimp [A] at *
    rw [mul_add, mul_one]
    linarith [max_le (hn.trans (le_add_of_nonneg_right (by positivity)))
      (hz.trans (le_add_of_nonneg_left (by positivity)))]
  refine (h (s,z)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hp _) (by positivity)
    (le_max_right _ _)

end
end SigmaModel.RegularFamily


