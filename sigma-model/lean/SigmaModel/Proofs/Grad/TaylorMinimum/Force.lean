module

public import SigmaModel.Proofs.Grad.TaylorMinimum.Utilities
public import SigmaModel.Proofs.Grad.CoordinateMoments.Proof
public import SigmaModel.Proofs.Stiff.LocalMinimum.Cutoff
public import SigmaModel.Proofs.Stiff.LocalMinimum.Force

/-!
# GradTaylorMinimum: the force at the origin
P2:L3122–3123, L3131. The gradient of the conditional potential at `z = 0` is cubic in the
edge average of the coarse field. The force of the uncut potential in tangent coordinates is
`ConditionalLocalMinimum.tangent_force`, which holds at every block side; here it is read in
the Euclidean coordinates of the frame, and the chord majorant is bounded by the edge average.
-/

public section

namespace SigmaModel.GradTaylorMinimum

open Set Filter Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.ConditionalLocalMinimum
open scoped Topology

/-- At the origin of the Euclidean coordinates the gradient of the potential is the force of
the uncut potential in tangent coordinates, since the cut is the identity near the origin. -/
private theorem coordDeriv_origin {g : Grid} {d : ℕ} {D : ConditionalData g d}
    {V : Config g.Y (d+1)} {E : Frame d g.X} {T : Config g.X (d+1)}
    (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E)
    (hT : ∀ x, D.pred V x = (T x : Amb (d+1))) (x : g.X) (k : Fin d) :
    Bg.coordDeriv (x, k) (D.W V E) 0 =
      fderiv ℝ (g.W D.φ D.b D.incoming.U V (T := T)) 0
        (Pi.single x (tangentFrame E hE x (EuclideanSpace.single k 1))) := by
  set L := chartEquiv E hE with hL
  have hcut : ∀ᶠ z in 𝓝 (0 : EuclidCoords g.X d), ∀ y,
      ‖euclidSite z y‖ / D.tests.τ ≤ 1/32 := by
    rw [eventually_all]
    intro y
    have hc : Continuous fun z : EuclidCoords g.X d => ‖euclidSite z y‖ / D.tests.τ := by
      unfold euclidSite
      exact ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun a => continuous_apply (y, a))).norm.div_const _
    have h0 : ‖euclidSite (0 : EuclidCoords g.X d) y‖ / D.tests.τ = 0 := by
      have : euclidSite (0 : EuclidCoords g.X d) y = 0 := rfl
      rw [this, norm_zero, zero_div]
    exact (hc.tendsto 0).eventually_le_const (by rw [h0]; norm_num)
  have heq : ∀ᶠ z in 𝓝 (0 : EuclidCoords g.X d),
      g.W D.φ D.b D.incoming.U V (L z) = D.W V E z := by
    filter_upwards [hcut] with z hz
    have h1 : tangentCut D.trunc D.tests.τ T (L z) = L z := by
      funext y
      rw [tangentCut, hL, chartEquiv_norm hE, D.trunc.one _ (hz y), one_smul]
    have h2 : (fun y => cutCoord D.trunc D.tests.τ (euclidSite z y)) = euclidSite z := by
      funext y
      rw [cutCoord, D.trunc.one _ (hz y), one_smul]
    have h := cutoff_decomposition (D := D) (V := V) hE hT (L z)
    rw [← hL, L.symm_apply_apply, h1, h2, add_sub_cancel_right] at h
    exact h.symm
  have h0 : L.symm 0 = 0 := map_zero _
  have heq' : g.W D.φ D.b D.incoming.U V (T := T) =ᶠ[𝓝 0] D.W V E ∘ L.symm := by
    have ht : Tendsto L.symm (𝓝 0) (𝓝 0) := by
      simpa only [h0] using L.symm.continuous.tendsto 0
    filter_upwards [ht.eventually heq] with w hw
    rwa [L.apply_symm_apply] at hw
  have hsingle : L.symm (Pi.single x (tangentFrame E hE x (EuclideanSpace.single k 1))) =
      Pi.single (x, k) 1 := by
    refine L.symm_apply_eq.mpr ?_
    funext y
    rw [hL, chartEquiv_apply]
    by_cases hy : y = x
    · subst y
      rw [Pi.single_eq_same]
      congr 1
      ext a
      by_cases ha : a = k <;> simp [euclidSite, ha]
    · rw [Pi.single_eq_of_ne hy]
      have : euclidSite (Pi.single (x, k) (1 : ℝ)) y = (0 : Amb d) := by
        ext a
        simp [euclidSite, hy]
      rw [this, map_zero]
  rw [heq'.fderiv_eq, L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, h0]
  exact congrArg _ hsingle.symm

/-- The gradient of the potential at the origin is cubic in the coarse chords. -/
theorem force_origin (d L : ℕ) (hd : 2 ≤ d) (hL : 2 ≤ L) (M : ℕ → ℝ) (M' a B γ csp : ℝ)
    (ha : 0 < a) (hB : 0 < B) (hcsp : 0 < csp) :
    ∃ s K τ₀ : ℝ, 0 < s ∧ 0 < K ∧ 0 < τ₀ ∧ ∀ α : ℝ, 0 ≤ α → α ≤ s →
      ∀ (p : ℝ) (g : Grid) (D : ConditionalData g d), g.L = L → D.tests.τ ≤ τ₀ →
      ∀ V ∈ Compact.chart D.tests.τ, ∀ E : Frame d g.X,
        GradRegularInput D M M' p a B γ csp V E →
        ∀ x, ‖euclidSite (euclidGrad (D.W V E) 0) x‖ ≤
          K * edgeAverage α (Bg.ambientConfig V) (g.index x) ^ 3 := by
  set s := min (a/8) (csp/32) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsa : 4 * s < a := by
    have := min_le_left (a/8) (csp/32)
    rw [← hs] at this
    linarith
  have hsr : 32 * s ≤ csp := by
    have := min_le_right (a/8) (csp/32)
    rw [← hs] at this
    linarith
  obtain ⟨C, τ₁, hC, hτ₁, hforce⟩ := tangent_force (d := d) (L := L) (c := γ) (B := B) (a := a)
    (r := csp) (M := 1 + ∑ i ∈ range 9, |M i|) (M' := M') (s := s) hd hB hcsp
    (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)) hs0 hsa hsr
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨s, d * C * (4 * Real.exp s)^3, min τ₁ (min (1/2) (1/(4*L))), hs0,
    by positivity, lt_min hτ₁ (lt_min (by norm_num) (by positivity)), ?_⟩
  intro α hα hαs p g D hgL hτ₀ V hV E hin x
  have hin' := hin
  obtain ⟨hleg, htests, hbump, hstep, hprec, hquad, -, -, -, -, hframe, -, -, -⟩ := hin'
  have hτ : 0 < D.tests.τ := htests.2.2.2.2.1
  have hfield := GradCoordinateMoments.field_of_input hin hτ
    (hτ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by rw [hgL]; exact hτ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  set T := poleConfig D V E hframe with hTdef
  have hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E := hframe
  have hT (y : g.X) : D.pred V y = (T y : Amb (d+1)) := rfl
  have hq0 (y : g.X) : (T y : Amb (d+1)) = D.q V E 0 y := by
    obtain ⟨e, he⟩ := (hframe y).2.1
    have h0 : euclidSite (0 : EuclidCoords g.X d) y = 0 := rfl
    change D.pred V y =
      spinAt (D.pred V y) (E y) (cutCoord D.trunc D.tests.τ (euclidSite 0 y))
    rw [h0, cutCoord, smul_zero, spinAt, he, map_zero, add_zero, norm_zero,
      zero_pow two_ne_zero, sub_zero, Real.sqrt_one, one_smul]
  obtain ⟨hTc, hTm⟩ := hfield.inside 0 T hq0
  have hV2 : V ∈ Compact.chart (2 * D.tests.τ) := fun e => (hV e).trans_le (by linarith)
  have hf := hforce g D hleg hgL hbump hprec hquad hτ (hτ₀.trans (min_le_left _ _)) p
    (stepRegular_const hstep) V hV2 T hT hTc hTm
  have hmaj := majorant_le_edgeAverage (g := g) hα hαs V x
  have hm0 : 0 ≤ g.majorant s V x :=
    sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hcoord (k : Fin d) : |Bg.coordDeriv (x, k) (D.W V E) 0| ≤
      C * (4 * Real.exp s * edgeAverage α (Bg.ambientConfig V) (g.index x))^3 := by
    rw [coordDeriv_origin hE hT x k]
    refine (hf x _ ?_).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmaj 3) hC.le)
    rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]
  refine (norm_le_sum_abs _).trans ((sum_le_sum fun k _ => hcoord k).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SigmaModel.GradTaylorMinimum
