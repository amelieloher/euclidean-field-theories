module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Rule
public import SigmaModel.Proofs.Ends.MarkMass.Proof
public import SigmaModel.Proofs.Moves.NoiseFlow.Lipschitz
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The mass of the rule of `CompactObservedReplacement` (P2:L1750–1753)

The observation rotations integrate out: the mass is the average over the site rotations of the
weight times the cutoffs of the mean lengths. Near the rotations which send the old fine field to
an accepted candidate this is at least one half, and these rotations have uniformly positive mass.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservedReplacement

noncomputable section

variable {g : Grid} {φ : ℝ → ℝ} {y : g.X} {r D : ℕ}

/-- The density at fixed site rotations, after the observation rotations are integrated out. -/
def siteWeight (φ : ℝ → ℝ) (w : Config (g.X ⊕ g.X) 3 → ℝ) (q : Config g.X 3)
    (O : ball y r → G) : ℝ :=
  w (joinState (q, fineRot (extA (O, fun _ : obsSet g y r => 1)) q)) *
    ∏ Y : obsSet g y r, chiF (‖g.mean φ q Y.val‖ ^ 2) *
      chiF (‖g.mean φ (fineRot (extA (O, fun _ : obsSet g y r => 1)) q) Y.val‖ ^ 2)

/-- The integral over the observation rotations. -/
theorem integral_failFn_obs (w : Config (g.X ⊕ g.X) 3 → ℝ)
    (s : Config g.X 3 × Config g.Y 3) (O : ball y r → G) :
    ∫ O' : obsSet g y r → G, failFn φ w (s, (O, O')) ∂Measure.pi (fun _ => haar)
      = siteWeight φ w s.1 O := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : obsSet g y r => haar)
    fun (Y : obsSet g y r) (b : G) => phi (g.mean φ s.1 Y.val)
      (g.mean φ (fineRot (extA (O, fun _ : obsSet g y r => 1)) s.1) Y.val) b
  simp only [integral_phi] at h
  unfold siteWeight
  rw [← h, ← integral_const_mul]
  rfl

theorem integrable_failFn {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : Continuous w)
    (s : Config g.X 3 × Config g.Y 3) :
    Integrable (fun O : Mark g y r => failFn φ w (s, O)) (marks g y r) := by
  have hb : BorelSpace (Mark g y r) := borel_marks
  have hp : IsProbabilityMeasure (marks g y r) := prob_marks
  exact ((continuous_failFn φ hw).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The mass is the average of the site weight. -/
theorem mass_eq {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : Continuous w)
    (s : Config g.X 3 × Config g.Y 3) :
    (rule φ y r D w).mass s =
        ∫ O : ball y r → G, siteWeight φ w s.1 O ∂Measure.pi (fun _ => haar) ∧
      Integrable (siteWeight (y := y) (r := r) φ w s.1) (Measure.pi fun _ => haar) := by
  have hi : Integrable (fun O : Mark g y r => failFn φ w (s, O))
      ((Measure.pi fun _ => haar).prod (Measure.pi fun _ => haar)) := integrable_failFn hw s
  refine ⟨?_, ?_⟩
  · change ∫ O : Mark g y r, failFn φ w (s, O)
      ∂((Measure.pi fun _ => haar).prod (Measure.pi fun _ => haar)) = _
    rw [integral_prod _ hi]
    exact integral_congr_ae (.of_forall fun O => integral_failFn_obs w s O)
  · exact hi.integral_prod_left.congr (.of_forall fun O => integral_failFn_obs w s O)

theorem ball_card_le : Fintype.card (ball y r) ≤ (2 * r + 1) ^ 2 := by
  rw [Fintype.card_coe]
  refine Finset.card_image_le.trans ?_
  simp [sq]

open scoped Matrix.Norms.Elementwise in
/-- Close rotations act closely on unit spins. -/
theorem exists_op_close {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b : G, dist a b < ε → ‖op a - op b‖ ≤ η := by
  have h : UniformContinuous (op : G → E →L[ℝ] E) :=
    CompactSpace.uniformContinuous_of_continuous continuous_op
  obtain ⟨ε, hε, h1⟩ := Metric.uniformContinuous_iff.mp h η hη
  refine ⟨ε, hε, fun a b hab => ?_⟩
  rw [← dist_eq_norm]
  exact (h1 hab).le

open scoped Matrix.Norms.Elementwise in
/-- Every ball of site rotations has uniformly positive mass. -/
theorem exists_ball_mass (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ (X : Type) [Fintype X], Fintype.card X ≤ k → ∀ O : X → G,
      MeasurableSet {O' : X → G | ∀ x, dist (O' x) (O x) < ε} ∧
        ENNReal.ofReal a ≤ (Measure.pi fun _ : X => haar) {O' | ∀ x, dist (O' x) (O x) < ε} :=
  CompactReplacementMarkMass.proof haar inferInstance inferInstance k ε hε

open scoped Matrix.Norms.Elementwise in
/-- The uniform mass of an accepted candidate (P2:L1750–1753). -/
theorem exists_mass_bound (Bw : ℕ → ℝ) (kf : ℕ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ m : ℝ, 0 < m ∧ ∀ (g : Grid) (φ : ℝ → ℝ),
      (∀ q : Config g.X 3, q ∈ chart τ₀ → ∀ Y, 3 / 4 < ‖g.mean φ q Y‖) →
      ∀ (y : g.X) (r : ℕ), r ≤ kf → ∀ (D : ℕ) (w : Config (g.X ⊕ g.X) 3 → ℝ),
      SquareWeight w y r D Bw →
      ∀ (s : Config g.X 3 × Config g.Y 3) (q' : Config g.X 3),
      s.1 ∈ chart (τ₀ / 8) → q' ∈ chart (τ₀ / 8) → (∀ z ∉ ball y r, q' z = s.1 z) →
      w (joinState (s.1, q')) = 1 → m ≤ (rule φ y r D w).mass s := by
  let C : ℝ := max (Bw 1) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC : 0 < C := by linarith
  let η : ℝ := min (τ₀ / 4) (1 / (4 * C))
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 : η ≤ τ₀ / 4 := min_le_left _ _
  have hη2 : 2 * C * η ≤ 1 / 2 := by
    have h : η * (4 * C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨ε, hε, hop⟩ := exists_op_close hη
  obtain ⟨a, ha, hball⟩ := exists_ball_mass ((2 * kf + 1) ^ 2) hε
  refine ⟨a / 2, by linarith, fun g φ hm y r hr D w hw s q' hs hq' hout h1 => ?_⟩
  have hw0 : ∀ z, 0 ≤ w z := fun z => (hw.1 z).1
  have hcont : Continuous w := continuous_weight (hw.2.2.2 0)
  have hs1 : s.1 ∈ chart τ₀ := fun e => lt_of_lt_of_le (hs e) (by linarith)
  have hlong : ∀ q : Config g.X 3, q ∈ chart τ₀ → ∀ Y, chiF (‖g.mean φ q Y‖ ^ 2) = 1 := by
    intro q hq Y
    have h := hm q hq Y
    exact chiF_one (by nlinarith [norm_nonneg (g.mean φ q Y)])
  have hex : ∀ x : ball y r, ∃ P : G, turnSpin P (s.1 x.val) = q' x.val := fun x =>
    exists_turnSpin _ _
  choose O₀ hO₀ using hex
  have hfar : ∀ O : ball y r → G, (∀ x, dist (O x) (O₀ x) < ε) → ∀ x,
      ‖(fineRot (extA (O, fun _ : obsSet g y r => 1)) s.1 x : E) - q' x‖ ≤ η := by
    intro O hO x
    rw [fineRot_apply]
    by_cases hx : x ∈ ball y r
    · rw [extA_in _ hx, ← hO₀ ⟨x, hx⟩, turnSpin_val, turnSpin_val,
        ← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_eq_of_mem_sphere, mul_one]
      exact hop _ _ (hO ⟨x, hx⟩)
    · rw [extA_out _ hx, turnSpin_one, hout x hx, sub_self, norm_zero]
      exact hη.le
  have hhalf : ∀ O : ball y r → G, (∀ x, dist (O x) (O₀ x) < ε) →
      1 / 2 ≤ siteWeight φ w s.1 O := by
    intro O hO
    let q'' := fineRot (extA (O, fun _ : obsSet g y r => 1)) s.1
    have hq'' : q'' ∈ chart τ₀ := by
      intro e
      have h2 := hfar O hO e.1
      have h3 := hfar O hO e.tip
      rw [norm_sub_rev] at h3
      have h4 : ‖(q' e.1 : E) - q' e.tip‖ < τ₀ / 8 := hq' e
      have h5 := norm_sub_le_norm_sub_add_norm_sub (q'' e.1 : E) (q' e.1) (q'' e.tip)
      have h6 := norm_sub_le_norm_sub_add_norm_sub (q' e.1 : E) (q' e.tip) (q'' e.tip)
      change ‖(q'' e.1 : E) - q'' e.tip‖ < τ₀
      change ‖(q'' e.1 : E) - q' e.1‖ ≤ η at h2
      change ‖(q' e.tip : E) - q'' e.tip‖ ≤ η at h3
      linarith
    have hlip := CompactMoveLipschitz.proof (g.X ⊕ g.X) 3 le_rfl ℝ w C hC.le
      (smoothBound_of_le (hw.2.2.2 1) (le_max_left _ _)) (joinState (s.1, q'))
      (joinState (s.1, q''))
    have hsup : (⨆ x, ‖((joinState (s.1, q') : Config (g.X ⊕ g.X) 3) x : E)
        - (joinState (s.1, q'') : Config (g.X ⊕ g.X) 3) x‖) ≤ η := by
      refine Real.iSup_le (fun x => ?_) hη.le
      rcases x with x | x
      · change ‖(s.1 x : E) - s.1 x‖ ≤ η
        rw [sub_self, norm_zero]
        exact hη.le
      · change ‖(q' x : E) - q'' x‖ ≤ η
        rw [norm_sub_rev]
        exact hfar O hO x
    have h7 := hlip.trans (mul_le_mul_of_nonneg_left hsup (by positivity))
    rw [h1] at h7
    have h8 := (Real.le_norm_self _).trans (h7.trans hη2)
    have h9 : ∏ Y : obsSet g y r, chiF (‖g.mean φ s.1 Y.val‖ ^ 2) *
        chiF (‖g.mean φ q'' Y.val‖ ^ 2) = 1 :=
      Finset.prod_eq_one fun Y _ => by rw [hlong _ hs1, hlong _ hq'', one_mul]
    change 1 / 2 ≤ w (joinState (s.1, q'')) * ∏ Y : obsSet g y r,
      chiF (‖g.mean φ s.1 Y.val‖ ^ 2) * chiF (‖g.mean φ q'' Y.val‖ ^ 2)
    rw [h9, mul_one]
    linarith
  let S : Set (ball y r → G) := {O' | ∀ x, dist (O' x) (O₀ x) < ε}
  obtain ⟨hS, hmass⟩ : MeasurableSet S ∧
      ENNReal.ofReal a ≤ (Measure.pi fun _ : ball y r => haar) S :=
    hball (ball y r) (ball_card_le.trans (Nat.pow_le_pow_left (by omega) 2)) O₀
  obtain ⟨he, hi⟩ := mass_eq (φ := φ) (y := y) (r := r) (D := D) hcont s
  have h0 : ∀ O : ball y r → G, 0 ≤ siteWeight φ w s.1 O := fun O =>
    mul_nonneg (hw0 _) (Finset.prod_nonneg fun _ _ => mul_nonneg (chiF_nonneg _) (chiF_nonneg _))
  have h2 : a ≤ (Measure.pi fun _ : ball y r => haar).real S :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmass
  rw [he]
  calc a / 2 ≤ (Measure.pi fun _ : ball y r => haar).real S * (1 / 2) := by linarith
    _ = ∫ _ in S, (1 / 2 : ℝ) ∂Measure.pi (fun _ => haar) := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ O in S, siteWeight φ w s.1 O ∂Measure.pi (fun _ => haar) :=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hS hhalf
    _ ≤ ∫ O, siteWeight φ w s.1 O ∂Measure.pi (fun _ => haar) :=
      setIntegral_le_integral hi (.of_forall h0)

end

end SigmaModel.CompactObservedReplacement
