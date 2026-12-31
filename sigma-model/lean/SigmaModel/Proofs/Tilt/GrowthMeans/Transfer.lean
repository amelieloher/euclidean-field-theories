module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Grad.FrameRule.NormalizedWallLimit
public import SigmaModel.Proofs.Stiff.Taylor.Setting
public import SigmaModel.Proofs.Stiff.RegularSize.MovingFrame

/-!
# Moments of the difference of two spins under three laws, for TiltGrowthMeans, P2:L5486

A moment of the difference of two spins of the actual reverse law is at most its moment under
the residual law plus the probability that the history moves one of the two spins. Under the
residual law it is at most the moment under the regular coordinate law plus the wall coupling.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Filter Finset Compact Stiff Grad
open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {n d : ℕ}

/-- The power of the distance of two spins of a configuration. -/
@[expose] def pairPow {X : Type*} (a b : X) (j : ℕ) (q : Config X n) : ℝ :=
  (‖(q a : Amb n) - (q b : Amb n)‖^2)^j

theorem pairPow_nonneg {X : Type*} (a b : X) (j : ℕ) (q : Config X n) : 0 ≤ pairPow a b j q :=
  pow_nonneg (sq_nonneg _) _

theorem pairPow_le {X : Type*} (a b : X) {j : ℕ} (hj : j ≤ 2) (q : Config X n) :
    pairPow a b j q ≤ 16 := by
  have h : ‖(q a : Amb n) - (q b : Amb n)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [mem_sphere_zero_iff_norm.mp (q a).2, mem_sphere_zero_iff_norm.mp (q b).2]
    norm_num
  have h2 : ‖(q a : Amb n) - (q b : Amb n)‖^2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    norm_num at this
    exact this
  refine (pow_le_pow_left₀ (sq_nonneg _) h2 j).trans ?_
  refine (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)

theorem continuous_pairPow {X : Type*} (a b : X) (j : ℕ) :
    Continuous (pairPow (n := n) a b j) := by
  unfold pairPow
  fun_prop

/-- A power of a distance is Lipschitz on unit vectors. -/
theorem sq_pow_sub_le {x y x' y' : Amb n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : ‖x'‖ = 1)
    (hy' : ‖y'‖ = 1) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    |(‖x - y‖^2)^j - (‖x' - y'‖^2)^j| ≤ 32 * (‖x - x'‖ + ‖y - y'‖) := by
  set t := ‖x - y‖ with ht
  set s := ‖x' - y'‖ with hs
  have ht2 : t ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [hx, hy]; norm_num)
  have hs2 : s ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [hx', hy']; norm_num)
  have ht0 : 0 ≤ t := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have hts : |t - s| ≤ ‖x - x'‖ + ‖y - y'‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have : x - y - (x' - y') = (x - x') - (y - y') := by abel
    rw [this]
    exact norm_sub_le _ _
  have key : |(t^2)^j - (s^2)^j| ≤ 32 * |t - s| := by
    rcases hj with rfl | rfl
    · rw [pow_one, pow_one, show t^2 - s^2 = (t - s) * (t + s) by ring, abs_mul,
        abs_of_nonneg (add_nonneg ht0 hs0), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · rw [show (t^2)^2 - (s^2)^2 = (t - s) * ((t + s) * (t^2 + s^2)) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (t + s) * (t^2 + s^2)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have a : t^2 ≤ 4 := by nlinarith
      have b : s^2 ≤ 4 := by nlinarith
      refine (mul_le_mul (show t + s ≤ 4 by linarith) (show t^2 + s^2 ≤ 8 by linarith)
        (by positivity) (by norm_num)).trans (by norm_num)
  exact key.trans (mul_le_mul_of_nonneg_left hts (by norm_num))

/-- The history moves the two spins rarely, P2:L5486. -/
theorem integral_pairPow_undo_le {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    {J : Measure Ω} [IsFiniteMeasure J] (π u : Ω → Config X n) (hπ : Measurable π)
    (hu : Measurable u) (a b : X) {j : ℕ} (hj : j ≤ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : J {ω | ∃ x ∈ ({a, b} : Finset X), u ω x ≠ π ω x} ≤ ENNReal.ofReal ε) :
    ∫ q, pairPow a b j q ∂J.map u ≤ (∫ q, pairPow a b j q ∂J.map π) + 16 * ε := by
  set S := {ω | ∃ x ∈ ({a, b} : Finset X), u ω x ≠ π ω x} with hS
  have hSm : MeasurableSet S := by
    have he : S = ⋃ x ∈ ({a, b} : Finset X), {ω | u ω x = π ω x}ᶜ := by
      ext ω
      simp [hS]
    rw [he]
    exact Finset.measurableSet_biUnion _ fun x _ => (measurableSet_eq_fun
      ((measurable_pi_apply x).comp hu) ((measurable_pi_apply x).comp hπ)).compl
  have hF := continuous_pairPow (n := n) a b j
  have hFb (q : Config X n) : ‖pairPow a b j q‖ ≤ 16 := by
    rw [Real.norm_of_nonneg (pairPow_nonneg _ _ _ _)]
    exact pairPow_le a b hj q
  have i1 : Integrable (fun ω => pairPow a b j (u ω)) J :=
    Integrable.of_bound (hF.measurable.comp hu).aestronglyMeasurable 16
      (ae_of_all _ fun _ => hFb _)
  have i2 : Integrable (fun ω => pairPow a b j (π ω)) J :=
    Integrable.of_bound (hF.measurable.comp hπ).aestronglyMeasurable 16
      (ae_of_all _ fun _ => hFb _)
  have i3 : Integrable (S.indicator fun _ => (16 : ℝ)) J := (integrable_const _).indicator hSm
  rw [integral_map hu.aemeasurable hF.aestronglyMeasurable,
    integral_map hπ.aemeasurable hF.aestronglyMeasurable]
  have hpt (ω : Ω) : pairPow a b j (u ω) ≤
      pairPow a b j (π ω) + S.indicator (fun _ => (16 : ℝ)) ω := by
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h]
      linarith [pairPow_le a b hj (u ω), pairPow_nonneg a b j (π ω)]
    · rw [Set.indicator_of_notMem h, add_zero]
      have ha : u ω a = π ω a := by
        by_contra hc
        exact h ⟨a, by simp, hc⟩
      have hb : u ω b = π ω b := by
        by_contra hc
        exact h ⟨b, by simp, hc⟩
      simp only [pairPow, ha, hb, le_refl]
  have i23 : Integrable (fun ω => pairPow a b j (π ω) + S.indicator (fun _ => (16 : ℝ)) ω) J :=
    i2.add i3
  refine (integral_mono i1 i23 hpt).trans ?_
  rw [integral_add i2 i3, integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact ENNReal.toReal_le_of_le_ofReal hε hbad

/-- The truncated coordinate is Lipschitz uniformly in the cutoff. -/
theorem exists_lipschitz_cut (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord χ τ z - cutCoord χ τ z'‖ ≤ Λ * ‖z - z'‖ := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    (ConditionalTaylor.cutMap_support (d := d) χ)
    (ConditionalTaylor.cutMap_smooth (d := d) χ) (by simp)
  refine ⟨K, K.coe_nonneg, fun τ hτ z z' => ?_⟩
  have h (w : Amb d) : cutCoord χ τ w = τ • ConditionalTaylor.cutMap χ (τ⁻¹ • w) := by
    unfold cutCoord ConditionalTaylor.cutMap
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, ← div_eq_inv_mul, smul_comm,
      smul_smul τ, mul_inv_cancel₀ hτ.ne', one_smul]
  have h1 := hK.norm_sub_le (τ⁻¹ • z) (τ⁻¹ • z')
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le] at h1
  rw [h, h, ← smul_sub, norm_smul, Real.norm_of_nonneg hτ.le]
  refine (mul_le_mul_of_nonneg_left h1 hτ.le).trans_eq ?_
  field_simp

private theorem abs_sqrt_sub_sqrt_le {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ht : 0 ≤ t)
    (ht' : t ≤ 1/2) : |Real.sqrt (1-s^2) - Real.sqrt (1-t^2)| ≤ |s-t| := by
  have hs2 : (1/2 : ℝ) ≤ Real.sqrt (1-s^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have ht2 : (1/2 : ℝ) ≤ Real.sqrt (1-t^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h1 : Real.sqrt (1-s^2) ^ 2 = 1-s^2 := Real.sq_sqrt (by nlinarith)
  have h2 : Real.sqrt (1-t^2) ^ 2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
  have h : |Real.sqrt (1-s^2) - Real.sqrt (1-t^2)| *
      (Real.sqrt (1-s^2) + Real.sqrt (1-t^2)) = |s-t| * (s+t) := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (1-s^2) + Real.sqrt (1-t^2) by positivity),
      ← abs_of_nonneg (show 0 ≤ s+t by positivity), ← abs_mul, ← abs_mul]
    rw [show (Real.sqrt (1-s^2) - Real.sqrt (1-t^2)) *
        (Real.sqrt (1-s^2) + Real.sqrt (1-t^2)) = -((s-t)*(s+t)) by
      linear_combination h1 - h2, abs_neg]
  have h3 := mul_le_mul_of_nonneg_left
    (show (1 : ℝ) ≤ Real.sqrt (1-s^2) + Real.sqrt (1-t^2) by linarith)
    (abs_nonneg (Real.sqrt (1-s^2) - Real.sqrt (1-t^2)))
  have h4 := mul_le_mul_of_nonneg_left (show s+t ≤ 1 by linarith) (abs_nonneg (s-t))
  linarith

theorem norm_spinAt_sub_le {T : Amb (d+1)} (hT : ‖T‖ = 1) (E : Amb d →ₗᵢ[ℝ] Amb (d+1))
    {u v : Amb d} (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2) :
    ‖spinAt T E u - spinAt T E v‖ ≤ 2 * ‖u-v‖ := by
  have h : spinAt T E u - spinAt T E v =
      (Real.sqrt (1-‖u‖^2) - Real.sqrt (1-‖v‖^2)) • T + E (u-v) := by
    unfold spinAt
    rw [map_sub, sub_smul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hT, mul_one, Real.norm_eq_abs, E.norm_map, two_mul]
  refine add_le_add ?_ le_rfl
  exact (abs_sqrt_sub_sqrt_le (norm_nonneg _) hu (norm_nonneg _) hv).trans
    (abs_norm_sub_norm_le u v)

private theorem normalizedExtension_coe {X E : Type*} [Zero E] (F : Config X n → E)
    (q : Config X n) : normalizedExtension F (fun x => (q x : Amb n)) = F q := by
  have hq (x : X) : ‖(q x : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp (q x).2
  have h (x : X) : (q x : Amb n) ≠ 0 := by
    intro h
    have := hq x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [normalizedExtension, dite_eq_left h]
  congr 1
  funext x
  apply Subtype.ext
  change ‖(q x : Amb n)‖⁻¹ • (q x : Amb n) = _
  rw [hq x, inv_one, one_smul]

/-- On unit vectors the extension of `pairPow` is the same formula. -/
theorem normalizedExtension_pairPow {X : Type*} (a b : X) (j : ℕ) {w : X → Amb n}
    (hw : ∀ x, ‖w x‖ = 1) :
    normalizedExtension (pairPow a b j) w = (‖w a - w b‖^2)^j := by
  have h0 (x : X) : w x ≠ 0 := by
    intro h
    have := hw x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [normalizedExtension, dite_eq_left h0]
  change (‖‖w a‖⁻¹ • w a - ‖w b‖⁻¹ • w b‖^2)^j = _
  rw [hw a, hw b, inv_one, one_smul, one_smul]

private theorem smooth_pairPow {X : Type*} [Fintype X] (a b : X) (j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (pairPow (n := n) a b j))
      (ambientChart Set.univ) := by
  have h : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : X → Amb n => (‖‖w a‖⁻¹ • w a - ‖w b‖⁻¹ • w b‖^2)^j) (ambientChart Set.univ) := by
    rintro w ⟨hw, -⟩
    have hx (x : X) : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : X → Amb n => ‖v x‖⁻¹ • v x) w := by
      have h := contDiffAt_apply (𝕜 := ℝ) (n := (⊤ : ℕ∞)) (Amb n) x w
      exact ((h.norm ℝ (hw x)).inv (norm_ne_zero_iff.mpr (hw x))).smul h
    exact (((hx a).sub (hx b)).norm_sq ℝ).pow j |>.contDiffWithinAt
  refine h.congr fun w hw => ?_
  obtain ⟨hw, -⟩ := hw
  rw [normalizedExtension, dite_eq_left hw]
  rfl

/-- The moments of the difference of two spins of the residual law, up to the wall coupling. -/
theorem integral_pairPow_compact_le (hN : GradNormalizedWallLimit.Stmt) (hd : 2 ≤ d)
    {g : Grid} (D : ConditionalData g d)
    {c B a₀ csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j₀ : ℕ}
    (hI : D.Input c B a₀ csp M' p Cc ac Ch ch vh M Ader j₀)
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (hcen : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32)
    (hchart : ∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
      D.q V E z ∈ ambientChart (chart (D.tests.τ/2)))
    (hconv : ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ)
    (hpos : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)
    [IsProbabilityMeasure (euclidLaw D.b (D.W V E))]
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord D.trunc τ z - cutCoord D.trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    {ε : ℝ} {N₁ : ℕ} (hcoup : ∀ N ≥ N₁, ∃ ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d),
      IsProbabilityMeasure ν ∧
      Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E N)) ν ∧
      ∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) 2 ν ∧
        euclidLp ν 2 (fun z => euclidSite (z.2-z.1) x) ≤ ε)
    (a b : g.X) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    ∫ q, pairPow a b j q ∂compactResidual D V ≤
      (∫ z, (‖D.q V E z a - D.q V E z b‖^2)^j ∂euclidLaw D.b (D.W V E)) + 128 * Λ * ε := by
  have hself : D.localFrame V E V = E := by
    funext y v
    have h0 : ⟪D.pred V y, E y v⟫ = 0 := (hE y).2.2 v
    change transport (D.pred V y) (D.pred V y) (E y v) = E y v
    rw [transport, h0, zero_div, zero_smul, sub_zero]
  have hfam (m : ℕ) : D.family V E (some m) V = D.WM V E m := by
    change D.WM V (D.localFrame V E V) m = _
    rw [hself]
  have hcutu (y : Amb d) : ‖cutCoord D.trunc D.tests.τ y‖ ≤ 1/2 :=
    (RegularSizeEstimate.norm_cutCoord_le_upper D.trunc hτ y).trans (by linarith)
  have hsite (x : g.X) : Continuous fun z : EuclidCoords g.X d => euclidSite z x := by
    unfold euclidSite
    fun_prop
  have hQc (x : g.X) : Continuous fun z => D.q V E z x := by
    have hcut : Continuous (cutCoord (d := d) D.trunc D.tests.τ) := by
      unfold cutCoord
      exact (D.trunc.smooth.continuous.comp (continuous_norm.div_const _)).smul continuous_id
    obtain ⟨e, he⟩ := (hE x).2.1
    change Continuous fun z => spinAt (D.pred V x) (E x) _
    rw [he]
    unfold spinAt
    have hc := hcut.comp (hsite x)
    exact ((Real.continuous_sqrt.comp (continuous_const.sub (hc.norm.pow 2))).smul
      continuous_const).add (e.continuous.comp hc)
  have hQlip (x : g.X) (z z' : EuclidCoords g.X d) :
      ‖D.q V E z x - D.q V E z' x‖ ≤ 2*Λ*‖euclidSite z x - euclidSite z' x‖ := by
    obtain ⟨e, he⟩ := (hE x).2.1
    change ‖spinAt (D.pred V x) (E x) _ - spinAt (D.pred V x) (E x) _‖ ≤ _
    rw [he]
    refine (norm_spinAt_sub_le (hE x).1 e (hcutu _) (hcutu _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip _ hτ _ _) two_pos.le
  have hQ1 (z : EuclidCoords g.X d) (x : g.X) : ‖D.q V E z x‖ = 1 := (hchart z).1 x
  set f : EuclidCoords g.X d → ℝ := fun z => (‖D.q V E z a - D.q V E z b‖^2)^j with hf
  have hfc : Continuous f := (((hQc a).sub (hQc b)).norm.pow 2).pow j
  have hf16 (z : EuclidCoords g.X d) : ‖f z‖ ≤ 16 := by
    have h2 : ‖D.q V E z a - D.q V E z b‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [hQ1, hQ1]; norm_num)
    have h4 : ‖D.q V E z a - D.q V E z b‖^2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      norm_num at this
      exact this
    rw [Real.norm_of_nonneg (by positivity)]
    refine (pow_le_pow_left₀ (sq_nonneg _) h4 j).trans ?_
    rcases hj with rfl | rfl <;> norm_num
  have hext (z : EuclidCoords g.X d) :
      normalizedExtension (pairPow a b j) (D.q V (D.localFrame V E V) z) = f z := by
    rw [hself]
    exact normalizedExtension_pairPow a b j (hQ1 z)
  have hlim := hN d hd g D c B a₀ csp M' p Cc ac Ch ch vh M Ader j₀ hI V hV E hE hcen hchart
    hconv hpos (pairPow a b j) (smooth_pairPow a b j) 0 zero_le_one Fin.elim0 Fin.elim0
  have hjet (G : Config g.Y (d+1) → ℝ) : jet G V Fin.elim0 Fin.elim0 = G V := by
    unfold jet
    rw [iteratedFDeriv_zero_apply, normalizedExtension_coe]
  simp only [hjet, hext, hfam] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N₁] with m hm
  obtain ⟨ν, hν, hc, hz⟩ := hcoup m hm
  have h1 : (∫ z, f z ∂euclidLaw D.b (D.W V E)) = ∫ p, f p.1 ∂ν := by
    rw [← hc.1, integral_map measurable_fst.aemeasurable hfc.aestronglyMeasurable]
  have h2 : (∫ z, f z ∂euclidLaw D.b (D.WM V E m)) = ∫ p, f p.2 ∂ν := by
    rw [← hc.2, integral_map measurable_snd.aemeasurable hfc.aestronglyMeasurable]
  have hi1 : Integrable (fun p : EuclidCoords g.X d × EuclidCoords g.X d => f p.1) ν :=
    Integrable.of_bound (hfc.measurable.comp measurable_fst).aestronglyMeasurable 16
      (ae_of_all _ fun p => hf16 p.1)
  have hi2 : Integrable (fun p : EuclidCoords g.X d × EuclidCoords g.X d => f p.2) ν :=
    Integrable.of_bound (hfc.measurable.comp measurable_snd).aestronglyMeasurable 16
      (ae_of_all _ fun p => hf16 p.2)
  have hsub (x : g.X) : (fun p : EuclidCoords g.X d × EuclidCoords g.X d =>
      euclidSite p.2 x - euclidSite p.1 x) = fun p => euclidSite (p.2-p.1) x := by
    funext p
    rfl
  have hn (x : g.X) : Integrable (fun p : EuclidCoords g.X d × EuclidCoords g.X d =>
      ‖euclidSite (p.2-p.1) x‖) ν := ((hz x).1.integrable one_le_two).norm
  have hn1 (x : g.X) : ∫ p, ‖euclidSite (p.2-p.1) x‖ ∂ν ≤ ε := by
    refine le_trans ?_ (hz x).2
    have hm := (hz x).1.aestronglyMeasurable
    rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hm]
    exact ENNReal.toReal_mono (hz x).1.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  have hpt (p : EuclidCoords g.X d × EuclidCoords g.X d) : f p.2 ≤ f p.1 +
      64 * Λ * (‖euclidSite (p.2-p.1) a‖ + ‖euclidSite (p.2-p.1) b‖) := by
    have h := sq_pow_sub_le (hQ1 p.2 a) (hQ1 p.2 b) (hQ1 p.1 a) (hQ1 p.1 b) hj
    have ha : ‖D.q V E p.2 a - D.q V E p.1 a‖ ≤ 2*Λ*‖euclidSite (p.2-p.1) a‖ := hQlip a _ _
    have hb : ‖D.q V E p.2 b - D.q V E p.1 b‖ ≤ 2*Λ*‖euclidSite (p.2-p.1) b‖ := hQlip b _ _
    have h' := (le_abs_self _).trans h
    simp only [hf]
    linarith
  have j1 : Integrable (fun p : EuclidCoords g.X d × EuclidCoords g.X d =>
      64 * Λ * (‖euclidSite (p.2-p.1) a‖ + ‖euclidSite (p.2-p.1) b‖)) ν :=
    ((hn a).add (hn b)).const_mul _
  have j2 : Integrable (fun p : EuclidCoords g.X d × EuclidCoords g.X d => f p.1 +
      64 * Λ * (‖euclidSite (p.2-p.1) a‖ + ‖euclidSite (p.2-p.1) b‖)) ν := hi1.add j1
  have h := integral_mono hi2 j2 hpt
  rw [integral_add hi1 j1, integral_const_mul, integral_add (hn a) (hn b), ← h1, ← h2] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add (hn1 a) (hn1 b))
    (mul_nonneg (by norm_num) hΛ)).trans_eq (by ring)

end SigmaModel.TiltGrowthMeans
