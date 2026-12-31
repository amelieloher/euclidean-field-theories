module

public import SigmaModel.Statements.Grad.InitialGradientTools
public import SigmaModel.Statements.Grad.Projection

/-!
# Assembly of l.grad.initial: the gradient estimate (P2:L3659–3674)
`GradInitialGradient` follows from the common history derivative `GradHistoryBlock` with
`Y = Empty`, `GradInitialRemoval`, the omission bound of p.cpt.omit at the level `-1` and
the law identities of Section 4. All hypotheses are named statements.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist SigmaModel.Stiff
open scoped ContDiff ENNReal

namespace SigmaModel

noncomputable section

/-! ## The initial step -/

section Velocity

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- A restored spin velocity is tangent, also at points without differentiability. -/
theorem gradVelocity_tangent (h : StepData X Y (Site R R) J n) (r : State X Y n)
    (Γ : h.Collection) (u : X ⊕ Y → Amb n) :
    Tangent (Collection.undo Γ r).1 (gradUndoVelocity h r Γ u) := by
  intro x
  set G := normalizedExtension (fun q : Config (X ⊕ Y) n =>
    Bg.ambientConfig (Collection.undo Γ (splitState q)).1) with hG
  set p := Bg.ambientConfig (joinState r) with hp
  have hunit : ∀ q : Config (X ⊕ Y) n, G (Bg.ambientConfig q) =
      Bg.ambientConfig (Collection.undo Γ (splitState q)).1 := by
    intro q
    have h0 : ∀ z, Bg.ambientConfig q z ≠ 0 := (gradAmbient_mem q).1
    simp only [hG, normalizedExtension, dite_eq_left h0]
    refine congrArg (fun p => Bg.ambientConfig (Collection.undo Γ p).1)
      (congrArg splitState (funext fun z => ?_))
    apply Subtype.ext
    have h1 : ‖(q z : Amb n)‖ = 1 := by simp
    change hat (q z : Amb n) = (q z : Amb n)
    rw [hat, h1, inv_one, one_smul]
  have hr : splitState (joinState r) = r := rfl
  have hGp : G p = Bg.ambientConfig (Collection.undo Γ r).1 := by rw [hp, hunit, hr]
  change inner ℝ ((Collection.undo Γ r).1 x : Amb n) (fderiv ℝ G p u x) = 0
  by_cases hd : DifferentiableAt ℝ G p
  · have hc : (fun w => ‖G w x‖^2) =ᶠ[nhds p] fun _ => (1:ℝ) := by
      filter_upwards [gradAmbient_open.mem_nhds (gradAmbient_mem (joinState r))] with w hw
      have h0 : ∀ z, w z ≠ 0 := hw.1
      simp only [hG, normalizedExtension, dite_eq_left h0, Bg.ambientConfig]
      rw [show ‖_‖ = (1:ℝ) from by simp, one_pow]
    have h1 := ((hasFDerivAt_pi'.mp hd.hasFDerivAt) x).norm_sq
    have h2 := (h1.congr_of_eventuallyEq hc.symm).unique (hasFDerivAt_const (1:ℝ) p)
    have h3 := congrArg (fun T => T u) h2
    have h4 : G p x = ((Collection.undo Γ r).1 x : Amb n) := congrFun hGp x
    simpa [h4] using h3
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact inner_zero_right _

end Velocity

/-- The omission law with no omitted site is the compact law. -/
theorem gradOmitted_empty {R n : ℕ} [NeZero R] {t : Tests}
    (hg : CutoffGuards (R := R) (n := n) t) (b : ℝ) (U : Config (Site R R) n → ℝ) :
    omittedLaw t b U ∅ = compactLaw t b U := by
  unfold omittedLaw compactLaw
  congr 1
  funext q
  congr 2
  unfold omittedWeight compactWeight
  simp only [Finset.notMem_empty, ite_false]
  by_cases hc : q ∈ chart t.τ
  swap
  · simp [hc]
  by_cases hE : Ecut t.rate q < 8 * t.T
  · rw [ite_eq_left ⟨hc,hE⟩, ite_eq_left hc]
  · rw [ite_eq_right fun h => hE h.2, ite_eq_left hc]
    symm
    refine mul_eq_zero_of_right _ ?_
    by_contra h0
    apply hE
    have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
    have hx : ∀ x, weightedEnergy t.rate q x ≤ 3 * t.T := by
      intro x
      have h1 : t.χ q x ≠ 0 := fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ x) h)
      have h2 : t.Ezero q x / t.T < 2 := by
        by_contra h3
        exact h1 (t.cut.zero _ (not_lt.mp h3))
      rw [div_lt_iff₀ hT] at h2
      have h4 := (hg.2.2 q x).2
      linarith
    exact lt_of_le_of_lt (ciSup_le hx) (by linarith)

theorem gradBounded {R n : ℕ} [NeZero R] {g : Config (Site R R) n → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, ∀ q, ‖g q‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨M,fun q => hM q trivial⟩

/-- The derivative bound at one output spin, P2:L3659–3668. The three hypotheses `hvel`,
`hid`, `hS` are the velocity, identity and covariance clauses of `GradHistoryBlock`. -/
theorem gradInitialDual {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
    (h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n) (Fa : GradInitialFacts h)
    (hblock : h.block = id) (u₀ ε : ℝ) (hε0 : 0 < ε) {f F : Config (Site R R) n → ℂ}
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ))
    (hFsm : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart Set.univ))
    (q : Config (Site R R) n) (G : State (Site R R) Empty n → ℂ)
    (L : (Site R R → Amb n) → (Site R R ⊕ Empty → Amb n))
    (hLl : ∀ v x, L v (.inl x) = v x)
    (hDF : ∀ v, fderiv ℝ (normalizedExtension F) (Bg.ambientConfig q) v =
      fderiv ℝ (normalizedExtension (G ∘ splitState))
        (Bg.ambientConfig (joinState (spinState q))) (L v))
    (Sg : (Site R R ⊕ Empty → Amb n) → ℂ)
    (hvel : ∀ u, Tangent (joinState (spinState q)) u → ∀ o : Site R R,
      Integrable (fun Γ => ∑ x : Site R R, if h.block x = o then
        ‖gradUndoVelocity h (spinState q) Γ u x-u (.inl x)‖^2 else 0) (h.π ∅ (spinState q)) ∧
      (∫ Γ, ∑ x : Site R R, if h.block x = o then
        ‖gradUndoVelocity h (spinState q) Γ u x-u (.inl x)‖^2 else 0 ∂h.π ∅ (spinState q)) ≤
        ε*∑ z : Site R R ⊕ Empty, if h.blockOf z = o then ‖u z‖^2 else 0)
    (hid : ∀ u, Tangent (joinState (spinState q)) u →
      fderiv ℝ (normalizedExtension (G ∘ splitState))
          (Bg.ambientConfig (joinState (spinState q))) u =
        (∫ Γ, fderiv ℝ (normalizedExtension f)
          (Bg.ambientConfig (Collection.undo Γ (spinState q)).1)
          (gradUndoVelocity h (spinState q) Γ u) ∂h.π ∅ (spinState q)) + Sg u)
    (hS : ∀ u, Tangent (joinState (spinState q)) u → ∀ o, (∀ z, h.blockOf z ≠ o → u z = 0) →
      ‖Sg u‖^2 ≤ ε*countSq u*historyRemoval h u₀ (some o) f (spinState q))
    (Lc : ℂ →L[ℝ] ℝ) (hLc : ∀ z, |Lc z| ≤ ‖z‖)
    (v : Site R R → Amb n) (hv : Tangent q v) (hcount : countSq v ≤ 1) :
    (derivative (fun q => Lc (F q)) q v)^2 ≤
      (1+Real.sqrt ε)^3 * (∑ x, ∫ Γ, siteDerivativeSq (fun p => Lc (f p))
          (Collection.undo Γ (spinState q)).1 x ∂h.π ∅ (spinState q)) +
        (ε+Real.sqrt ε) * ∑ x, initialRemoval h u₀ (some x) f q := by
  set δ := Real.sqrt ε with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hε0
  have hδ2 : δ^2 = ε := Real.sq_sqrt hε0.le
  set Rm := fun x (q : Config (Site R R) n) => initialRemoval h u₀ (some x) f q with hRm
  have hRm0 : ∀ x q, 0 ≤ Rm x q := fun x q => gradInitialRemoval_nonneg h u₀ _ f q
  change _ ≤ _ + _ * ∑ x, Rm x q
  set r : State (Site R R) Empty n := spinState q with hr
  have := Fa.prob q
  set φ := fun x => ∫ Γ, siteDerivativeSq (fun p => Lc (f p))
    (Collection.undo Γ r).1 x ∂h.π ∅ r with hφ
  have hs0 : ∀ (p : Config (Site R R) n) x, 0 ≤ siteDerivativeSq (fun p => Lc (f p)) p x := by
    intro p x
    unfold siteDerivativeSq
    positivity
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => integral_nonneg fun _ => hs0 _ _
  have hsm : ∀ x, Continuous (fun p => siteDerivativeSq (fun p => Lc (f p)) p x) := by
    intro x
    refine continuous_finsetSum _ fun j _ => Continuous.pow ?_ 2
    refine gradDeriv_continuous Lc f hf continuous_id ?_
    refine (continuous_single x).comp ?_
    have hc : Continuous (fun q : Config (Site R R) n => (q x : Amb n)) :=
      continuous_subtype_val.comp (continuous_apply x)
    unfold Bg.spinProj
    fun_prop
  have hMint : ∀ x, Integrable (fun Γ => siteDerivativeSq (fun p => Lc (f p))
      (Collection.undo Γ r).1 x) (h.π ∅ r) := by
    intro x
    obtain ⟨M,hM⟩ := gradBounded (hsm x)
    exact Integrable.of_bound ((hsm x).measurable.comp
      (gradUndo_measurable_right Fa q)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun Γ => hM _)
  have hR0 : 0 ≤ ∑ x, Rm x q := Finset.sum_nonneg fun x _ => hRm0 x q
  let vo := fun o : Site R R => (Pi.single o (v o) : Site R R → Amb n)
  let uo := fun o => L (vo o)
  let Hc := fun (o : Site R R) (Γ : h.Collection) => fderiv ℝ (normalizedExtension f)
    (Bg.ambientConfig (Collection.undo Γ r).1) (gradUndoVelocity h r Γ (uo o))
  let S := fun o => Sg (uo o)
  have huo : ∀ o x, uo o (.inl x) = vo o x := fun o x => hLl _ _
  have htan : ∀ o, Tangent (joinState r) (uo o) := by
    intro o z
    rcases z with x | e
    · rw [huo, show joinState r (.inl x) = q x from rfl]
      by_cases hx : x = o
      · subst hx
        simpa [vo] using hv x
      · simp [vo, hx]
    · exact e.elim
  have hcu : ∀ o, countSq (uo o) = ‖v o‖^2 := by
    intro o
    unfold countSq
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [Finset.sum_eq_single o]
    · rw [huo]
      simp [vo]
    · intro x _ hx
      rw [huo]
      simp [vo, hx]
    · simp
  have hsupp : ∀ o z, h.blockOf z ≠ o → uo o z = 0 := by
    intro o z hz
    rcases z with x | e
    · have hx : x ≠ o := by simpa [StepData.blockOf, hblock] using hz
      rw [huo]
      simp [vo, hx]
    · exact e.elim
  have hderiv : ∀ o, derivative (fun q => Lc (F q)) q (vo o) =
      Lc (∫ Γ, Hc o Γ ∂h.π ∅ r) + Lc (S o) := by
    intro o
    have h1 := hid (uo o) (htan o)
    rw [gradFderiv_comp Lc F hFsm, hDF, ← map_add]
    exact congrArg Lc h1
  have hSb : ∀ o, ‖S o‖ ≤ Real.sqrt (ε * Rm o q) * ‖v o‖ := by
    intro o
    have h1 := hS (uo o) (htan o) o (hsupp o)
    rw [hcu] at h1
    have h2 : ‖S o‖^2 ≤ ε * Rm o q * ‖v o‖^2 := by
      refine h1.trans (le_of_eq ?_)
      change ε * ‖v o‖^2 * Rm o q = _
      ring
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (mul_nonneg hε0.le (hRm0 o q)),
      Real.sqrt_sq (norm_nonneg _)] at h3
  let A := fun o => ∫ Γ, |Lc (Hc o Γ)| ∂h.π ∅ r
  have hA : ∀ o, ∀ t > 0, 2*t*A o ≤ φ o + t^2*(‖v o‖*(1+δ))^2 := by
    intro o t ht
    have hvel := fun o' => hvel (uo o) (htan o) o'
    have hsel : ∀ (o' : Site R R) (g : Site R R → ℝ),
        (∑ x, if h.block x = o' then g x else 0) = g o' := by
      intro o' g
      simp [hblock]
    have hsel' : ∀ o' : Site R R,
        (∑ z : Site R R ⊕ Empty, if h.blockOf z = o' then ‖uo o z‖^2 else 0) =
          ‖vo o o'‖^2 := by
      intro o'
      rw [Fintype.sum_sum_type]
      simp only [StepData.blockOf, Sum.elim_inl, hblock, id_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, huo]
    have hz : ∀ᵐ Γ ∂h.π ∅ r, ∀ o', o' ≠ o → gradUndoVelocity h r Γ (uo o) o' = 0 := by
      rw [ae_all_iff]
      intro o'
      by_cases ho : o' = o
      · exact Filter.Eventually.of_forall fun Γ h' => absurd ho h'
      obtain ⟨hi,hb'⟩ := hvel o'
      simp only [hsel] at hi hb'
      rw [hsel'] at hb'
      have hv0 : vo o o' = 0 := by simp [vo, ho]
      simp only [huo, hv0, sub_zero, norm_zero] at hi hb'
      have h1 : (∫ Γ, ‖gradUndoVelocity h r Γ (uo o) o'‖^2 ∂h.π ∅ r) = 0 :=
        le_antisymm (by simpa using hb') (integral_nonneg fun _ => sq_nonneg _)
      have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h1
      filter_upwards [h2] with Γ hΓ _
      simpa using hΓ
    obtain ⟨hi,hb'⟩ := hvel o
    simp only [hsel] at hi hb'
    rw [hsel'] at hb'
    have h0 : uo o (.inl o) = v o := by
      rw [huo]
      simp [vo]
    have h0' : vo o o = v o := by simp [vo]
    rw [h0] at hi
    rw [h0, h0'] at hb'
    refine gradBlockIntegral (h.π ∅ r) (fun Γ => Lc (Hc o Γ))
      (fun Γ => siteDerivativeSq (fun p => Lc (f p)) (Collection.undo Γ r).1 o)
      (fun Γ => ‖gradUndoVelocity h r Γ (uo o) o - v o‖^2) ‖v o‖ ε t hε0 ht (hMint o) hi
      (fun _ => hs0 _ _) (fun _ => sq_nonneg _) hb' ?_
    filter_upwards [hz] with Γ hΓ
    set w := gradUndoVelocity h r Γ (uo o) with hw
    have h1 : w = Pi.single o (w o) := by
      funext x
      by_cases hx : x = o
      · subst hx; simp
      · rw [Pi.single_eq_of_ne hx, hΓ x hx]
    have h2 : Lc (Hc o Γ) = derivative (fun p => Lc (f p)) (Collection.undo Γ r).1
        (Pi.single o (w o)) := by
      rw [gradFderiv_comp Lc f hf, ← h1]
    have h3 := gradSite_apply (fun p => Lc (f p)) (Collection.undo Γ r).1 o (w o)
      (gradVelocity_tangent h r Γ (uo o) o)
    rw [h2, Real.sqrt_sq (norm_nonneg _)]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact norm_le_insert' _ _
  have hA0 : ∀ o, 0 ≤ A o := fun o => integral_nonneg fun _ => abs_nonneg _
  have hvsum : ∑ o, ‖v o‖^2 ≤ 1 := hcount
  have hAs : (∑ o, A o)^2 ≤ (∑ o, φ o) * (1+δ)^2 := by
    refine gradSq_of_forall (Finset.sum_nonneg fun o _ => hA0 o)
      (Finset.sum_nonneg fun o _ => hφ0 o) fun t ht => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun o _ => hA o t ht).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    have h1 : (∑ o, t^2*(‖v o‖*(1+δ))^2) = t^2*(1+δ)^2 * ∑ o, ‖v o‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) hvsum
  have hSs : (∑ o, ‖S o‖)^2 ≤ ε * ∑ o, Rm o q := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun o => Real.sqrt (ε * Rm o q)) (fun o => ‖v o‖)
    simp only [Real.sq_sqrt (mul_nonneg hε0.le (hRm0 _ q))] at h1
    rw [← Finset.mul_sum] at h1
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_le_sum fun o _ => hSb o) 2).trans
      (h1.trans (mul_le_of_le_one_right (mul_nonneg hε0.le hR0) hvsum))
  have hint : ∀ o, |Lc (∫ Γ, Hc o Γ ∂h.π ∅ r)| ≤ A o := by
    intro o
    by_cases hi : Integrable (Hc o) (h.π ∅ r)
    · rw [← Lc.integral_comp_comm hi]
      exact abs_integral_le_integral_abs
    · rw [integral_undef hi, map_zero, abs_zero]
      exact hA0 o
  have hsplit : derivative (fun q => Lc (F q)) q v =
      ∑ o, derivative (fun q => Lc (F q)) q (vo o) := by
    rw [← map_sum, Finset.univ_sum_single]
  have habs : |derivative (fun q => Lc (F q)) q v| ≤ (∑ o, A o) + ∑ o, ‖S o‖ := by
    rw [hsplit, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
    rw [hderiv]
    exact (abs_add_le _ _).trans (add_le_add (hint o) (hLc _))
  set x := ∑ o, A o
  set y := ∑ o, ‖S o‖
  have hxy : (x+y)^2 ≤ (1+δ)*x^2 + (1+1/δ)*y^2 := by
    have h1 : (1+δ)*x^2 + (1+1/δ)*y^2 - (x+y)^2 = (δ*x-y)^2/δ := by
      field_simp
      ring
    have h2 : 0 ≤ (δ*x-y)^2/δ := by positivity
    linarith
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (hxy.trans ?_)
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hAs (by positivity)).trans_eq ?_
    change (1+δ) * ((∑ o, φ o) * (1+δ)^2) = (1+δ)^3 * ∑ o, φ o
    ring
  · refine (mul_le_mul_of_nonneg_left hSs (by positivity)).trans_eq ?_
    rw [← hδ2]
    field_simp

/-- The scalar part of P2:L3668–3674. -/
theorem gradInitialArith (Bh ch co Br K b E : ℝ) (hBh : 0 < Bh) (hco : 0 < co) (hch : 0 < ch)
    (hBr : 0 < Br) (hK0 : 0 < K) (hb1 : 1 ≤ b) (hE0 : 0 ≤ E) :
    (1+Real.sqrt (Bh * Real.exp (-ch * b)))^3 * E +
        2*(Bh * Real.exp (-ch * b)+Real.sqrt (Bh * Real.exp (-ch * b))) * (Br * E / b) +
        (Bh * Real.exp (-co * b) * E + Bh * Real.exp (-ch * b) * (Br/b * (K * E))) ≤
      (1+((3*Real.sqrt Bh+3*Real.sqrt Bh^2+Real.sqrt Bh^3) + 2*(Bh+Real.sqrt Bh)*Br + Bh +
        Bh*Br*K)*Real.exp (-(min (ch/2) co)*b))*E := by
  have hb0 : 0 < b := by linarith
  set sq := Real.sqrt Bh with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.mpr hBh
  set c := min (ch/2) co with hc
  have hc0 : 0 < c := lt_min (by linarith) hco
  set eo := Real.exp (-co * b) with heo
  set ε := Bh * Real.exp (-ch * b) with hε
  have hε0 : 0 < ε := mul_pos hBh (Real.exp_pos _)
  set δ := Real.sqrt ε with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hε0
  set e := Real.exp (-c * b) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_pos hc0 hb0
    linarith)
  have hmono : ∀ a : ℝ, c ≤ a → Real.exp (-a * b) ≤ e := fun a ha =>
    Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right ha hb0.le
      linarith)
  have hee : eo ≤ e := hmono co (min_le_right _ _)
  have hεe : ε ≤ Bh * e := mul_le_mul_of_nonneg_left
    (hmono ch ((min_le_left _ _).trans (by linarith))) hBh.le
  have hδe : δ ≤ sq * e := by
    have h1 : δ = sq * Real.exp (-(ch/2) * b) := by
      rw [hδ, hε, Real.sqrt_mul hBh.le, hsq, ← Real.exp_half]
      congr 2
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hmono _ (min_le_left _ _)) hsq0.le
  have hcube : (1+δ)^3 ≤ 1 + (3*sq+3*sq^2+sq^3)*e := by
    have h2 : (sq*e)^2 ≤ sq^2*e := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one he0.le he1 two_ne_zero) (sq_nonneg _)
    have h3 : (sq*e)^3 ≤ sq^3*e := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one he0.le he1 three_ne_zero) (by positivity)
    have h4 := pow_le_pow_left₀ hδ0.le hδe 2
    have h5 := pow_le_pow_left₀ hδ0.le hδe 3
    have h6 : (1+δ)^3 = 1+3*δ+3*δ^2+δ^3 := by ring
    rw [h6]
    linarith
  have hBrE : Br * E / b ≤ Br * E := div_le_self (mul_nonneg hBr.le hE0) hb1
  have h2 : 2*(ε+δ) * (Br * E / b) ≤ 2*(Bh+sq)*Br*e*E := by
    have h3 : ε+δ ≤ (Bh+sq)*e := by rw [add_mul]; exact add_le_add hεe hδe
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)) hBrE
      (div_nonneg (mul_nonneg hBr.le hE0) hb0.le) (by positivity)).trans_eq ?_
    ring
  have h4 : Bh * eo * E ≤ Bh * e * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hee hBh.le) hE0
  have h5 : ε * (Br/b * (K * E)) ≤ Bh*Br*K*e*E := by
    have h6 : Br/b ≤ Br := div_le_self hBr.le hb1
    refine (mul_le_mul hεe (mul_le_mul_of_nonneg_right h6 (mul_nonneg hK0.le hE0))
      (mul_nonneg (div_nonneg hBr.le hb0.le) (mul_nonneg hK0.le hE0))
      (mul_nonneg hBh.le he0.le)).trans_eq ?_
    ring
  have h7 := mul_le_mul_of_nonneg_right hcube hE0
  have h8 : (1+((3*sq+3*sq^2+sq^3) + 2*(Bh+sq)*Br + Bh + Bh*Br*K)*e)*E =
      (1+(3*sq+3*sq^2+sq^3)*e)*E + 2*(Bh+sq)*Br*e*E + Bh*e*E + Bh*Br*K*e*E := by ring
  rw [h8]
  linarith

/-- Integration of the pointwise bounds, P2:L3668–3674. -/
theorem gradInitialIntegrate {Q I : Type*} [MeasurableSpace Q] [Fintype I] [DecidableEq I]
    (μ : Measure Q) (om : Finset I → Measure Q) (Dl : Q → ℝ) (Fs Φ Rm : I → Q → ℝ)
    (Ex : I → ℝ) (w : I → I → ℝ) (A B Bh eo ε Br b K : ℝ)
    (hB : 0 ≤ B) (hBh : 0 ≤ Bh) (heo : 0 ≤ eo) (hε : 0 ≤ ε) (hBr : 0 ≤ Br)
    (hb : 0 < b) (hw : ∀ x y, 0 ≤ w x y) (hK : ∀ y, ∑ x, w x y ≤ K) (hEx : ∀ x, 0 ≤ Ex x)
    (hDl : Integrable Dl μ) (hΦ : ∀ x, Integrable (Φ x) μ) (hRm : ∀ x, Integrable (Rm x) μ)
    (hdual : ∀ q, Dl q ≤ A * (∑ x, Φ x q) + B * ∑ x, Rm x q)
    (hΦμ : ∀ x, (∫ q, Φ x q ∂μ) = Ex x)
    (hRsum : (∑ x, ∫ q, Rm x q ∂μ) ≤ Br * (∑ x, Ex x) / b)
    (hFs : ∀ x D, Integrable (Fs x) (om D)) (hΦo : ∀ x D, Integrable (Φ x) (om D))
    (hRo : ∀ x D, Integrable (Rm x) (om D)) (hpt : ∀ q x, Fs x q ≤ Bh * Φ x q + ε * Rm x q)
    (hΦb : ∀ x (D : Finset I), D.Nonempty → (∫ q, Φ x q ∂om D) ≤ eo * Ex x)
    (hRb : ∀ x D, (∫ q, Rm x q ∂om D) ≤ Br/b * ∑ y, w x y * Ex y) :
    (∫ q, Dl q ∂μ) + (∑ x, sSup { t | ∃ D : Finset I, D.Nonempty ∧
        t = ∫ q, Fs x q ∂om D }) ≤
      A * (∑ x, Ex x) + B * (Br * (∑ x, Ex x) / b) +
        (Bh * eo * (∑ x, Ex x) + ε * (Br/b * (K * ∑ x, Ex x))) := by
  refine add_le_add ?_ ?_
  · have h1 : Integrable (fun q => A * ∑ x, Φ x q) μ :=
      (integrable_finsetSum _ fun x _ => hΦ x).const_mul _
    have h2 : Integrable (fun q => B * ∑ x, Rm x q) μ :=
      (integrable_finsetSum _ fun x _ => hRm x).const_mul _
    have h3 : Integrable (fun q => A * (∑ x, Φ x q) + B * ∑ x, Rm x q) μ := h1.add h2
    refine (integral_mono hDl h3 hdual).trans ?_
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun x _ => hΦ x, integral_finsetSum _ fun x _ => hRm x]
    simp only [hΦμ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hRsum hB)
  · let T := fun x => Bh * eo * Ex x + ε * (Br/b * ∑ y, w x y * Ex y)
    have hT0 : ∀ x, 0 ≤ T x := by
      intro x
      have h1 : 0 ≤ ∑ y, w x y * Ex y :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hw _ _) (hEx y)
      exact add_nonneg (mul_nonneg (mul_nonneg hBh heo) (hEx x))
        (mul_nonneg hε (mul_nonneg (div_nonneg hBr hb.le) h1))
    have h1 : ∀ x, sSup { t | ∃ D : Finset I, D.Nonempty ∧ t = ∫ q, Fs x q ∂om D } ≤ T x := by
      intro x
      refine Real.sSup_le ?_ (hT0 x)
      rintro a ⟨D,hD,rfl⟩
      have h3 : Integrable (fun q => Bh * Φ x q) (om D) := (hΦo x D).const_mul _
      have h4 : Integrable (fun q => ε * Rm x q) (om D) := (hRo x D).const_mul _
      have h5 : Integrable (fun q => Bh * Φ x q + ε * Rm x q) (om D) := h3.add h4
      refine (integral_mono (hFs x D) h5 fun q => hpt q x).trans ?_
      rw [integral_add h3 h4, integral_const_mul, integral_const_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hRb x D) hε)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hΦb x D hD) hBh
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    simp only [T, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg hBr hb.le)) hε)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hK y) (hEx y)

/-- The restored test is smooth and its derivative is that of the history mean. -/
theorem gradInitialSmooth {R n : ℕ} [NeZero R] (F : Config (Site R R) n → ℂ)
    (G : State (Site R R) Empty n → ℂ) (hGF : ∀ p, G p = F p.1)
    (hGsm : ContDiffOn ℝ ∞ (normalizedExtension (G ∘ splitState)) (ambientChart Set.univ))
    (L : (Site R R → Amb n) →L[ℝ] (Site R R ⊕ Empty → Amb n))
    (hLl : ∀ v x, L v (.inl x) = v x) :
    ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart Set.univ) ∧
    ∀ q v, fderiv ℝ (normalizedExtension F) (Bg.ambientConfig q) v =
      fderiv ℝ (normalizedExtension (G ∘ splitState))
        (Bg.ambientConfig (joinState (spinState q))) (L v) := by
  have hext : normalizedExtension F = normalizedExtension (G ∘ splitState) ∘ L := by
    funext v
    change normalizedExtension F v = normalizedExtension (G ∘ splitState) (L v)
    unfold normalizedExtension
    by_cases h0 : ∀ x, v x ≠ 0
    · have h1 : ∀ z, L v z ≠ 0 := by
        rintro (x | e)
        · rw [hLl]; exact h0 x
        · exact e.elim
      rw [dite_eq_left h0, dite_eq_left h1, Function.comp, hGF]
      refine congrArg F (funext fun x => Subtype.ext ?_)
      change hat (v x) = hat (L v (.inl x))
      rw [hLl]
    · have h1 : ¬ ∀ z, L v z ≠ 0 := fun h1 => h0 fun x => hLl v x ▸ h1 (.inl x)
      rw [dite_eq_right h0, dite_eq_right h1]
  have hFsm : ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart Set.univ) := by
    rw [hext]
    refine hGsm.comp L.contDiff.contDiffOn fun v hv => ⟨?_,trivial⟩
    rintro (x | e)
    · rw [hLl]; exact hv.1 x
    · exact e.elim
  refine ⟨hFsm,fun q v => ?_⟩
  have hp : L (Bg.ambientConfig q) = Bg.ambientConfig (joinState (spinState q)) := by
    funext z
    rcases z with x | e
    · rw [hLl]; rfl
    · exact e.elim
  have hd : DifferentiableAt ℝ (normalizedExtension (G ∘ splitState))
      (L (Bg.ambientConfig q)) := by
    rw [hp]
    exact (hGsm.contDiffAt (gradAmbient_open.mem_nhds (gradAmbient_mem _))).differentiableAt
      (by simp)
  rw [hext, (hd.hasFDerivAt.comp _ L.hasFDerivAt).fderiv, hp]
  rfl

theorem gradInitialGradient_of (blk : GradHistoryBlock.Stmt) (rem : GradInitialRemoval.Stmt)
    (ker : HistoryInitialKernel.Stmt) (joint : HistoryJointLaw.Stmt)
    (norm : HistoryNormalisation.Stmt) (site : HistorySiteOmission.Stmt)
    (res : CompactReservedBonds.Stmt) : GradInitialGradient.Stmt := by
  intro n hn tests hres C α c₀ cPath u₀ Kvel hC hα hc₀ hcP hu huα hK P sStar
  by_cases hv : tests.Valid
  swap
  · refine ⟨1,1,1,one_pos,one_pos,le_rfl,?_⟩
    intro R _ _ _ h _ hin
    exact absurd hin.1.1 hv
  obtain ⟨Bh,ch,b₁,hBh,hch,hb₁,blk⟩ := blk n hn C α c₀ cPath u₀ hC hα hc₀ hcP hu huα P sStar
  obtain ⟨Br,b₂,hBr,hb₂,rem⟩ := rem n hn tests hres C α c₀ cPath u₀ hC hα hc₀ hcP hu huα P sStar
  obtain ⟨co,b₃,hco,hb₃,om⟩ := historyInitialOmissionAssembly ker site res n hn tests hv hres
    C P c₀ cPath hC hc₀ hcP
  obtain ⟨K,hK0,hsum⟩ := gradTorusExpSum hu
  set sq := Real.sqrt Bh with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.mpr hBh
  set c := min (ch/2) co with hc
  have hc0 : 0 < c := lt_min (by linarith) hco
  set B := (3*sq+3*sq^2+sq^3) + 2*(Bh+sq)*Br + Bh + Bh*Br*K with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B,c,max b₁ (max b₂ b₃),hB0,hc0,hb₁.trans (le_max_left _ _),?_⟩
  intro R hR _ _ h hb hin f hf U F
  obtain ⟨hguard,hstep,rp,rs,hinc,-⟩ := id hin
  have hbb1 : b₁ ≤ h.b := (le_max_left _ _).trans hb
  have hbb2 : b₂ ≤ h.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbb3 : b₃ ≤ h.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb1 : 1 ≤ h.b := hb₁.trans hbb1
  have hb0 : 0 < h.b := by linarith
  have hchart : h.chart = Set.univ := hstep.2.2.1
  have hblock : h.block = id := hstep.1
  have Fa := gradInitialFacts h norm hn hR hC hc₀ hcP rp rs hchart
  have hfc : Continuous f := gradContinuous_of_smooth hf
  set μ := compactLaw tests h.b U with hμ
  set τ := torusLaw h.b R R n with hτ
  -- the restored laws
  have htorus : h.restoredFine (μ.bind (gradInitialKernel h)) = τ := by
    obtain ⟨hin1,-,-,hbind,-⟩ := ker n hn tests C P c₀ cPath hC hc₀ hcP R hR hguard h rp rs hstep
    obtain ⟨-,-,hundo,-⟩ := joint n hn C P c₀ cPath hC hc₀ hcP R hR _ _ _ h rp rs
    have hbind' : h.jointLaw = μ.bind (gradInitialKernel h) := hbind
    rw [← hbind', hτ, ← hin1]
    unfold StepData.restoredFine
    rw [← hundo, Measure.map_map measurable_fst
      (show Measurable (fun z : State (Site R R) Empty n × h.Collection =>
        Collection.undo z.2 z.1) from ?_)]
    · rfl
    · exact Measurable.prodMk Fa.undo (measurable_const' fun _ _ => Subsingleton.elim _ _)
  have htfin : IsFiniteMeasure τ := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    rw [hτ]
    unfold torusLaw normalize
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  have hμfin : IsFiniteMeasure μ :=
    ⟨by rw [← gradRestored_univ Fa μ, htorus]; exact measure_lt_top _ _⟩
  have hom : ∀ D : Finset (Site R R), h.restoredFine
      ((omittedLaw tests h.b U D).bind (gradInitialKernel h)) ≤
        ENNReal.ofReal (Real.exp (-co * h.b * D.card)) • τ := fun D =>
    (om R hR hguard h hbb3 rp rs hstep D).2.1
  have hofin : ∀ D : Finset (Site R R), IsFiniteMeasure (omittedLaw tests h.b U D) := by
    intro D
    refine ⟨?_⟩
    rw [← gradRestored_univ Fa (omittedLaw tests h.b U D)]
    refine lt_of_le_of_lt (hom D Set.univ) ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- the output test on one-component states
  set G := historyMean h f with hG
  have hGF : ∀ p : State (Site R R) Empty n, G p = F p.1 := by
    intro p
    have he : p = spinState p.1 := Prod.ext rfl (Subsingleton.elim _ _)
    conv_lhs => rw [he]
    rfl
  set L : (Site R R → Amb n) →L[ℝ] (Site R R ⊕ Empty → Amb n) := ContinuousLinearMap.pi
    (fun z => Sum.elim (fun x => ContinuousLinearMap.proj x) (fun e => e.elim) z) with hL
  have hLl : ∀ (v : Site R R → Amb n) (x : Site R R), L v (.inl x) = v x := fun v x => rfl
  have hfsm : ContDiffOn ℝ ∞ (normalizedExtension f)
      (ambientChart (Prod.fst '' h.chart)) := by
    rw [hchart, Set.image_univ, Prod.range_fst]
    exact hf
  have hblk := fun q : Config (Site R R) n => blk R hR _ _ _ h hbb1 rp rs hinc f hfc.measurable
    hfsm (spinState q) (by rw [hchart]; trivial)
  have hGsm : ContDiffOn ℝ ∞ (normalizedExtension (G ∘ splitState))
      (ambientChart Set.univ) := by
    have h1 := (hblk (fun _ => ⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩)).2.1
    rwa [hchart, Set.preimage_univ] at h1
  obtain ⟨hFsm,hDF⟩ := gradInitialSmooth F G hGF hGsm L hLl
  have hFc : Continuous F := gradContinuous_of_smooth hFsm
  -- integrals of bounded site squares
  have hbound : ∀ g : Config (Site R R) n → ℝ, Continuous g → ∃ M : ℝ, ∀ q, ‖g q‖ ≤ M := by
    intro g hg
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨M,fun q => hM q trivial⟩
  set Ex := fun x => ∫ q, complexSiteSq f q x ∂τ with hEx
  have hsite0 : ∀ (g : Config (Site R R) n → ℂ) q x, 0 ≤ complexSiteSq g q x :=
    fun g q x => gradSiteSq_nonneg g q x
  have hEx0 : ∀ x, 0 ≤ Ex x := fun x => integral_nonneg fun q => hsite0 _ _ _
  have hEint : ∀ x, Integrable (fun q => complexSiteSq f q x) τ := by
    intro x
    obtain ⟨M,hM⟩ := hbound _ (gradSiteSq_continuous f hf x)
    exact Integrable.of_bound (gradSiteSq_continuous f hf x).aestronglyMeasurable M
      (Filter.Eventually.of_forall hM)
  have hmicro : microscopicEnergy h.b f = ∑ x, Ex x := by
    unfold microscopicEnergy
    rw [← hτ, integral_finsetSum _ fun x _ => hEint x]
  set Φ := fun x (q : Config (Site R R) n) =>
    ∫ Γ, complexSiteSq f (Collection.undo Γ (spinState q)).1 x ∂h.π ∅ (spinState q) with hΦ
  have hΦint : ∀ (ν : Measure (Config (Site R R) n)) [IsFiniteMeasure ν] (x : Site R R),
      Integrable (Φ x) ν ∧ (∫ q, Φ x q ∂ν) =
        ∫ q, complexSiteSq f q x ∂h.restoredFine (ν.bind (gradInitialKernel h)) := by
    intro ν _ x
    obtain ⟨M,hM⟩ := hbound _ (gradSiteSq_continuous f hf x)
    exact gradIntegral_restored Fa ν _ (gradSiteSq_continuous f hf x).measurable
      (fun q => hsite0 _ _ _) (M := M) fun q => (le_abs_self _).trans (hM q)
  set Rm := fun x (q : Config (Site R R) n) => initialRemoval h u₀ (some x) f q with hRm
  have hRm0 : ∀ x q, 0 ≤ Rm x q := fun x q => gradInitialRemoval_nonneg h u₀ _ f q
  obtain ⟨⟨hRnone,hRint⟩,hcost,hRom⟩ := rem R hR h hbb2 hin f hf
  -- the constants at this step
  set ε := Bh * Real.exp (-ch * h.b) with hε
  have hε0 : 0 < ε := mul_pos hBh (Real.exp_pos _)
  set δ := Real.sqrt ε with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hε0
  have hδ2 : δ^2 = ε := Real.sq_sqrt hε0.le
  -- the block estimate at every output spin
  have hP1 : ∀ q x, complexSiteSq F q x ≤ Bh * Φ x q + ε * Rm x q := by
    intro q x
    have h1 := (hblk q).2.2.2.2 x
    have h2 : gradBlockSq h G (spinState q) x = complexSiteSq F q x := by
      unfold gradBlockSq
      rw [Fintype.sum_sum_type]
      simp only [StepData.blockOf, Sum.elim_inl, hblock, id_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have h3 : ∀ Lc : ℂ →L[ℝ] ℝ,
          siteDerivativeSq (fun p => Lc ((G ∘ splitState) p)) (joinState (spinState q))
            (.inl x) = siteDerivativeSq (fun p => Lc (F p)) q x := by
        intro Lc
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [gradFderiv_comp Lc _ hGsm, gradFderiv_comp Lc F hFsm, hDF]
        congr 2
        funext z
        rcases z with y | e
        · rw [hLl]
          by_cases hy : y = x
          · subst hy
            simp
            rfl
          · simp [hy]
        · exact e.elim
      exact congrArg₂ (· + ·) (h3 Complex.reCLM) (h3 Complex.imCLM)
    have h4 : (∫ Γ, ∑ x', (if h.block x' = x then
        complexSiteSq f (Collection.undo Γ (spinState q)).1 x' else 0) ∂h.π ∅ (spinState q)) =
        Φ x q := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun Γ => ?_)
      simp [hblock]
    rw [h2, h4] at h1
    exact h1
  have hP2 : ∀ (Lc : ℂ →L[ℝ] ℝ), (∀ z, |Lc z| ≤ ‖z‖) → ∀ q,
      dualSq q (metric Kvel 1 q) (derivative (fun q => Lc (F q)) q).toLinearMap ≤
        (1+δ)^3 * (∑ x, ∫ Γ, siteDerivativeSq (fun p => Lc (f p))
          (Collection.undo Γ (spinState q)).1 x ∂h.π ∅ (spinState q)) +
        (ε+δ) * ∑ x, Rm x q := by
    intro Lc hLc q
    refine Real.sSup_le ?_ (add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x _ => integral_nonneg fun _ => by
        unfold siteDerivativeSq
        positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hRm0 x q)))
    rintro a ⟨v,hv,hm,rfl⟩
    exact gradInitialDual h Fa hblock u₀ ε hε0 hf hFsm q G L hLl (hDF q)
      (fun u => histCov (h.π ∅ (spinState q))
        (fun Γ => (∑ z, h.score ∅ (spinState q) z (u z) Γ : ℝ)) (historyTest h f (spinState q)))
      (fun u hu o => (hblk q).2.2.1 u hu o) (fun u hu => ((hblk q).2.2.2.1 u hu).1)
      (fun u hu o ho => ((hblk q).2.2.2.1 u hu).2 o ho) Lc hLc v hv
      ((gradCount_le_metric (zero_le_one.trans hK) q v).trans hm)

  -- the cost
  have hdual : ∀ q, complexDualSq Kvel 1 F q ≤
      (1+δ)^3 * (∑ x, Φ x q) + 2*(ε+δ) * ∑ x, Rm x q := by
    intro q
    have := Fa.prob q
    have hre := hP2 Complex.reCLM (fun z => Complex.abs_re_le_norm z) q
    have him := hP2 Complex.imCLM (fun z => Complex.abs_im_le_norm z) q
    have hsplit : ∀ x, Φ x q =
        (∫ Γ, siteDerivativeSq (fun p => (f p).re)
          (Collection.undo Γ (spinState q)).1 x ∂h.π ∅ (spinState q)) +
        ∫ Γ, siteDerivativeSq (fun p => (f p).im)
          (Collection.undo Γ (spinState q)).1 x ∂h.π ∅ (spinState q) := by
      intro x
      have hi : ∀ Lc : ℂ →L[ℝ] ℝ, Integrable (fun Γ => siteDerivativeSq (fun p => Lc (f p))
          (Collection.undo Γ (spinState q)).1 x) (h.π ∅ (spinState q)) := by
        intro Lc
        have hsm : Continuous (fun p => siteDerivativeSq (fun p => Lc (f p)) p x) := by
          refine continuous_finsetSum _ fun j _ => Continuous.pow ?_ 2
          refine gradDeriv_continuous Lc f hf continuous_id ?_
          refine (continuous_single x).comp ?_
          have hc : Continuous (fun q : Config (Site R R) n => (q x : Amb n)) :=
            continuous_subtype_val.comp (continuous_apply x)
          unfold Bg.spinProj
          fun_prop
        obtain ⟨M,hM⟩ := hbound _ hsm
        exact Integrable.of_bound (hsm.measurable.comp
          (gradUndo_measurable_right Fa q)).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun Γ => hM _)
      exact integral_add (hi Complex.reCLM) (hi Complex.imCLM)
    unfold complexDualSq
    refine (add_le_add hre him).trans_eq ?_
    simp only [hsplit, Finset.sum_add_distrib, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have hdual0 : ∀ q, 0 ≤ complexDualSq Kvel 1 F q := fun q =>
    add_nonneg (gradDual_nonneg ..) (gradDual_nonneg ..)
  have hdualm : Measurable (complexDualSq Kvel 1 F) :=
    (gradDualSq_measurable (zero_le_one.trans hK) Complex.reCLM F hFsm).add
      (gradDualSq_measurable (zero_le_one.trans hK) Complex.imCLM F hFsm)
  have hFsite : ∀ x, ∃ M : ℝ, ∀ q, ‖complexSiteSq F q x‖ ≤ M := fun x =>
    hbound _ (gradSiteSq_continuous F hFsm x)
  have hdualcount : ∀ q, complexDualSq Kvel 1 F q ≤ ∑ x, complexSiteSq F q x := by
    intro q
    have h1 : ∀ g : Config (Site R R) n → ℝ,
        dualSq q (metric Kvel 1 q) (derivative g q).toLinearMap ≤
          ∑ x, siteDerivativeSq g q x := by
      intro g
      have h0 : 0 ≤ ∑ x, siteDerivativeSq g q x := Finset.sum_nonneg fun x _ => by
        unfold siteDerivativeSq
        positivity
      refine Real.sSup_le ?_ h0
      rintro a ⟨v,hv,hm,rfl⟩
      exact (gradDeriv_sq_le g q v hv).trans (mul_le_of_le_one_right h0
        ((gradCount_le_metric (zero_le_one.trans hK) q v).trans hm))
    unfold complexDualSq complexSiteSq
    rw [Finset.sum_add_distrib]
    exact add_le_add (h1 _) (h1 _)
  have hdualint : Integrable (complexDualSq Kvel 1 F) μ := by
    choose M hM using hFsite
    refine Integrable.of_bound hdualm.aestronglyMeasurable (∑ x, M x)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hdual0 q)]
    exact (hdualcount q).trans (Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hM x q))
  have hsiteint : ∀ x D, Integrable (fun q => complexSiteSq F q x)
      (omittedLaw tests h.b U D) := by
    intro x D
    have := hofin D
    obtain ⟨M,hM⟩ := hFsite x
    exact Integrable.of_bound (gradSiteSq_continuous F hFsm x).aestronglyMeasurable M
      (Filter.Eventually.of_forall hM)
  refine ⟨hFc.measurable,hFsm.mono (fun v hv => ⟨hv.1,trivial⟩),⟨hdualint,hsiteint⟩,?_⟩
  set E := ∑ x, Ex x with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun x _ => hEx0 x
  have hRmμ : ∀ x, Integrable (Rm x) μ := fun x => by
    have := hRint x ∅
    rwa [gradOmitted_empty hguard] at this
  have hΦμ : ∀ x, (∫ q, Φ x q ∂μ) = Ex x := fun x => by
    rw [(hΦint μ x).2, htorus]
  have hRsum : (∑ x, ∫ q, Rm x q ∂μ) ≤ Br * E / h.b := by
    have h1 : (∑ x, ∫ q, Rm x q ∂μ) ≤
        removalCost tests h.b U (fun o => initialRemoval h u₀ o f) := by
      unfold removalCost
      have h2 : 0 ≤ ∫ q, initialRemoval h u₀ none f q ∂compactLaw tests h.b U :=
        integral_nonneg fun q => gradInitialRemoval_nonneg h u₀ _ f q
      refine le_add_of_nonneg_of_le h2 (Finset.sum_le_sum fun x _ => ?_)
      refine le_csSup (Set.finite_range _).bddAbove ⟨∅,?_⟩
      change (∫ q, Rm x q ∂omittedLaw tests h.b U ∅) = _
      rw [gradOmitted_empty hguard]
    rw [← hmicro]
    exact h1.trans hcost
  set eo := Real.exp (-co * h.b) with heo
  have hΦb : ∀ x (D : Finset (Site R R)), D.Nonempty →
      (∫ q, Φ x q ∂omittedLaw tests h.b U D) ≤ eo * Ex x := by
    intro x D hD
    have := hofin D
    rw [(hΦint (omittedLaw tests h.b U D) x).2]
    have h5 : h.restoredFine ((omittedLaw tests h.b U D).bind (gradInitialKernel h)) ≤
        ENNReal.ofReal eo • τ := by
      refine (hom D).trans ?_
      have h6 : Real.exp (-co * h.b * D.card) ≤ eo := by
        refine Real.exp_le_exp.mpr ?_
        have h7 : (1:ℝ) ≤ D.card := by exact_mod_cast hD.card_pos
        have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hco.le hb0.le)
        linarith
      refine Measure.le_iff.mpr fun W _ => ?_
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h6) _
    refine (integral_mono_measure h5 (Filter.Eventually.of_forall fun q => hsite0 _ _ _)
      ((hEint x).smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hRb : ∀ x D, (∫ q, Rm x q ∂omittedLaw tests h.b U D) ≤
      Br/h.b * ∑ y, Real.exp (-u₀*siteDist x y) * Ex y := by
    intro x D
    refine le_trans (le_csSup (Set.finite_range _).bddAbove ?_) (hRom x)
    exact ⟨D,rfl⟩
  have hint := gradInitialIntegrate μ (omittedLaw tests h.b U) (complexDualSq Kvel 1 F)
    (fun x q => complexSiteSq F q x) Φ Rm Ex (fun x y => Real.exp (-u₀*siteDist x y))
    ((1+δ)^3) (2*(ε+δ)) Bh eo ε Br h.b K (by positivity) hBh.le
    (Real.exp_pos _).le hε0.le hBr.le hb0 (fun _ _ => (Real.exp_pos _).le) (hsum R) hEx0
    hdualint (fun x => (hΦint μ x).1) hRmμ hdual hΦμ hRsum hsiteint
    (fun x D => by
      have := hofin D
      exact (hΦint (omittedLaw tests h.b U D) x).1)
    hRint hP1 hΦb hRb
  rw [← hE] at hint
  have har := gradInitialArith Bh ch co Br K h.b E hBh hco hch hBr hK0 hb1 hE0
  rw [hmicro]
  change (∫ q, complexDualSq Kvel 1 F q ∂μ) + (∑ x, sSup { t | ∃ D : Finset (Site R R),
    D.Nonempty ∧ t = ∫ q, complexSiteSq F q x ∂omittedLaw tests h.b U D }) ≤
      (1+B*Real.exp (-c*h.b))*E
  exact hint.trans har

end
end SigmaModel
