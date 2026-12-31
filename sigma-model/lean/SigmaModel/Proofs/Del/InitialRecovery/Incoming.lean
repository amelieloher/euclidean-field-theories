module

public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Proofs.Stiff.InitialInput.Bond
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Join.Cutoff.BoxShells
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Incoming bounds of the first change at a positive rate (P2:L2450, L2462, L3606)

`InitialHistoryInput.proof` gives `Incoming` at rate zero and for one constant. The history
moment and covariance estimates need a positive rate and the constant `C` of `RuleProperties`.
Both hold at large strength after raising the power `P` to at least one.

The jet computations are copied from `SigmaModel/Proofs/Stiff/InitialInput/Initial.lean` of
this library, where they are private.
-/

public section

namespace SigmaModel.DelInitialRecovery

open SigmaModel.Compact SigmaModel.Hist SigmaModel.InitialHistoryInput

variable {R n m : ℕ} [NeZero R]

/-! ### Monotonicity in the power -/

section Mono

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P P' : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
/-- Only the patch radius of `RuleProperties` depends on the power. -/
theorem ruleProperties_mono (h : RuleProperties d C P c₀ cPath) (hP : P ≤ P') :
    RuleProperties d C P' c₀ cPath := by
  have hlog : (1 : ℝ) ≤ 1 + Real.log d.b := by
    have := Real.log_nonneg h.positive.2.1
    linarith
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  refine { h with patch := fun j => (h.patch j).trans ?_ }
  have hle : Nat.ceil (logarithmic C P d.b) ≤ Nat.ceil (logarithmic C P' d.b) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hP) hC)
  intro x hx
  rw [JoinCutoff.mem_ball_iff] at hx ⊢
  exact hx.trans hle

omit [NeZero R] [Fintype J] [LinearOrder J] in
theorem ruleSmooth_mono (h : RuleSmooth d C P) (hC : 0 ≤ C) (hb : 1 ≤ d.b) (hP : P ≤ P') :
    RuleSmooth d C P' := by
  have hle : C * d.b ^ P ≤ C * d.b ^ P' :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hP) hC
  refine { h with quantitative := fun m I v r h1 h9 hv => ?_ }
  obtain ⟨hc, hj⟩ := h.quantitative m I v r h1 h9 hv
  exact ⟨fun z => (hc z).trans hle, fun j mark =>
    ⟨(hj j mark).1.trans hle, (hj j mark).2.1.trans hle, (hj j mark).2.2⟩⟩

end Mono

/-! ### The jets of the nearest neighbour energy -/

/-- The two ambient spins of a bond. -/
private def proj (e : Bond R) : (Site R R ⊕ Empty → Amb n) →L[ℝ] Amb n × Amb n :=
  (ContinuousLinearMap.proj (Sum.inl e.1)).prod (ContinuousLinearMap.proj (Sum.inl e.tip))

/-- The contribution of one bond to a jet of the energy. -/
private noncomputable def term (r : State (Site R R) Empty n) (I : Fin m → Site R R ⊕ Empty)
    (v : Fin m → Amb n) (e : Bond R) : ℝ :=
  iteratedFDeriv ℝ m bondFn ((r.1 e.1 : Amb n), (r.1 e.tip : Amb n))
    (fun j => proj e (Pi.single (I j) (v j)))

/-- All labels are ends of the bond. -/
private def Covers (e : Bond R) (I : Fin m → Site R R ⊕ Empty) : Prop :=
  ∀ j, I j = Sum.inl e.1 ∨ I j = Sum.inl e.tip

omit [NeZero R] in
private theorem term_eq_zero (r : State (Site R R) Empty n) {I : Fin m → Site R R ⊕ Empty}
    (v : Fin m → Amb n) {e : Bond R} (h : ¬Covers e I) : term r I v e = 0 := by
  obtain ⟨j, hj⟩ := not_forall.1 h
  rw [not_or] at hj
  refine ContinuousMultilinearMap.map_coord_zero _ j (Prod.ext ?_ ?_)
  · exact Pi.single_eq_of_ne (Ne.symm hj.1) _
  · exact Pi.single_eq_of_ne (Ne.symm hj.2) _

private theorem abs_term_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a c : Amb n, ‖a‖ = 1 → ‖c‖ = 1 → ‖iteratedFDeriv ℝ m bondFn (a, c)‖ ≤ M)
    (r : State (Site R R) Empty n) (I : Fin m → Site R R ⊕ Empty) {v : Fin m → Amb n}
    (hv : ∀ j, ‖v j‖ ≤ 1) (e : Bond R) : |term r I v e| ≤ M := by
  have hsingle : ∀ j x, ‖(Pi.single (I j) (v j) : Site R R ⊕ Empty → Amb n) x‖ ≤ 1 :=
    fun j x => (norm_le_pi_norm _ x).trans
      ((Pi.norm_single (G := fun _ => Amb n) (i := I j) (v j)).le.trans (hv j))
  have hprod : ∏ j, ‖proj e (Pi.single (I j) (v j))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ =>
      max_le (hsingle j _) (hsingle j _)
  have h := (iteratedFDeriv ℝ m bondFn ((r.1 e.1 : Amb n), (r.1 e.tip : Amb n))).le_opNorm
    (fun j => proj e (Pi.single (I j) (v j)))
  rw [← Real.norm_eq_abs]
  refine h.trans ((mul_le_mul (hM _ _ (by simp) (by simp)) hprod
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM0).trans (mul_one M).le)

/-- At most four bonds contain a given site. -/
private theorem abs_sum_term_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a c : Amb n, ‖a‖ = 1 → ‖c‖ = 1 → ‖iteratedFDeriv ℝ m bondFn (a, c)‖ ≤ M)
    (hm : 1 ≤ m) (r : State (Site R R) Empty n) (I : Fin m → Site R R ⊕ Empty)
    {v : Fin m → Amb n} (hv : ∀ j, ‖v j‖ ≤ 1) : |∑ e, term r I v e| ≤ 4 * M := by
  classical
  rcases h0 : I ⟨0, hm⟩ with x | y
  swap
  · exact y.elim
  let S : Finset (Bond R) := Finset.univ.image fun p : Fin 2 × Bool =>
    (if p.2 then x else x - step R R p.1, p.1)
  have hS : ∑ e ∈ S, term r I v e = ∑ e, term r I v e := by
    refine Finset.sum_subset (Finset.subset_univ S) fun e _ he => term_eq_zero r v fun hc => he ?_
    obtain ⟨z, i⟩ := e
    refine Finset.mem_image.2 ?_
    rcases hc ⟨0, hm⟩ with h | h <;> rw [h0] at h <;> have h := Sum.inl_injective h
    · exact ⟨(i, true), Finset.mem_univ _, by simp [h]⟩
    · exact ⟨(i, false), Finset.mem_univ _, by simp [h, Bond.tip]⟩
  have hcard : S.card ≤ 4 := Finset.card_image_le.trans (by simp)
  rw [← hS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul S _ M fun e _ => abs_term_le hM0 hM r I hv e).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM0

omit [NeZero R] in
theorem siteDist_ends (e : Bond R) {y z : Site R R} (hy : y = e.1 ∨ y = e.tip)
    (hz : z = e.1 ∨ z = e.tip) : siteDist y z ≤ 1 := by
  have h1 : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  have h2 : siteDist e.tip e.1 ≤ 1 := (Bg.PathGeometry.dist_comm _ _).trans_le h1
  have h0 : ∀ a : Site R R, siteDist a a ≤ 1 := fun a =>
    ((Bg.PathGeometry.dist_zero_iff a a).2 rfl).trans_le zero_le_one
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  exacts [h0 _, h1, h2, h0 _]

section

variable [LinearOrder (InitialLabel R)]
  {d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n} {t : Tests}

/-- The first energy divided by `b` is the sum of the bond functions. -/
theorem energy_eq (h : InitialStep d t) (hb : d.b ≠ 0) (r : State (Site R R) Empty n) :
    d.energy r = ∑ e : Bond R, bondFn ((r.1 e.1 : Amb n), (r.1 e.tip : Amb n)) := by
  obtain ⟨-, -, -, -, -, henergy, -, -⟩ := h
  have hunit : ∀ e : Bond R, bondFn ((r.1 e.1 : Amb n), (r.1 e.tip : Amb n)) =
      ‖(r.1 e.1 : Amb n) - (r.1 e.tip : Amb n)‖ ^ 2 / 2 := by
    intro e
    unfold bondFn
    rw [hat_of_norm_eq_one (by simp), hat_of_norm_eq_one (by simp)]
  rw [henergy, div_eq_iff hb, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [torusEnergy, energyOn, bondsMeeting_univ, bondEnergy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hunit (x, i)]
  change d.b / 2 * ‖(r.1 x : Amb n) - (r.1 (x + step R R i) : Amb n)‖ ^ 2 =
    ‖(r.1 x : Amb n) - (r.1 (x + step R R i) : Amb n)‖ ^ 2 / 2 * d.b
  ring

private theorem jointJet_eq (h : InitialStep d t) (hb : d.b ≠ 0) (r : State (Site R R) Empty n)
    (I : Fin m → Site R R ⊕ Empty) (v : Fin m → Amb n) :
    jointJet d.energy r I v = ∑ e, term r I v e := by
  let w₀ : Site R R ⊕ Empty → Amb n := fun z => (joinState r z : Amb n)
  let O : Set (Site R R ⊕ Empty → Amb n) := {w | ∀ z, w z ≠ 0}
  have hO : IsOpen O := by
    have : O = ⋂ z, {w | w z ≠ 0} := by ext; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun z => isOpen_ne_fun (continuous_apply z) continuous_const
  have hw₀ : w₀ ∈ O := fun z => ne_zero_of_mem_unit_sphere (joinState r z)
  have hext : normalizedExtension (d.energy ∘ splitState) =ᶠ[nhds w₀]
      fun w => ∑ e : Bond R, (bondFn ∘ proj e) w := by
    filter_upwards [hO.mem_nhds hw₀] with w hw
    unfold normalizedExtension
    rw [dite_eq_left (show ∀ z, w z ≠ 0 from hw), Function.comp_apply, energy_eq h hb]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hhat : ∀ a : Amb n, a ≠ 0 → hat (hat a) = hat a := fun a ha =>
      hat_of_norm_eq_one (norm_smul_inv_norm ha)
    change bondFn (hat (w (Sum.inl e.1)), hat (w (Sum.inl e.tip))) =
      bondFn (w (Sum.inl e.1), w (Sum.inl e.tip))
    unfold bondFn
    rw [hhat _ (hw _), hhat _ (hw _)]
  have hmem : ∀ e : Bond R, proj e w₀ ∈ nonzeroPairs n := fun e => ⟨hw₀ _, hw₀ _⟩
  have hsmooth : ∀ e : Bond R, ContDiffAt ℝ m (bondFn ∘ proj e) w₀ := fun e =>
    (contDiffAt_bondFn (hmem e)).comp w₀ (proj e).contDiff.contDiffAt
  have hcomp : ∀ e : Bond R, iteratedFDeriv ℝ m (bondFn ∘ proj e) w₀ =
      (iteratedFDeriv ℝ m bondFn (proj e w₀)).compContinuousLinearMap fun _ => proj e := by
    intro e
    have hpre : IsOpen (proj (n := n) e ⁻¹' nonzeroPairs n) :=
      isOpen_nonzeroPairs.preimage (proj e).continuous
    have hf : ContDiffOn ℝ (m : ℕ) bondFn (nonzeroPairs n) := fun p hp =>
      (contDiffAt_bondFn hp).contDiffWithinAt
    have := (proj e).iteratedFDerivWithin_comp_right hf isOpen_nonzeroPairs.uniqueDiffOn
      hpre.uniqueDiffOn (hmem e) le_rfl
    rwa [iteratedFDerivWithin_of_isOpen m hpre (hmem e),
      iteratedFDerivWithin_of_isOpen m isOpen_nonzeroPairs (hmem e)] at this
  have hsum : iteratedFDeriv ℝ m (fun w => ∑ e : Bond R, (bondFn ∘ proj e) w) w₀ =
      ∑ e : Bond R, iteratedFDeriv ℝ m (bondFn ∘ proj e) w₀ := by
    rw [show (fun w => ∑ e : Bond R, (bondFn ∘ proj (n := n) e) w) =
      ∑ e : Bond R, bondFn ∘ proj e from funext fun w => (Finset.sum_apply w _ _).symm]
    have := iteratedFDerivWithin_sum_apply (𝕜 := ℝ) (i := m) (u := Finset.univ)
      (f := fun e : Bond R => bondFn ∘ proj (n := n) e) (x := w₀) uniqueDiffOn_univ
      (Set.mem_univ _) fun e _ => (hsmooth e).contDiffWithinAt
    simpa only [iteratedFDerivWithin_univ] using this
  change iteratedFDeriv ℝ m (normalizedExtension (d.energy ∘ splitState)) w₀
    (fun j => Pi.single (I j) (v j)) = _
  rw [(hext.iteratedFDeriv ℝ m).eq_of_nhds, hsum, sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hcomp]
  rfl

private theorem incoming_of_bound (h : InitialStep d t) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ m ≤ 9, ∀ a c : Amb n, ‖a‖ = 1 → ‖c‖ = 1 → ‖iteratedFDeriv ℝ m bondFn (a, c)‖ ≤ M)
    (hb : 1 ≤ d.b) (hbM : 24 * M ≤ d.b) {C : ℝ} {P : ℕ} (hC : 1 ≤ C) (hP : 1 ≤ P) :
    Hist.Incoming d C P 1 1 := by
  have hb0 : d.b ≠ 0 := by positivity
  have hblock : d.block = id := h.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hbig : d.b ≤ C * d.b ^ P :=
    (le_self_pow₀ hb (by omega)).trans (le_mul_of_one_le_left (by positivity) hC)
  have hexp : d.b / 3 ≤ d.b * Real.exp (-1) := by
    have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
    calc d.b / 3 = d.b * (1 / 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hjet : ∀ (r : State (Site R R) Empty n) (m : ℕ) (I : Fin m → Site R R ⊕ Empty)
      (v : Fin m → Amb n), admissibleJet I → (∀ j, ‖v j‖ ≤ 1) →
      |jointJet d.energy r I v| ≤ 4 * M := by
    intro r m I v hI hv
    have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
    rw [jointJet_eq h hb0]
    exact abs_sum_term_le hM0 (hM m hm9) hI.1 r I hv
  refine ⟨fun r _ m I v hI hv => ?_, fun r _ r' _ m I v hI hv i l _ hagree => ?_,
    fun A s hs r₀ _ r₁ _ r₀' _ r₁' _ h01 h01' h0 h1 => ?_⟩
  · by_cases hc : ∃ e : Bond R, Covers e I
    · obtain ⟨e, he⟩ := hc
      have hends : ∀ j, ∃ y, (y = e.1 ∨ y = e.tip) ∧ d.blockOf (I j) = y := by
        intro j
        rcases he j with hj | hj
        · exact ⟨e.1, Or.inl rfl, by rw [hj]; exact congrFun hblock _⟩
        · exact ⟨e.tip, Or.inr rfl, by rw [hj]; exact congrFun hblock _⟩
      have hdiam : diameter (d.blockOf ∘ I) ≤ 1 := by
        refine ciSup_le' fun j => ciSup_le' fun k => ?_
        obtain ⟨y, hy, hjy⟩ := hends j
        obtain ⟨z, hz, hkz⟩ := hends k
        rw [Function.comp_apply, Function.comp_apply, hjy, hkz]
        exact siteDist_ends e hy hz
      have h1 : (diameter (d.blockOf ∘ I) : ℝ) ≤ 1 := by exact_mod_cast hdiam
      have h2 : Real.exp (-1) ≤ Real.exp (-1 * diameter (d.blockOf ∘ I)) :=
        Real.exp_le_exp.2 (by linarith)
      calc |jointJet d.energy r I v| ≤ 4 * M := hjet r m I v hI hv
        _ ≤ d.b / 3 := by linarith
        _ ≤ d.b * Real.exp (-1) := hexp
        _ ≤ C * d.b ^ P * Real.exp (-1 * diameter (d.blockOf ∘ I)) :=
          mul_le_mul hbig h2 (Real.exp_pos _).le (by positivity)
    · rw [jointJet_eq h hb0, Finset.sum_eq_zero fun e _ => term_eq_zero r v fun he => hc ⟨e, he⟩,
        abs_zero]
      positivity
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      refine (abs_sub _ _).trans (le_trans ?_ hbig)
      linarith [hjet r m I v hI hv, hjet r' m I v hI hv]
    · have hzero : jointJet d.energy r I v - jointJet d.energy r' I v = 0 := by
        rw [jointJet_eq h hb0, jointJet_eq h hb0, sub_eq_zero]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : Covers e I
        · have hnear : ∀ z, (z = e.1 ∨ z = e.tip) → r.1 z = r'.1 z := by
            intro z hz
            have hz' : d.blockOf (Sum.inl z) = z := congrFun hblock z
            refine hagree (Sum.inl z) ?_
            rw [hz', JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist]
            refine (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (le_trans ?_ hl)
            rcases he i with hi | hi
            · rw [hi, show d.blockOf (Sum.inl e.1) = e.1 from congrFun hblock _]
              exact siteDist_ends e hz (Or.inl rfl)
            · rw [hi, show d.blockOf (Sum.inl e.tip) = e.tip from congrFun hblock _]
              exact siteDist_ends e hz (Or.inr rfl)
          unfold term
          rw [hnear _ (Or.inl rfl), hnear _ (Or.inr rfl)]
        · rw [term_eq_zero r v he, term_eq_zero r' v he]
      rw [hzero, abs_zero]
      positivity
  · have hzero : (d.energy r₁ - d.energy r₀) - (d.energy r₁' - d.energy r₀') = 0 := by
      simp only [energy_eq h hb0, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hz : ∀ z : Site R R, d.blockOf (Sum.inl z) = z := congrFun hblock
      by_cases he : e.1 ∈ A ∨ e.tip ∈ A
      · have hnear : ∀ z, (z = e.1 ∨ z = e.tip) → r₀.1 z = r₀'.1 z ∧ r₁.1 z = r₁'.1 z := by
          intro z hz'
          have hmem : z ∈ Compact.neighbourhood A s := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rcases he with he | he
            · exact ⟨_, he, (siteDist_ends e hz' (Or.inl rfl)).trans hs⟩
            · exact ⟨_, he, (siteDist_ends e hz' (Or.inr rfl)).trans hs⟩
          have hmem' : d.blockOf (Sum.inl z) ∈ Compact.neighbourhood A s := by rwa [hz]
          exact ⟨h0 (Sum.inl z) hmem', h1 (Sum.inl z) hmem'⟩
        obtain ⟨ha, hb'⟩ := hnear _ (Or.inl rfl)
        obtain ⟨hc, hd⟩ := hnear _ (Or.inr rfl)
        rw [ha, hb', hc, hd, sub_self]
      · rw [not_or] at he
        have hfar : ∀ z, z ∉ A → d.blockOf (Sum.inl z) ∈ Finset.univ \ A := fun z h => by
          rw [hz]
          exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩
        have ha : r₀.1 e.1 = r₁.1 e.1 := h01 (Sum.inl e.1) (hfar _ he.1)
        have hc : r₀.1 e.tip = r₁.1 e.tip := h01 (Sum.inl e.tip) (hfar _ he.2)
        have ha' : r₀'.1 e.1 = r₁'.1 e.1 := h01' (Sum.inl e.1) (hfar _ he.1)
        have hc' : r₀'.1 e.tip = r₁'.1 e.tip := h01' (Sum.inl e.tip) (hfar _ he.2)
        rw [ha, hc, ha', hc', sub_self, sub_self, sub_self]
    rw [hzero, abs_zero]
    positivity

end

/-- The first change satisfies `Incoming` at rate one, for every constant `C ≥ 1` and power
`P ≥ 1`, at large strength. -/
theorem initial_incoming (n : ℕ) : ∃ b₁ : ℝ, 1 ≤ b₁ ∧
    ∀ (R : ℕ) [NeZero R] [LinearOrder (InitialLabel R)]
      (d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n) (t : Tests),
      InitialStep d t → b₁ ≤ d.b → ∀ (C : ℝ) (P : ℕ), 1 ≤ C → 1 ≤ P →
        Hist.Incoming d C P 1 1 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound n
  refine ⟨max 1 (24 * M), le_max_left _ _, ?_⟩
  intro R _ _ d t h hb C P hC hP
  exact incoming_of_bound h hM0 hM ((le_max_left _ _).trans hb) ((le_max_right _ _).trans hb) hC hP

end SigmaModel.DelInitialRecovery
