module

public import SigmaModel.Proofs.Stiff.Convexity.RegularJets
public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# The history term of the modified potential

P2:L2487–2489, L2559–2562. The logarithm of the history partition of the actual spins has
exponentially small first derivatives and site blocks.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Filter Set SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology

variable {g : Grid} {d : ℕ}

namespace Setup

variable (S : Setup g d)

/-- The logarithm of the history partition in ambient fine variables. -/
@[expose] noncomputable def logZ (v : g.X → Amb (d+1)) : ℝ :=
  Real.log (normalizedExtension (fun q => S.D.Z (q, S.V)) v)

/-- The spin map of one site of this field. -/
@[expose] noncomputable def spinSite (x : g.X) : Amb d → Amb (d+1) :=
  siteSpin S.D.trunc S.D.tests.τ (S.D.pred S.V x) (S.e x).toContinuousLinearMap

/-- All spins as functions of the coordinates. -/
@[expose] noncomputable def spins (z : EuclidCoords g.X d) : g.X → Amb (d+1) :=
  fun x => S.spinSite x (siteL x z)

theorem q_eq_spins (z : EuclidCoords g.X d) : S.D.q S.V S.E z = S.spins z := rfl

private def joint (v : g.X → Amb (d+1)) : g.X ⊕ g.Y → Amb (d+1) := Sum.elim v S.base

private noncomputable def inlL :
    (g.X → Amb (d+1)) →L[ℝ] (g.X ⊕ g.Y → Amb (d+1)) :=
  ContinuousLinearMap.pi fun c =>
    Sum.elim (fun x => ContinuousLinearMap.proj x) (fun _ => 0) c

private def offset : g.X ⊕ g.Y → Amb (d+1) := Sum.elim (fun _ => 0) S.base

private theorem joint_affine (v : g.X → Amb (d+1)) :
    joint S v = offset S + inlL v := by
  funext c
  cases c <;> simp [joint, inlL, offset]

private theorem inlL_single (x : g.X) (a : Amb (d+1)) :
    (inlL (g := g) (d := d)) (Pi.single x a) = Pi.single (Sum.inl x) a := by
  funext c
  cases c with
  | inl y =>
    change (Pi.single x a : g.X → Amb (d+1)) y =
      (Pi.single (Sum.inl x) a : g.X ⊕ g.Y → Amb (d+1)) (Sum.inl y)
    by_cases h : y = x
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e => h (Sum.inl.inj e))]
  | inr Y => simp [inlL]

variable {Ch ch vh : ℝ}

private noncomputable def jointZ : (g.X ⊕ g.Y → Amb (d+1)) → ℝ :=
  normalizedExtension fun r : Config (g.X ⊕ g.Y) (d+1) => S.D.Z (splitState r)

/-- The joint logarithm is smooth at a fine field of the history domain. -/
private theorem joint_smooth (hH : S.D.HistoryControl Ch ch vh)
    (hV : S.V ∈ chart (2*S.D.tests.τ)) (q : Config g.X (d+1)) (hq : q ∈ chart S.D.tests.τ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Real.log (jointZ S w))
        (joint S fun x => (q x : Amb (d+1))) ∧
      (fun v => S.logZ v) =ᶠ[𝓝 fun x => (q x : Amb (d+1))]
        fun v => Real.log (jointZ S (joint S v)) := by
  obtain ⟨_, hsm, hpos, _, _⟩ := hH
  have hdom : (q, S.V) ∈ S.D.HistoryDomain := by
    refine ⟨hq, fun b => (hV b).trans ?_⟩
    have := S.tau_pos
    linarith
  set r := joinState (q, S.V) with hr
  have hsplit : splitState r = (q, S.V) := rfl
  have hw : joint S (fun x => (q x : Amb (d+1))) = fun c => (r c : Amb (d+1)) := by
    funext c
    cases c <;> rfl
  have hopen : IsOpen (splitState ⁻¹' S.D.HistoryDomain :
      Set (Config (g.X ⊕ g.Y) (d+1))) := by
    refine IsOpen.preimage ?_ ((CompactMinimumTools.isOpen_chart _).prod
      (CompactMinimumTools.isOpen_chart _))
    exact (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
      (continuous_pi fun x => continuous_apply (Sum.inr x))
  have hmem : (fun c => (r c : Amb (d+1))) ∈
      ambientChart (splitState ⁻¹' S.D.HistoryDomain) := by
    refine ⟨fun c => ne_zero_of_mem_unit_sphere (r c), ?_⟩
    simp only [CompactLocalCentres.unitSpin_coe]
    exact hdom
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (fun r => S.D.Z (splitState r)))
      (fun c => (r c : Amb (d+1))) :=
    hsm.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ hopen).mem_nhds hmem)
  have h2 : normalizedExtension (fun r => S.D.Z (splitState r))
      (fun c => (r c : Amb (d+1))) ≠ 0 := by
    rw [CompactLocalCentres.normalizedExtension_coe, hsplit]
    exact (hpos _ hdom).ne'
  refine ⟨?_, ?_⟩
  · rw [hw]
    exact ContDiffAt.log h1 h2
  · have hne : ∀ᶠ v in 𝓝 (fun x => (q x : Amb (d+1))), ∀ x : g.X,
        (v : g.X → Amb (d+1)) x ≠ 0 := by
      rw [eventually_all]
      intro x
      exact (continuous_apply x).continuousAt.eventually_ne (ne_zero_of_mem_unit_sphere (q x))
    filter_upwards [hne] with v hv
    have hv' : ∀ c, joint S v c ≠ 0 := by
      intro c
      cases c with
      | inl x => exact hv x
      | inr Y => exact ne_zero_of_mem_unit_sphere (S.V Y)
    unfold logZ jointZ normalizedExtension
    rw [dite_eq_left hv, dite_eq_left hv']
    have he : splitState (X := g.X) (Y := g.Y) (fun c => unitSpin (joint S v c) (hv' c)) =
        ((fun x => unitSpin (v x) (hv x)), S.V) := by
      have h2 : (fun Y => unitSpin (joint S v (Sum.inr Y)) (hv' (Sum.inr Y))) = S.V :=
        funext fun Y => CompactLocalCentres.unitSpin_coe (S.V Y) (hv' (Sum.inr Y))
      exact congrArg (Prod.mk fun x => unitSpin (v x) (hv x)) h2
    exact congrArg (fun r => Real.log (S.D.Z r)) he.symm

theorem logZ_contDiffAt (hH : S.D.HistoryControl Ch ch vh)
    (hV : S.V ∈ chart (2*S.D.tests.τ)) (q : Config g.X (d+1)) (hq : q ∈ chart S.D.tests.τ) :
    ContDiffAt ℝ (⊤ : ℕ∞) S.logZ (fun x => (q x : Amb (d+1))) := by
  obtain ⟨h1, h2⟩ := S.joint_smooth hH hV q hq
  have ha : ContDiff ℝ (⊤ : ℕ∞) (joint S) := by
    rw [show joint S = fun v => offset S + inlL v from funext (joint_affine S)]
    exact contDiff_const.add inlL.contDiff
  exact (h1.comp (fun x => (q x : Amb (d+1))) ha.contDiffAt).congr_of_eventuallyEq h2

/-- The derivatives of the history logarithm at one site and at two sites. -/
theorem logZ_bounds (hH : S.D.HistoryControl Ch ch vh) (hCh : 0 ≤ Ch) (hvh : 0 ≤ vh)
    (hV : S.V ∈ chart (2*S.D.tests.τ)) (q : Config g.X (d+1)) (hq : q ∈ chart S.D.tests.τ) :
    (∀ x (a : Amb (d+1)), ‖a‖ ≤ 1 →
      |fderiv ℝ S.logZ (fun x => (q x : Amb (d+1))) (Pi.single x a)| ≤
        Ch * Real.exp (-ch * S.D.b)) ∧
    ∀ x y (a c : Amb (d+1)), ‖a‖ ≤ 1 → ‖c‖ ≤ 1 →
      |fderiv ℝ (fderiv ℝ S.logZ) (fun x => (q x : Amb (d+1))) (Pi.single x a)
          (Pi.single y c)| ≤
        Ch * Real.exp (-ch * S.D.b) * Real.exp (-vh * siteDist (g.index x) (g.index y)) := by
  obtain ⟨h1, h2⟩ := S.joint_smooth hH hV q hq
  set G : (g.X ⊕ g.Y → Amb (d+1)) → ℝ := fun w => Real.log (jointZ S w) with hG
  set v₀ : g.X → Amb (d+1) := fun x => (q x : Amb (d+1)) with hv₀
  set r := (q, S.V) with hr
  have hdom : r ∈ S.D.HistoryDomain := by
    refine ⟨hq, fun b => (hV b).trans ?_⟩
    have := S.tau_pos
    linarith
  have hw : (fun c => (joinState r c : Amb (d+1))) = joint S v₀ := by
    funext c
    cases c <;> rfl
  have hlog : normalizedExtension ((fun r => Real.log (S.D.Z r)) ∘ splitState) = G := by
    funext w
    unfold G jointZ normalizedExtension
    split_ifs with h
    · rfl
    · rw [Real.log_zero]
  have hjet : ∀ (m : ℕ) (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb (d+1)),
      Hist.admissibleJet I → (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ m G (joint S v₀) (fun j => Pi.single (I j) (v j))| ≤
        Ch * Real.exp (-ch * S.D.b - vh * diameter (blockLabel g ∘ I)) := by
    intro m I v hI hv
    have h := (hH.2.2.2.2 r hdom m I v hI hv).1
    unfold Hist.jointJet jet at h
    rw [hlog, hw] at h
    exact h
  have hG2 : ContDiffAt ℝ 2 G (offset S + inlL v₀) := by
    rw [← joint_affine]
    exact h1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hev : S.logZ =ᶠ[𝓝 v₀] fun v => G (offset S + inlL v) := by
    refine h2.trans (.of_forall fun v => ?_)
    change G (joint S v) = G _
    rw [joint_affine]
  constructor
  · intro x a ha
    have hd : fderiv ℝ S.logZ v₀ (Pi.single x a) =
        fderiv ℝ G (joint S v₀) (Pi.single (Sum.inl x) a) := by
      rw [hev.fderiv_eq, fderiv_comp_affine inlL _ (hG2.differentiableAt (by simp)),
        inlL_single, joint_affine]
    have h := hjet 1 ![Sum.inl x] ![a] ⟨le_rfl, Or.inl (by norm_num)⟩
      (fun j => by fin_cases j; simpa using ha)
    rw [iteratedFDeriv_one_apply] at h
    rw [hd]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCh)
    exact sub_le_self _ (mul_nonneg hvh (Nat.cast_nonneg _))
  · intro x y a c ha hc
    have hd : fderiv ℝ (fderiv ℝ S.logZ) v₀ (Pi.single x a) (Pi.single y c) =
        fderiv ℝ (fderiv ℝ G) (joint S v₀) (Pi.single (Sum.inl x) a)
          (Pi.single (Sum.inl y) c) := by
      rw [hev.fderiv.fderiv_eq, fderiv2_comp_affine inlL _ hG2, inlL_single, inlL_single,
        joint_affine]
    have h := hjet 2 ![Sum.inl x, Sum.inl y] ![a, c] ⟨by norm_num, Or.inl (by norm_num)⟩
      (fun j => by fin_cases j <;> simpa)
    rw [iteratedFDeriv_two_apply] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    rw [hd]
    refine h.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCh
    have hdist : siteDist (g.index x) (g.index y) ≤
        diameter (blockLabel g ∘ ![Sum.inl x, Sum.inl y]) :=
      CompactLocalCentres.siteDist_le_diameter
        (blockLabel g ∘ ![(Sum.inl x : g.X ⊕ g.Y), Sum.inl y]) 0 1
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hdist) hvh
    linarith

theorem spins_contDiff : ContDiff ℝ (⊤ : ℕ∞) S.spins :=
  contDiff_pi.mpr fun x =>
    (siteSpin_contDiff _ S.tau_pos S.tau_lt _ _).comp (siteL x).contDiff

theorem spins_config (z : EuclidCoords g.X d) :
    ∃ q : Config g.X (d+1), q ∈ chart S.D.tests.τ ∧ S.spins z = fun x => (q x : Amb (d+1)) := by
  obtain ⟨q, hq, hc, _⟩ := S.domain z
  exact ⟨q, hc, funext fun x => (hq x).symm⟩

private theorem fderiv_spins (z h : EuclidCoords g.X d) (x : g.X) :
    fderiv ℝ S.spins z h x = fderiv ℝ (S.spinSite x) (siteL x z) (siteL x h) := by
  have h2 : ContDiff ℝ 2 (S.spinSite x) :=
    (siteSpin_contDiff _ S.tau_pos S.tau_lt _ _).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have h1 := fderiv_comp_affine (f := S.spinSite x) (siteL x) 0 (x := z)
    (h2.differentiable (by simp) _) h
  simp only [zero_add] at h1
  rw [← h1]
  change _ = fderiv ℝ (fun z => S.spins z x) z h
  rw [fderiv_apply (S.spins_contDiff.differentiable (by simp) z)]
  rfl

private theorem fderiv2_spins (z h k : EuclidCoords g.X d) (x : g.X) :
    fderiv ℝ (fderiv ℝ S.spins) z h k x =
      fderiv ℝ (fderiv ℝ (S.spinSite x)) (siteL x z) (siteL x h) (siteL x k) := by
  have h2 : ContDiff ℝ 2 (S.spinSite x) :=
    (siteSpin_contDiff _ S.tau_pos S.tau_lt _ _).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hs : ContDiff ℝ 2 S.spins :=
    S.spins_contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have h1 := fderiv2_comp_affine (f := S.spinSite x) (siteL x) 0 (x := z) h2.contDiffAt h k
  simp only [zero_add] at h1
  rw [← h1]
  let P : (g.X → Amb (d+1)) →L[ℝ] Amb (d+1) := ContinuousLinearMap.proj x
  have h3 := fderiv2_comp (f := P) (Q := S.spins) (x := z) P.contDiff.contDiffAt hs.contDiffAt h k
  have h4 : fderiv ℝ P = fun _ => P := funext fun w => P.fderiv
  rw [h4] at h3
  simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_add] at h3
  exact h3.symm

theorem fderiv_spins_insL (z : EuclidCoords g.X d) (x : g.X) (w : Amb d) :
    fderiv ℝ S.spins z (insL x w) = Pi.single x (fderiv ℝ (S.spinSite x) (siteL x z) w) := by
  funext y
  rw [fderiv_spins, siteL_insL]
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right h, map_zero, Pi.single_eq_of_ne h]

theorem fderiv2_spins_insL (z : EuclidCoords g.X d) (x y : g.X) (v w : Amb d) :
    fderiv ℝ (fderiv ℝ S.spins) z (insL x v) (insL y w) =
      if x = y then Pi.single x (fderiv ℝ (fderiv ℝ (S.spinSite x)) (siteL x z) v w)
      else 0 := by
  funext c
  rw [fderiv2_spins, siteL_insL, siteL_insL]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    by_cases h : c = x
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right h, map_zero, Pi.single_eq_of_ne h]
  · rw [ite_eq_right hxy]
    by_cases h : c = x
    · subst h
      rw [ite_eq_right hxy, map_zero]
      rfl
    · rw [ite_eq_right h, map_zero]
      rfl

/-- The history term as a function of the coordinates. -/
@[expose] noncomputable def hist (z : EuclidCoords g.X d) : ℝ := S.logZ (S.spins z)

theorem hist_jets (hH : S.D.HistoryControl Ch ch vh) (hV : S.V ∈ chart (2*S.D.tests.τ)) :
    Bg.HasPolynomialJets S.hist := by
  let f : (g.X → Amb d) → ℝ := fun u => S.logZ fun x =>
    Real.sqrt (1 - ‖u x‖ ^ 2) • S.D.pred S.V x + S.e x (u x)
  have h : S.hist = f ∘ S.cutMap := rfl
  rw [h]
  refine S.polynomialJets_cut fun z => ?_
  obtain ⟨q, hq, hs⟩ := S.spins_config z
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : g.X → Amb d => fun x =>
      Real.sqrt (1 - ‖u x‖ ^ 2) • S.D.pred S.V x + S.e x (u x)) (S.cutMap z) := by
    refine contDiffAt_pi.mpr fun x => ?_
    have hw : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : g.X → Amb d => u x) (S.cutMap z) :=
      contDiffAt_apply ℝ (Amb d) x (S.cutMap z)
    have hu : 1 - ‖S.cutMap z x‖ ^ 2 ≠ 0 :=
      (one_sub_cut_pos _ S.tau_pos S.tau_lt (siteL x z)).ne'
    exact (((contDiffAt_const.sub (hw.norm_sq ℝ)).sqrt hu).smul contDiffAt_const).add
      ((S.e x).toContinuousLinearMap.contDiff.contDiffAt.comp (S.cutMap z) hw)
  refine ContDiffAt.comp (g := S.logZ) (f := fun u : g.X → Amb d => fun x =>
    Real.sqrt (1 - ‖u x‖ ^ 2) • S.D.pred S.V x + S.e x (u x)) (S.cutMap z) ?_ h1
  change ContDiffAt ℝ (⊤ : ℕ∞) S.logZ (S.spins z)
  rw [hs]
  exact S.logZ_contDiffAt hH hV q hq

/-- First derivatives and site blocks of the history term. -/
theorem hist_bounds (hH : S.D.HistoryControl Ch ch vh) (hCh : 0 ≤ Ch) (hvh : 0 ≤ vh)
    (hV : S.V ∈ chart (2*S.D.tests.τ)) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK : ∀ x z v w, ‖fderiv ℝ (S.spinSite x) z v‖ ≤ K₁ * ‖v‖ ∧
      ‖fderiv ℝ (fderiv ℝ (S.spinSite x)) z v w‖ ≤ K₂ * ‖v‖ * ‖w‖)
    (z : EuclidCoords g.X d) :
    (∀ x (w : Amb d), |fderiv ℝ S.hist z (insL x w)| ≤
      Ch * Real.exp (-ch * S.D.b) * K₁ * ‖w‖) ∧
    ∀ x y (v w : Amb d), |fderiv ℝ (fderiv ℝ S.hist) z (insL x v) (insL y w)| ≤
      Ch * Real.exp (-ch * S.D.b) * (K₁^2 + K₂) *
        Real.exp (-vh * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖w‖ := by
  obtain ⟨q, hq, hs⟩ := S.spins_config z
  set ε := Ch * Real.exp (-ch * S.D.b) with hε
  have hε0 : 0 ≤ ε := mul_nonneg hCh (Real.exp_pos _).le
  have hlog : ContDiffAt ℝ 2 S.logZ (S.spins z) := by
    rw [hs]
    exact (S.logZ_contDiffAt hH hV q hq).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨b1, b2⟩ := S.logZ_bounds hH hCh hvh hV q hq
  rw [← hs] at b1 b2
  have hsp : ContDiff ℝ 2 S.spins :=
    S.spins_contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have c1 : ∀ x (a : Amb (d+1)), |fderiv ℝ S.logZ (S.spins z) (Pi.single x a)| ≤ ε * ‖a‖ := by
    intro x a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have h := b1 x (‖a‖⁻¹ • a) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    rw [Pi.single_smul, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h
    rwa [inv_mul_le_iff₀ (norm_pos_iff.mpr ha), mul_comm] at h
  have c2 : ∀ x y (a c : Amb (d+1)),
      |fderiv ℝ (fderiv ℝ S.logZ) (S.spins z) (Pi.single x a) (Pi.single y c)| ≤
        ε * Real.exp (-vh * siteDist (g.index x) (g.index y)) * ‖a‖ * ‖c‖ := by
    intro x y a c
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have h := b2 x y (‖a‖⁻¹ • a) (‖c‖⁻¹ • c)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm])
    rw [Pi.single_smul, Pi.single_smul, map_smul, map_smul] at h
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_norm] at h
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hc), inv_mul_le_iff₀ (norm_pos_iff.mpr ha)] at h
    refine h.trans_eq ?_
    ring
  have hd : fderiv ℝ S.hist z = (fderiv ℝ S.logZ (S.spins z)).comp (fderiv ℝ S.spins z) :=
    fderiv_comp z (hlog.differentiableAt (by simp)) (hsp.differentiable (by simp) z)
  constructor
  · intro x w
    rw [hd]
    change |fderiv ℝ S.logZ (S.spins z) (fderiv ℝ S.spins z (insL x w))| ≤ _
    rw [fderiv_spins_insL]
    refine (c1 _ _).trans ?_
    rw [mul_assoc ε]
    exact mul_le_mul_of_nonneg_left (hK x (siteL x z) w w).1 hε0
  · intro x y v w
    have h2 := fderiv2_comp (f := S.logZ) (Q := S.spins) (x := z) hlog hsp.contDiffAt
      (insL x v) (insL y w)
    change fderiv ℝ (fderiv ℝ (S.logZ ∘ S.spins)) z (insL x v) (insL y w) = _ at h2
    change |fderiv ℝ (fderiv ℝ (S.logZ ∘ S.spins)) z (insL x v) (insL y w)| ≤ _
    rw [h2, fderiv_spins_insL, fderiv_spins_insL, fderiv2_spins_insL]
    have t1 : |fderiv ℝ (fderiv ℝ S.logZ) (S.spins z)
          (Pi.single x (fderiv ℝ (S.spinSite x) (siteL x z) v))
          (Pi.single y (fderiv ℝ (S.spinSite y) (siteL y z) w))| ≤
        ε * Real.exp (-vh * siteDist (g.index x) (g.index y)) * K₁^2 * ‖v‖ * ‖w‖ := by
      refine (c2 _ _ _ _).trans ?_
      have a1 := (hK x (siteL x z) v v).1
      have a2 := (hK y (siteL y z) w w).1
      have h0 : 0 ≤ ε * Real.exp (-vh * siteDist (g.index x) (g.index y)) :=
        mul_nonneg hε0 (Real.exp_pos _).le
      refine (mul_le_mul (mul_le_mul_of_nonneg_left a1 h0) a2 (norm_nonneg _)
        (mul_nonneg h0 (mul_nonneg hK₁ (norm_nonneg _)))).trans_eq ?_
      ring
    have t2 : |fderiv ℝ S.logZ (S.spins z) (if x = y then
          Pi.single x (fderiv ℝ (fderiv ℝ (S.spinSite x)) (siteL x z) v w) else 0)| ≤
        ε * Real.exp (-vh * siteDist (g.index x) (g.index y)) * K₂ * ‖v‖ * ‖w‖ := by
      split_ifs with h
      · subst h
        have h0 : siteDist (g.index x) (g.index x) = 0 := by simp [siteDist]
        rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        refine (c1 _ _).trans ?_
        rw [mul_assoc (ε * K₂), mul_assoc ε]
        refine mul_le_mul_of_nonneg_left ?_ hε0
        rw [← mul_assoc]
        exact (hK x (siteL x z) v w).2
      · rw [map_zero, abs_zero]
        have := (Real.exp_pos (-vh * siteDist (g.index x) (g.index y))).le
        positivity
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq ?_)
    ring

end Setup

end SigmaModel.ConditionalConvexity
