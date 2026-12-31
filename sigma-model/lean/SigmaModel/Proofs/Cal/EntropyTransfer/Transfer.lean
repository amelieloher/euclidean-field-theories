module

public import SigmaModel.Statements.Cal.Entropy
public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Statements.Cal.EntropySteps
public import SigmaModel.Proofs.Cal.EntropyTransfer.Forward
public import SigmaModel.Proofs.Cal.EntropyTransfer.Reverse
public import SigmaModel.Proofs.Cal.EntropyTransfer.Bounds

/-!
# `CalEntropyTransfer`, P2:L4795–4801, L4815
The forward directions use the local kernels of the restricted coupling `CalRestrictedForward`.
The reverse directions restore the reference kernel by the entropy estimate `CalEntropyReverse`
and replace it by a kernel of the doubled input window by the posterior locality
`CalPosteriorStep`. The visited data kept in each window are carried along in both.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

namespace CalEntropyTransfer

open Compact Stiff Cal CalRestrictedCoupling

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Reference D true}

/-- The terminal reverse kernel is the appended one at the last level, on its support. -/
theorem terminal_eq_appendReverse (hE : E.Valid r) (V : Level s true (Fin.last s.J))
    (hV : V ∈ outputSupport s true (Fin.last s.J) r.a₂ r.cut) :
    E.reverse.terminal V = E.appendReverse (Fin.last s.J) V := by
  have hrev := hE.2.2.2.2.1
  have h1 := hrev.2.2.1 (Fin.last s.J) V hV
  have h2 := hrev.2.2.2 V hV
  have hlast : E.appended (Fin.last s.J) = D.terminal true := hE.2.1.1
  rw [h1, h2, ← hlast]

/-- Almost everywhere the output of a reverse step on a window is a kernel of the doubled input
window, P2:L4795. -/
theorem reverse_local {C c : ℝ} {P : ℕ}
    (hpost : ∀ u : ReverseStep s, letI := s.levelNeZero hs true u.source
      ∀ (A : Finset (s.LevelSite true u.source)), A.Nonempty →
      ∀ f : Level s true u.target → ℝ, Measurable f → (∀ q, |f q| ≤ 1) →
      (∀ q q', Set.EqOn q q' (descendants s hs true u.target u.source A) → f q = f q') →
      ∀ V V', V ∈ u.support D r true → V' ∈ u.support D r true →
        ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
          |(∫ q, f q ∂u.kernel E V) - ∫ q, f q ∂u.kernel E V'| ≤
            C * (D.b u.source.val)^P * (1+(A.card : ℝ))^P * Real.exp (-c*radius))
    (hE : E.Valid r) (tr : Transition s) (htr : ¬ tr.isForward)
    (A : Finset (s.LevelSite true tr.target)) (hA : A.Nonempty) (radius : ℕ) {δ : ℝ}
    (hδ : C * (D.b tr.source.val)^P *
      (1+((A.image (Cal.ancestor s true tr.target tr.source)).card : ℝ))^P *
        Real.exp (-c*(2*radius : ℕ)) ≤ δ) :
    ∃ κ : Kernel (Config (tr.inputWindow hs true A (2*radius)) s.n) (Config A s.n),
      IsMarkovKernel κ ∧ ∀ᵐ v ∂E.P.map (tr.input E),
        Bg.tv ((tr.kernel E v).map (restrictField A))
          (κ (restrictField _ v)) ≤ ENNReal.ofReal δ := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have : Nonempty (Sph s.n) := nonempty_spin hs
  have : NeZero (s.sideAt true tr.source) := s.levelNeZero hs true tr.source
  have hin := measurable_transitionInput hE tr
  have := isProbabilityMeasure_map' E.P hin
  have hKm := isMarkov_transitionKernel hE tr
  have hres : Measurable (restrictField A : Level s true tr.target → Config A s.n) :=
    measurable_restrictField A
  have : IsMarkovKernel ((tr.kernel E).map (restrictField A)) :=
    Kernel.IsMarkovKernel.map _ hres
  have key : ∀ F : Set (Level s true tr.source), MeasurableSet F →
      (E.P.map (tr.input E)) Fᶜ = 0 → tr.coarse = tr.source →
      (∀ V ∈ F, ∀ V' ∈ F, Set.EqOn V V' (Compact.neighbourhood
          (A.image (Cal.ancestor s true tr.target tr.source)) (2*radius)) →
        Bg.tv ((tr.kernel E V).map (restrictField A)) ((tr.kernel E V').map (restrictField A)) ≤
          ENNReal.ofReal δ) →
      ∃ κ : Kernel (Config (tr.inputWindow hs true A (2*radius)) s.n) (Config A s.n),
        IsMarkovKernel κ ∧ ∀ᵐ v ∂E.P.map (tr.input E),
          Bg.tv ((tr.kernel E v).map (restrictField A))
            (κ (restrictField _ v)) ≤ ENNReal.ofReal δ := by
    intro F hF h0 hc hloc
    obtain ⟨κ, hκ, h⟩ := exists_local_approx (E.P.map (tr.input E))
      (u := restrictField (tr.inputWindow hs true A (2*radius)))
      (measurable_restrictField _) ((tr.kernel E).map (restrictField A)) hF h0
      (δ := ENNReal.ofReal δ) (fun V hV V' hV' heq => by
        rw [Kernel.map_apply _ hres, Kernel.map_apply _ hres]
        exact hloc V hV V' hV' fun x hx => congrFun heq
          ⟨x, mem_inputWindow_of_coarse tr hc A _ x hx⟩)
    refine ⟨κ, hκ, h.mono fun v hv => ?_⟩
    rwa [Kernel.map_apply _ hres] at hv
  have hexp : ∀ u : ReverseStep s, letI := s.levelNeZero hs true u.source
      ∀ [IsMarkovKernel (u.kernel E)] (B : Finset (s.LevelSite true u.target)), B.Nonempty →
      ∀ (V V' : Level s true u.source), V ∈ u.support D r true → V' ∈ u.support D r true →
      Set.EqOn V V' (Compact.neighbourhood
        (B.image (Cal.ancestor s true u.target u.source)) (2*radius)) →
      Bg.tv ((u.kernel E V).map (restrictField B)) ((u.kernel E V').map (restrictField B)) ≤
        ENNReal.ofReal (C * (D.b u.source.val)^P *
          (1+((B.image (Cal.ancestor s true u.target u.source)).card : ℝ))^P *
          Real.exp (-c*(2*radius : ℕ))) := by
    intro u _ B hB V V' hV hV' heq
    have := s.levelNeZero hs true u.source
    exact posterior_window (hs := hs) (D := D) (r := r) (E := E) (C := C) (c := c) (P := P) u
      (hpost u) B hB (2*radius) hV hV' heq
  cases tr with
  | forward i => exact (htr trivial).elim
  | backward i =>
    have hM : IsMarkovKernel ((ReverseStep.kernel E (.inl (some i)))) := hKm
    have hF : MeasurableSet (levelSupport D r.t true i.succ) := by
      unfold levelSupport
      exact isClosed_closure.measurableSet
    refine key (levelSupport D r.t true i.succ) hF (hE.2.2.2.2.2.2.2.2.1 i.succ)
      (max_eq_left (Fin.castSucc_lt_succ (i := i)).le) fun V hV V' hV' heq => ?_
    exact (hexp (.inl (some i)) A hA V V' hV hV' heq).trans (ENNReal.ofReal_le_ofReal hδ)
  | append i undo =>
    cases undo with
    | false => exact (htr trivial).elim
    | true =>
      have hM : IsMarkovKernel ((ReverseStep.kernel E (.inr i))) := hKm
      have hF : MeasurableSet (outputSupport s true i r.a₂ r.cut) := by
        unfold outputSupport
        exact isClosed_closure.measurableSet
      refine key (outputSupport s true i r.a₂ r.cut) hF ?_ (max_self i)
        fun V hV V' hV' heq => ?_
      · exact (Measure.map_apply hin hF.compl).trans (output_passes hE i (fun d => d.2 i)
          ((measurable_pi_apply i).comp measurable_snd)
          (fun c => (draws_marginals E hE.2.2.2.1 hE.2.2.2.2.2.1 c).1 i))
      · exact (hexp (.inr i) A hA V V' hV hV' heq).trans (ENNReal.ofReal_le_ofReal hδ)
  | terminal undo =>
    cases undo with
    | false => exact (htr trivial).elim
    | true =>
      have hM : IsMarkovKernel ((ReverseStep.kernel E (.inr (Fin.last s.J)))) :=
        hE.2.2.2.1.2.2.2.2.1 (Fin.last s.J)
      have hF : MeasurableSet (outputSupport s true (Fin.last s.J) r.a₂ r.cut) := by
        unfold outputSupport
        exact isClosed_closure.measurableSet
      refine key (outputSupport s true (Fin.last s.J) r.a₂ r.cut) hF ?_ (max_self _)
        fun V hV V' hV' heq => ?_
      · exact (Measure.map_apply hin hF.compl).trans (output_passes hE (Fin.last s.J)
          (fun d => d.1) measurable_fst
          (fun c => (draws_marginals E hE.2.2.2.1 hE.2.2.2.2.2.1 c).2))
      · have h := (hexp (.inr (Fin.last s.J)) A hA V V' hV hV' heq).trans
          (ENNReal.ofReal_le_ofReal hδ)
        change Bg.tv ((E.reverse.terminal V).map (restrictField A))
          ((E.reverse.terminal V').map (restrictField A)) ≤ _
        rw [terminal_eq_appendReverse hE V hV, terminal_eq_appendReverse hE V' hV']
        exact h

private lemma map_comap_fst_apply {α β γ γ' : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace γ'] (K : Kernel α γ) {f : γ → γ'} (hf : Measurable f)
    (p : α × β) :
    ((K.comap (Prod.fst : α × β → α)
      (measurable_fst : Measurable (Prod.fst : α × β → α))).map f) p = (K.map f) p.1 := by
  rw [Kernel.map_apply _ hf, Kernel.map_apply _ hf, Kernel.comap_apply]

/-- The sum over the windows for a reverse transition. -/
theorem reverse_sum (hE : E.Valid r) (tr : Transition s) {m : ℕ}
    (A : Fin m → Finset (s.LevelSite true tr.target)) (radius : ℕ) {δ B Cr : ℝ} (hδ : 0 ≤ δ)
    (hlocal : ∀ a,
      ∃ κ : Kernel (Config (tr.inputWindow hs true (A a) (2*radius)) s.n) (Config (A a) s.n),
        IsMarkovKernel κ ∧ ∀ᵐ v ∂E.P.map (tr.input E),
          Bg.tv ((tr.kernel E v).map (restrictField (A a)))
            (κ (restrictField _ v)) ≤ ENNReal.ofReal δ)
    {Z : Type} [MeasurableSpace Z] {z : Run s true → Z} (hz : Measurable z)
    {Y : Fin m → Type*} [∀ a, MeasurableSpace (Y a)] (keep : ∀ a, Z → Y a)
    (hkeep : ∀ a, Measurable (keep a))
    (hpin : ∀ R : Measure (Run s true), IsProbabilityMeasure R → R ≪ E.P → klDiv R E.P ≠ ∞ →
      ∀ η : Kernel (Level s true tr.source × Z) (Level s true tr.target), IsMarkovKernel η →
      R.map (fun w => ((tr.input E w, z w), tr.result E w)) =
        R.map (fun w => (tr.input E w, z w)) ⊗ₘ η →
      (∀ a, Measurable fun p : Level s true tr.source × Z =>
        Bg.tv ((η.map (restrictField (A a))) p) (((tr.kernel E).map (restrictField (A a))) p.1)) ∧
      (∑ a : Fin m, ∫ p, (Bg.tv ((η.map (restrictField (A a))) p)
        (((tr.kernel E).map (restrictField (A a))) p.1)).toReal
          ∂R.map (fun w => (tr.input E w, z w))) / m ≤
        B + Real.sqrt (Cr * (klDiv R E.P).toReal / m))
    (hm : 0 < m)
    (T S : Measure (Run s true)) [IsProbabilityMeasure T] [IsProbabilityMeasure S]
    (hT : T ≪ E.P) (hS : S ≪ E.P) (hkT : klDiv T E.P ≠ ∞) (hkS : klDiv S E.P ≠ ∞) :
    let input := fun a w => (keep a (z w),
      restrictField (tr.inputWindow hs true (A a) (2*radius)) (tr.input E w))
    let output := fun a w => (keep a (z w), restrictField (A a) (tr.result E w))
    ∑ a, (Bg.tv (T.map (output a)) (S.map (output a))).toReal ≤
      ∑ a, (Bg.tv (T.map (input a)) (S.map (input a))).toReal +
        m * (B + Real.sqrt (Cr * (klDiv T E.P).toReal / m)) + m * δ +
        (m * (B + Real.sqrt (Cr * (klDiv S E.P).toReal / m)) + m * δ) := by
  intro input output
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hin := measurable_transitionInput hE tr
  have hout := measurable_transitionResult hE tr
  have hKm := isMarkov_transitionKernel hE tr
  have : Nonempty (Sph s.n) := nonempty_spin hs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  choose κ hκm hκ using hlocal
  have hinput : ∀ a, Measurable (input a) := fun a =>
    ((hkeep a).comp hz).prodMk ((measurable_restrictField _).comp hin)
  have houtput : ∀ a, Measurable (output a) := fun a =>
    ((hkeep a).comp hz).prodMk ((measurable_restrictField _).comp hout)
  have herr : ∀ R : Measure (Run s true), IsProbabilityMeasure R → R ≪ E.P →
      klDiv R E.P ≠ ∞ →
      ∑ a, (Bg.tv (R.map (output a)) (lift (κ a) ∘ₘ R.map (input a))).toReal ≤
        m * (B + Real.sqrt (Cr * (klDiv R E.P).toReal / m)) + m * δ := by
    intro R _ hR hkR
    have hvz : Measurable (fun w => (tr.input E w, z w)) := hin.prodMk hz
    have hall : Measurable (fun w => ((tr.input E w, z w), tr.result E w)) := hvz.prodMk hout
    have := isProbabilityMeasure_map' R hall
    obtain ⟨η, hηm, hη⟩ : ∃ η : Kernel (Level s true tr.source × Z) (Level s true tr.target),
        IsMarkovKernel η ∧ R.map (fun w => ((tr.input E w, z w), tr.result E w)) =
          R.map (fun w => (tr.input E w, z w)) ⊗ₘ η := by
      refine ⟨(R.map (fun w => ((tr.input E w, z w), tr.result E w))).condKernel,
        inferInstance, ?_⟩
      have hfst : (R.map (fun w => ((tr.input E w, z w), tr.result E w))).fst =
          R.map (fun w => (tr.input E w, z w)) := by
        change (R.map (fun w => ((tr.input E w, z w), tr.result E w))).map Prod.fst = _
        rw [Measure.map_map measurable_fst hall]
        rfl
      rw [← hfst]
      exact (Measure.disintegrate _ _).symm
    obtain ⟨hmeas, hbound⟩ := hpin R inferInstance hR hkR η hηm hη
    have hone : ∀ a, (Bg.tv (R.map (output a)) (lift (κ a) ∘ₘ R.map (input a))).toReal ≤
        (∫ p, (Bg.tv ((η.map (restrictField (A a))) p)
          (((tr.kernel E).map (restrictField (A a))) p.1)).toReal
          ∂R.map (fun w => (tr.input E w, z w))) + δ := by
      intro a
      have := hκm a
      have : IsMarkovKernel ((tr.kernel E).map (restrictField (A a))) :=
        Kernel.IsMarkovKernel.map _ (measurable_restrictField _)
      exact local_error E.P R hR hin hz hout η hη
        ((tr.kernel E).map (restrictField (A a))) (κ a)
        (u := restrictField (tr.inputWindow hs true (A a) (2*radius)))
        (measurable_restrictField _) hδ
        ((hκ a).mono fun v hv => by
          rwa [Kernel.map_apply _ (measurable_restrictField _)])
        (read := restrictField (A a)) (measurable_restrictField _)
        (keep := fun p => keep a p.2) ((hkeep a).comp measurable_snd) (hmeas a)
    refine (Finset.sum_le_sum fun a _ => hone a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [div_le_iff₀ hm', mul_comm _ (m : ℝ)] at hbound
    exact add_le_add hbound le_rfl
  have hmain : ∀ a, (Bg.tv (T.map (output a)) (S.map (output a))).toReal ≤
      (Bg.tv (T.map (input a)) (S.map (input a))).toReal +
      (Bg.tv (T.map (output a)) (lift (κ a) ∘ₘ T.map (input a))).toReal +
      (Bg.tv (S.map (output a)) (lift (κ a) ∘ₘ S.map (input a))).toReal := by
    intro a
    have := hκm a
    have := isProbabilityMeasure_map' T (hinput a)
    have := isProbabilityMeasure_map' S (hinput a)
    refine (tv_triangle_lift (κ a) (hinput a) (houtput a)).trans ?_
    exact add_le_add (add_le_add (ENNReal.toReal_mono (tv_ne_top _ _) (tv_bind_le _ _ _))
      le_rfl) le_rfl
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hmain a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hT' := herr T inferInstance hT hkT
  have hS' := herr S inferInstance hS hkS
  linarith

/-- The strength of a level of bounded depth. -/
theorem strength_le (hC : r.ChainInput D) (hCL : 0 ≤ r.CL) {H : ℝ} (hsH : s.H = H)
    (i : Fin (s.J+1)) {k : ℕ} (hk : depth i ≤ k) (hH : 0 ≤ H) :
    0 ≤ D.b i.val ∧ D.b i.val ≤ r.CL*(H+k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hclock, -⟩ := hC
  have hi : i.val ≤ s.J := Nat.le_of_lt_succ i.isLt
  refine ⟨(hH.trans_eq hsH.symm).trans (hclock.2.2.1 _ hi), ?_⟩
  refine (hclock.2.2.2.2.1 _ hi).2.2.trans ?_
  rw [hsH]
  have : ((s.J - i.val : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_left (by linarith) hCL

/-- A window of bounded diameter on a level of bounded depth has boundedly many sites. -/
theorem card_window_le (hC : r.ChainInput D) (i : Fin (s.J+1)) {k diam : ℕ} (hk : depth i ≤ k)
    (A : Finset (s.LevelSite true i)) (hA : A.Nonempty)
    (h : Hist.setDiameter (A.image (Cal.ancestor s true i (Fin.last s.J))) ≤ diam) :
    A.card ≤ (2 * spread r.L diam k + 1) ^ 2 := by
  have := s.levelNeZero hs true i
  have := s.levelNeZero hs true (Fin.last s.J)
  obtain ⟨-, hL, -, -, -, -, -, -, hobs, -⟩ := hC
  have hd : Hist.setDiameter A ≤ spread r.L diam k := by
    rw [← hL]
    exact setDiameter_le_spread hs (fun j => (hobs true j).1) i diam k hk A h
  obtain ⟨y0, hy0⟩ := hA
  refine (Finset.card_le_card fun y hy => ?_).trans (card_near_le y0 _)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans ?_ hd⟩
  unfold Hist.setDiameter
  exact (Finset.le_sup (f := fun y' => siteDist y0 y') hy).trans
    (Finset.le_sup (f := fun x => A.sup fun y' => siteDist x y') hy0)

theorem transfer.{u, v} (fwd : CalRestrictedForward.Stmt) (rev : CalEntropyReverse.Stmt.{0})
    (post : CalPosteriorStep.Stmt) : CalEntropyTransfer.Stmt.{u, v} := by
  refine Cal.forLargeRules_mono ?_
    (Cal.forLargeRules_and (forward_mean.{u, v} fwd) (Cal.forLargeRules_and rev post))
  rintro r hr ⟨⟨Hf, hHf, hf⟩, ⟨Hr, -, hrev⟩, Cp, cp, P, hCp, hcp, Hp, -, hp⟩
  have hCL : 0 < r.CL := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hCL, -⟩ := hr
    exact hCL
  refine ⟨max Hf (max Hr Hp), hHf.trans (le_max_left _ _), fun H hH k diam mult => ?_⟩
  have hHf' : Hf ≤ H := (le_max_left _ _).trans hH
  have hHr : Hr ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have hHp : Hp ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have hH0 : 0 ≤ H := (zero_le_one.trans hHf).trans hHf'
  obtain ⟨cf, hcf, s₀, hs₀, hf⟩ := hf H hHf' k diam mult
  obtain ⟨Cr, cr, hCr, hcr, hrev⟩ := hrev H hHr k diam mult
  obtain ⟨c, hc, hccf, hccr, hccp⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ cf ∧ c ≤ cr ∧ c ≤ cp :=
    ⟨min cf (min cr cp), lt_min hcf (lt_min hcr hcp), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨M, hM, hMdef⟩ : ∃ M : ℝ, 0 ≤ M ∧
      M = Cp * (r.CL*(H+k))^P * (1+(((2 * spread r.L diam k + 1) ^ 2 : ℕ) : ℝ))^P := by
    refine ⟨_, ?_, rfl⟩
    have : 0 ≤ r.CL*(H+k) := mul_nonneg hCL.le (add_nonneg hH0 (Nat.cast_nonneg _))
    exact mul_nonneg (mul_nonneg hCp.le (pow_nonneg this _)) (by positivity)
  obtain ⟨C, hC4, hCexp, hCrev⟩ : ∃ C : ℝ, 4 ≤ C ∧ Real.exp (c * s₀) ≤ C ∧
      2 * Cr + 2 * M ≤ C :=
    ⟨max (max 4 (Real.exp (c * s₀))) (2 * Cr + 2 * M),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  refine ⟨C, c, four_pos.trans_le hC4, hc, fun radius hrad => ?_⟩
  obtain ⟨Csr, hCsr, hrev⟩ := hrev radius hrad
  have hr0 : (0 : ℝ) ≤ radius := Nat.cast_nonneg _
  have hexp : ∀ c' : ℝ, c ≤ c' → Real.exp (-c' * radius) ≤ Real.exp (-c * radius) := by
    intro c' h
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hr0)
  -- the reverse directions, with any constant at least `2 Csr`
  have hback : ∀ Cs : ℝ, 2 * Csr ≤ Cs →
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r →
      ∀ tr : Transition s, ¬ tr.isForward → depth tr.source ≤ k → depth tr.target ≤ k →
      ∀ m : ℕ, 0 < m → ∀ A : Fin m → Finset (s.LevelSite true tr.target),
        tr.windowsValid true A diam mult →
      ∀ (Z : Type u) [MeasurableSpace Z] (aux : Run s true → Z), Measurable aux →
      E.P.map (fun z => ((tr.input E z, aux z), tr.result E z)) =
        E.P.map (fun z => (tr.input E z, aux z)) ⊗ₘ
          (tr.kernel E).comap Prod.fst measurable_fst →
      ∀ (Y : Fin m → Type v) [∀ a, MeasurableSpace (Y a)] (keep : ∀ a, Z → Y a),
        (∀ a, Measurable (keep a)) →
      ∀ T S : Measure (Run s true), IsProbabilityMeasure T → IsProbabilityMeasure S →
        T ≪ E.P → S ≪ E.P → klDiv T E.P ≠ ∞ → klDiv S E.P ≠ ∞ →
      let input := fun a z => (keep a (aux z),
        restrictField (tr.inputWindow hs true (A a) (2*radius)) (tr.input E z))
      let output := fun a z => (keep a (aux z), restrictField (A a) (tr.result E z))
      (∑ a : Fin m, (Bg.tv (T.map (output a)) (S.map (output a))).toReal) / m ≤
        (∑ a : Fin m, (Bg.tv (T.map (input a)) (S.map (input a))).toReal) / m +
          C * Real.exp (-c*radius) +
          Real.sqrt (Cs*((klDiv T E.P).toReal+(klDiv S E.P).toReal)/m) := by
    intro Cs hCs s hs D hsH E hE tr htr hsource htarget m hm A hA Z _ aux haux hK Y _ keep
      hkeep T S _ _ hTac hSac hkT hkS input output
    have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
    have hin := measurable_transitionInput hE tr
    have hout := measurable_transitionResult hE tr
    have hKm := isMarkov_transitionKernel hE tr
    obtain ⟨z, hz, hcomp, hza, hK'⟩ := markov_auxCopy E.P haux hin hout (tr.kernel E) hK
    have hHps : Hp ≤ s.H := hsH.symm ▸ hHp
    have hb := strength_le hE.1 hCL.le hsH tr.source hsource hH0
    have hlocal : ∀ a, ∃ κ : Kernel
        (Config (tr.inputWindow hs true (A a) (2*radius)) s.n) (Config (A a) s.n),
        IsMarkovKernel κ ∧ ∀ᵐ v ∂E.P.map (tr.input E),
          Bg.tv ((tr.kernel E v).map (restrictField (A a)))
            (κ (restrictField _ v)) ≤ ENNReal.ofReal (M * Real.exp (-c * radius)) := by
      intro a
      refine reverse_local (C := Cp) (c := cp) (P := P)
        (fun u A' hA' f hf hfb hloc V V' hV hV' rad heq =>
          (hp s hs D hHps E hE u A' hA' f hf hfb hloc).1 V V' hV hV' rad heq)
        hE tr htr (A a) (hA.1 a).1 radius ?_
      have hcard : ((A a).image (Cal.ancestor s true tr.target tr.source)).card ≤
          (2 * spread r.L diam k + 1) ^ 2 :=
        Finset.card_image_le.trans
          (card_window_le hE.1 tr.target htarget (A a) (hA.1 a).1 (hA.1 a).2)
      have hexp2 : Real.exp (-cp * (2*radius : ℕ)) ≤ Real.exp (-c * radius) := by
        refine Real.exp_le_exp.mpr ?_
        push_cast
        nlinarith
      rw [hMdef]
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hb.1 hb.2 _) hCp.le) (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (by exact_mod_cast hcard)) _) (by positivity) ?_) hexp2
        (Real.exp_pos _).le ?_
      · exact mul_nonneg hCp.le (pow_nonneg (hb.1.trans hb.2) _)
      · exact mul_nonneg (mul_nonneg hCp.le (pow_nonneg (hb.1.trans hb.2) _)) (by positivity)
    have hsum := reverse_sum (B := Cr * Real.exp (-cr * radius)) (Cr := Csr) hE tr A radius
      (mul_nonneg hM (Real.exp_pos (-c * radius)).le) hlocal hz
      (fun a (w : AuxCopy (Run s true) aux) => keep a (aux w))
      (fun a => hcomp (keep a) (hkeep a))
      (fun R hR hRac hRkl η hη hηeq => by
        have h := hrev s hs D hsH E hE tr htr hsource htarget m hm A hA
          (AuxCopy (Run s true) aux) z hz hK' R hR hRac hRkl η hη hηeq
        simpa only [map_comap_fst_apply _ (measurable_restrictField _)] using h)
      hm T S hTac hSac hkT hkS
    simp only [hza] at hsum
    refine reverse_final hm ENNReal.toReal_nonneg ENNReal.toReal_nonneg hCsr.le hCs ?_ hsum
    have h1 := mul_le_mul_of_nonneg_left (hexp cr hccr) hCr.le
    have h2 := mul_le_mul_of_nonneg_right hCrev (Real.exp_pos (-c * radius)).le
    linarith
  by_cases hbig : s₀ ≤ radius
  · obtain ⟨Csf, -, N, hf⟩ := hf radius hbig
    refine ⟨max (8 * N) (2 * Csr), lt_max_of_lt_right (mul_pos two_pos hCsr), ?_⟩
    intro s hs D hsH E hE tr hsource htarget m hm A hA Z _ aux haux inp K hK Y _ keep hkeep
      T S hT hS hTac hSac hkT hkS input output
    by_cases htr : tr.isForward
    swap
    · exact hback _ (le_max_right _ _) s hs D hsH E hE tr htr hsource htarget m hm A hA Z aux
        haux hK Y keep hkeep T S hT hS hTac hSac hkT hkS
    have hin := measurable_transitionInput hE tr
    have hKm := isMarkov_transitionKernel hE tr
    have hinput : ∀ a, Measurable (input a) := fun a =>
      ((hkeep a).comp haux).prodMk ((measurable_restrictField _).comp hin)
    have hmean := hf s hs D hsH E hE tr htr hsource htarget m A hA
      (Level s true tr.source × Z) inp Prod.fst (hin.prodMk haux) measurable_fst (fun _ => rfl)
      (tr.kernel E) hK Y (fun a p => keep a p.2) (fun a => (hkeep a).comp measurable_snd)
      T S hT hS hkT hkS (fun a => (Bg.tv (T.map (input a)) (S.map (input a))).toReal)
      (fun a κ hκ _ => by
        have := isProbabilityMeasure_map' T (hinput a)
        have := isProbabilityMeasure_map' S (hinput a)
        exact ENNReal.toReal_mono (tv_ne_top _ _) (tv_bind_le _ _ (lift κ)))
    exact forward_final hm ENNReal.toReal_nonneg ENNReal.toReal_nonneg (le_max_left _ _) hC4
      (Real.exp_pos (-cf * radius)).le (hexp cf hccf) hmean
  · refine ⟨2 * Csr, mul_pos two_pos hCsr, ?_⟩
    intro s hs D hsH E hE tr hsource htarget m hm A hA Z _ aux haux inp K hK Y _ keep hkeep
      T S hT hS hTac hSac hkT hkS input output
    by_cases htr : tr.isForward
    swap
    · exact hback _ le_rfl s hs D hsH E hE tr htr hsource htarget m hm A hA Z aux
        haux hK Y keep hkeep T S hT hS hTac hSac hkT hkS
    have hout := measurable_transitionResult hE tr
    have hop : ∀ a, Measurable (output a) := fun a =>
      ((hkeep a).comp haux).prodMk ((measurable_restrictField _).comp hout)
    have hsum : (∑ a : Fin m, (Bg.tv (T.map (output a)) (S.map (output a))).toReal) / m ≤ 1 :=
      mean_tv_le_one hm _ _ (fun a => isProbabilityMeasure_map' T (hop a))
        (fun a => isProbabilityMeasure_map' S (hop a))
    have htriv := one_le_exp_term hc.le hCexp (Nat.le_of_lt (not_le.mp hbig))
    have h0 : 0 ≤ (∑ a : Fin m, (Bg.tv (T.map (input a)) (S.map (input a))).toReal) / m :=
      div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
    refine (hsum.trans htriv).trans ?_
    exact (le_add_of_nonneg_left h0).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

end CalEntropyTransfer

/-- u.cal.entropy, the transfer of joint windows with the visited data, P2:L4795–4801, L4815,
from the restricted forward coupling, the reverse entropy estimate and one step of the posterior
locality. -/
theorem CalEntropyTransfer.proof_of (fwd : CalRestrictedForward.Stmt)
    (rev : CalEntropyReverse.Stmt.{0}) (post : CalPosteriorStep.Stmt) :
    CalEntropyTransfer.Stmt :=
  CalEntropyTransfer.transfer fwd rev post

end SigmaModel
