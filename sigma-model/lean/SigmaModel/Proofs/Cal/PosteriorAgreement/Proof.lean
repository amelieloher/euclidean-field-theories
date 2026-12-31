module

public import SigmaModel.Proofs.Cal.PosteriorAgreement.Iteration
public import SigmaModel.Proofs.Cal.PosteriorAgreement.Truncation
public import SigmaModel.Statements.Cal.Assembly

/-!
# p.cal.posterior, agreement: `CalPosteriorAgreement`
P2:L4657–4661, L4672–4707. Iteration of the one-step bound `CalPosteriorStep` over the depth, and
truncation for tests with fourth norm at most one (L4707). The kernels of the changes of level
stay in the closed support by `CalReverseStepSupport` (P2:L4654).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalPosteriorAgreement

open Compact Stiff Cal

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true}
  {i : Fin (s.J+1)} {A : Finset (s.LevelSite true i)} {t : ℕ} {Q q : ℝ}

/-- A test of the level `l` starts the iteration without any replacement. -/
theorem approx_base_level (hE : E.Valid r) (hQ : 0 ≤ Q) (hq : 0 ≤ q) (l : Fin (s.J+1))
    (f : Level s true l → ℝ) (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    (hloc : ∀ x x', Set.EqOn x x' (descendants s hs true l i A) → f x = f x') :
    Approx r E i A t Q q (fun z => f (z.v l)) l := by
  have hM : E.Markov := hE.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hgiven, -⟩ := hM
  have := hgiven l
  have := s.levelNeZero hs true l
  refine ⟨f, f, 0, hf, hf1, hf, hf1, fun x x' h => hloc x x' (h.mono ?_), by omega,
    fun V _ => ?_, fun V hV => ?_⟩
  · intro y hy
    exact Finset.mem_coe.mpr (mem_window_of_mem hs hy 0)
  · rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hQ) (pow_nonneg hq _)
  · have hlaw : E.LawEquations r.t := hE.2.2.2.2.2.1
    have hae := hlaw.2.2.2.1 l V hV
    change ∫ z, f (z.v l) ∂E.givenV l V = f V
    rw [integral_congr_ae (g := fun _ => f V) (hae.mono fun z hz => by
      change f (z.v l) = f V
      rw [hz.1])]
    simp

/-- The mean of a test of the microscopic field given the field of level zero. -/
theorem integral_givenV_zero (hE : E.Valid r) (f : Level s true 0 → ℝ) (hf : Measurable f)
    {V : Level s true 0} (hV : V ∈ levelSupport D r.t true 0) :
    ∫ z, f z.q ∂E.givenV 0 V = ∫ x, f x ∂E.reverse.initial V := by
  have hlaw : E.LawEquations r.t := hE.2.2.2.2.2.1
  have hq : Measurable (Run.q (s := s) (ref := true)) := by
    unfold Run.q
    fun_prop
  rw [← hlaw.2.2.2.2.1 V hV, integral_map hq.aemeasurable hf.aestronglyMeasurable]

/-- A test of the microscopic field starts the iteration after the initial cutoff. -/
theorem approx_base_initial (hE : E.Valid r) (hstep : StepDecay r E i A t Q q)
    (hQ : 0 ≤ Q) (hq : 0 ≤ q) (f : Level s true 0 → ℝ) (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1)
    (hloc : ∀ x x', Set.EqOn x x' (descendants s hs true 0 i A) → f x = f x') :
    Approx r E i A t Q q (fun z => f z.q) 0 := by
  have hM : E.Markov := hE.2.2.2.1
  have hK := isMarkov_step hM (.inl none : ReverseStep s)
  have := s.levelNeZero hs true 0
  have hw : ∀ x x', Set.EqOn x x' (window hs i 0 A 0) → f x = f x' := fun x x' h =>
    hloc x x' (h.mono fun y hy => Finset.mem_coe.mpr (mem_window_of_mem hs hy 0))
  have hsub : window hs i 0 A 0 ⊆ descendants s hs true 0 0 (window hs i 0 A 0) :=
    (descendants_self hs 0 _).symm.subset
  obtain ⟨G, hG, hG1, hGloc, hGerr⟩ := exists_completion hM hstep (.inl none) (Fin.zero_le i)
    f hf hf1 0 0 hw hsub (Nat.zero_le _) (t*((i.val-(0 : Fin (s.J+1)).val)+1)) le_rfl
  set F : Level s true 0 → ℝ :=
    fun V => ∫ x, f x ∂ReverseStep.kernel E (s := s) (.inl none) V with hFdef
  have hF : Measurable F :=
    (hf.stronglyMeasurable.integral_kernel
      (κ := ReverseStep.kernel E (s := s) (.inl none))).measurable
  refine ⟨F, G, 0 + t*((i.val-(0 : Fin (s.J+1)).val)+1), hF,
    fun V => ?_, hG, hG1, hGloc, ?_, fun V hV => ?_, fun V hV => ?_⟩
  · have := hK.isProbabilityMeasure V
    exact abs_integral_le_one _ hf1
  · rw [Nat.zero_add, mul_assoc]; omega
  · refine (hGerr V hV).trans ?_
    have h0 : 0 ≤ Q*q^((i.val-(0 : Fin (s.J+1)).val)+1) := mul_nonneg hQ (pow_nonneg hq _)
    change Q*q^((i.val-(0 : Fin (s.J+1)).val)+1) ≤ 2*Q*q^((i.val-(0 : Fin (s.J+1)).val)+1)
    linarith
  · exact integral_givenV_zero hE f hf hV

/-- The iteration from the level of the test to the starting level. -/
theorem approx_all (hE : E.Valid r) (hL : 10 ≤ s.L) (hstep : StepDecay r E i A t Q q)
    (hsupp : ∀ k : Fin s.J, ∀ V ∈ levelSupport D r.t true k.succ,
      stepKernel E k V (levelSupport D r.t true k.castSucc)ᶜ = 0)
    (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hq2 : q ≤ 1/2) {Φ : Run s true → ℝ} (k₀ : Fin (s.J+1))
    (hbase : Approx r E i A t Q q Φ k₀)
    (hpre : ∀ k : Fin (s.J+1), k₀ ≤ k → ∃ φ : Prefix s true k → ℝ, Measurable φ ∧
      (∀ p, |φ p| ≤ 1) ∧ ∀ z, Φ z = φ (Run.prefix k z)) :
    ∀ k : Fin (s.J+1), k₀ ≤ k → k ≤ i → Approx r E i A t Q q Φ k := by
  intro k
  induction k using Fin.induction with
  | zero =>
    intro h _
    obtain rfl : k₀ = 0 := Fin.le_zero_iff.mp h
    exact hbase
  | succ k ih =>
    intro h hk
    rcases h.eq_or_lt with h' | h'
    · rwa [h'] at hbase
    have h0 : k₀ ≤ k.castSucc := Fin.le_castSucc_iff.mpr h'
    obtain ⟨φ, hφ, hφ1, hΦ⟩ := hpre _ h0
    exact approx_succ hE hL hstep hsupp hQ hq hq2 k hk φ hφ hφ1 hΦ
      (ih h0 (Fin.castSucc_lt_succ.le.trans hk))

/-- The observable of a local bounded test: its iteration and its two starting facts. -/
theorem approx_of_test (hE : E.Valid r) (hL : 10 ≤ s.L) (hstep : StepDecay r E i A t Q q)
    (hsupp : ∀ k : Fin s.J, ∀ V ∈ levelSupport D r.t true k.succ,
      stepKernel E k V (levelSupport D r.t true k.castSucc)ᶜ = 0)
    (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hq2 : q ≤ 1/2) (j : Target s)
    (f : Level s true j.level → ℝ) (hf : LocalTest hs true i A j f) (hf1 : ∀ x, |f x| ≤ 1) :
    ∀ k : Fin (s.J+1), j.level ≤ k → k ≤ i →
      Approx r E i A t Q q (fun z => f (j.field z)) k := by
  match j, f, hf, hf1 with
  | none, f, hf, hf1 =>
    refine approx_all hE hL hstep hsupp hQ hq hq2 (0 : Fin (s.J+1))
      (approx_base_initial hE hstep hQ hq f hf.1 hf1 hf.2) fun k _ => ?_
    exact ⟨fun p => f p.1, hf.1.comp measurable_fst, fun p => hf1 _, fun z => rfl⟩
  | some l, f, hf, hf1 =>
    refine approx_all hE hL hstep hsupp hQ hq hq2 l
      (approx_base_level hE hQ hq l f hf.1 hf1 hf.2) fun k hk => ?_
    exact ⟨fun p => f (p.2 ⟨l, hk⟩),
      hf.1.comp ((measurable_pi_apply _).comp measurable_snd), fun p => hf1 _, fun z => rfl⟩

/-- Agreement of the reverse runs without the appended cutoff. -/
theorem agree_level (hE : E.Valid r) (hL : 10 ≤ s.L) (hstep : StepDecay r E i A t Q q)
    (hsupp : ∀ k : Fin s.J, ∀ V ∈ levelSupport D r.t true k.succ,
      stepKernel E k V (levelSupport D r.t true k.castSucc)ᶜ = 0)
    (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hq2 : q ≤ 1/2) (ht : 1 ≤ t) (j : Target s) (hj : j.level ≤ i)
    (f : Level s true j.level → ℝ) (hf : LocalTest hs true i A j f) (hf1 : ∀ x, |f x| ≤ 1)
    (V V' : Level s true i) (hV : V ∈ levelSupport D r.t true i)
    (hV' : V' ∈ levelSupport D r.t true i) (radius : ℕ) (hrad : 8*t ≤ radius)
    (heq : Set.EqOn V V' (window hs i i A radius)) :
    |(∫ z, f (j.field z) ∂E.givenV i V) - ∫ z, f (j.field z) ∂E.givenV i V'| ≤
      5*Q*q := by
  have hM : E.Markov := hE.2.2.2.1
  have hQq : 0 ≤ Q*q := mul_nonneg hQ hq
  rcases hj.eq_or_lt with hj' | hj'
  · match j, f, hf, hf1, hj' with
    | none, f, hf, hf1, hj' =>
      obtain rfl : (0 : Fin (s.J+1)) = i := hj'
      have := isMarkov_step hM (.inl none : ReverseStep s)
      have := s.levelNeZero hs true 0
      change |(∫ z, f z.q ∂E.givenV 0 V) - ∫ z, f z.q ∂E.givenV 0 V'| ≤ _
      rw [integral_givenV_zero hE f hf.1 hV, integral_givenV_zero hE f hf.1 hV']
      have h := hstep (.inl none) le_rfl f hf.1 hf1 0 0 (fun x x' h => hf.2 x x' (h.mono
          fun y hy => Finset.mem_coe.mpr (mem_window_of_mem hs hy 0)))
        (descendants_self hs 0 _).symm.subset (Nat.zero_le _) V V' hV hV' radius
        (by
          change t*((0-0)+1) ≤ radius
          omega)
        (by rwa [Nat.zero_add])
      change _ ≤ Q*q^((0-0)+1) at h
      rw [Nat.sub_zero, Nat.zero_add, pow_one] at h
      exact h.trans (by linarith)
    | some l, f, hf, hf1, hj' =>
      obtain rfl : l = i := hj'
      have hb : ∀ W ∈ levelSupport D r.t true l, ∫ z, f (z.v l) ∂E.givenV l W = f W := by
        intro W hW
        obtain ⟨-, -, -, -, -, -, hgiven, -⟩ := hM
        have := hgiven l
        have hlaw : E.LawEquations r.t := hE.2.2.2.2.2.1
        have hae := hlaw.2.2.2.1 l W hW
        rw [integral_congr_ae (g := fun _ => f W) (hae.mono fun z hz => by
          change f (z.v l) = f W
          rw [hz.1])]
        simp
      have hsame : f V = f V' := hf.2 V V' (heq.mono fun y hy =>
        Finset.mem_coe.mpr (mem_window_of_mem hs hy radius))
      change |(∫ z, f (z.v l) ∂E.givenV l V) - ∫ z, f (z.v l) ∂E.givenV l V'| ≤ _
      rw [hb V hV, hb V' hV', hsame, sub_self, abs_zero]
      linarith
  · obtain ⟨k, rfl⟩ : ∃ k : Fin s.J, i = k.succ :=
      (Fin.eq_zero_or_eq_succ i).resolve_left (fun h => by
        rw [h] at hj'
        exact Fin.not_lt_zero _ hj')
    have h0 : j.level ≤ k.castSucc := Fin.le_castSucc_iff.mpr hj'
    obtain ⟨F, G, w, hF, hF1, hG, hG1, hloc, hw, herr, hrep⟩ :=
      approx_of_test hE hL hstep hsupp hQ hq hq2 j f hf hf1 _ h0 Fin.castSucc_lt_succ.le
    have hm : k.succ.val - k.castSucc.val = 1 := by simp
    rw [hm] at hw herr
    have := isMarkov_stepKernel hM k
    have hint : ∀ W ∈ levelSupport D r.t true k.succ,
        ∫ z, f (j.field z) ∂E.givenV k.succ W = ∫ x, F x ∂stepKernel E k W := by
      intro W hW
      have hpre : ∃ φ : Prefix s true k.castSucc → ℝ, Measurable φ ∧
          (∀ p, |φ p| ≤ 1) ∧ ∀ z : Run s true, f (j.field z) = φ (Run.prefix k.castSucc z) := by
        match j, f, hf, hf1, h0 with
        | none, f, hf, hf1, _ =>
          exact ⟨fun p => f p.1, hf.1.comp measurable_fst, fun p => hf1 _, fun z => rfl⟩
        | some l, f, hf, hf1, h0 =>
          exact ⟨fun p => f (p.2 ⟨l, h0⟩),
            hf.1.comp ((measurable_pi_apply _).comp measurable_snd), fun p => hf1 _,
            fun z => rfl⟩
      obtain ⟨φ, hφ, hφ1, hΦ⟩ := hpre
      rw [integral_givenV_succ hE k φ hφ hφ1 hΦ hW]
      have hae : ∀ᵐ U ∂stepKernel E k W, U ∈ levelSupport D r.t true k.castSucc := hsupp k W hW
      exact integral_congr_ae (hae.mono hrep)
    rw [hint V hV, hint V' hV']
    have hsub : window hs k.succ k.castSucc A w ⊆ descendants s hs true k.castSucc k.succ
        (window hs k.succ k.succ A (w / s.L + 2)) := by
      have h := window_subset_descendants hs (k := k.castSucc) (j := k.succ) (i := k.succ)
        Fin.castSucc_lt_succ.le le_rfl A w
      rwa [hm, pow_one] at h
    have hw10 : w / s.L ≤ w / 10 := Nat.div_le_div_left hL (by norm_num)
    have hww : w / s.L + 2 ≤ radius ∧ w / s.L + 2 ≤ 2*t+4 ∧ t + (w / s.L + 2) ≤ radius := by
      have h1 : 2*t*(1+1)+4 = 4*t+4 := by ring
      omega
    have h := hstep (.inl (some k)) le_rfl G hG hG1 w (w / s.L + 2) hloc hsub
      (by
        change _ ≤ 2*t*((k.succ.val-k.succ.val)+1)+4
        rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]
        exact hww.2.1)
      V V' hV hV' (radius - (w / s.L + 2))
      (by
        change t*((k.succ.val-k.succ.val)+1) ≤ _
        rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]
        omega)
      (by
        change Set.EqOn V V' (window hs k.succ k.succ A (w / s.L + 2 + (radius - (w / s.L + 2))))
        rwa [Nat.add_sub_cancel' hww.1])
    change |(∫ x, G x ∂stepKernel E k V) - ∫ x, G x ∂stepKernel E k V'| ≤
      Q*q^((k.succ.val-k.succ.val)+1) at h
    rw [Nat.sub_self, Nat.zero_add, pow_one] at h
    refine (abs_sub_le_of_approx _ _ hF hF1 hG hG1 (hsupp k V hV) (hsupp k V' hV') herr h).trans ?_
    have h2 : Q*q^(1+1) ≤ Q*q := by
      rw [pow_succ, pow_one, ← mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hq2 hQq]
    linarith

/-- Agreement of the reverse runs from the output of the appended cutoff. -/
theorem agree_appended (hE : E.Valid r) (hL : 10 ≤ s.L) (hstep : StepDecay r E i A t Q q)
    (hsupp : ∀ k : Fin s.J, ∀ V ∈ levelSupport D r.t true k.succ,
      stepKernel E k V (levelSupport D r.t true k.castSucc)ᶜ = 0)
    (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hq2 : q ≤ 1/2) (ht : 1 ≤ t) (j : Target s) (hj : j.level ≤ i)
    (f : Level s true j.level → ℝ) (hf : LocalTest hs true i A j f) (hf1 : ∀ x, |f x| ≤ 1)
    (V V' : Level s true i) (hV : V ∈ outputSupport s true i r.a₂ r.cut)
    (hV' : V' ∈ outputSupport s true i r.a₂ r.cut) (radius : ℕ) (hrad : 8*t ≤ radius)
    (heq : Set.EqOn V V' (window hs i i A radius)) :
    |(∫ z, f (j.field z) ∂(E.givenV i ∘ₘ E.appendReverse i V)) -
      ∫ z, f (j.field z) ∂(E.givenV i ∘ₘ E.appendReverse i V')| ≤ 5*Q*q := by
  have hM : E.Markov := hE.2.2.2.1
  have happ := isMarkov_step hM (.inr i : ReverseStep s)
  change IsMarkovKernel (E.appendReverse i) at happ
  obtain ⟨-, -, -, -, -, -, hgiven, -⟩ := hM
  have := hgiven i
  have := s.levelNeZero hs true i
  have happsupp : ∀ W ∈ outputSupport s true i r.a₂ r.cut,
      E.appendReverse i W (levelSupport D r.t true i)ᶜ = 0 :=
    hE.2.2.2.2.2.2.2.2.2 i
  obtain ⟨F, G, w, hF, hF1, hG, hG1, hloc, hw, herr, hrep⟩ :=
    approx_of_test hE hL hstep hsupp hQ hq hq2 j f hf hf1 i hj le_rfl
  rw [Nat.sub_self, Nat.zero_add] at hw herr
  have hΦ : Measurable fun z : Run s true => f (j.field z) := by
    match j, f, hf with
    | none, f, hf =>
      exact hf.1.comp (show Measurable fun z : Run s true => z.q by unfold Run.q; fun_prop)
    | some l, f, hf =>
      exact hf.1.comp (show Measurable fun z : Run s true => z.v l by unfold Run.v; fun_prop)
  have hint : ∀ W ∈ outputSupport s true i r.a₂ r.cut,
      ∫ z, f (j.field z) ∂(E.givenV i ∘ₘ E.appendReverse i W) =
        ∫ x, F x ∂E.appendReverse i W := by
    intro W hW
    have hI : Integrable (fun z : Run s true => f (j.field z))
        ((E.givenV i ∘ₖ E.appendReverse i) W) :=
      Integrable.of_bound hΦ.aestronglyMeasurable 1 (ae_of_all _ fun z => hf1 _)
    rw [← Kernel.comp_apply, Kernel.integral_comp hI]
    have hae : ∀ᵐ U ∂E.appendReverse i W, U ∈ levelSupport D r.t true i := happsupp W hW
    exact integral_congr_ae (hae.mono hrep)
  rw [hint V hV, hint V' hV']
  have h1 : 2*t*1+4 = 2*t+4 := by ring
  have hwr : w ≤ radius ∧ t + w ≤ radius := by omega
  have h := hstep (.inr i) le_rfl G hG hG1 w w hloc
    (descendants_self hs i _).symm.subset
    (by
      change w ≤ 2*t*((i.val-i.val)+1)+4
      rwa [Nat.sub_self, Nat.zero_add])
    V V' hV hV' (radius - w)
    (by
      change t*((i.val-i.val)+1) ≤ _
      rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]
      omega)
    (by
      change Set.EqOn V V' (window hs i i A (w + (radius - w)))
      rwa [Nat.add_sub_cancel' hwr.1])
  change |(∫ x, G x ∂E.appendReverse i V) - ∫ x, G x ∂E.appendReverse i V'| ≤
    Q*q^((i.val-i.val)+1) at h
  rw [Nat.sub_self, Nat.zero_add, pow_one] at h
  have := happ
  refine (abs_sub_le_of_approx _ _ hF hF1 hG hG1 (happsupp V hV) (happsupp V' hV') herr h).trans ?_
  rw [pow_one]
  linarith

theorem isProbability_reverseRun (hE : E.Valid r) (app : Bool) (i : Fin (s.J+1))
    (V : Level s true i) : IsProbabilityMeasure (E.reverseRun app i V) := by
  have hM : E.Markov := hE.2.2.2.1
  have happ := isMarkov_step hM (.inr i : ReverseStep s)
  change IsMarkovKernel (E.appendReverse i) at happ
  obtain ⟨-, -, -, -, -, -, hgiven, -⟩ := hM
  have := hgiven i
  unfold Reference.reverseRun
  split
  · infer_instance
  · infer_instance

/-- Agreement for bounded tests, at every radius. -/
theorem agree_bounded (hr : r.Valid) (hH : 1 ≤ s.H) (hE : E.Valid r)
    {C c K : ℝ} {P t₀ : ℕ} (hc : 0 < c) (hK : 0 < K) (ht₀ : 1 ≤ t₀)
    (hstepA : StepAgreement r E C c P)
    (hsupp : ∀ k : Fin s.J, ∀ V ∈ levelSupport D r.t true k.succ,
      stepKernel E k V (levelSupport D r.t true k.castSucc)ᶜ = 0)
    (hdecay : ∀ t ≥ t₀, Real.exp (-c*t/4) ≤ 1/2 ∧
      ∀ (m w ρ B : ℕ) (β b a : ℝ), 0 ≤ β → 1 ≤ b → 0 ≤ a → β ≤ r.CL*(r.CL+1)*b*(1+m) →
        (B : ℝ) ≤ a * ((r.L : ℝ)^m)^2 * (2*w+1)^2 → w ≤ 2*t*(m+1)+4 → t*(m+1) ≤ ρ →
        C * β^P * (1+(B : ℝ))^P * Real.exp (-c*ρ) ≤
          K * b^P * (1+a)^P * Real.exp (-c*t/4)^(m+1))
    (app : Bool) (i : Fin (s.J+1)) (A : Finset (s.LevelSite true i)) (hA : A.Nonempty)
    (j : Target s) (hj : j.level ≤ i) (f : Level s true j.level → ℝ)
    (hf : LocalTest hs true i A j f) (hf1 : ∀ x, |f x| ≤ 1) (V V' : Level s true i)
    (hV : V ∈ startSupport D r true app i) (hV' : V' ∈ startSupport D r true app i)
    (radius : ℕ) (heq : letI := s.levelNeZero hs true i
      Set.EqOn V V' (Compact.neighbourhood A radius)) :
    |(∫ z, f (j.field z) ∂E.reverseRun app i V) -
      ∫ z, f (j.field z) ∂E.reverseRun app i V'| ≤
        (5*K*Real.exp (7*c/32) + 2*Real.exp (c/32*(8*t₀))) * (D.b i.val)^P *
          (1+(A.card : ℝ))^P * Real.exp (-(c/32)*radius) := by
  have := s.levelNeZero hs true i
  have hC : r.ChainInput D := hE.1
  have hL : 10 ≤ s.L := by
    have h1 : s.L = r.L := hC.2.1
    have h2 : 10 ≤ r.L := hr.2.1
    omega
  have hb : 1 ≤ D.b i.val := (strength_le hr hC hH (le_refl i)).1
  have hbP : 1 ≤ (D.b i.val)^P := one_le_pow₀ hb
  have haP : 1 ≤ (1+(A.card : ℝ))^P :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) A.card])
  have hM1 : 1 ≤ (D.b i.val)^P * (1+(A.card : ℝ))^P :=
    one_le_mul_of_one_le_of_one_le hbP haP
  rcases lt_or_ge radius (8*t₀) with hsmall | hlarge
  · have := isProbability_reverseRun hE app i V
    have := isProbability_reverseRun hE app i V'
    have h2 : |(∫ z, f (j.field z) ∂E.reverseRun app i V) -
        ∫ z, f (j.field z) ∂E.reverseRun app i V'| ≤ 2 := by
      have h1 := abs_integral_le_one (E.reverseRun app i V) (f := fun z => f (j.field z))
        fun z => hf1 _
      have h2 := abs_integral_le_one (E.reverseRun app i V') (f := fun z => f (j.field z))
        fun z => hf1 _
      refine (abs_sub _ _).trans ?_
      linarith
    have hexp : 1 ≤ Real.exp (c/32*(8*t₀)) * Real.exp (-(c/32)*radius) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (radius : ℝ) ≤ 8*t₀ := by exact_mod_cast hsmall.le
      nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ c/32 by positivity)]
    refine h2.trans ?_
    have h3 : 2 ≤ 2*Real.exp (c/32*(8*t₀)) * ((D.b i.val)^P * (1+(A.card : ℝ))^P) *
        Real.exp (-(c/32)*radius) := by
      nlinarith [one_le_mul_of_one_le_of_one_le hexp hM1]
    have h4 : 0 ≤ 5*K*Real.exp (7*c/32) * ((D.b i.val)^P * (1+(A.card : ℝ))^P) *
        Real.exp (-(c/32)*radius) := by
      have := zero_le_one.trans hM1
      positivity
    linear_combination h3 + h4
  · set t := radius/8 with htdef
    have htt : t₀ ≤ t := by omega
    have h8 : 8*t ≤ radius := by omega
    obtain ⟨hq2, hdec⟩ := hdecay t htt
    set q := Real.exp (-c*t/4) with hqdef
    set Q := K * (D.b i.val)^P * (1+(A.card : ℝ))^P with hQdef
    have hQ : 0 ≤ Q := by
      have := zero_le_one.trans hb
      positivity
    have hq : 0 ≤ q := (Real.exp_pos _).le
    have hstep : StepDecay r E i A t Q q := stepDecay_of hr hC hH hstepA hdec hA
    have hwin : Set.EqOn V V' (window hs i i A radius) := by
      rwa [window_self]
    have h5 : |(∫ z, f (j.field z) ∂E.reverseRun app i V) -
        ∫ z, f (j.field z) ∂E.reverseRun app i V'| ≤ 5*Q*q := by
      cases app
      · exact agree_level hE hL hstep hsupp hQ hq hq2 (ht₀.trans htt) j hj f hf hf1 V V' hV hV'
          radius h8 hwin
      · exact agree_appended hE hL hstep hsupp hQ hq hq2 (ht₀.trans htt) j hj f hf hf1 V V'
          hV hV' radius h8 hwin
    have hqr : q ≤ Real.exp (7*c/32) * Real.exp (-(c/32)*radius) := by
      rw [hqdef, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : (radius : ℝ) ≤ 8*t+7 := by exact_mod_cast (show radius ≤ 8*t+7 by omega)
      nlinarith [mul_le_mul_of_nonneg_left this hc.le]
    refine h5.trans ((mul_le_mul_of_nonneg_left hqr (by positivity)).trans ?_)
    have h6 : 0 ≤ 2*Real.exp (c/32*(8*t₀)) * ((D.b i.val)^P * (1+(A.card : ℝ))^P) *
        Real.exp (-(c/32)*radius) := by
      have := zero_le_one.trans hM1
      positivity
    rw [hQdef]
    linear_combination h6

end SigmaModel.CalPosteriorAgreement

namespace SigmaModel

open Compact Stiff Cal CalPosteriorAgreement

/-- p.cal.posterior, agreement of two reverse runs on local tests with fourth norm at most one
(P2:L4657–4661, L4672–4707), from the one-step bound and the support of the reverse steps. -/
theorem CalPosteriorAgreement.proof_of (step : CalPosteriorStep.Stmt)
    (support : CalReverseStepSupport.Stmt) : CalPosteriorAgreement.Stmt := by
  unfold CalPosteriorStep.Stmt at step
  unfold CalPosteriorAgreement.Stmt
  refine Cal.forLargeRules_mono (fun r hr h => ?_) step
  obtain ⟨C, c, P, hC0, hc, H₀, hH₀, h⟩ := h
  obtain ⟨H₁, -, support⟩ := support r hr
  have hr' := hr
  unfold Rules.Valid at hr'
  obtain ⟨-, hL, -, -, -, -, -, -, -, -, -, -, -, -, hCL, -⟩ := hr'
  obtain ⟨K, hK, t₀, ht₀, hdecay⟩ := exists_decay C c (r.CL*(r.CL+1)) P r.L hC0 hc
    (by positivity) (by omega)
  set C₁ := 5*K*Real.exp (7*c/32) + 2*Real.exp (c/32*(8*t₀)) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨C₁+2, 3*(c/32)/4, P, by positivity, by positivity, max H₀ H₁,
    hH₀.trans (le_max_left _ _), ?_⟩
  intro s hs D hH E hE app i
  have := s.levelNeZero hs true i
  intro A hA j hj f hf h4 V V' hV hV' radius heq
  have hH0 : H₀ ≤ s.H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ s.H := hH₀.trans hH0
  have hCI : r.ChainInput D := hE.1
  have hstepA : StepAgreement r E C c P := fun u => by
    have := s.levelNeZero hs true u.source
    intro B hB g hg hg1 hgloc W W' hW hW' ρ hρ
    exact (h s hs D hH0 E hE u B hB g hg hg1 hgloc).1 W W' hW hW' ρ hρ
  have hsupp : ∀ k : Fin s.J, ∀ W ∈ levelSupport D r.t true k.succ,
      stepKernel E k W (levelSupport D r.t true k.castSucc)ᶜ = 0 := by
    intro k W hW
    have h1 := ((support s hs D ((le_max_right _ _).trans hH) hCI true k).1 W hW).2
    have h2 : E.ReverseEquations r.φ r.t r.a₂ r.cut := hE.2.2.2.2.1
    have h3 := h2.2.1 k W hW
    change E.reverse.steps k W (levelSupport D r.t true k.castSucc)ᶜ = 0
    rw [h3]
    exact h1
  have hb : 1 ≤ D.b i.val := (strength_le hr hCI hH1 (le_refl i)).1
  set M := Real.exp (c/32*radius/4) with hMdef
  have hM : 0 < M := Real.exp_pos _
  have hcut : LocalTest hs true i A j (cutTest M f) := by
    refine ⟨measurable_cutTest M hf.1, fun x x' hx => ?_⟩
    unfold cutTest
    rw [hf.2 x x' hx]
  have h5 := agree_bounded hr hH1 hE hc hK ht₀ hstepA hsupp hdecay app i A hA j hj
    (cutTest M f) hcut (abs_cutTest_le hM f) V V' hV hV' radius heq
  rw [← hC₁] at h5
  have htr : ∀ W ∈ startSupport D r true app i,
      |(∫ z, f (j.field z) ∂E.reverseRun app i W) -
        M * ∫ z, cutTest M f (j.field z) ∂E.reverseRun app i W| ≤ 1/M^3 := by
    intro W hW
    have := isProbability_reverseRun hE app i W
    have hΦ : Measurable fun z : Run s true => f (j.field z) := by
      match j, f, hf with
      | none, f, hf =>
        exact hf.1.comp (show Measurable fun z : Run s true => z.q by unfold Run.q; fun_prop)
      | some l, f, hf =>
        exact hf.1.comp (show Measurable fun z : Run s true => z.v l by unfold Run.v; fun_prop)
    exact abs_integral_sub_cut_le (E.reverseRun app i W) hΦ (h4 W hW).1 (h4 W hW).2 hM
  have h6 := abs_le.mp (htr V hV)
  have h7 := abs_le.mp (htr V' hV')
  have h5' : |M * (∫ z, cutTest M f (j.field z) ∂E.reverseRun app i V) -
      M * ∫ z, cutTest M f (j.field z) ∂E.reverseRun app i V'| ≤
        M * (C₁ * (D.b i.val)^P * (1+(A.card : ℝ))^P * Real.exp (-(c/32)*radius)) := by
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left h5 hM.le
  have e1 : M * Real.exp (-(c/32)*radius) = Real.exp (-(3*(c/32)/4)*radius) := by
    rw [hMdef, ← Real.exp_add]
    ring_nf
  have e2 : 1/M^3 = Real.exp (-(3*(c/32)/4)*radius) := by
    rw [hMdef, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have h9 : M * (C₁ * (D.b i.val)^P * (1+(A.card : ℝ))^P * Real.exp (-(c/32)*radius)) =
      C₁ * (D.b i.val)^P * (1+(A.card : ℝ))^P * Real.exp (-(3*(c/32)/4)*radius) := by
    rw [← e1]; ring
  rw [h9] at h5'
  have h8 := abs_le.mp h5'
  rw [e2] at h6 h7
  have hM1 : 1 ≤ (D.b i.val)^P * (1+(A.card : ℝ))^P :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) A.card]))
  have h10 : Real.exp (-(3*(c/32)/4)*radius) ≤
      (D.b i.val)^P * (1+(A.card : ℝ))^P * Real.exp (-(3*(c/32)/4)*radius) :=
    le_mul_of_one_le_left (Real.exp_pos _).le hM1
  rw [abs_le]
  constructor
  · linear_combination h6.1 + h7.2 + h8.1 + 2*h10
  · linear_combination h6.2 + h7.1 + h8.2 + 2*h10

end SigmaModel
