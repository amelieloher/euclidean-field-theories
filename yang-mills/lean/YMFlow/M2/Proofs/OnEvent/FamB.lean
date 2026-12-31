module

public import YMFlow.M2.Proofs.OnEvent.Fam
public import YMFlow.Lib.OneStep.OneStep05

/-!
# OnEvent: the sums of (e.everyfield)

For a family of terms with (e.everyfield), summed over the terms and over all links but the first: the total, the
tail of the terms which reach distance `R` from the first link, the dependence on the field in the ball of radius `R`
only, the Lipschitz bound.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ} {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ} {c C β : ℝ}

/-- The term `t` depends on a link at distance at least `R` from `e`. -/
def Far (r : ι → Field ℤ (Lie N) → ℝ) (e : Link ℤ) (R : ℝ) (t : ι) : Prop :=
  ∃ f, DependsOnLink (r t) f ∧ R ≤ (ldist e f : ℝ)

/-- The bound of (e.everyfield). -/
def efb (c C β R : ℝ) : ℝ := C * β ^ C * Real.exp (-(c * R) / (1 + Real.log β ^ 2))

/-- The bound does not depend on the link. -/
theorem dirDeriv_indep {F : Field ℤ (Lie N) → ℝ} {e : Link ℤ} (h : ¬ DependsOnLink F e) (A : Field ℤ (Lie N))
    {j : ℕ} (hF : SmoothSlices j F) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) {i : Fin j} (hi : es i = e) :
    dirDeriv F A es Xs = 0 := by
  set T : (Fin j → ℝ) →L[ℝ] (Fin j → ℝ) :=
    ContinuousLinearMap.pi fun k => if k = i then 0 else ContinuousLinearMap.proj k
  have hT : ∀ t k, T t k = if k = i then 0 else t k := fun t k => by
    simp only [T, ContinuousLinearMap.coe_pi']; split_ifs <;> rfl
  have he : (fun t : Fin j → ℝ => F (A + ∑ k, t k • atLink (es k) (Xs k))) =
      (fun t : Fin j → ℝ => F (A + ∑ k, t k • atLink (es k) (Xs k))) ∘ T := by
    funext t
    by_contra hne
    refine h ⟨_, _, fun e' he' => ?_, hne⟩
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hT]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [atLink, hi, he']
    · rw [if_neg hk]
  rw [dirDeriv, he, ContinuousLinearMap.iteratedFDeriv_comp_right _ (hF j A es Xs) 0 le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ i (funext fun k => ?_)
  rw [hT]
  by_cases hk : k = i
  · rw [if_pos hk]; rfl
  · rw [if_neg hk, Pi.single_eq_of_ne hk]; rfl

/-- A derivative depends only on the links of which the function is a function. -/
theorem dirDeriv_agree {F : Field ℤ (Lie N) → ℝ} {X : Set (Link ℤ)} (hF : DependsOn F X) {A A' : Field ℤ (Lie N)}
    (hA : ∀ e ∈ X, A e = A' e) {j : ℕ} (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv F A es Xs - dirDeriv F A' es Xs = 0 := by
  have : (fun t : Fin j → ℝ => F (A + ∑ k, t k • atLink (es k) (Xs k))) =
      fun t : Fin j → ℝ => F (A' + ∑ k, t k • atLink (es k) (Xs k)) :=
    funext fun t => hF _ _ fun e he => by rw [Pi.add_apply, Pi.add_apply, hA e he]
  rw [dirDeriv, dirDeriv, this, sub_self]

/-- The sizes in (e.everyfield), as a function on all terms. -/
def sz (r : ι → Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ) {j : ℕ}
    (p : ι × (Fin j → Link ℤ)) : ℝ≥0∞ :=
  {i | DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e f : ℝ)}.indicator
    (fun i => dirDerivSup (r i) A (Fin.cons e p.2 : Fin (j + 1) → Link ℤ)) p.1

theorem tsum_sz_le (hr : EveryFieldFam c C β r) (A : Field ℤ (Lie N)) (e : Link ℤ) {R : ℝ} (hR : 0 ≤ R) {j : ℕ}
    (hj : j < 6) : ∑' p : ι × (Fin j → Link ℤ), sz r A e R p ≤ ENNReal.ofReal (efb c C β R) := by
  refine le_trans (le_of_eq ?_) (hr.2 A e R hR j hj)
  rw [ENNReal.tsum_prod', everyFieldSumFam,
    show ∑' i : {i : ι // DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e f : ℝ)},
      ∑' es : Fin j → Link ℤ, dirDerivSup (r i.1) A (Fin.cons e es : Fin (j + 1) → Link ℤ) = _ from
    tsum_subtype {i | DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e f : ℝ)}
      fun i => ∑' es : Fin j → Link ℤ, dirDerivSup (r i) A (Fin.cons e es : Fin (j + 1) → Link ℤ)]
  refine tsum_congr fun i => ?_
  by_cases h : i ∈ {i | DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e f : ℝ)}
  · rw [Set.indicator_of_mem h]; exact tsum_congr fun es => Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h]
    exact ENNReal.tsum_eq_zero.2 fun es => Set.indicator_of_notMem h _

theorem enorm_le_sz (hr : EveryFieldFam c C β r) (A : Field ℤ (Lie N)) (e : Link ℤ) {R : ℝ} {j : ℕ} (hj : j < 6)
    (p : ι × (Fin j → Link ℤ)) (hp : Far r e R p.1) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖dirDeriv (r p.1) A (Fin.cons e p.2) Xs‖ₑ ≤ sz r A e R p := by
  by_cases h : DependsOnLink (r p.1) e
  · rw [sz, Set.indicator_of_mem
      (show p.1 ∈ {i | DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ R ≤ (ldist e f : ℝ)} from ⟨h, hp⟩)]
    exact YMFlow.Lib.OneStep.enorm_le_dirDerivSup _ _ _ _ hX
  · rw [dirDeriv_indep h A (fun k A es Xs => (hr.1 p.1 k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6)))
      _ Xs (i := 0) rfl, enorm_zero]
    exact bot_le

theorem far_zero (e : Link ℤ) (t : ι) (h : DependsOnLink (r t) e) : Far r e 0 t := ⟨e, h, Nat.cast_nonneg _⟩

theorem enorm_le_sz_zero (hr : EveryFieldFam c C β r) (A : Field ℤ (Lie N)) (e : Link ℤ) {j : ℕ} (hj : j < 6)
    (p : ι × (Fin j → Link ℤ)) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖dirDeriv (r p.1) A (Fin.cons e p.2) Xs‖ₑ ≤ sz r A e 0 p := by
  by_cases h : DependsOnLink (r p.1) e
  · exact enorm_le_sz hr A e hj p (far_zero e p.1 h) Xs hX
  · rw [dirDeriv_indep h A (fun k A es Xs => (hr.1 p.1 k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6)))
      _ Xs (i := 0) rfl, enorm_zero]
    exact bot_le

/-- **The total.** -/
theorem tsum_all_le (hr : EveryFieldFam c C β r) (A : Field ℤ (Lie N)) (e : Link ℤ) {j : ℕ} (hj : j < 6)
    (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' p : ι × (Fin j → Link ℤ), ‖dirDeriv (r p.1) A (Fin.cons e p.2) Xs‖ₑ ≤ ENNReal.ofReal (efb c C β 0) :=
  (ENNReal.tsum_le_tsum fun p => enorm_le_sz_zero hr A e hj p Xs hX).trans (tsum_sz_le hr A e le_rfl hj)

open Classical in
/-- **The tail.** -/
theorem tsum_far_le (hr : EveryFieldFam c C β r) (A : Field ℤ (Lie N)) (e : Link ℤ) {R : ℝ} (hR : 0 ≤ R) {j : ℕ}
    (hj : j < 6) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' p : ι × (Fin j → Link ℤ), (if Far r e R p.1 then ‖dirDeriv (r p.1) A (Fin.cons e p.2) Xs‖ₑ else 0) ≤
      ENNReal.ofReal (efb c C β R) := by
  refine (ENNReal.tsum_le_tsum fun p => ?_).trans (tsum_sz_le hr A e hR hj)
  split_ifs with h
  · exact enorm_le_sz hr A e hj p h Xs hX
  · exact bot_le

/-- A function of finitely many links, none of them at distance `≥ R` from `e`, is a function of the ball. -/
theorem dependsOn_ball {F : Field ℤ (Lie N) → ℝ} (hF : ∃ X : Finset (Link ℤ), DependsOn F (X : Set (Link ℤ)))
    {e : Link ℤ} {R : ℝ} (h : ¬ ∃ f, DependsOnLink F f ∧ R ≤ (ldist e f : ℝ)) :
    DependsOn F {f | (ldist e f : ℝ) < R} := by
  classical
  obtain ⟨X, hX⟩ := hF
  have key : ∀ (S : Finset (Link ℤ)) (U U' : Field ℤ (Lie N)), (∀ f ∈ S, R ≤ (ldist e f : ℝ)) →
      (∀ f ∉ S, U f = U' f) → F U = F U' := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro U U' _ hU; rw [funext fun f => hU f (notMem_empty f)]
    | insert a S _ ih =>
      intro U U' hS hU
      have h1 : F U = F (Function.update U a (U' a)) := by
        by_contra hne
        exact h ⟨a, ⟨U, _, fun f hf => (Function.update_of_ne hf _ _).symm, hne⟩, hS a (mem_insert_self a S)⟩
      rw [h1]
      refine ih _ _ (fun f hf => hS f (mem_insert_of_mem hf)) fun f hf => ?_
      by_cases hfa : f = a
      · subst hfa; simp
      · rw [Function.update_of_ne hfa]; exact hU f (by simp [hfa, hf])
  intro U U' hU
  have h1 : F U' = F fun f => if f ∈ X then U' f else U f := hX _ _ fun f hf => by
    rw [if_pos (mem_coe.1 hf)]
  rw [h1]
  refine key (X.filter fun f => R ≤ (ldist e f : ℝ)) _ _ (fun f hf => (mem_filter.1 hf).2) fun f hf => ?_
  by_cases hfX : f ∈ X
  · rw [if_pos hfX]; exact hU f (by simpa [hfX] using hf)
  · rw [if_neg hfX]

/-- **Two fields which agree in the ball of radius `R`.** -/
theorem tsum_agree_le (hr : EveryFieldFam c C β r)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) {A A' : Field ℤ (Lie N)} (e : Link ℤ)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ f, (ldist e f : ℝ) < R → A f = A' f) {j : ℕ} (hj : j < 6)
    (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' p : ι × (Fin j → Link ℤ), ‖dirDeriv (r p.1) A (Fin.cons e p.2) Xs - dirDeriv (r p.1) A' (Fin.cons e p.2) Xs‖ₑ ≤
      2 * ENNReal.ofReal (efb c C β R) := by
  classical
  rw [two_mul]
  refine le_trans ?_ (add_le_add (tsum_far_le hr A e hR hj Xs hX) (tsum_far_le hr A' e hR hj Xs hX))
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases h : Far r e R p.1
  · rw [if_pos h, if_pos h]; exact enorm_sub_le
  · rw [dirDeriv_agree (dependsOn_ball (hfin p.1) h) (fun f hf => hA f hf), enorm_zero]
    exact bot_le

/-- The Lipschitz bound for finitely many terms. -/
theorem sum_lip_le (hr : EveryFieldFam c C β r) (hM : 0 ≤ efb c C β 0) (A : Field ℤ (Lie N)) (S : Finset (Link ℤ))
    (v : S → Lie N) (hv : ∀ f, ‖v f‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (e : Link ℤ) {j : ℕ} (hj : j + 1 < 6)
    (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) (P : Finset (ι × (Fin j → Link ℤ))) :
    ∑ p ∈ P, |dirDeriv (r p.1) (A + δ • extL S v) (Fin.cons e p.2) Xs - dirDeriv (r p.1) A (Fin.cons e p.2) Xs| ≤
      efb c C β 0 * δ := by
  set d : ι × (Fin j → Link ℤ) → ℝ → ℝ := fun p t => dirDeriv (r p.1) (A + t • extL S v) (Fin.cons e p.2) Xs
  set d' : ι × (Fin j → Link ℤ) → ℝ → ℝ := fun p t => ∑ f : S, dirDeriv (r p.1) (A + t • extL S v)
    (Fin.cons e (Fin.cons f.1 p.2) : Fin (j + 2) → Link ℤ) (Fin.cons (Xs 0) (Fin.cons (v f) (Fin.tail Xs)))
  have hd : ∀ p t, HasDerivAt (d p) (d' p t) t := fun p t =>
    hasDerivAt_dirDeriv (fun k A es Xs => (hr.1 p.1 k A es Xs).of_le (by exact_mod_cast (by omega : j + 2 ≤ 6)))
      A S v e p.2 Xs t
  have hXf : ∀ (f : S) (i : Fin (j + 2)),
      ‖(Fin.cons (Xs 0) (Fin.cons (v f) (Fin.tail Xs)) : Fin (j + 2) → Lie N) i‖ ≤ 1 := fun f i => by
    refine Fin.cases (hX 0) (fun i => ?_) i
    exact Fin.cases (hv f) (fun i => hX i.succ) i
  have hb : ∀ t, ∑ p ∈ P, |d' p t| ≤ efb c C β 0 := fun t => by
    have h1 : ∑ p ∈ P, ∑ f : S, ‖dirDeriv (r p.1) (A + t • extL S v) (Fin.cons e (Fin.cons f.1 p.2) :
        Fin (j + 2) → Link ℤ) (Fin.cons (Xs 0) (Fin.cons (v f) (Fin.tail Xs)))‖ₑ ≤ ENNReal.ofReal (efb c C β 0) := by
      refine le_trans ?_ (tsum_sz_le hr (A + t • extL S v) e le_rfl hj)
      rw [← Finset.sum_product']
      have hinj : Function.Injective fun q : (ι × (Fin j → Link ℤ)) × S =>
          ((q.1.1, Fin.cons q.2.1 q.1.2) : ι × (Fin (j + 1) → Link ℤ)) := by
        rintro ⟨⟨a, b⟩, f⟩ ⟨⟨a', b'⟩, f'⟩ h
        simp only [Prod.mk.injEq] at h
        have h2 := h.2
        have h3 := congrFun h2 0
        have h4 : b = b' := funext fun i => by have := congrFun h2 i.succ; simpa using this
        simp only [Fin.cons_zero] at h3
        rw [h.1, h4, Subtype.ext h3]
      refine le_trans (Finset.sum_le_sum fun q _ => enorm_le_sz_zero hr (A + t • extL S v) e hj
        ((q.1.1, Fin.cons q.2.1 q.1.2) : ι × (Fin (j + 1) → Link ℤ)) _ (hXf q.2)) ?_
      exact (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
    have h2 : ENNReal.ofReal (∑ p ∈ P, |d' p t|) ≤ ENNReal.ofReal (efb c C β 0) := by
      refine le_trans ?_ h1
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Real.enorm_eq_ofReal_abs]
      exact enorm_sum_le _ _
    exact (ENNReal.ofReal_le_ofReal_iff hM).1 h2
  set σ : ι × (Fin j → Link ℤ) → ℝ := fun p => if 0 ≤ d p δ - d p 0 then 1 else -1
  have hσ : ∀ p, |σ p| = 1 := fun p => by simp only [σ]; split_ifs <;> simp
  have hσ' : ∀ p, |d p δ - d p 0| = σ p * (d p δ - d p 0) := fun p => by
    simp only [σ]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := δ) (f := fun t => ∑ p ∈ P, σ p * d p t)
    (f' := fun t => ∑ p ∈ P, σ p * d' p t) (C := efb c C β 0)
    (fun t _ => (HasDerivAt.fun_sum fun p _ => (hd p t).const_mul (σ p)).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (hb t))
      exact Finset.sum_congr rfl fun p _ => by rw [abs_mul, hσ, one_mul]) δ ⟨hδ, le_rfl⟩
  have e0 : ∀ p, d p 0 = dirDeriv (r p.1) A (Fin.cons e p.2) Xs := fun p => by simp only [d, zero_smul, add_zero]
  have e1 : ∑ p ∈ P, |dirDeriv (r p.1) (A + δ • extL S v) (Fin.cons e p.2) Xs -
      dirDeriv (r p.1) A (Fin.cons e p.2) Xs| = ∑ p ∈ P, σ p * d p δ - ∑ p ∈ P, σ p * d p 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [← e0, ← mul_sub]; exact hσ' p
  rw [e1]
  refine (le_abs_self _).trans ?_
  simpa using hm

/-- **The Lipschitz bound.** -/
theorem tsum_lip_le (hr : EveryFieldFam c C β r) (hM : 0 ≤ efb c C β 0) (A : Field ℤ (Lie N)) (S : Finset (Link ℤ))
    (w : S → Lie N) {δ : ℝ} (hδ : 0 ≤ δ) (hw : ∀ f, ‖w f‖ ≤ δ) (e : Link ℤ) {j : ℕ} (hj : j + 1 < 6)
    (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' p : ι × (Fin j → Link ℤ), ‖dirDeriv (r p.1) (A + extL S w) (Fin.cons e p.2) Xs -
      dirDeriv (r p.1) A (Fin.cons e p.2) Xs‖ₑ ≤ ENNReal.ofReal (efb c C β 0 * δ) := by
  have hw' : extL S w = δ • extL S (δ⁻¹ • w) := by
    rcases hδ.eq_or_lt with h | h
    · have : w = 0 := funext fun f => norm_le_zero_iff.1 ((hw f).trans h.ge)
      rw [this, ← h, zero_smul]; funext e; simp [extL_apply]
    · rw [← extL_smul, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  have hv : ∀ f, ‖(δ⁻¹ • w) f‖ ≤ 1 := fun f => by
    rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hδ]
    rcases hδ.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [inv_mul_le_iff₀ h, mul_one]; exact hw f
  rw [ENNReal.tsum_eq_iSup_sum, hw']
  refine iSup_le fun P => ?_
  have := sum_lip_le hr hM A S _ hv hδ e hj Xs hX P
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal this)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact Finset.sum_congr rfl fun p _ => Real.enorm_eq_ofReal_abs _

end YMFlow.M2.Proofs.OnEvent
