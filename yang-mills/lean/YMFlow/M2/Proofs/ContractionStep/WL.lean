module

public import YMFlow.M2.Proofs.ContractionStep.Dep
public import YMFlow.M2.Proofs.ContractionStep.Labels
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06

/-!
# p.contraction: a translation invariant family of terms as the functions `a_X` of a weakly local action

Data: orbits `τ : T` (countable), base functions `G τ` of the group valued fields, depending on finite sets
`Y τ`, and `s ≠ 0`. The terms are `r (τ, y) A = G τ (θ_y exp(sA))`. The exact link set of `r (τ, 0)` is
`D τ`; the orbit gets the label `X_τ = D τ + o_τ` (`Labels`) and `a_{X_τ} = G τ ∘ θ_{o_τ}`; `a_X = 0` off the
labels. The term `(x, X_τ)` of the weakly local action is `r (τ, x + o_τ)`, and the sums over the terms are
the sums over the pairs `(τ, y)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

variable {N : ℕ} {T : Type}

/-- The base term `A ↦ G τ (exp(sA))`. -/
def rB (s : ℝ) (G : T → Field ℤ (SU N) → ℝ) (τ : T) (A : Field ℤ (Lie N)) : ℝ := G τ (expField (s • A))

/-- The term `(τ, y)`: `A ↦ G τ (θ_y exp(sA))`. -/
def rT (s : ℝ) (G : T → Field ℤ (SU N) → ℝ) (p : T × Pt ℤ) (A : Field ℤ (Lie N)) : ℝ :=
  G p.1 (translate p.2 (expField (s • A)))

/-- The exact link set of the base term. -/
def Dset (s : ℝ) (G : T → Field ℤ (SU N) → ℝ) (Y : T → Finset (Link ℤ)) (τ : T) : Finset (Link ℤ) :=
  depSet (rB s G τ) (Y τ)

variable [Countable T]

open Classical in
/-- The functions `a_X`. -/
def aFun (s : ℝ) (G : T → Field ℤ (SU N) → ℝ) (Y : T → Finset (Link ℤ)) (X : Finset (Link ℤ)) :
    Field ℤ (SU N) → ℝ :=
  if h : ∃ τ, (Dset s G Y τ).Nonempty ∧ label (Dset s G Y) τ = X then
    fun U => G (Classical.choose h) (translate (offset (Dset s G Y) (Classical.choose h)) U)
  else 0

variable {s : ℝ} {G : T → Field ℤ (SU N) → ℝ} {Y : T → Finset (Link ℤ)}

theorem aFun_label {τ : T} (hτ : (Dset s G Y τ).Nonempty) :
    aFun s G Y (label (Dset s G Y) τ) = fun U => G τ (translate (offset (Dset s G Y) τ) U) := by
  have h : ∃ τ', (Dset s G Y τ').Nonempty ∧ label (Dset s G Y) τ' = label (Dset s G Y) τ := ⟨τ, hτ, rfl⟩
  have hc : Classical.choose h = τ :=
    label_injective _ (Classical.choose_spec h).1 hτ (Classical.choose_spec h).2
  unfold aFun
  rw [dif_pos h, hc]

theorem aFun_not {X : Finset (Link ℤ)} (h : ¬ ∃ τ, (Dset s G Y τ).Nonempty ∧ label (Dset s G Y) τ = X) :
    aFun s G Y X = 0 := by
  unfold aFun
  rw [dif_neg h]

omit [Countable T] in
theorem rB_dependsOn (hY : ∀ τ, DependsOn (G τ) (Y τ : Set (Link ℤ))) (τ : T) :
    DependsOn (rB s G τ) (Y τ : Set (Link ℤ)) := fun A A' h =>
  hY τ _ _ fun e he => by simp only [expField, Pi.smul_apply, h e he]

omit [Countable T] in
theorem G_dependsOn_Dset (hs : s ≠ 0) (hY : ∀ τ, DependsOn (G τ) (Y τ : Set (Link ℤ))) (τ : T) :
    DependsOn (G τ) (Dset s G Y τ : Set (Link ℤ)) :=
  dependsOn_of_exp hs (dependsOn_depSet (rB_dependsOn hY τ))

theorem aFun_dep (hs : s ≠ 0) (hY : ∀ τ, DependsOn (G τ) (Y τ : Set (Link ℤ))) (X : Finset (Link ℤ)) :
    DependsOn (aFun s G Y X) (X : Set (Link ℤ)) := by
  by_cases h : ∃ τ, (Dset s G Y τ).Nonempty ∧ label (Dset s G Y) τ = X
  · obtain ⟨τ, hτ, rfl⟩ := h
    rw [aFun_label hτ, label_eq]
    exact Lib.Torus.dependsOn_shift (G_dependsOn_Dset hs hY τ) _
  · rw [aFun_not h]
    intro _ _ _; rfl

theorem aFun_gauge (hg : ∀ τ, GaugeInv (G τ)) (X : Finset (Link ℤ)) : GaugeInv (aFun s G Y X) := by
  by_cases h : ∃ τ, (Dset s G Y τ).Nonempty ∧ label (Dset s G Y) τ = X
  · obtain ⟨τ, hτ, rfl⟩ := h
    rw [aFun_label hτ]
    intro g U
    show G τ (translate _ (gaugeAct g U)) = G τ (translate _ U)
    rw [Lib.Misc.translate_gaugeAct]
    exact hg τ _ _
  · rw [aFun_not h]
    intro _ _; rfl

/-! ## Smoothness -/

theorem aFun_smooth (hsm : ∀ τ, IsCk 6 (G τ) (Y τ))
    (X : Finset (Link ℤ)) : IsCk 3 (aFun s G Y X) X := by
  classical
  by_cases h : ∃ τ, (Dset s G Y τ).Nonempty ∧ label (Dset s G Y) τ = X
  · obtain ⟨τ, hτ, rfl⟩ := h
    rw [aFun_label hτ]
    set o := offset (Dset s G Y) τ
    set X := label (Dset s G Y) τ
    have hXY : ∀ e ∈ X, ((e.1 - o, e.2) : Link ℤ) ∈ Y τ := fun e he => by
      have he' : e ∈ shiftLinks o (Dset s G Y τ) := he
      rw [Lib.Torus.mem_shiftLinks] at he'
      exact depSet_subset _ _ he'
    set L : (X → Lie N) → (Y τ → Lie N) := fun a y =>
      if hy : ((y.1.1 + o, y.1.2) : Link ℤ) ∈ X then a ⟨_, hy⟩ else 0
    have hL : ContDiff ℝ 3 L := by
      refine contDiff_pi.2 fun y => ?_
      by_cases hy : ((y.1.1 + o, y.1.2) : Link ℤ) ∈ X
      · simp only [L, dif_pos hy]
        exact contDiff_apply ℝ (Lie N) (⟨_, hy⟩ : X)
      · simp only [L, dif_neg hy]
        exact contDiff_const
    have hL0 : L 0 = 0 := by
      funext y; simp only [L]; split_ifs <;> rfl
    intro U
    have hch : ∀ a, chart (fun U => G τ (translate o U)) X U a = chart (G τ) (Y τ) (translate o U) (L a) := by
      intro a
      show G τ (translate o (expMul (extendZero X a) U)) =
        G τ (expMul (extendZero (Y τ) (L a)) (translate o U))
      congr 1
      funext e
      simp only [translate, expMul, extendZero, L]
      by_cases he : ((e.1 + o, e.2) : Link ℤ) ∈ X
      · have heY : e ∈ Y τ := by simpa using hXY _ he
        rw [dif_pos he, dif_pos heY, dif_pos he]
      · rw [dif_neg he]
        by_cases heY : e ∈ Y τ
        · rw [dif_pos heY, dif_neg he]
        · rw [dif_neg heY]
    have h6 : ContDiffAt ℝ 3 (chart (G τ) (Y τ) (translate o U)) (L 0) := by
      rw [hL0]; exact (hsm τ (translate o U)).of_le (by norm_num)
    refine (h6.comp (0 : X → Lie N) hL.contDiffAt).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun a => hch a
  · rw [aFun_not h]
    intro U
    exact contDiffAt_const

/-! ## The terms and the sums over them -/

/-- The pair `(τ, y)` gives the term `(y - o_τ, X_τ)`. -/
def phi (s : ℝ) (G : T → Field ℤ (SU N) → ℝ) (Y : T → Finset (Link ℤ))
    (p : {p : T × Pt ℤ // (Dset s G Y p.1).Nonempty}) : Pt ℤ × Finset (Link ℤ) :=
  (p.1.2 - offset (Dset s G Y) p.1.1, label (Dset s G Y) p.1.1)

theorem phi_injective : Function.Injective (phi s G Y) := by
  rintro ⟨⟨τ, y⟩, hτ⟩ ⟨⟨τ', y'⟩, hτ'⟩ h
  simp only [phi, Prod.mk.injEq] at h
  have hττ : τ = τ' := label_injective _ hτ hτ' h.2
  subst hττ
  have hy : y = y' := by simpa using h.1
  subst hy
  rfl

theorem tsum_eq_phi {M : Type} [AddCommMonoid M] [TopologicalSpace M] (f : Pt ℤ × Finset (Link ℤ) → M)
    (hf : ∀ t : Pt ℤ × Finset (Link ℤ),
      (¬ ∃ τ, (Dset s G Y τ).Nonempty ∧ label (Dset s G Y) τ = t.2) → f t = 0) :
    ∑' t, f t = ∑' p, f (phi s G Y p) := by
  refine (phi_injective.tsum_eq fun t ht => ?_).symm
  by_contra hr
  apply ht
  apply hf
  rintro ⟨τ, hτ, hl⟩
  apply hr
  refine ⟨⟨(τ, t.1 + offset (Dset s G Y) τ), hτ⟩, ?_⟩
  simp only [phi, add_sub_cancel_right, hl]

theorem wlTerm_phi {β : ℝ} (hβ : s = β ^ (-(1 : ℝ) / 2)) (p : {p : T × Pt ℤ // (Dset s G Y p.1).Nonempty}) :
    wlTerm (aFun s G Y) β (phi s G Y p) = rT s G p.1 := by
  subst hβ
  funext A
  obtain ⟨⟨τ, y⟩, hτ⟩ := p
  simp only [wlTerm, phi, rT]
  simp only [aFun_label hτ, Lib.Misc.translate_translate, add_sub_cancel]

theorem wlTerm_not {β : ℝ} {t : Pt ℤ × Finset (Link ℤ)}
    (h : ¬ ∃ τ, (Dset s G Y τ).Nonempty ∧ label (Dset s G Y) τ = t.2) :
    wlTerm (aFun s G Y) β t = 0 := by
  funext A
  simp only [wlTerm, aFun_not h, Pi.zero_apply]

theorem shiftLinks_phi (p : {p : T × Pt ℤ // (Dset s G Y p.1).Nonempty}) :
    shiftLinks (phi s G Y p).1 (phi s G Y p).2 = shiftLinks p.1.2 (Dset s G Y p.1.1) := by
  simp only [phi, label_eq, shiftLinks_shiftLinks, add_sub_cancel]

omit [Countable T] in
theorem rT_eq_rB (p : T × Pt ℤ) : rT s G p = fun A => rB s G p.1 (translate p.2 A) := rfl

omit [Countable T] in
theorem mem_shift_Dset_iff (hY : ∀ τ, DependsOn (G τ) (Y τ : Set (Link ℤ))) (p : T × Pt ℤ) (e : Link ℤ) :
    e ∈ shiftLinks p.2 (Dset s G Y p.1) ↔ DependsOnLink (rT s G p) e := by
  rw [Lib.Torus.mem_shiftLinks, Dset, mem_depSet (rB_dependsOn hY p.1), rT_eq_rB, dependsOnLink_comp_translate]

omit [Countable T] in
theorem rT_dependsOn_empty (hY : ∀ τ, DependsOn (G τ) (Y τ : Set (Link ℤ))) {p : T × Pt ℤ}
    (hp : ¬ (Dset s G Y p.1).Nonempty) : DependsOn (rT s G p) (∅ : Set (Link ℤ)) := by
  have h0 : Dset s G Y p.1 = ∅ := Finset.not_nonempty_iff_eq_empty.1 hp
  have hd := dependsOn_depSet (rB_dependsOn (s := s) hY p.1)
  intro A A' _
  rw [rT_eq_rB]
  apply hd
  intro e he
  have : e ∈ Dset s G Y p.1 := he
  rw [h0] at this
  simp at this

omit [Countable T] in
theorem G_dependsOn_empty (hs : s ≠ 0) (hY : ∀ τ, DependsOn (G τ) (Y τ : Set (Link ℤ))) {τ : T}
    (hp : ¬ (Dset s G Y τ).Nonempty) : DependsOn (G τ) (∅ : Set (Link ℤ)) := by
  have h0 : Dset s G Y τ = ∅ := Finset.not_nonempty_iff_eq_empty.1 hp
  have := G_dependsOn_Dset hs hY τ
  rwa [h0, Finset.coe_empty] at this

/-! ## Sums over the terms -/

variable (hY : ∀ τ, DependsOn (G τ) (Y τ : Set (Link ℤ)))
include hY

/-- A sum over the terms of the weakly local action is the sum over the pairs `(τ, y)`, for a
functional which vanishes at the constant functions. -/
theorem tsum_wlTerm {M : Type} [AddCommMonoid M] [TopologicalSpace M] {β : ℝ} (hβ : s = β ^ (-(1 : ℝ) / 2))
    (Φ : (Field ℤ (Lie N) → ℝ) → M) (hΦ : ∀ r, DependsOn r (∅ : Set (Link ℤ)) → Φ r = 0) :
    ∑' t, Φ (wlTerm (aFun s G Y) β t) = ∑' p, Φ (rT s G p) := by
  rw [tsum_eq_phi (s := s) (G := G) (Y := Y) (fun t => Φ (wlTerm (aFun s G Y) β t))
    fun t ht => by rw [wlTerm_not ht]; exact hΦ _ fun _ _ _ => rfl]
  simp only [wlTerm_phi hβ]
  refine tsum_subtype_eq_of_support_subset (f := fun p => Φ (rT s G p)) fun p hp => ?_
  by_contra h
  exact hp (hΦ _ (rT_dependsOn_empty hY h))

/-- The same for the sums of differences of the group functions. -/
theorem tsum_aFun_diff (hs : s ≠ 0) (W W' : Field ℤ (SU N)) :
    ∑' t : Pt ℤ × Finset (Link ℤ), (aFun s G Y t.2 (translate t.1 W') - aFun s G Y t.2 (translate t.1 W)) =
      ∑' p : T × Pt ℤ, (G p.1 (translate p.2 W') - G p.1 (translate p.2 W)) := by
  rw [tsum_eq_phi (s := s) (G := G) (Y := Y)
    (fun t => aFun s G Y t.2 (translate t.1 W') - aFun s G Y t.2 (translate t.1 W))
    fun t ht => by simp only [aFun_not ht, Pi.zero_apply, sub_self]]
  have h1 : ∀ p : {p : T × Pt ℤ // (Dset s G Y p.1).Nonempty},
      aFun s G Y (phi s G Y p).2 (translate (phi s G Y p).1 W') -
        aFun s G Y (phi s G Y p).2 (translate (phi s G Y p).1 W) =
      G p.1.1 (translate p.1.2 W') - G p.1.1 (translate p.1.2 W) := by
    rintro ⟨⟨τ, y⟩, hτ⟩
    simp only [phi, aFun_label hτ, Lib.Misc.translate_translate, add_sub_cancel]
  simp only [h1]
  refine tsum_subtype_eq_of_support_subset
    (f := fun p : T × Pt ℤ => G p.1 (translate p.2 W') - G p.1 (translate p.2 W)) fun p hp => ?_
  by_contra h
  apply hp
  have h0 := G_dependsOn_empty hs hY h
  simp only [h0 (translate p.2 W') (translate p.2 W) (by simp), sub_self]

open scoped ENNReal in
/-- The sums of (e.decay): the terms whose support satisfies `P` are the pairs whose exact link set
satisfies `P`. -/
theorem tsum_cond_wlTerm {β : ℝ} (hβ : s = β ^ (-(1 : ℝ) / 2)) (P : Finset (Link ℤ) → Prop)
    (Φ : (Field ℤ (Lie N) → ℝ) → ℝ≥0∞) (hΦ : ∀ r, DependsOn r (∅ : Set (Link ℤ)) → Φ r = 0) :
    ∑' t : {t : Pt ℤ × Finset (Link ℤ) // P (shiftLinks t.1 t.2)}, Φ (wlTerm (aFun s G Y) β t.1) =
      ∑' p : {p : T × Pt ℤ // P (shiftLinks p.2 (Dset s G Y p.1))}, Φ (rT s G p.1) := by
  classical
  refine (tsum_subtype {t : Pt ℤ × Finset (Link ℤ) | P (shiftLinks t.1 t.2)}
      (fun t => Φ (wlTerm (aFun s G Y) β t))).trans
    (Eq.trans ?_ (tsum_subtype {p : T × Pt ℤ | P (shiftLinks p.2 (Dset s G Y p.1))}
      (fun p => Φ (rT s G p))).symm)
  rw [tsum_eq_phi (s := s) (G := G) (Y := Y) _ fun t ht => by
    simp only [Set.indicator, Set.mem_setOf_eq, wlTerm_not ht,
      hΦ (0 : Field ℤ (Lie N) → ℝ) (fun _ _ _ => rfl), ite_self]]
  have h1 : ∀ p : {p : T × Pt ℤ // (Dset s G Y p.1).Nonempty},
      {t : Pt ℤ × Finset (Link ℤ) | P (shiftLinks t.1 t.2)}.indicator
        (fun t => Φ (wlTerm (aFun s G Y) β t)) (phi s G Y p) =
      {p : T × Pt ℤ | P (shiftLinks p.2 (Dset s G Y p.1))}.indicator (fun p => Φ (rT s G p)) p.1 := by
    intro p
    simp only [Set.indicator, Set.mem_setOf_eq, shiftLinks_phi, wlTerm_phi hβ]
  simp only [h1]
  refine tsum_subtype_eq_of_support_subset
    (f := {p : T × Pt ℤ | P (shiftLinks p.2 (Dset s G Y p.1))}.indicator (fun p => Φ (rT s G p)))
    fun p hp => ?_
  by_contra h
  apply hp
  simp only [Set.indicator]
  split_ifs <;> simp [hΦ _ (rT_dependsOn_empty hY h)]

end YMFlow.M2.Proofs.ContractionStep
