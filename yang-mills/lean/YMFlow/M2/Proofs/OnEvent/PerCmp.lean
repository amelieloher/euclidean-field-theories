module

public import YMFlow.M2.Proofs.OnEvent.FamB
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Critical.Critical03

/-!
# OnEvent: the torus against `ℤ⁴` (09:322-334)

The sum over the lifts of given links of the torus of the derivatives of a family with (e.everyfield), at a periodic
field, against the derivatives on `ℤ⁴` at a field which agrees with it near the first link.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2
open scoped ENNReal

/-- A family with summable sizes. -/
theorem tsum_bound {κ : Type*} {f : κ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∑' k, ‖f k‖ₑ ≤ ENNReal.ofReal B) :
    Summable f ∧ |∑' k, f k| ≤ B := by
  have hne : ∑' k, ‖f k‖ₑ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable f := by
    refine Summable.of_norm ((ENNReal.summable_toReal hne).congr fun k => ?_)
    simp
  refine ⟨hs, ?_⟩
  have h1 := (enorm_tsum_le_tsum_enorm (f := f)).trans h
  rw [Real.enorm_eq_ofReal_abs] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h1

theorem tsum_swap {α κ : Type*} {g : α × κ → ℝ} (h : Summable g) : ∑' p, g p = ∑' b, ∑' a, g (a, b) := by
  rw [← (Equiv.prodComm κ α).tsum_eq]
  exact Summable.tsum_prod ((Equiv.prodComm κ α).summable_iff.2 h)

theorem tsum_slice {α κ : Type*} [DecidableEq κ] {g : α → ℝ} (b : κ)
    (h : Summable fun p : α × κ => if p.2 = b then g p.1 else 0) :
    Summable g ∧ ∑' p : α × κ, (if p.2 = b then g p.1 else 0) = ∑' a, g a := by
  constructor
  · refine (h.comp_injective (i := fun a => ((a, b) : α × κ)) fun a a' h => (Prod.mk.inj h).1).congr fun a => ?_
    simp
  · rw [h.tsum_prod]
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single b fun c hc => if_neg hc, if_pos rfl]

/-- Two lifts of one link of the torus. -/
theorem lift_far {L : ℕ+} {f g : Link ℤ} (h : projLink L f = projLink L g) (hne : f ≠ g) (e : Link ℤ) :
    (L : ℕ) ≤ ldist e f + ldist e g := by
  have h1 : proj L f.1 = proj L g.1 := (Prod.ext_iff.1 h).1
  have h2 : f.2 = g.2 := (Prod.ext_iff.1 h).2
  have hd : ∀ α, ∃ v : ℤ, f.1 α = g.1 α + (L : ℤ) * v := fun α => by
    have := congrFun h1 α
    have h3 : ((f.1 α : ℤ) : ZMod L) = ((g.1 α : ℤ) : ZMod L) := this
    obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3.symm
    exact ⟨v, by linarith⟩
  choose v hv using hd
  have hf : f.1 = g.1 + (L : ℤ) • v := funext fun α => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact hv α
  have hv0 : v ≠ 0 := fun h0 => hne (Prod.ext (by rw [hf, h0, smul_zero, add_zero]) h2)
  have := YMFlow.Lib.Resolvent.pdist_translate_ge L e.1 g.1 v hv0
  rw [← hf] at this
  unfold ldist
  omega

variable {N : ℕ} {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ} {c C β : ℝ}

/-- The lifts of links of the torus. -/
abbrev Lifts (L : ℕ+) {j : ℕ} (es : Fin j → Link ℤ) : Type :=
  (i : Fin j) → {f : Link ℤ // projLink L f = projLink L (es i)}

/-- **The sum over the lifts against the derivative on `ℤ⁴`.** -/
theorem abs_lifts_sub_le (hr : EveryFieldFam c C β r) (hM : 0 ≤ C * β ^ C)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) {A A' : Field ℤ (Lie N)} (e : Link ℤ)
    {R ρ : ℝ} (hR : 0 ≤ R) (hA : ∀ f, (ldist e f : ℝ) < R → A f = A' f) {L : ℕ+} (hL : R + ρ ≤ (L : ℕ)) {j : ℕ}
    (hj : j < 6) (es : Fin j → Link ℤ) (hes : ∀ i, (ldist e (es i) : ℝ) ≤ ρ)
    (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    (Summable fun t => dirDeriv (r t) A' (Fin.cons e es) Xs) ∧
    |∑' fs : Lifts L es, ∑' t, dirDeriv (r t) A (Fin.cons e fun i => (fs i).1) Xs -
      ∑' t, dirDeriv (r t) A' (Fin.cons e es) Xs| ≤ 3 * efb c C β R := by
  classical
  have hpos : ∀ R, 0 ≤ efb c C β R := fun R => mul_nonneg hM (Real.exp_pos _).le
  set f0 : Lifts L es := fun i => ⟨es i, rfl⟩
  set u : ι × Lifts L es → ι × (Fin j → Link ℤ) := fun p => (p.1, fun i => (p.2 i).1)
  have hu : Function.Injective u := fun p q h => by
    obtain ⟨t, a⟩ := p; obtain ⟨t', a'⟩ := q
    simp only [u, Prod.mk.injEq] at h
    rw [h.1, show a = a' from funext fun i => Subtype.ext (congrFun h.2 i)]
  set h1 : ι × Lifts L es → ℝ := fun p => dirDeriv (r p.1) A (Fin.cons e fun i => (p.2 i).1) Xs
  set h2 : ι × Lifts L es → ℝ := fun p => if p.2 = f0 then dirDeriv (r p.1) A' (Fin.cons e es) Xs else 0
  have s1 : ∑' p, ‖h1 p‖ₑ ≤ ENNReal.ofReal (efb c C β 0) :=
    (ENNReal.tsum_comp_le_tsum_of_injective hu fun p => ‖dirDeriv (r p.1) A (Fin.cons e p.2) Xs‖ₑ).trans
      (tsum_all_le hr A e hj Xs hX)
  have s2 : ∑' p, ‖h2 p‖ₑ ≤ ENNReal.ofReal (efb c C β 0) := by
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) ((ENNReal.tsum_comp_le_tsum_of_injective hu
      fun p => ‖dirDeriv (r p.1) A' (Fin.cons e p.2) Xs‖ₑ).trans (tsum_all_le hr A' e hj Xs hX))
    simp only [h2]
    split_ifs with h
    · simp only [u, h]; exact le_rfl
    · rw [enorm_zero]; exact bot_le
  have b1 := tsum_bound (hpos 0) s1
  have b2 := tsum_bound (hpos 0) s2
  have e2 := tsum_slice (g := fun t => dirDeriv (r t) A' (Fin.cons e es) Xs) f0 b2.1
  refine ⟨e2.1, ?_⟩
  have e1 := tsum_swap b1.1
  rw [← e1, ← e2.2, ← b1.1.tsum_sub b2.1]
  refine (tsum_bound (mul_nonneg (by norm_num) (hpos R)) ?_).2
  have hle : ∀ p, ‖h1 p - h2 p‖ₑ ≤
      ‖dirDeriv (r (u p).1) A (Fin.cons e (u p).2) Xs - dirDeriv (r (u p).1) A' (Fin.cons e (u p).2) Xs‖ₑ +
      if Far r e R (u p).1 then ‖dirDeriv (r (u p).1) A (Fin.cons e (u p).2) Xs‖ₑ else 0 := fun p => by
    simp only [h1, h2, u]
    by_cases h : p.2 = f0
    · rw [if_pos h, h]; exact le_self_add
    · rw [if_neg h, sub_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      have hne : (p.2 i).1 ≠ es i := fun h' => hi (Subtype.ext h')
      have hfar : R ≤ (ldist e (p.2 i).1 : ℝ) := by
        have h3 : ((L : ℕ) : ℝ) ≤ (ldist e (p.2 i).1 : ℝ) + ldist e (es i) := by
          exact_mod_cast lift_far (p.2 i).2 hne e
        have := hes i
        linarith
      by_cases hd : DependsOnLink (r p.1) (p.2 i).1
      · rw [if_pos (show Far r e R p.1 from ⟨_, hd, hfar⟩)]; exact le_add_self
      · rw [dirDeriv_indep hd A (fun k A es Xs => (hr.1 p.1 k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6)))
          _ Xs (i := i.succ) (by simp), enorm_zero]
        exact bot_le
  calc ∑' p, ‖h1 p - h2 p‖ₑ ≤ _ := ENNReal.tsum_le_tsum hle
    _ = _ := ENNReal.tsum_add
    _ ≤ 2 * ENNReal.ofReal (efb c C β R) + ENNReal.ofReal (efb c C β R) := add_le_add
        ((ENNReal.tsum_comp_le_tsum_of_injective hu fun p => ‖dirDeriv (r p.1) A (Fin.cons e p.2) Xs -
          dirDeriv (r p.1) A' (Fin.cons e p.2) Xs‖ₑ).trans (tsum_agree_le hr hfin e hR hA hj Xs hX))
        ((ENNReal.tsum_comp_le_tsum_of_injective hu fun p => if Far r e R p.1 then
          ‖dirDeriv (r p.1) A (Fin.cons e p.2) Xs‖ₑ else 0).trans (tsum_far_le hr A e hR hj Xs hX))
    _ = ENNReal.ofReal (3 * efb c C β R) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring

/-- Derivatives of a rescaled function. -/
theorem dirDeriv_rescale {S : Type} [CommRing S] [DecidableEq S] {F : Field S (Lie N) → ℝ} {j : ℕ}
    (hF : SmoothSlices j F) (κ : ℝ) (A : Field S (Lie N)) (es : Fin j → Link S) (Xs : Fin j → Lie N) :
    dirDeriv (fun B => F (κ • B)) A es Xs = κ ^ j * dirDeriv F (κ • A) es Xs := by
  have e : (fun t : Fin j → ℝ => F (κ • (A + ∑ i, t i • atLink (es i) (Xs i)))) =
      (fun t : Fin j → ℝ => F (κ • A + ∑ i, t i • atLink (es i) (Xs i))) ∘
        (κ • ContinuousLinearMap.id ℝ (Fin j → ℝ)) := by
    funext t
    simp only [Function.comp, smul_add, Finset.smul_sum, smul_smul]
    rfl
  rw [dirDeriv, e, ContinuousLinearMap.iteratedFDeriv_comp_right _ (hF j (κ • A) es Xs) 0 le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have e2 : (fun i : Fin j => (κ • ContinuousLinearMap.id ℝ (Fin j → ℝ)) (Pi.single i 1)) =
      fun i => κ • (Pi.single i 1 : Fin j → ℝ) := rfl
  rw [e2, ContinuousMultilinearMap.map_smul_univ, map_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rfl

end YMFlow.M2.Proofs.OnEvent
