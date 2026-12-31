module

public import SigmaModel.Proofs.Count.RawTail.Grouping
public import SigmaModel.Proofs.Exp.LogSmooth.Grouping

/-! Smooth raw tail estimates for CountRuleRawTail, L7062–L7071. -/

public section

open scoped ENNReal Classical

namespace SigmaModel.CountRawTail

open Bg.Polymer

variable {n : ℕ} {G Λ : Type} [AddCommGroup G]

private theorem negateJet {T : Periods G} {r : ℕ} {u : ℝ} {o : G}
    {E : Finset (EdgeOf G)} {f : Config G n → ℂ} {N : ℝ}
    (h : T.JetLe r u o E f N) : T.JetLe r u o E (-f) N := by
  obtain ⟨a, ha, hj⟩ := h
  refine ⟨a, ha, fun j hj' q hq A hA => ?_⟩
  change ‖iteratedFDeriv ℝ j (-(fun z => f (rotateSpins A z q))) 0 _‖ ≤ _
  rw [iteratedFDeriv_neg_apply, neg_apply, norm_neg]
  exact hj j hj' q hq A hA

private theorem summand_select (S : Selections ℂ n G Λ) (T : Periods G)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) (q : Config G n) :
    S.smoothSummand T sel o P E c q =
      if sel c then S.smoothSummand T (fun _ => True) o P E c q else 0 := by
  by_cases h : sel c <;> simp [Selections.smoothSummand, h]

private theorem smooth_difference (S : Selections ℂ n G Λ) (T : Periods G)
    (u : ℝ) (M A : ℕ) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (hs : ∀ q, (∀ f ∈ E, ‖T.diff q f‖ < 4 * u) →
      ∀ sel, Summable fun c => ‖S.smoothSummand T sel o P E c q‖) :
    (fun q => S.smoothOut T u o P E q -
      if T.load M P ≤ A then S.smoothPart T u (fun c => c.1 + 1 ≤ A) o P E q else 0) =
      S.smoothPart T u (fun c => A < T.load M P ∨ A < c.1 + 1) o P E := by
  funext q
  by_cases hq : ∀ f ∈ E, ‖T.diff q f‖ < 4 * u
  · have hval (sel : Tuple (Finset Λ) → Prop) :
        S.smoothPart T u sel o P E q = -∑' c, S.smoothSummand T sel o P E c q := by
      rw [Selections.smoothPart, ite_eq_left hq]
    simp only [Selections.smoothOut, hval]
    by_cases hP : T.load M P ≤ A
    · simp only [hP, ite_true, not_lt_of_ge hP, false_or]
      have h := (hs q hq (fun _ => True)).of_norm.tsum_sub
        (hs q hq (fun c => c.1 + 1 ≤ A)).of_norm
      have he (c : Tuple (Finset Λ)) :
          S.smoothSummand T (fun _ => True) o P E c q -
          S.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c q =
          S.smoothSummand T (fun c => A < c.1 + 1) o P E c q := by
        rw [summand_select S T (fun c => c.1 + 1 ≤ A),
          summand_select S T (fun c => A < c.1 + 1)]
        by_cases hc : c.1 + 1 ≤ A
        · simp only [hc, ite_true, not_lt_of_ge hc, ite_false, sub_self]
        · simp only [hc, ite_false, Nat.lt_of_not_ge hc, ite_true, sub_zero]
      rw [tsum_congr he] at h
      rw [h]
      abel
    · simp [hP, Nat.lt_of_not_ge hP]
  · have hz (sel : Tuple (Finset Λ) → Prop) :
        S.smoothPart T u sel o P E q = 0 := by
      rw [Selections.smoothPart, ite_eq_right hq]
    simp only [Selections.smoothOut, hz, ite_self, sub_zero]

private theorem smooth_part_smooth {S : Selections ℂ n G Λ} {T : Periods G}
    {r M m : ℕ} {u Q X : ℝ} {a : Λ → ℝ}
    (hu : 0 < u) (hl : S.IsLocal T u) (hb : S.HasBounds T u r M Q X m a)
    (W : G → Tuple (Finset Λ) → ℝ) (hw : ∀ o c, 0 ≤ W o c)
    (hsum : ∀ o, Summable (W o))
    (hjet : ∀ sel o P E c, T.JetLe r u o E (S.smoothSummand T sel o P E c) (W o c))
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (q : Config G n) (hq : ∀ f ∈ E, ‖T.diff q f‖ < 4 * u)
    (k : ℕ) (D : Fin k → G → Skew n) :
    ContDiffAt ℝ r (fun z => S.smoothPart T u sel o P E (rotateSpins D z q)) 0 := by
  have h := LogSmooth.local_rotation_series hu (hsum o) (hw o)
    (LogSmooth.summand_local hl sel o P E) (LogSmooth.summand_smooth hb sel o P E)
    (hjet sel o P E) q hq k D
  refine h.1.neg.congr_of_eventuallyEq ?_
  filter_upwards [LogSmooth.rotate_good hu q hq k D] with z hz
  rw [Selections.smoothPart, ite_eq_left hz]

private theorem tailJet {S : Selections ℂ n G Λ} {T : Periods G}
    {r M m A : ℕ} {u Q X : ℝ} {a : Λ → ℝ}
    (hu : 0 < u) (hl : S.IsLocal T u) (hb : S.HasBounds T u r M Q X m a)
    (W : G → Tuple (Finset Λ) → ℝ) (hw : ∀ o c, 0 ≤ W o c)
    (hsum : ∀ o, Summable (W o))
    (hjet : ∀ sel o P E c, T.JetLe r u o E (S.smoothSummand T sel o P E c) (W o c))
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
    let b := discardedMass (fun c => (S.tupleSupp c, S.tupleGraphOf T c))
      (fun k => T.load M k.1) (fun c => c.1 + 1) (W o) A (P, E)
    T.JetLe r u o E
      (S.smoothPart T u (fun c => A < T.load M P ∨ A < c.1 + 1) o P E) (∑' c, b c) := by
  intro b
  let sel (c : Tuple (Finset Λ)) := A < T.load M P ∨ A < c.1 + 1
  have hn (c : Tuple (Finset Λ)) : 0 ≤ b c := by
    dsimp [b, discardedMass]
    split_ifs <;> simp_all
  have hle (c : Tuple (Finset Λ)) : b c ≤ W o c := by
    dsimp [b, discardedMass]
    split_ifs <;> simp_all
  have hj (c : Tuple (Finset Λ)) :
      T.JetLe r u o E (S.smoothSummand T sel o P E c) (b c) := by
    by_cases h : (S.tupleSupp c, S.tupleGraphOf T c) = (P, E) ∧ sel c
    · have he : b c = W o c := by
        unfold b discardedMass
        exact ite_eq_left h
      rw [he]
      exact hjet sel o P E c
    · have he : S.smoothSummand T sel o P E c = 0 := by
        funext q
        unfold Selections.smoothSummand
        split_ifs with h'
        · exact (h ⟨Prod.ext h'.2.2.1 h'.2.2.2, h'.2.1⟩).elim
        · rfl
      rw [he]
      refine ⟨fun _ => 0, by simpa using hn c, ?_⟩
      intro j hj q hq D hD
      simp
  exact LogSmooth.sum_jets hu ((hsum o).of_nonneg_of_le hn hle) hn
    (LogSmooth.summand_local hl sel o P E) (LogSmooth.summand_smooth hb sel o P E) hj

/-- The discarded smooth coefficients in both orders of subtraction have a common weighted
majorant. The full and retained coefficients are smooth on their jet domains. -/
theorem smooth_tail {S : Selections ℂ n G Λ} {T : Periods G} {r M m : ℕ}
    {u Q X p : ℝ} {a : Λ → ℝ} (hp : 0 ≤ p) (hu : 0 < u)
    (hl : S.IsLocal T u) (hb : S.HasBounds T u r M Q X m a)
    (W : G → Tuple (Finset Λ) → ℝ) (hw : ∀ o c, 0 ≤ W o c)
    (hjet : ∀ sel o P E c, T.JetLe r u o E (S.smoothSummand T sel o P E c) (W o c))
    (hbound : ∀ o (Y : Finset (Tuple (Finset Λ))),
      ∑ c ∈ Y, Real.exp ((p + 1) * T.load M (S.tupleSupp c)) *
        2 ^ (c.1 + 1) * W o c ≤ 1)
    (hs : ∀ sel o P E q, (∀ f ∈ E, ‖T.diff q f‖ < 4 * u) →
      Summable fun c => ‖S.smoothSummand T sel o P E c q‖) (A : ℕ) :
    let F := S.smoothOut T u
    let F' : TermFamily ℂ n G := fun o P E q => if T.load M P ≤ A then
      S.smoothPart T u (fun c => c.1 + 1 ≤ A) o P E q else 0
    (∀ o P E q, (∀ f ∈ E, ‖T.diff q f‖ < 4 * u) → ∀ k (D : Fin k → G → Skew n),
      ContDiffAt ℝ r (fun z => F o P E (rotateSpins D z q)) 0 ∧
      ContDiffAt ℝ r (fun z => F' o P E (rotateSpins D z q)) 0) ∧
    CountRemainder.smoothNorm T r M u p (F - F') ≤ ENNReal.ofReal (1 / ((A : ℝ) + 1)) ∧
    CountRemainder.smoothNorm T r M u p (F' - F) ≤ ENNReal.ofReal (1 / ((A : ℝ) + 1)) := by
  intro F F'
  have hsum (o : G) : Summable (W o) := by
    apply summable_of_sum_le (hw o)
    intro Y
    refine (Finset.sum_le_sum fun c _ => ?_).trans (hbound o Y)
    exact le_mul_of_one_le_left (hw o c) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by positivity)) (one_le_pow₀ (by norm_num)))
  refine ⟨?_, ?_, ?_⟩
  · intro o P E q hq k D
    refine ⟨smooth_part_smooth hu hl hb W hw hsum hjet _ o P E q hq k D, ?_⟩
    by_cases h : T.load M P ≤ A
    · simpa [F', h] using smooth_part_smooth hu hl hb W hw hsum hjet
        (fun c => c.1 + 1 ≤ A) o P E q hq k D
    · simpa [F', h] using (contDiffAt_const : ContDiffAt ℝ r
        (fun _ : Fin k → ℝ => (0 : ℂ)) 0)
  all_goals
    unfold CountRemainder.smoothNorm
    apply iSup_le
    intro o
    let key (c : Tuple (Finset Λ)) := (S.tupleSupp c, S.tupleGraphOf T c)
    let load (k : Finset G × Finset (EdgeOf G)) := T.load M k.1
    let b := discardedMass key load (fun c => c.1 + 1) (W o) A
    have hbnd := discardedMass_bound key load (fun c => c.1 + 1) (W o)
      (fun _ => True) p 1 A (hw o) (fun Y _ => hbound o Y) (fun k => by
        apply (hsum o).of_nonneg_of_le
        · intro c; unfold discardedMass; split_ifs <;> simp_all
        · intro c; unfold discardedMass; split_ifs <;> simp_all)
    simp only [ite_true] at hbnd
    refine (ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl ?_).trans hbnd
    have hj : T.JetLe r u o k.2
        (S.smoothPart T u (fun c => A < T.load M k.1 ∨ A < c.1 + 1) o k.1 k.2)
        (∑' c, b k c) := tailJet (A := A) hu hl hb W hw hsum hjet o k.1 k.2
    have he : (F - F') o k.1 k.2 =
        S.smoothPart T u (fun c => A < T.load M k.1 ∨ A < c.1 + 1) o k.1 k.2 :=
      smooth_difference S T u M A o k.1 k.2 (fun q hq sel => hs sel o k.1 k.2 q hq)
    let f₀ := S.smoothPart T u (fun c => A < T.load M k.1 ∨ A < c.1 + 1) o k.1 k.2
    have hjle : CountRemainder.jet T r u o k.2 f₀ ≤ ENNReal.ofReal (∑' c, b k c) :=
      iInf_le _ (⟨∑' c, b k c, hj⟩ : {N : ℝ // T.JetLe r u o k.2 f₀ N})
    have hnle : CountRemainder.jet T r u o k.2 (-f₀) ≤ ENNReal.ofReal (∑' c, b k c) :=
      iInf_le _ (⟨∑' c, b k c, negateJet hj⟩ : {N : ℝ // T.JetLe r u o k.2 (-f₀) N})
    first
    | rw [he]
      exact hjle
    | have he' : (F' - F) o k.1 k.2 = -((F - F') o k.1 k.2) := by
        funext q
        change F' _ _ _ q - F _ _ _ q = -(F _ _ _ q - F' _ _ _ q)
        abel
      rw [he', he]
      exact hnle

end SigmaModel.CountRawTail
