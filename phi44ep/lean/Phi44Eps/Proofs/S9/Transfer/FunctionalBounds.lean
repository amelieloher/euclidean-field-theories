module

public import Phi44Eps.Proofs.S9.Transfer.Functional

/-!
# The functions of finitely many values are good families
-/

public section

open Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {l : ℕ} {Λ : Finset Site} {T : ℝ → SourceJet} {a b : ℝ} {n₀ N : ℕ}

private theorem growsBy_embed (z : Coord l Λ → ℝ) (j : Option (Fin l)) : GrowsBy (1 + ‖z‖) (embed z j) := fun x => by
  have h1 := one_le_weight x
  have h2 := norm_nonneg z
  nlinarith [abs_embed_le z j x]

private theorem embed_decay (j : Option (Fin l)) (Λ : Finset Site) (M : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (z : Coord l Λ → ℝ) (x : Site), |embed z j x| ≤ B * (1 + ‖z‖) * (siteWeight x ^ M)⁻¹ := by
  have hw (x : Site) : 0 < siteWeight x ^ M := pow_pos (siteWeight_pos _) _
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x ∈ Λ, siteWeight x ^ M := ⟨_, rfl⟩
  have h0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun x _ => (hw x).le
  refine ⟨1 + S, le_add_of_nonneg_right h0, fun z x => ?_⟩
  have hz := norm_nonneg z
  by_cases hx : x ∈ Λ
  · have h1 : siteWeight x ^ M ≤ S := hS ▸ Finset.single_le_sum (f := fun x => siteWeight x ^ M) (fun x _ => (hw x).le) hx
    rw [← div_eq_mul_inv, le_div_iff₀ (hw x)]
    have h2 := abs_embed_le z j x
    have h3 : |embed z j x| * siteWeight x ^ M ≤ (1 + ‖z‖) * (1 + S) := mul_le_mul (h2.trans (by linarith)) (by linarith) (hw x).le (by linarith)
    exact h3.trans_eq (mul_comm _ _)
  · have h1 : embed z j x = 0 := by simp only [embed, dite_eq_right hx]
    rw [h1, abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (inv_nonneg.2 (hw x).le)

theorem single_decay (y : Site) (M : ℕ) (x : Site) : |(Pi.single y 1 : Field) x| ≤ siteWeight y ^ M * (siteWeight x ^ M)⁻¹ := by
  have hw (x : Site) : 0 < siteWeight x ^ M := pow_pos (siteWeight_pos _) _
  by_cases hx : x = y
  · subst hx
    rw [mul_inv_cancel₀ (hw _).ne', Pi.single_eq_same, abs_one]
  · rw [Pi.single_eq_of_ne hx, abs_zero]
    exact mul_nonneg (hw y).le (inv_nonneg.2 (hw x).le)

private theorem slot_decay (s : Fin l ⊕ Site) (Λ : Finset Site) (M : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (z : Coord l Λ → ℝ) (x : Site), |slot z s x| ≤ B * (1 + ‖z‖) * (siteWeight x ^ M)⁻¹ := by
  cases s with
  | inl j => exact embed_decay (some j) Λ M
  | inr y =>
    refine ⟨siteWeight y ^ M, one_le_pow₀ (one_le_weight y), fun z x => (single_decay y M x).trans ?_⟩
    have h2 := norm_nonneg z
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg (siteWeight_pos _).le _) (by linarith)) (inv_nonneg.2 (pow_nonneg (siteWeight_pos _).le _))

/-- Polynomial growth at one order. -/
theorem polyBound_of_jetBound {D : Set ℝ} {n p : ℕ} {C : ℝ} (hn : 1 ≤ n) (hlin : ∀ r ∈ D, ∀ h, IsSource h → IsLinearAt (T r) n h) (hC : ∀ r ∈ D, JetBound (T r) n N p C) (hN : 4 * n ≤ N) (s : Fin n → Fin l ⊕ Site) :
    PolyBound D fun r => jetFun (Λ := Λ) (T r) n s := by
  let M := p + (0 + 4) * n
  choose B hB1 hB using fun i => slot_decay (s i) Λ M
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨(∏ i, B i) * |C| * dominSum n, n + p, mul_nonneg (mul_nonneg (prod_nonneg fun i _ => (zero_le_one.trans (hB1 i))) (abs_nonneg _)) (dominSum_nonneg n), fun r hr z => ?_⟩
  have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have hs : Slots (fun i => slot z (s i)) (fun i => B i * (1 + ‖z‖)) 0 M i₀ := by
    refine ⟨fun x => hB i₀ z x, fun j x => (hB j z x).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (zero_le_one.trans (hB1 j)) (by linarith)))⟩
    rw [pow_zero]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))
  have h1 := abs_jetSeries_le (hC r hr) (g := 0) (M := M) ⟨by omega, le_rfl⟩ hz (growsBy_embed z none) hs
  rw [(jetSeries_eq_of_linear (hlin r hr _ (isSource_of_finite (finite_embed z none))) fun i => finite_slot z (s i)).2] at h1
  refine h1.trans ?_
  have h2 : 0 ≤ C := (hC r hr).nonneg
  rw [abs_of_nonneg h2, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_add]
  exact le_of_eq (by ring)

theorem polyBound_jetFun (hT : TameFamily T a b n₀ N) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ n₀) (hN : 4 * n ≤ N) (s : Fin n → Fin l ⊕ Site) : PolyBound (Set.Icc a b) fun r => jetFun (Λ := Λ) (T r) n s := by
  obtain ⟨p, C, hC⟩ := hT.bound n hn hn'
  exact polyBound_of_jetBound hn (fun r hr h hh => hT.linear hr hn hh) hC hN s

theorem polyBound_jetPartial (hT : TameFamily T a b n₀ N) {n : ℕ} (hn : 1 ≤ n) (hn' : n + 1 ≤ n₀) (hN : 4 * (n + 1) ≤ N) (s : Fin n → Fin l ⊕ Site) (p : Coord l Λ) :
    PolyBound (Set.Icc a b) fun r => jetPartial (T r) n s p := by
  obtain ⟨_ | j, x⟩ := p
  · exact polyBound_jetFun hT (by omega) hn' hN _
  · refine PolyBound.sum fun i => ?_
    by_cases h : s i = .inl j
    · simpa only [h, ite_true] using polyBound_jetFun hT hn (by omega) (by omega) _
    · simpa only [h, ite_false] using (Good.zero (D := Set.Icc a b)).bound

theorem good_jetFun (hT : TameFamily T a b n₀ N) {n : ℕ} (hn : 1 ≤ n) (hn' : n + 1 ≤ n₀) (hN : 4 * (n + 1) ≤ N) {s : Fin n → Fin l ⊕ Site} (hs : Simple s) : Good (Set.Icc a b) fun r => jetFun (Λ := Λ) (T r) n s :=
  good_of_partials (F₁ := fun p r => jetPartial (T r) n s p) (fun z => hT.cont n hn _ (isSource_of_finite (finite_embed z none)) _ fun i => finite_slot z (s i)) (fun r hr => hasPartials_jetFun (hT.jet r hr) hn hs)
    (polyBound_jetFun hT hn (by omega) (by omega) s) fun p => polyBound_jetPartial hT hn hn' hN s p

theorem good_jetPartial (hT : TameFamily T a b n₀ N) {n : ℕ} (hn : 1 ≤ n) (hn' : n + 2 ≤ n₀) (hN : 4 * (n + 2) ≤ N) {s : Fin n → Fin l ⊕ Site} (hs : Simple s) (p : Coord l Λ) :
    Good (Set.Icc a b) fun r => jetPartial (T r) n s p := by
  obtain ⟨_ | j, x⟩ := p
  · exact good_jetFun hT (by omega) hn' hN (hs.snoc _)
  · refine Good.sum fun i => ?_
    exact Good.ite fun _ => good_jetFun hT hn (by omega) (by omega) (hs.update i _)

/-- The second partial derivatives. -/
@[expose] noncomputable def jetPartial₂ (T : SourceJet) (n : ℕ) (s : Fin n → Fin l ⊕ Site) (p q : Coord l Λ) (z : Coord l Λ → ℝ) : ℝ :=
  match p.1 with
  | none => jetPartial T (n + 1) (Fin.snoc (α := fun _ => Fin l ⊕ Site) s (.inr p.2)) q z
  | some j => ∑ i, if s i = .inl j then jetPartial T n (Function.update s i (.inr p.2)) q z else 0

theorem good_jetPartial₂ (hT : TameFamily T a b n₀ N) {n : ℕ} (hn : 1 ≤ n) (hn' : n + 3 ≤ n₀) (hN : 4 * (n + 3) ≤ N) {s : Fin n → Fin l ⊕ Site} (hs : Simple s) (p q : Coord l Λ) :
    Good (Set.Icc a b) fun r => jetPartial₂ (T r) n s p q := by
  obtain ⟨_ | j, x⟩ := p
  · exact good_jetPartial hT (by omega) hn' hN (hs.snoc _) q
  · refine Good.sum fun i => ?_
    exact Good.ite fun _ => good_jetPartial hT hn (by omega) (by omega) (hs.update i _) q

theorem hasPartials_jetPartial {T : SourceJet} (hT : IsSourceJet T) {n : ℕ} (hn : 1 ≤ n) {s : Fin n → Fin l ⊕ Site} (hs : Simple s) (p : Coord l Λ) : HasPartials (jetPartial T n s p) (jetPartial₂ T n s p) := by
  obtain ⟨_ | j, x⟩ := p
  · exact hasPartials_jetFun hT (by omega) (hs.snoc _)
  · refine HasPartials.sum fun i => ?_
    exact HasPartials.ite fun _ => hasPartials_jetFun hT hn (hs.update i _)

end Phi44Eps.Proofs.Transfer
