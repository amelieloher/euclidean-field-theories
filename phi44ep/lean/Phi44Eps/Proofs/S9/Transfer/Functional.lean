module

public import Phi44Eps.Proofs.S9.Transfer.Good
public import Phi44Eps.Proofs.S9.Transfer.Values

/-!
# The functions of finitely many values of the source

For a finite set `Λ` of sites, a variable `z` contains the values of a source and of `l` directions at the sites of `Λ`. The functions `z ↦ ∂ⁿT_r(z_0)[v₁,…,v_n]`, where each `v_i` is one of the directions or a function `δ_x` (`jetFun`), have partial derivatives of the
same form, and they are good families if the values of the derivatives of `T_r` satisfy the bounds `JetBound`.
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- A family of functions of the source on the interval `[a,b]` of lengths, with the bounds of the orders `1 ≤ n ≤ n₀` and with the power `N` of the diameter. -/
structure TameFamily (T : ℝ → SourceJet) (a b : ℝ) (n₀ N : ℕ) : Prop where
  jet : ∀ r ∈ Set.Icc a b, IsSourceJet (T r)
  bound : ∀ n, 1 ≤ n → n ≤ n₀ → ∃ (p : ℕ) (C : ℝ), ∀ r ∈ Set.Icc a b, JetBound (T r) n N p C
  cont : ∀ n, 1 ≤ n → ∀ h, IsSource h → ∀ q : Fin n → Field, (∀ i, (q i).support.Finite) → ContinuousOn (fun r => T r n h q) (Set.Icc a b)

theorem TameFamily.linear {T : ℝ → SourceJet} {a b : ℝ} {n₀ N : ℕ} (hT : TameFamily T a b n₀ N) {r : ℝ} (hr : r ∈ Set.Icc a b) {n : ℕ} (hn : 1 ≤ n) {h : Field} (hh : IsSource h) : IsLinearAt (T r) n h := (hT.jet r hr).linear n hn h hh

variable {l : ℕ} {Λ : Finset Site}

/-- The coordinates: the source (`none`) and the directions at the sites of `Λ`. -/
abbrev Coord (l : ℕ) (Λ : Finset Site) : Type := Option (Fin l) × Λ

/-- The function on the lattice with the values `z(a,·)` on `Λ`. -/
@[expose] noncomputable def embed (z : Coord l Λ → ℝ) (a : Option (Fin l)) : Field := fun x => if h : x ∈ Λ then z (a, ⟨x, h⟩) else 0

theorem finite_embed (z : Coord l Λ → ℝ) (a : Option (Fin l)) : (embed z a).support.Finite :=
  Λ.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (by simp only [embed, dite_eq_right (show x ∉ Λ from h)])

theorem isSource_of_finite {h : Field} (hh : h.support.Finite) : IsSource h := by
  refine ⟨∑ x ∈ hh.toFinset, |h x|, fun x => ?_⟩
  have h0 : 0 ≤ siteNorm x := norm_nonneg _
  rw [pow_one]
  by_cases hx : h x = 0
  · rw [hx, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
  · have h1 : |h x| ≤ ∑ x ∈ hh.toFinset, |h x| := Finset.single_le_sum (f := fun x => |h x|) (fun _ _ => abs_nonneg _) (hh.mem_toFinset.2 hx)
    nlinarith [abs_nonneg (h x)]

theorem embed_add_single (z : Coord l Λ → ℝ) (a a' : Option (Fin l)) (x : Λ) (s : ℝ) : embed (z + s • Pi.single (a', x) 1) a = if a = a' then embed z a + s • Pi.single (x : Site) 1 else embed z a := by
  funext y
  by_cases ha : a = a'
  · subst ha
    by_cases hy : y ∈ Λ
    · by_cases hyx : y = x
      · subst hyx
        simp [embed]
      · have h1 : (⟨y, hy⟩ : Λ) ≠ x := fun h => hyx (by rw [← h])
        simp [embed, hy, hyx, h1]
    · have h1 : y ≠ x := fun h => hy (h ▸ x.2)
      simp [embed, hy, h1]
  · simp [embed, ha]

theorem abs_embed_le (z : Coord l Λ → ℝ) (a : Option (Fin l)) (x : Site) : |embed z a x| ≤ ‖z‖ := by
  by_cases h : x ∈ Λ
  · simpa only [embed, dite_eq_left h, Real.norm_eq_abs] using norm_le_pi_norm z (a, ⟨x, h⟩)
  · simp [embed, h]

/-- The direction for the index `s`: one of the `l` directions, or `δ_x`. -/
@[expose] noncomputable def slot (z : Coord l Λ → ℝ) : Fin l ⊕ Site → Field
  | .inl j => embed z (some j)
  | .inr x => Pi.single x 1

theorem finite_slot (z : Coord l Λ → ℝ) (s : Fin l ⊕ Site) : (slot z s).support.Finite := by
  cases s with
  | inl j => exact finite_embed z _
  | inr x => exact finite_support_single x

/-- `∂ⁿT` at the source of `z`, in the directions `s`. -/
@[expose] noncomputable def jetFun (T : SourceJet) (n : ℕ) (s : Fin n → Fin l ⊕ Site) (z : Coord l Λ → ℝ) : ℝ := T n (embed z none) fun i => slot z (s i)

/-- Each direction occurs at most once. -/
@[expose] def Simple {n : ℕ} (s : Fin n → Fin l ⊕ Site) : Prop := ∀ i i' j, s i = .inl j → s i' = .inl j → i = i'

/-- The partial derivatives of `jetFun`. -/
@[expose] noncomputable def jetPartial (T : SourceJet) (n : ℕ) (s : Fin n → Fin l ⊕ Site) (p : Coord l Λ) (z : Coord l Λ → ℝ) : ℝ :=
  match p.1 with
  | none => jetFun T (n + 1) (Fin.snoc (α := fun _ => Fin l ⊕ Site) s (.inr p.2)) z
  | some j => ∑ i, if s i = .inl j then jetFun T n (Function.update s i (.inr p.2)) z else 0

theorem slot_comp_snoc {n : ℕ} (z : Coord l Λ → ℝ) (s : Fin n → Fin l ⊕ Site) (t : Fin l ⊕ Site) :
    (fun i => slot z (Fin.snoc (α := fun _ => Fin l ⊕ Site) s t i)) = Fin.snoc (α := fun _ => Field) (fun i => slot z (s i)) (slot z t) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem slot_comp_update {n : ℕ} (z : Coord l Λ → ℝ) (s : Fin n → Fin l ⊕ Site) (i : Fin n) (t : Fin l ⊕ Site) :
    (fun k => slot z (Function.update s i t k)) = Function.update (fun k => slot z (s k)) i (slot z t) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem jetFun_snoc (T : SourceJet) {n : ℕ} (z : Coord l Λ → ℝ) (s : Fin n → Fin l ⊕ Site) (t : Fin l ⊕ Site) :
    jetFun T (n + 1) (Fin.snoc (α := fun _ => Fin l ⊕ Site) s t) z = T (n + 1) (embed z none) (Fin.snoc (α := fun _ => Field) (fun i => slot z (s i)) (slot z t)) := by
  rw [jetFun, slot_comp_snoc]

theorem jetFun_update (T : SourceJet) {n : ℕ} (z : Coord l Λ → ℝ) (s : Fin n → Fin l ⊕ Site) (i : Fin n) (t : Fin l ⊕ Site) :
    jetFun T n (Function.update s i t) z = T n (embed z none) (Function.update (fun k => slot z (s k)) i (slot z t)) := by
  rw [jetFun, slot_comp_update]

theorem Simple.snoc {n : ℕ} {s : Fin n → Fin l ⊕ Site} (hs : Simple s) (x : Site) : Simple (Fin.snoc (α := fun _ => Fin l ⊕ Site) s (.inr x)) := by
  intro i i' j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro h; simp at h
  · refine Fin.lastCases ?_ (fun i' => ?_) i'
    · intro _ h; simp at h
    · intro h h'
      rw [Fin.snoc_castSucc] at h h'
      rw [hs i i' j h h']

theorem Simple.update {n : ℕ} {s : Fin n → Fin l ⊕ Site} (hs : Simple s) (i₀ : Fin n) (x : Site) : Simple (Function.update s i₀ (.inr x)) := by
  intro i i' j h h'
  have h1 : i ≠ i₀ := by rintro rfl; simp at h
  have h2 : i' ≠ i₀ := by rintro rfl; simp at h'
  rw [Function.update_of_ne h1] at h
  rw [Function.update_of_ne h2] at h'
  exact hs i i' j h h'

theorem hasPartials_jetFun {T : SourceJet} (hT : IsSourceJet T) {n : ℕ} (hn : 1 ≤ n) {s : Fin n → Fin l ⊕ Site} (hs : Simple s) : HasPartials (jetFun (Λ := Λ) T n s) (jetPartial T n s) := by
  rintro z ⟨a, x⟩
  have hk := isSource_of_finite (finite_embed z none)
  have hslot (i : Fin n) (j : Fin l) (hi : s i ≠ .inl j) (t : ℝ) : slot (z + t • Pi.single (some j, x) 1) (s i) = slot z (s i) := by
    cases h : s i with
    | inl j' =>
      have : j' ≠ j := fun e => hi (by rw [h, e])
      simp only [slot, embed_add_single]
      rw [ite_eq_right (by simpa using this)]
    | inr y => rfl
  cases a with
  | none =>
    have h1 := hT.deriv n hn _ hk (fun i => slot z (s i)) (fun i => finite_slot z _) (Pi.single (x : Site) 1) (finite_support_single _)
    have e : (fun t : ℝ => jetFun T n s (z + t • Pi.single (none, x) 1)) = fun t => T n (embed z none + t • Pi.single (x : Site) 1) fun i => slot z (s i) := by
      funext t
      have e1 (i : Fin n) : slot (z + t • Pi.single (none, x) 1) (s i) = slot z (s i) := by
        cases s i with
        | inl j => simp only [slot, embed_add_single]; rw [ite_eq_right (by simp)]
        | inr y => rfl
      simp only [jetFun, e1, embed_add_single, ite_true]
    rw [e]
    rw [jetPartial, jetFun_snoc]
    exact h1
  | some j =>
    have hsrc (t : ℝ) : embed (z + t • Pi.single (some j, x) 1) none = embed z none := by rw [embed_add_single, ite_eq_right (by simp)]
    by_cases hj : ∃ i, s i = .inl j
    · obtain ⟨i, hi⟩ := hj
      have e : (fun t : ℝ => jetFun T n s (z + t • Pi.single (some j, x) 1)) = fun t => jetFun T n s z + t * jetFun T n (Function.update s i (.inr x)) z := by
        funext t
        have h1 := hT.linear n hn _ hk (fun i => slot z (s i)) (fun i => finite_slot z _) i (embed z (some j)) (Pi.single (x : Site) 1) 1 t (finite_embed z _) (finite_support_single _)
        have e1 : (fun k => slot (z + t • Pi.single (some j, x) 1) (s k)) = Function.update (fun k => slot z (s k)) i ((1 : ℝ) • embed z (some j) + t • Pi.single (x : Site) 1) := by
          funext k
          by_cases hk : k = i
          · subst hk
            simp only [Function.update_self, hi, slot, embed_add_single, ite_true, one_smul]
          · rw [Function.update_of_ne hk]
            exact hslot k j (fun h => hk (hs k i j h hi)) t
        have e2 : Function.update (fun k => slot z (s k)) i (embed z (some j)) = fun k => slot z (s k) := by
          refine Function.update_eq_self_iff.2 ?_
          rw [hi]; rfl
        rw [jetFun, hsrc, e1, h1, e2, one_mul, jetFun, jetFun, slot_comp_update]
        rfl
      have e3 : jetPartial T n s (some j, x) z = jetFun T n (Function.update s i (.inr x)) z := by
        rw [jetPartial]
        simp only
        rw [Finset.sum_eq_single i (fun k _ hk => ite_eq_right fun h => hk (hs k i j h hi)) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left hi]
      rw [e, e3]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (jetFun T n (Function.update s i (.inr (x : Site))) z)).const_add (jetFun T n s z)
    · push Not at hj
      have e : (fun t : ℝ => jetFun T n s (z + t • Pi.single (some j, x) 1)) = fun _ => jetFun T n s z := by
        funext t
        simp only [jetFun, hsrc, fun i => hslot i j (hj i) t]
      have e3 : jetPartial T n s (some j, x) z = 0 := by
        rw [jetPartial]
        simp only
        exact Finset.sum_eq_zero fun k _ => ite_eq_right (hj k)
      rw [e, e3]
      exact hasDerivAt_const _ _

end Phi44Eps.Proofs.Transfer
