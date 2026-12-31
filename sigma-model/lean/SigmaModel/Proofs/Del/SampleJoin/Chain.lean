module

public import SigmaModel.Defs.Del.Path
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Concatenating arcs and jumps for DelSampleJoin

Use a common point predicate, a common energy cap and additive lengths for the
pieces assembled at P2:L4505 and P2:L4515–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

/-- Finite chain with both a vertex test and a length-dependent edge test. -/
@[expose] def ChainWithin {X : Type*} (V : X → Prop) (S : ℝ → X → X → Prop)
    (m : ℕ) (length : ℝ) (a b : X) : Prop :=
  ∃ v : Fin (m + 1) → X, ∃ l : Fin m → ℝ,
    v 0 = a ∧ v (Fin.last m) = b ∧ (∀ i, 0 ≤ l i) ∧ (∑ i, l i) ≤ length ∧
    (∀ i, V (v i)) ∧ ∀ i, S (l i) (v i.castSucc) (v i.succ)

theorem ChainWithin.refl {X : Type*} {V : X → Prop} {S : ℝ → X → X → Prop}
    {a : X} (ha : V a) : ChainWithin V S 0 0 a a :=
  ⟨fun _ => a, Fin.elim0, rfl, rfl, (fun i => i.elim0), by simp, fun _ => ha, fun i => i.elim0⟩

theorem ChainWithin.single {X : Type*} {V : X → Prop} {S : ℝ → X → X → Prop}
    {a b : X} {len : ℝ} (hlen : 0 ≤ len) (ha : V a) (hb : V b) (h : S len a b) :
    ChainWithin V S 1 len a b := by
  refine ⟨![a, b], fun _ => len, rfl, rfl, fun _ => hlen, by simp, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · intro i
    fin_cases i
    exact h

theorem ChainWithin.trans {X : Type*} {V : X → Prop} {S : ℝ → X → X → Prop}
    {a b c : X} {m n : ℕ} {l₁ l₂ : ℝ}
    (h₁ : ChainWithin V S m l₁ a b) (h₂ : ChainWithin V S n l₂ b c) :
    ChainWithin V S (m + n) (l₁ + l₂) a c := by
  obtain ⟨v, l, h0, hlast, hl, hs, hV, hS⟩ := h₁
  obtain ⟨w, k, h0', hlast', hk, hs', hV', hS'⟩ := h₂
  let u := Fin.append (v ∘ Fin.castSucc) w
  let len := Fin.append l k
  let left (i : Fin (m + 1)) : Fin (m + (n + 1)) := Fin.castLE (by omega) i
  have hx (i : Fin (m + 1)) : u (left i) = v i := by
    by_cases hi : i.val < m
    · have heq : left i = Fin.castAdd (n + 1) (⟨i.val, hi⟩ : Fin m) := Fin.ext rfl
      rw [heq]
      simp only [u, Fin.append_left, Function.comp_apply]
      rfl
    · have hlast_i : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
      have heq : left i = Fin.natAdd m (0 : Fin (n + 1)) := Fin.ext (by simp [left, hlast_i])
      rw [heq, hlast_i, hlast]
      simpa only [u, Fin.append_right] using h0'
  have hy (j : Fin (n + 1)) : u (Fin.natAdd m j) = w j :=
    Fin.append_right _ _ _
  refine ⟨u, len, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [left, Fin.castLE_zero] using (hx 0).trans h0
  · simpa only [Fin.natAdd_last] using (hy (Fin.last n)).trans hlast'
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa only [len, Fin.append_left] using hl i
    · simpa only [len, Fin.append_right] using hk i
  · rw [Fin.sum_univ_add]
    simpa only [len, Fin.append_left, Fin.append_right] using add_le_add hs hs'
  · refine @Fin.addCases m (n + 1) (fun i => V (u i)) (fun i => ?_) (fun i => ?_)
    · simp only [u, Fin.append_left, Function.comp_apply]
      exact hV i.castSucc
    · rw [hy]
      exact hV' i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · have hcast : (Fin.castAdd n i).castSucc = left i.castSucc := Fin.ext rfl
      have hsucc : (Fin.castAdd n i).succ = left i.succ := Fin.ext rfl
      simpa only [len, Fin.append_left, hcast, hsucc, hx] using hS i
    · simpa only [len, Fin.append_right, Fin.castSucc_natAdd, Fin.succ_natAdd, hy] using hS' j

open Del Compact in
theorem ChainWithin.ballPath {R : ℕ} [NeZero R] {t : Tests} {P faces : Finset (Site R R)}
    {U : Spins R 3 → ℝ} {ψ : ℝ → ℝ} {D s : ℝ} {frame : Sph 3 → Sph 3}
    {eps δ length : ℝ} {m N : ℕ} {q q' : Spins R 3} (hm : m ≤ N)
    (h :
      let E := spinEnergy t U
      let M := max (E q) (E q')
      ChainWithin
      (fun x => agreesOff P q x ∧ marginAt t P δ x ∧ E x ≤ M + 4 * eps)
      (fun len a b => compactArc t P E (M + 4 * eps) δ len a b ∨
        profileJump ψ D s frame faces E M eps δ a b)
      m length q q') :
    BallPath t P faces U ψ D s frame eps δ length N q q' :=
  ⟨m, hm, h⟩

end SigmaModel.DelSampleJoin

