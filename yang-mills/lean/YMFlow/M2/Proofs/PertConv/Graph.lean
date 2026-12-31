module

public import YMFlow.M2.Proofs.PertConv.Bar2

/-!
# x.pertconv, helper: the forms `Ḡ'_m = G'_{h,l}(K_m; Gin_m)` converge (08:354-358)

`Gin_m` is `G_m` with `Ḡ_m` at `(h,l)` and `0` at the pairs of the same weight with `l' < l`. Its forms of
weight `≤ w` converge (the induction hypothesis), so l.graphs (i)-(ii) (with l.km for `K_m`) make `Ḡ'_m`
bounded and Cauchy.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

/-- The inputs `Gin_m`. -/
def Gin (h l : ℕ) (Gb : ℕ → (l : ℕ) → Form N l) (m : ℕ) : ℕ → (l : ℕ) → Form N l := fun h' l' =>
  if h' = h ∧ l' = l then Gb m l'
  else if l' + 2 * h' - 2 = l + 2 * h - 2 ∧ l' < l then 0 else S.G m h' l'

/-- The pairs which enter: `h' ≤ q`, `l' ≥ 2`, weight between `1` and `w`. -/
def pairs (q w : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (q + 1) ×ˢ Finset.range (2 * q + 4)).filter fun x =>
    2 ≤ x.2 ∧ 1 ≤ x.2 + 2 * x.1 - 2 ∧ x.2 + 2 * x.1 - 2 ≤ w

theorem mem_pairs {q w : ℕ} (hw : w ≤ 2 * q + 1) {h' l' : ℕ} (hh : h' ≤ q) (h2 : 2 ≤ l')
    (h1 : 1 ≤ l' + 2 * h' - 2) (hw' : l' + 2 * h' - 2 ≤ w) : (h', l') ∈ pairs q w := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem gin_props {h l : ℕ} (Gb : ℕ → (l : ℕ) → Form N l)
    (hGbp : ∀ m, (Gb m l).IsSymm ∧ (Gb m l).TransInv) (m h' l' : ℕ) :
    (S.Gin h l Gb m h' l').IsSymm ∧ (S.Gin h l Gb m h' l').TransInv := by
  unfold Gin
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1; exact hGbp m
  · exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨S.G_symm m h' l', S.G_transInv m h' l'⟩

theorem gin_conv {h l : ℕ} (hl : 2 ≤ l) (Gb : ℕ → (l : ℕ) → Form N l) {ν : ℝ}
    (hGb : ConvF ν fun m => Gb m l)
    (hIH : ∀ h' l', h' ≤ S.q → 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 →
      (l' + 2 * h' - 2 < l + 2 * h - 2 ∨ (l' + 2 * h' - 2 = l + 2 * h - 2 ∧ l < l')) →
        ConvF ν fun m => S.G m h' l')
    (h' l' : ℕ) (hh : h' ≤ S.q) (h2 : 2 ≤ l') (h1 : 1 ≤ l' + 2 * h' - 2)
    (hw : l' + 2 * h' - 2 ≤ l + 2 * h - 2) : ConvF ν fun m => S.Gin h l Gb m h' l' := by
  unfold Gin
  by_cases e1 : h' = h ∧ l' = l
  · obtain ⟨rfl, rfl⟩ := e1
    simpa using hGb
  · simp only [if_neg e1]
    by_cases e2 : l' + 2 * h' - 2 = l + 2 * h - 2 ∧ l' < l
    · simpa [if_pos e2] using ConvF.zero (N := N) (l := l') ν
    · simp only [if_neg e2]
      exact hIH h' l' hh h2 h1 (by omega)

end Setup

end YMFlow.M2.Proofs.PertConv
