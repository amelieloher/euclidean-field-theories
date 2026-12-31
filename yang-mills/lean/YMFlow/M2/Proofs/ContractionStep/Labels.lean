module

public import YMFlow.M1.Defs.Nodes
import YMFlow.Lib.Torus.Torus06

/-!
# p.contraction: injective labels for the orbits of the terms

A weakly local action has one function `a_X` for each finite set `X` of links, and its terms are the
translates `a_X ∘ θ_x`. The terms of the remainder come in translation orbits `τ`, each with an exact set of
links `D τ`. The orbit gets the label `X_τ = D τ + o_τ`, a translate of `D τ`, where the offset `o_τ` (in
the first coordinate) is chosen so that `⌊(Σ_{e ∈ X_τ} e₁) / |X_τ|⌋` is an injective code of `τ`. So
`τ ↦ X_τ` is injective on the orbits with `D τ ≠ ∅`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow

/-- The sum of the first coordinates of the base points of the links of `X`. -/
def colSum (X : Finset (Link ℤ)) : ℤ := ∑ e ∈ X, e.1 0

theorem shiftLinks_injective (x : Pt ℤ) : Function.Injective fun e : Link ℤ => ((e.1 + x, e.2) : Link ℤ) :=
  fun e f h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [add_left_inj] at h1 h2
    exact Prod.ext h1 h2

theorem card_shiftLinks (x : Pt ℤ) (X : Finset (Link ℤ)) : (shiftLinks x X).card = X.card :=
  Finset.card_image_of_injective _ (shiftLinks_injective x)

theorem colSum_shiftLinks (x : Pt ℤ) (X : Finset (Link ℤ)) :
    colSum (shiftLinks x X) = colSum X + X.card * x 0 := by
  unfold colSum shiftLinks
  rw [Finset.sum_image fun a _ b _ h => shiftLinks_injective x h]
  simp [Finset.sum_add_distrib, Pi.add_apply]

theorem shiftLinks_shiftLinks (x y : Pt ℤ) (X : Finset (Link ℤ)) :
    shiftLinks x (shiftLinks y X) = shiftLinks (y + x) X := by
  ext e
  simp only [Lib.Torus.mem_shiftLinks]
  rw [show e.1 - x - y = e.1 - (y + x) by abel]

variable {T : Type} [Countable T] (D : T → Finset (Link ℤ))

/-- An injective code of the orbits. -/
def code : T → ℤ := fun τ => (Classical.choose (Countable.exists_injective_nat T) τ : ℤ)

theorem code_injective : Function.Injective (code (T := T)) := fun τ τ' h => by
  have := Classical.choose_spec (Countable.exists_injective_nat T)
  exact this (by unfold code at h; exact_mod_cast h)

/-- The offset of the orbit `τ`, in the first coordinate. -/
def offset (τ : T) : Pt ℤ := Pi.single 0 (code τ - colSum (D τ) / (D τ).card)

/-- The label `X_τ = D τ + o_τ`. -/
@[expose] def label (τ : T) : Finset (Link ℤ) := shiftLinks (offset D τ) (D τ)

theorem label_eq (τ : T) : label D τ = shiftLinks (offset D τ) (D τ) := rfl

theorem code_label {τ : T} (hτ : (D τ).Nonempty) :
    colSum (label D τ) / (label D τ).card = code τ := by
  unfold label
  rw [colSum_shiftLinks, card_shiftLinks]
  set n : ℤ := ((D τ).card : ℤ) with hn_def
  set S := colSum (D τ)
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast hτ.card_pos
  have hoff : offset D τ 0 = code τ - S / n := by simp [offset, S, n]
  rw [hoff]
  have hid := Int.emod_add_mul_ediv S n
  have h1 : S + n * (code τ - S / n) = S % n + code τ * n := by linear_combination (-1 : ℤ) * hid
  rw [h1, Int.add_mul_ediv_right _ _ hn.ne', Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hn.ne')
    (Int.emod_lt_of_pos _ hn), zero_add]

theorem label_injective {τ τ' : T} (hτ : (D τ).Nonempty) (hτ' : (D τ').Nonempty)
    (h : label D τ = label D τ') : τ = τ' := by
  apply code_injective
  rw [← code_label D hτ, ← code_label D hτ', h]

end YMFlow.M2.Proofs.ContractionStep
