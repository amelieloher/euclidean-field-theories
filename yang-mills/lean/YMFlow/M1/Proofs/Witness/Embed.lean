module

public import YMFlow.M1.Statements.Volume

/-!
# Witness: the two embeddings of `Y₀` into `𝒴 = Y₀ ∪ (Y₀ + v)` (note:2063)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Witness

open YMFlow YMFlow.InfVol

variable {N : ℕ}

/-- `Y₀ ⊆ 𝒴`. -/
def iota₁ (Y₀ : Finset (Link ℤ)) (v : Pt ℤ) : ↥Y₀ → ↥(Y₀ ∪ shiftLinks v Y₀) :=
  fun e => ⟨e.1, Finset.mem_union_left _ e.2⟩

/-- `e ↦ e + v`, `Y₀ → Y₀ + v ⊆ 𝒴`. -/
def iota₂ (Y₀ : Finset (Link ℤ)) (v : Pt ℤ) : ↥Y₀ → ↥(Y₀ ∪ shiftLinks v Y₀) :=
  fun e => ⟨(e.1.1 + v, e.1.2), Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun e : Link ℤ => (e.1 + v, e.2)) e.2)⟩

theorem iota₁_injective (Y₀ : Finset (Link ℤ)) (v : Pt ℤ) : Function.Injective (iota₁ Y₀ v) :=
  fun e e' h => by
    have h' : (iota₁ Y₀ v e).1 = (iota₁ Y₀ v e').1 := congrArg Subtype.val h
    exact Subtype.ext h'

theorem iota₂_injective (Y₀ : Finset (Link ℤ)) (v : Pt ℤ) : Function.Injective (iota₂ Y₀ v) := by
  intro e e' h
  have h' : (iota₂ Y₀ v e).1 = (iota₂ Y₀ v e').1 := congrArg Subtype.val h
  simp only [iota₂, Prod.mk.injEq, add_left_inj] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem measurable_restr (Y : Finset (Link ℤ)) : Measurable (restr Y : Field ℤ (SU N) → ↥Y → SU N) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem restr_iota₁ (Y₀ : Finset (Link ℤ)) (v : Pt ℤ) (W : Field ℤ (SU N)) :
    restr (Y₀ ∪ shiftLinks v Y₀) W ∘ iota₁ Y₀ v = restr Y₀ W := rfl

theorem restr_iota₂ (Y₀ : Finset (Link ℤ)) (v : Pt ℤ) (W : Field ℤ (SU N)) :
    restr (Y₀ ∪ shiftLinks v Y₀) W ∘ iota₂ Y₀ v = restr Y₀ (translate v W) := rfl

end YMFlow.M1.Witness
