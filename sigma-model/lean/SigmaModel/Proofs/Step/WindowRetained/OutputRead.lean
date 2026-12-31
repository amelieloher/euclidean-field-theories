module

public import SigmaModel.Proofs.Step.WindowRetained.CumulantIntegral
public import SigmaModel.Proofs.Step.WindowRetained.CommonLegPath
public import SigmaModel.Proofs.Step.WindowRetained.OrdinaryGather

/-! A common finite output read set for the physical and formal Gaussian comparisons,
LowWindowRetainedBound, L2028–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory Bg.Polymer

variable {G : Type} [AddCommGroup G] {n : ℕ}

/-- Extend a field by its value at the anchor outside the gather region. -/
@[expose] noncomputable def constantExtension (P : Finset G) (Y : G)
    (V : Config G n) : Config G n :=
  fun x => if x ∈ P then V x else V Y

omit [AddCommGroup G] in
theorem constantExtension_agree (P : Finset G) (Y : G) (V : Config G n) :
    ∀ x ∈ P, constantExtension P Y V x = V x := fun x hx => by
  simp [constantExtension,hx]

omit [AddCommGroup G] in
theorem constantExtension_depends (P : Finset G) (Y : G) (hY : Y ∈ P)
    (V W : Config G n) (h : ∀ x ∈ P, V x = W x) :
    constantExtension P Y V = constantExtension P Y W := by
  funext x
  by_cases hx : x ∈ P <;> simp [constantExtension,hx,h x,h Y hY]

omit [AddCommGroup G] in
/-- The extension commutes with rotations when exterior directions are copied from
the anchor's rotation. -/
theorem constantExtension_rotate (P : Finset G) (Y : G) (V : Config G n)
    (m : ℕ) (A : Fin m → G → Skew n) (t : Fin m → ℝ) :
    constantExtension P Y (rotateSpins A t V) =
      rotateSpins (fun i x => if x ∈ P then A i x else A i Y) t
        (constantExtension P Y V) := by
  funext x
  by_cases hx : x ∈ P <;> simp [constantExtension, rotateSpins, hx]

variable {𝕜 G' : Type} [RCLike 𝕜] [AddCommGroup G']
  (X : StepOn 𝕜 n G' G)

/-- A common-region weight family can be evaluated using the extension of just
the gather-ball output. The locality is required only for the weights of valid selections. -/
theorem common_region_extension (Y : G) (B P : Finset G) (V : Config G n)
    (hP : P ⊆ B) (hn : 0 < n)
    (hw : ∀ C, X.ValidSel C → supportUnion X.supp C ⊆ B →
      ∀ V, X.weightIn B C V = X.selections.weight C V)
    (hV : ∀ e ∈ X.T'.bondsIn P, ‖X.T'.diff V e‖ < 4 * X.u') :
    CommonRegion X P B (constantExtension P Y V) := by
  refine ⟨hn,hP,?_,fun C hC hS => hw C hC hS _⟩
  intro e he
  have h := hV e he
  simp only [Periods.bondsIn,mem_filter,mem_product] at he
  simpa only [Periods.diff,constantExtension,ite_eq_left he.1.1,ite_eq_left he.2]
    using h

/-- The gathered ordinary part only reads the tested output ball. This follows directly
from locality of each base selection and the exact finite cumulant formula. -/
theorem gather_output_congr (Y : G) (V W : Config G n)
    (L : Finset (StepLabel G' G))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ X.T'.ball X.M' Y)
    (hV : ∀ e ∈ X.T'.bondsIn (X.T'.ball X.M' Y), ‖X.T'.diff V e‖ < 4 * X.u')
    (he : ∀ y ∈ X.T'.ball X.M' Y, V y = W y)
    (hlocal : ∀ C, X.ValidSel C → DependsOn (X.selections.weight C)
      (supportUnion X.supp C : Set G)) :
    let P := X.T'.ball X.M' Y;
    let E := X.T'.bondsIn P;
    (X.lowOut - X.smoothSingles).gather X.T' X.M' Y P E V =
      (X.lowOut - X.smoothSingles).gather X.T' X.M' Y P E W := by
  classical
  let P := X.T'.ball X.M' Y
  have hW (e : EdgeOf G) (h : e ∈ X.T'.bondsIn P) : ‖X.T'.diff W e‖ < 4 * X.u' := by
    have hv := hV e h
    simp only [Periods.bondsIn,mem_filter,mem_product] at h
    simpa only [Periods.diff,he e.1 h.1.1,he (X.T'.tip e) h.2] using hv
  have hw (C : Finset (StepLabel G' G)) (hC : X.selections.IsBase C)
      (hCB : C ⊆ L) : X.selections.weight C V = X.selections.weight C W := by
    apply hlocal C hC.2.1
    intro y hy
    obtain ⟨a,ha,hya⟩ := mem_biUnion.mp hy
    exact he y (((hL a).mp (hCB ha)).2 hya)
  have h₁ (a : StepLabel G' G) (ha : a ∈ L) :
      singleValue X.selections Y V a = singleValue X.selections Y W a := by
    unfold singleValue
    split
    · rename_i hb
      rw [hw {a} hb (singleton_subset_iff.mpr ha)]
    · rfl
  have h₂ (p : StepLabel G' G × StepLabel G' G) (hp : p ∈ L ×ˢ L) :
      pairValue X.selections Y V p = pairValue X.selections Y W p := by
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    unfold pairValue
    split
    · congr 1
      congr 1
      · split
        · rename_i hc
          rw [hw {p.1,p.2} hc.2 (insert_subset ha (singleton_subset_iff.mpr hb))]
        · rfl
      · split
        · rename_i hc
          rw [hw {p.1} hc.1 (singleton_subset_iff.mpr ha),
            hw {p.2} hc.2 (singleton_subset_iff.mpr hb)]
        · rfl
    · rfl
  apply neg_injective
  rw [gather_ordinary X Y V L hL hV, gather_ordinary X Y W L hL hW]
  congr 1
  · apply sum_congr rfl
    intro a ha
    split
    · rfl
    · exact h₁ a ha
  · rw [sum_congr rfl h₂]

end SigmaModel.WindowRetained

