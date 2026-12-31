module

public import Phi44Eps.Defs.S7.Shapes
import Mathlib.Tactic.Abel

/-!
# Configurations with one point at the origin, for any set of labels

Paper `paper/phi44eps.tex`, lines 1787–1815 and 1856–1872. A sum over configurations modulo translations is a sum over the families `x : ι → ℤ³` with `x i₀ = 0`, for any label `i₀`. This file has the
changes of variables for the operations of the flow: another label at the origin, other labels, a jump, a contact, a join, and the trees `Π_R`, `Π_R^B`.
-/

@[expose] public section

open Finset

namespace Phi44Eps.Proofs.Present

variable {ι κ : Type}

/-- The families of sites with the point `i₀` at the origin. -/
abbrev Pin (i₀ : ι) := {x : ι → Site // x i₀ = 0}

/-- Functions of configurations modulo translations. -/
def Shift {α : Type*} (F : (ι → Site) → α) : Prop := ∀ (x : ι → Site) (c : Site), F (fun i => x i + c) = F x

/-- The families of the statements have the first point at the origin. -/
def pinnedEquiv {m : ℕ} (h : 0 < m) : PinnedFamily Site m ≃ Pin (⟨0, h⟩ : Fin m) where
  toFun x := ⟨x.1, x.2 _ rfl⟩
  invFun x := ⟨x.1, fun i hi => by rw [show i = ⟨0, h⟩ from Fin.ext hi]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Another point at the origin. -/
def pinMove (i₀ i₁ : ι) : Pin i₀ ≃ Pin i₁ where
  toFun x := ⟨fun i => x.1 i - x.1 i₁, sub_self _⟩
  invFun x := ⟨fun i => x.1 i - x.1 i₀, sub_self _⟩
  left_inv x := Subtype.ext (funext fun i => by simp [x.2])
  right_inv x := Subtype.ext (funext fun i => by simp [x.2])

/-- Other labels. -/
def pinReindex (e : ι ≃ κ) (i₀ : ι) : Pin i₀ ≃ Pin (e i₀) where
  toFun x := ⟨x.1 ∘ e.symm, by simp [x.2]⟩
  invFun x := ⟨x.1 ∘ e, x.2⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv x := Subtype.ext (funext fun i => by simp)

theorem Shift.sub {α : Type*} {F : (ι → Site) → α} (hF : Shift F) (x : ι → Site) (c : Site) : F (fun i => x i - c) = F x := by
  simpa only [sub_eq_add_neg] using hF x (-c)

theorem tsum_pinMove {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {F : (ι → Site) → α} (hF : Shift F) (i₀ i₁ : ι) :
    ∑' x : Pin i₀, F x.1 = ∑' x : Pin i₁, F x.1 := by
  rw [← (pinMove i₀ i₁).tsum_eq]
  exact tsum_congr fun x => (hF.sub x.1 _).symm

theorem tsum_pinned {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {m : ℕ} (h : 0 < m) (F : (Fin m → Site) → α) :
    ∑' x : PinnedFamily Site m, F x.1 = ∑' x : Pin (⟨0, h⟩ : Fin m), F x.1 :=
  (pinnedEquiv h).tsum_eq fun x => F x.1

/-- The sum over the configurations with labels `ι` is one over the families of the statements. -/
theorem tsum_pin_fin {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {m : ℕ} {F : (Fin m → Site) → α} (hF : Shift F) (e : ι ≃ Fin m) (i₀ : ι) :
    ∑' x : Pin i₀, F (x.1 ∘ e.symm) = ∑' x : PinnedFamily Site m, F x.1 := by
  rw [tsum_pinned (Nat.zero_lt_of_lt (e i₀).2), tsum_pinMove hF _ (e i₀)]
  exact (pinReindex e i₀).tsum_eq fun x => F x.1

section Operations

variable [DecidableEq ι]

/-- The jump of the point `l`: the old position of `l` against its displacement. -/
def jumpSites (l i₀ : ι) (h : i₀ ≠ l) : Pin i₀ × Site ≃ Pin i₀ × Site where
  toFun p := (⟨Function.update p.1.1 l p.2, by rw [Function.update_of_ne h, p.1.2]⟩, p.1.1 l - p.2)
  invFun p := (⟨Function.update p.1.1 l (p.1.1 l + p.2), by rw [Function.update_of_ne h, p.1.2]⟩, p.1.1 l)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

variable [Fintype ι]

/-- The points of a join: `y` lives on `B` and the point `a`, `u` on the complement and the point `b`, and `a - b = v`. -/
def joinSites (B : Finset ι) (y : Option B → Site) (v : Site) (u : Option (Bᶜ : Finset ι) → Site) : ι → Site := fun i =>
  if h : i ∈ B then y (some ⟨i, h⟩) else y none - v + u (some ⟨i, mem_compl.2 h⟩)

/-- The two factors of a join and the vector between the removed points. -/
def joinEquiv (B : Finset ι) (i₀ : ι) (h₀ : i₀ ∈ B) :
    Pin (some ⟨i₀, h₀⟩ : Option B) × Site × Pin (none : Option (Bᶜ : Finset ι)) ≃ Pin i₀ × Site × Site where
  toFun p := (⟨joinSites B p.1.1 p.2.1 p.2.2.1, by rw [joinSites, dite_eq_left h₀, p.1.2]⟩, p.1.1 none, p.1.1 none - p.2.1)
  invFun p := (⟨attachSite (fun i : B => p.1.1 i) p.2.1, p.1.2⟩, p.2.1 - p.2.2,
    ⟨fun o => attachSite (fun i : (Bᶜ : Finset ι) => p.1.1 i) p.2.2 o - p.2.2, sub_self _⟩)
  left_inv p := by
    obtain ⟨y, v, u⟩ := p
    refine Prod.ext (Subtype.ext (funext fun o => ?_)) (Prod.ext (sub_sub_cancel _ _) (Subtype.ext (funext fun o => ?_)))
    · rcases o with _ | ⟨i, hi⟩
      · rfl
      · change joinSites B y.1 v u.1 i = _
        rw [joinSites, dite_eq_left hi]
    · rcases o with _ | ⟨i, hi⟩
      · exact (sub_self _).trans u.2.symm
      · change joinSites B y.1 v u.1 i - (y.1 none - v) = _
        rw [joinSites, dite_eq_right (mem_compl.1 hi), add_sub_cancel_left]
  right_inv p := by
    obtain ⟨x, a, b⟩ := p
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Prod.ext rfl (sub_sub_cancel _ _))
    change joinSites B _ _ _ i = x.1 i
    rw [joinSites]
    split_ifs with hi
    · rfl
    · change a - (a - b) + (x.1 i - b) = x.1 i
      abel

omit [DecidableEq ι] [Fintype ι] in
/-- A configuration with two more points. -/
def contactEquiv (i₀ : ι) : Pin i₀ × Site × Site ≃ Pin (some (some i₀) : Option (Option ι)) where
  toFun p := ⟨attachSite (attachSite p.1.1 p.2.1) p.2.2, p.1.2⟩
  invFun y := (⟨fun i => y.1 (some (some i)), y.2⟩, y.1 (some none), y.1 none)
  left_inv _ := rfl
  right_inv y := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | _ | i <;> rfl

omit [DecidableEq ι] [Fintype ι] in
/-- The displacements from the vertex of a star. -/
def starEquiv (i₀ : ι) : Pin i₀ × Site ≃ (ι → Site) where
  toFun p i := p.1.1 i - p.2
  invFun v := (⟨fun i => v i - v i₀, sub_self _⟩, -v i₀)
  left_inv p := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) ?_
    · change p.1.1 i - p.2 - (p.1.1 i₀ - p.2) = p.1.1 i
      rw [p.1.2]; abel
    · change -(p.1.1 i₀ - p.2) = p.2
      rw [p.1.2]; abel
  right_inv v := by
    funext i
    change v i - v i₀ - -v i₀ = v i
    abel

omit [Fintype ι] in
/-- The displacements from the two vertices of a pair, and the vector between the vertices. -/
def pairEquiv (B : Finset ι) (i₀ : ι) (h₀ : i₀ ∈ B) : Pin i₀ × Site × Site ≃ Site × (ι → Site) where
  toFun p := (p.2.2 - p.2.1, fun i => p.1.1 i - if i ∈ B then p.2.1 else p.2.2)
  invFun q := (⟨fun i => q.2 i + if i ∈ B then -q.2 i₀ else q.1 - q.2 i₀, by simp [h₀]⟩, -q.2 i₀, q.1 - q.2 i₀)
  left_inv p := by
    obtain ⟨x, a, b⟩ := p
    have hx := x.2
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Prod.ext ?_ ?_)
    · by_cases hi : i ∈ B <;> simp [hi, h₀, hx]
    · simp [h₀, hx]
    · simp [h₀, hx]
  right_inv q := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp
    · by_cases hi : i ∈ B <;> simp [hi]

end Operations

end Phi44Eps.Proofs.Present
