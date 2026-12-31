module

public import YMFlow.M1.Proofs.Tail.SymLift
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc04

/-!
# The plaquettes `Q_x` of the chessboard (helper of Tail, Steps 2-3)

With blocks of side `d = 2h₀+1` on `Λ_m` and `p₀ = (y₀, ij)`, `y₀ ≡ h₀`, the plaquette whose holonomy
is that of `V^{Θ_x}` around `p₀` has initial point `x d + δ_x`, `δ_x ∈ {h₀, h₀+1}` coordinatewise.
On `Λ_0` the points `b^m (x d + δ_x)` are at distance `≥ ℓ - b^m` (`ℓ = b^m d`) for `x ≠ x'`, so the
balls of radius `R` around them are disjoint once `2R + b^m < ℓ`; the ball around `b^m h₀` lies in the
block `{0, …, ℓ}⁴`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Tail

open YMFlow

/-- The offset `δ_x` of `Q_x`. -/
def delta (h₀ : ℕ) {M : ℕ} (x : Dir → Fin M) (ij : {ij : Dir × Dir // ij.1 < ij.2}) (α : Dir) : ℕ :=
  h₀ + if (x α : ℕ) % 2 = 1 ∧ α ≠ ij.1.1 ∧ α ≠ ij.1.2 then 1 else 0

theorem delta_bounds (h₀ : ℕ) {M : ℕ} (x : Dir → Fin M) (ij : {ij : Dir × Dir // ij.1 < ij.2})
    (α : Dir) : h₀ ≤ delta h₀ x ij α ∧ delta h₀ x ij α ≤ h₀ + 1 := by
  unfold delta
  split_ifs <;> omega

/-- The base point `y₀ ≡ h₀`. -/
def basePt (L : ℕ+) (h₀ : ℕ) : Pt (Torus L) := fun _ => ((h₀ : ℕ) : Torus L)

theorem unit_ite_apply {L : ℕ+} (b : Bool) (i α : Dir) :
    (if b = true then (unit i : Pt (Torus L)) else 0) α = if b = true ∧ α = i then 1 else 0 := by
  by_cases hb : b = true
  · by_cases hα : α = i
    · subst hα; simp [hb, unit]
    · simp [hb, hα, unit]
  · simp [hb]

theorem qPlaq_chess {L : ℕ+} (h₀ : ℕ) {M : ℕ} (x : Dir → Fin M) (ij : {ij : Dir × Dir // ij.1 < ij.2})
    (α : Dir) :
    (Lib.Misc.qPlaq (chessSym (2 * h₀ + 1) x : Sym (Torus L)) (basePt L h₀, ij)).1 α =
      (((x α : ℕ) * (2 * h₀ + 1) + delta h₀ x ij α : ℕ) : Torus L) := by
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  have hij' : i ≠ j := hij.ne
  rw [chessSym_nat]
  unfold Lib.Misc.qPlaq
  simp only [Pi.sub_apply, unit_ite_apply]
  simp only [Sym.apply, Sym.sgn, basePt, decide_eq_true_eq]
  unfold delta
  by_cases hx : (x α : ℕ) % 2 = 1
  · by_cases hi : α = i
    · subst hi
      simp only [hx, hij', if_true, true_and, ne_eq, not_true_eq_false, false_and, and_false,
        if_false]
      push_cast; ring
    · by_cases hj : α = j
      · subst hj
        simp only [hx, hi, if_true, true_and, ne_eq, not_true_eq_false, and_false, if_false]
        push_cast; ring
      · simp only [hx, hi, hj, if_true, and_false, if_false, ne_eq, not_false_eq_true, and_self]
        push_cast; ring
  · simp only [hx, if_false, false_and]
    by_cases hi : α = i
    · subst hi
      simp only [hx, hij', false_and, and_false, if_false]
      push_cast; ring
    · by_cases hj : α = j
      · subst hj
        simp only [hx, hi, false_and, and_false, if_false]
        push_cast; ring
      · simp only [hi, hj, and_false, if_false]
        push_cast; ring

/-- Two balls of radius `R` around `b^m (x d + δ)` and `b^m (x' d + δ')`, `x ≠ x'`, are disjoint. -/
theorem balls_disjoint {L0 : ℕ+} {M B d h₀ R : ℕ} (hL : (L0 : ℕ) = 2 * M * (B * d))
    (h2R : 2 * R + B < B * d) {x x' : Dir → Fin (2 * M)} (hxx : x ≠ x') (δ δ' : Dir → ℕ)
    (hδ : ∀ α, h₀ ≤ δ α ∧ δ α ≤ h₀ + 1) (hδ' : ∀ α, h₀ ≤ δ' α ∧ δ' α ≤ h₀ + 1) (z : Pt (Torus L0))
    (hz : pdist z (fun α => ((B * ((x α : ℕ) * d + δ α) : ℕ) : Torus L0)) ≤ R)
    (hz' : pdist z (fun α => ((B * ((x' α : ℕ) * d + δ' α) : ℕ) : Torus L0)) ≤ R) : False := by
  obtain ⟨α, hα⟩ := Function.ne_iff.1 hxx
  have hα' : (x α : ℕ) ≠ x' α := fun h => hα (Fin.ext h)
  set c : Pt (Torus L0) := fun α => ((B * ((x α : ℕ) * d + δ α) : ℕ) : Torus L0)
  set c' : Pt (Torus L0) := fun α => ((B * ((x' α : ℕ) * d + δ' α) : ℕ) : Torus L0)
  have hcc : pdist c c' ≤ 2 * R := by
    have := Lib.LatticeSym.pdist_triangle_Realise c z c'
    rw [Lib.LatticeSym.pdist_comm c z] at this
    omega
  have h1 := (Lib.LatticeSym.cabs_le_pdist_Tail c c' α).trans hcc
  have hlt1 := (x α).isLt
  have hlt2 := (x' α).isLt
  have hd1 := hδ α
  have hd2 := hδ' α
  have hlow := cabs_lower (L := L0) (M := M) (ℓ := B * d) hL
    (a := (x α : ℤ) - x' α) (e := (B : ℤ) * ((δ α : ℤ) - δ' α)) (by omega)
    (by rw [abs_lt]; constructor <;> omega) (s := B)
    (by
      rw [abs_mul, Nat.abs_cast]
      have : |(δ α : ℤ) - δ' α| ≤ 1 := by rw [abs_le]; constructor <;> omega
      calc (B : ℤ) * |(δ α : ℤ) - δ' α| ≤ B * 1 := by gcongr
        _ = B := mul_one _)
    (c α - c' α) (by simp only [c, c']; push_cast; ring)
  have h1' : ((CoordAbs.cabs (c α - c' α) : ℕ) : ℤ) ≤ 2 * R := by exact_mod_cast h1
  push_cast at hlow h2R
  have h2R' : (2 * R + B : ℤ) < B * d := by exact_mod_cast h2R
  linarith

/-- The ball of radius `R` around `b^m h₀` lies in the block `{0, …, ℓ}⁴`. -/
theorem ball_in_block {L0 : ℕ+} {B d h₀ R : ℕ} (hRh : R ≤ B * h₀) (hblock : B * h₀ + R + 1 ≤ B * d)
    (hL : B * d < L0) (e : Link (Torus L0))
    (he : pdist e.1 (fun _ => ((B * h₀ : ℕ) : Torus L0)) ≤ R) :
    e ∈ linksWithin fun z : Pt (Torus L0) => ∀ α, (z α).val ≤ B * d := by
  have h := val_le_of_pdist he (fun _ => B * h₀) (fun _ => rfl) (fun _ => hRh) (fun _ => by omega) e.2
  refine ⟨fun α => ?_, fun α => ?_⟩
  · have := (h α).1; omega
  · have := (h α).2
    show ((e.1 + unit e.2 : Pt (Torus L0)) α).val ≤ B * d
    omega

end YMFlow.M1.Tail
