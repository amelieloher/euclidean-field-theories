module

public import YMFlow.M1.Proofs.Tail.Dist
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.FlowBounds
public import Mathlib.Tactic.Group
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04

/-!
# Lifted symmetries (helper of Tail, Steps 2-3)

The lift `symLift0` of a symmetry of `Λ_m` with natural shifts multiplies the shifts by `ℓ_m = b^m`;
the chessboard symmetry `Θ_x` of `Λ_0` with blocks of side `b^m d` is the lift of that of `Λ_m` with
blocks of side `d`. The translations and the measurability of `U ↦ U^Θ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M1.Tail

open YMFlow

theorem coarsePt_nat {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (s : Dir → ℕ) :
    coarsePt h (fun α => ((s α : ℕ) : Torus Lc)) = fun α => ((b * s α : ℕ) : Torus Lf) := by
  funext α
  exact Lib.LatticeSym.scl_congr h _ (s α) rfl

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem symLift0_nat : ∀ (m : ℕ) (hm : F.Def m) (fl : Dir → Bool) (s : Dir → ℕ),
    F.symLift0 m hm ⟨1, fl, fun α => ((s α : ℕ) : Torus (F.side m))⟩ =
      ⟨1, fl, fun α => ((K.b ^ m * s α : ℕ) : Torus (F.side 0))⟩
  | 0, _, fl, s => by
      simp only [pow_zero, one_mul]
      rfl
  | m + 1, h, fl, s => by
      have hl : Sym.lift (F.side_succ h) (⟨1, fl, fun α => ((s α : ℕ) : Torus (F.side (m + 1)))⟩ :
          Sym (Torus (F.side (m + 1)))) =
          ⟨1, fl, fun α => ((K.b * s α : ℕ) : Torus (F.side m))⟩ := by
        unfold Sym.lift
        rw [coarsePt_nat]
      show F.symLift0 m h.prev (Sym.lift (F.side_succ h) _) = _
      rw [hl, symLift0_nat m h.prev fl (fun α => K.b * s α)]
      congr 2
      funext α
      rw [pow_succ, mul_assoc]

theorem chessSym_nat {L : ℕ+} (ℓ : ℕ) {M : ℕ} (x : Dir → Fin M) :
    (chessSym ℓ x : Sym (Torus L)) = ⟨1, fun α => decide ((x α : ℕ) % 2 = 1), fun α =>
      (((if (x α : ℕ) % 2 = 1 then ((x α : ℕ) + 1) * ℓ else (x α : ℕ) * ℓ : ℕ)) : Torus L)⟩ := by
  unfold chessSym
  congr 2
  funext α
  split_ifs <;> rfl

theorem chessSym_lift (m : ℕ) (hm : F.Def m) (d : ℕ) {M : ℕ} (x : Dir → Fin M) :
    F.symLift0 m hm (chessSym d x) = chessSym (K.b ^ m * d) x := by
  rw [chessSym_nat, symLift0_nat, chessSym_nat]
  congr 2
  funext α
  congr 1
  split_ifs <;> ring

/-- The translation by `s`. -/
def transl {R : Type} (s : Pt R) : Sym R := ⟨1, fun _ => false, s⟩

theorem qPlaq_transl {R : Type} [CommRing R] (s : Pt R) (p : Plaq R) :
    Lib.Misc.qPlaq (transl s) p = (p.1 + s, p.2) := by
  unfold Lib.Misc.qPlaq transl
  simp only [Bool.false_eq_true, if_false, sub_zero]
  congr 1
  funext k
  simp [Sym.apply, Sym.sgn]
  rfl

end YMFlow.M1.Tail
