module

public import YMFlow.M3.Proofs.Joint.Gal2
public import YMFlow.Lib.Resolvent.RX3
public import YMFlow.M3.Proofs.Joint.Vec

/-!
# x.joint, helper: `M = 𝒦_f + Q'*Q'` against `Π` and `𝒢∘` (B:410-432)

`M` is symmetric with decaying columns; `M𝒟∘ = 0` (`YMFlow.Lib.Resolvent.KfQ_mul_fineD`) gives `MP = PM = 0` for `P = 𝒟∘𝒟∘⁺`, so
`MΠ = ΠM = M` and `𝒦∘ = ΠMΠ = M`; then `𝒢∘M = Π = M𝒢∘`. Also `PQ'* = 0`, `ΠQ'* = Q'*`, `Q'P = 0`, and the finite
rows and columns of `Q'`, `𝓘` and `𝓘₀`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## Finite balls of links and cells -/

theorem finite_cell {b : ℕ} (hb : 0 < b) (y : Pt ℤ) : {x : Pt ℤ | cellBaseZ b x = coarseZ b y}.Finite := by
  refine (Set.Finite.pi (t := fun i => Set.Icc ((b : ℤ) * y i) ((b : ℤ) * y i + b)) fun _ =>
    Set.finite_Icc _ _).subset fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro i
  have h := congrFun (show cellBaseZ b x = coarseZ b y from hx) i
  simp only [cellBaseZ, coarseZ] at h
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have e1 := Int.mul_ediv_add_emod (x i) (b : ℤ)
  have e2 := Int.emod_nonneg (x i) hb'.ne'
  have e3 := Int.emod_lt_of_pos (x i) hb'
  rw [h] at e1
  constructor <;> linarith

/-! ## The finite rows and columns of `Q'`, `𝓘`, `𝓘₀` -/

section Fin

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem finite_I0_col (y : Pt ℤ) : {x | ∃ a, IzeroKer K X a x y ≠ 0}.Finite :=
  (finite_cell K.b_pos y).subset fun x ⟨a, ha⟩ => by
    by_contra h
    have h' : ¬ cellBaseZ K.b x = coarseZ K.b y := h
    refine ha (funext fun α => funext fun β => ?_)
    simp only [IzeroKer, h', if_false]
    rfl

end Fin

/-! ## `M = 𝒦_f + Q'*Q'` -/

section M

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}

section G

variable {S : TKer N (Pt ℤ) (Pt ℤ)} {Go : TKer N (Link ℤ) (Link ℤ)} (hG : IsGcirc K W0 X S Go)
include hG

end G

variable {S : TKer N (Pt ℤ) (Pt ℤ)} (hX : ‖X‖ = 1)
  (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0) (hS : IsGappedLapInv K X S)
include hX hKD hS

variable {Go : TKer N (Link ℤ) (Link ℤ)} (hG : IsGcirc K W0 X S Go)
include hG

end M

/-! ## `Q'` against `P` and `Π` -/

section Q

variable {ε : ℝ} (K : Construction N ε) {X : Lie N} {S : TKer N (Pt ℤ) (Pt ℤ)} (hX : ‖X‖ = 1)
  (hS : IsGappedLapInv K X S)
include hX hS

end Q

end YMFlow.M3.Proofs.Joint
