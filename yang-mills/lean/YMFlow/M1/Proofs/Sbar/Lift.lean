module

public import YMFlow.Defs.Admissible
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Symmetry
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.Lattice
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus11

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

/-- An anchor link of a set of links of the torus (the first link of the set if it is not empty). -/
def anc (X : Finset (Link (Torus L))) : Link (Torus L) :=
  if h : X.Nonempty then h.choose else ((0 : Pt (Torus L)), (0 : Dir))

theorem anc_mem {X : Finset (Link (Torus L))} (h : X.Nonempty) : anc X ∈ X := by
  unfold anc
  rw [dif_pos h]
  exact h.choose_spec

/-- `X̃`: the lift of `X` to `ℤ⁴`. -/
def liftSet (X : Finset (Link (Torus L))) : Finset (Link ℤ) := X.image (liftNear (anc X))

/-- `ẽ_X(V) = E_X(V ∘ ℓ_X)`. -/
def et {α : Type} (E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → α)
    (X : Finset (Link (Torus L))) (V : Field ℤ (SU N)) : α :=
  E X (V ∘ liftNear (anc X))

theorem injOn_lift (X : Finset (Link (Torus L))) : Set.InjOn (liftNear (anc X)) X :=
  (Lib.Torus.liftNear_injective (anc X)).injOn

theorem et_dependsOn (E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → ℝ) (X)
    (h : DependsOn (E X) (X : Set (Link (Torus L)))) :
    DependsOn (et E X) ((liftSet X : Finset (Link ℤ)) : Set (Link ℤ)) :=
  Lib.Misc.dependsOn_transport (liftNear (anc X)) h

theorem et_isCk (E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → ℝ) (X) {k : WithTop ℕ∞}
    (h : DependsOn (E X) (X : Set (Link (Torus L)))) (hk : IsCk k (E X) X) :
    IsCk k (et E X) (liftSet X) :=
  Lib.Taylor.isCk_transport (liftNear (anc X)) (injOn_lift X) h hk

theorem et_supDeriv_le (E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → ℝ) (X)
    (h : DependsOn (E X) (X : Set (Link (Torus L)))) (i : ℕ) :
    supDeriv (et E X) (liftSet X) i ≤ supDeriv (E X) X i :=
  Lib.Taylor.supDeriv_transport_le (liftNear (anc X)) (injOn_lift X) h i

/-- The identity `ẽ_X(θ_z W) = E_X(θ_{z - x_X} W)` for a torus field `W` regarded as periodic. -/
theorem et_torusTerm (E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → ℝ) (X)
    (z : Pt (Torus L)) (W : Field (Torus L) (SU N)) :
    torusTerm (et E X) z W = E X (translate (z - (anc X).1) W) := by
  unfold torusTerm et
  congr 1
  funext l
  simp only [Function.comp_apply, translate, periodic, projLink, Lib.Torus.liftNear_fst, Lib.Torus.liftNear_snd]
  congr 1
  refine Prod.ext ?_ rfl
  show proj L (Lib.Torus.liftBase (anc X).1 l.1 + liftPt z) = l.1 + (z - (anc X).1)
  rw [Lib.Misc.proj_add, Lib.Torus.proj_liftPt]
  funext k
  simp [proj, Lib.Torus.cast_liftBase]
  ring

theorem et_affine {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) (hX : X.Nonempty)
    (h10 : 10 * sdiam X ≤ (L : ℕ)) (A A' : liftSet X → Lie N) (hA : IsAffineZ A)
    (hA' : IsAffineZ A') : derivX (et d.E X) (liftSet X) 1 2 ![A, A'] = 0 := by
  have hdep := d.E_dep X
  have h1 : derivX (et d.E X) (liftSet X) 1 2 ![A, A'] =
      derivX (d.E X) X 1 2 ![Lib.Taylor.trL (liftNear (anc X)) X (injOn_lift X) A,
        Lib.Taylor.trL (liftNear (anc X)) X (injOn_lift X) A'] := by
    have := Lib.Taylor.derivX_transport_apply (liftNear (anc X)) (injOn_lift X) hdep 1 2 ![A, A']
    refine this.trans ?_
    congr 1
    funext l
    fin_cases l <;> rfl
  rw [h1]
  have hl : ∀ B : liftSet X → Lie N, IsAffineZ B →
      IsAffineLift (anc X) (Lib.Taylor.trL (liftNear (anc X)) X (injOn_lift X) B) := by
    rintro B ⟨v, w, hB⟩
    refine ⟨v, w, fun e => ?_⟩
    rw [Lib.Taylor.trL_apply, hB]
    rfl
  exact d.E_affine X h10 (anc X) (anc_mem hX) _ _ (hl A hA) (hl A' hA')

end YMFlow.M1.Sbar
