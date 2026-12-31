module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Region
public import SigmaModel.Proofs.Exp.SquareSymmetry.Energy
public import SigmaModel.Proofs.Step.Symmetry.Square

/-! Composition of the square actions used in WeightSquareSymmetry (L1093, L1752). -/

@[expose] public section

namespace SigmaModel.ExpSquareSymmetry

open StepSymmetry
open scoped Matrix

abbrev Code := Bool × Bool × Bool

def identityCode : Code := (false,false,false)
def quarterCode : Code := (true,true,false)
def swapCode : Code := (true,false,false)

def sign (h : Code) (e : EdgeOf Lattice) : ℝ :=
  if reversed h e.2 then -1 else 1

theorem sign_sq (h : Code) (e : EdgeOf Lattice) : sign h e * sign h e = 1 := by
  unfold sign
  split_ifs <;> norm_num

def faceSign (h : Code) : ℝ := if h.1 ^^ h.2.1 ^^ h.2.2 then -1 else 1

theorem faceSign_sq (h : Code) : faceSign h * faceSign h = 1 := by
  unfold faceSign
  split_ifs <;> norm_num

theorem symMap_comp (h k : Code) (x : Lattice) :
    symMap h (symMap k x) = symMap (composeCode h k) x := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := k
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    cases d <;> cases e <;> cases f <;> simp [sym_coord, composeCode]

theorem direction_comp (h k : Code) (i : Fin 2) :
    direction (composeCode h k) i = direction h (direction k i) := by
  revert h k i
  decide

theorem reversed_comp (h k : Code) (i : Fin 2) :
    reversed (composeCode h k) i = (reversed h (direction k i) ^^ reversed k i) := by
  revert h k i
  decide

theorem symEdge_tip (h : Code) (e : EdgeOf Lattice) :
    Periods.plane.tip (symEdge h e) =
      if reversed h e.2 then symMap h e.1 else symMap h (Periods.plane.tip e) := by
  rw [sym_edge_formula]
  by_cases hr : reversed h e.2 = true
  · rw [ite_eq_left hr, ite_eq_left hr]
    change symMap h (e.1 + unitStep e.2) + unitStep (direction h e.2) = symMap h e.1
    rw [sym_add, sym_step, ite_eq_left hr]
    abel
  · rw [ite_eq_right hr, ite_eq_right hr]
    change symMap h e.1 + unitStep (direction h e.2) = symMap h (e.1 + unitStep e.2)
    rw [sym_add, sym_step, ite_eq_right hr]

theorem symEdge_comp (h k : Code) (e : EdgeOf Lattice) :
    symEdge h (symEdge k e) = symEdge (composeCode h k) e := by
  apply Prod.ext
  · rw [sym_edge_formula h, symEdge_tip, sym_edge_formula k, sym_edge_formula (composeCode h k)]
    simp only [reversed_comp]
    cases hr : reversed k e.2 <;> cases hs : reversed h (direction k e.2) <;>
      simp [symMap_comp]
  · simp only [sym_edge_formula, direction_comp]

theorem sign_comp (h k : Code) (e : EdgeOf Lattice) :
    sign h (symEdge k e) * sign k e = sign (composeCode h k) e := by
  simp only [sign, sym_edge_formula k, reversed_comp]
  cases hr : reversed k e.2 <;> cases hs : reversed h (direction k e.2) <;> simp

theorem symSite_comp (g : StepGrid) (h k : Code) (x : Lattice) :
    g.symSite h (g.symSite k x) = g.symSite (composeCode h k) x := by
  have he := twice_site g h (g.symSite k x)
  rw [twice_site g k x, symMap_comp h k, ← twice_site g (composeCode h k) x] at he
  have he' := congrArg (· + g.twiceCentre) he
  simp only [sub_add_cancel] at he'
  ext i
  have hi := congrFun he' i
  change 2 * g.symSite h (g.symSite k x) i = 2 * g.symSite (composeCode h k) x i at hi
  omega

theorem symBond_comp (g : StepGrid) (h k : Code) (e : EdgeOf Lattice) :
    g.symBond h (g.symBond k e) = g.symBond (composeCode h k) e := by
  have hc (h : Code) (e : EdgeOf Lattice) :
      g.symBond h e = ((symEdge h e).1 + centreShift g h, (symEdge h e).2) := rfl
  have hs (h : Code) (e : EdgeOf Lattice) (a : Lattice) :
      symEdge h (e.1 + a,e.2) = ((symEdge h e).1 + symMap h a, (symEdge h e).2) := by
    rw [sym_edge_formula, sym_edge_formula h e]
    by_cases hr : reversed h e.2 = true
    · simp only [ite_eq_left hr, Periods.tip, Periods.plane, sym_add]
      congr 1
      abel
    · simp [ite_eq_right hr, sym_add]
  rw [hc, hc k, hs, symEdge_comp, hc]
  apply Prod.ext
  · change (symEdge (composeCode h k) e).1 + symMap h (centreShift g k) + centreShift g h =
      (symEdge (composeCode h k) e).1 + centreShift g (composeCode h k)
    have he := symSite_comp g h k (0 : Lattice)
    have hz (h : Code) : symMap h 0 = 0 := by ext i; simp [sym_coord]
    change symMap h (symMap k 0 + centreShift g k) + centreShift g h =
      symMap (composeCode h k) 0 + centreShift g (composeCode h k) at he
    simp only [hz, zero_add] at he
    rw [add_assoc, he]
  · rfl

theorem fine_sign_comp (g : StepGrid) (h k : Code) (e : EdgeOf Lattice) :
    sign h (g.symBond k e) * sign k e = sign (composeCode h k) e := sign_comp h k e

private theorem plaquette_twice (h : Code) (Y : Lattice) :
    2 • plaquetteEquiv h Y + (![1,1] : Lattice) =
      symMap h (2 • Y + (![1,1] : Lattice)) := by
  obtain ⟨a,b,c⟩ := h
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [plaquetteEquiv, coarseSite, plaquetteShift, Matrix.vecHead, Matrix.vecTail,
      sym_coord] <;> ring

theorem plaquette_comp (h k : Code) (Y : Lattice) :
    plaquetteEquiv h (plaquetteEquiv k Y) = plaquetteEquiv (composeCode h k) Y := by
  have he := plaquette_twice h (plaquetteEquiv k Y)
  rw [plaquette_twice k Y, symMap_comp h k, ← plaquette_twice (composeCode h k) Y] at he
  ext i
  have hi := congrFun he i
  change 2 * plaquetteEquiv h (plaquetteEquiv k Y) i + (![1,1] : Lattice) i =
    2 * plaquetteEquiv (composeCode h k) Y i + (![1,1] : Lattice) i at hi
  omega

theorem faceSign_comp (h k : Code) :
    faceSign h * faceSign k = faceSign (composeCode h k) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := k
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [faceSign, composeCode]

theorem all_codes {P : Code → Prop} (hid : P identityCode)
    (ht : ∀ h, P h → P (composeCode quarterCode h))
    (hs : P swapCode) (h : Code) : P h := by
  obtain ⟨a,b,c⟩ := h
  cases a <;> cases b <;> cases c
  · exact hid
  · exact ht _ (ht _ (ht _ hs))
  · exact ht _ hs
  · exact ht _ (ht _ hid)
  · exact hs
  · exact ht _ (ht _ (ht _ hid))
  · exact ht _ hid
  · exact ht _ (ht _ hs)

theorem turn_codes {P : Code → Prop} (hid : P identityCode)
    (ht : ∀ h, P h → P (composeCode quarterCode h))
    (h : Code) (hh : h ∈ turnCodes) : P h := by
  obtain ⟨a,b,c⟩ := h
  cases a <;> cases b <;> cases c <;> simp [turnCodes] at hh
  · exact hid
  · exact ht _ (ht _ hid)
  · exact ht _ (ht _ (ht _ hid))
  · exact ht _ hid

end SigmaModel.ExpSquareSymmetry
