module

public import SigmaModel.Proofs.Step.Structure.Square

/-! The two axial subtractions transform together under square symmetries (L2116–L2127). -/

public section

namespace SigmaModel.StepRestoration

open Classical ExpSquareSymmetry RestoreBoundsAux

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

theorem direction_involution (γ : Bool × Bool × Bool) (i : Fin 2) :
    direction γ (direction γ i) = i := by
  rcases γ with ⟨a,b,c⟩
  fin_cases i <;> cases a <;> simp [direction]

/-- A square action permutes the two axial compensation functions. -/
theorem axis_square (γ : Bool × Bool × Bool) (ν : Fin 2) (Y : Lattice)
    (V : Config Lattice n) :
    axisSquare ν (symMap γ Y) V =
      axisSquare (direction γ ν) Y (fun x => V (symMap γ x)) := by
  simp only [axis_formula, sym_add, sym_sub, sym_step, direction_involution]
  by_cases h : reversed γ (direction γ ν) = true
  · simp [h, sub_eq_add_neg, add_comm]
  · simp [h]

/-- Reflections of the affine line have the same second derivative. -/
theorem slope_square (F : TermFamily 𝕜 n Lattice) (γ : Bool × Bool × Bool)
    (hF : ∀ Y P E V, F (symMap γ Y) (P.image (symMap γ)) (E.image (symEdge γ)) V =
      F Y P E (fun x => V (symMap γ x)))
    (ν : Fin 2) (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    R.testSlope ν (symMap γ Y) (F (symMap γ Y) (P.image (symMap γ)) (E.image (symEdge γ))) =
      R.testSlope (direction γ ν) Y (F Y P E) := by
  let g : ℝ → 𝕜 := fun t => F Y P E (fun x =>
    tilt R.frame (t * (x (direction γ ν) - Y (direction γ ν) : ℤ)))
  unfold Restoration.testSlope
  change iteratedDeriv 2 (fun t : ℝ =>
    F (symMap γ Y) (P.image (symMap γ)) (E.image (symEdge γ))
      (fun x => tilt R.frame (t * (x ν - symMap γ Y ν : ℤ)))) 0 = iteratedDeriv 2 g 0
  simp_rw [hF, sym_coord]
  by_cases hsgn : (if ν = 0 then γ.2.1 else γ.2.2) = true
  · simp only [hsgn, ite_true]
    have hline : (fun t : ℝ => F Y P E (fun x =>
        tilt R.frame (t * ((-x (if γ.1 then 1 - ν else ν)) -
          (-Y (if γ.1 then 1 - ν else ν)) : ℤ)))) = fun t => g (-t) := by
      funext t
      congr 1
      funext x
      congr 1
      simp only [direction]
      push_cast
      ring
    rw [hline, iteratedDeriv_comp_neg]
    norm_num
  · simp [hsgn, g, direction]

/-- The square action preserves the whole counter family at each key. -/
theorem counter_square (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym)
    (hc : ∀ Y P E V, R.raw (symMap γ Y) (P.image (symMap γ)) (E.image (symEdge γ)) V =
      R.raw Y P E (fun x => V (symMap γ x)))
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    R.counter (symMap γ Y) (P.image (symMap γ)) (E.image (symEdge γ)) V =
      R.counter Y P E (fun x => V (symMap γ x)) := by
  simp only [Restoration.counter, Restoration.slopeRest, Restoration.testValue, hc,
    slope_square R R.raw γ hc, slope_square R R.energyRaw γ (energy_square R hs γ hg),
    axis_square, energy_square R hs γ hg, poly_square R hs γ hg]
  congr 2
  simp only [Fin.sum_univ_two]
  rcases γ with ⟨a,b,c⟩
  cases a
  · rfl
  · simp [direction, add_comm]

end SigmaModel.StepRestoration
