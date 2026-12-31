module

public import SigmaModel.Defs.Step.WindowMoments
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Injective relabeling of the noise letters for LowWindowRetainedBound, L2038–L2048.
The heat conjugation argument adapts this project's Step/Symmetry/Wick.lean. -/

public section

namespace SigmaModel.WindowRetained

open Classical

variable {A X Y : Type}

/-- Embed a noise carrier, retaining every output and pole letter. -/
@[expose] def noiseLegMap (f : A → X) : Leg A Y → Leg X Y
  | .pole => .pole
  | .out y => .out y
  | .noise a => .noise (f a)

theorem noiseLegMap_injective {f : A → X} (hf : Function.Injective f) :
    Function.Injective (noiseLegMap (Y := Y) f) := by
  intro a b h
  cases a <;> cases b <;> simp_all [noiseLegMap, hf.eq_iff]

/-- Every covariance letter is restricted along the injection on the noise labels. -/
theorem legCov_noiseMap (f : A → X) (C : X → X → ℝ) (a b : Leg A Y) :
    legCov C (noiseLegMap f a) (noiseLegMap f b) =
      legCov (fun a b => C (f a) (f b)) a b := by
  cases a <;> cases b <;> simp [noiseLegMap, legCov]

abbrev noiseLetterMap (f : A → X) : Sym2 (Leg A Y) → Sym2 (Leg X Y) :=
  Sym2.map (noiseLegMap f)

private theorem rename_letter (f : A → X) (a b : Leg A Y) :
    MvPolynomial.rename (noiseLetterMap f) (letterPoly a b) =
      letterPoly (noiseLegMap f a) (noiseLegMap f b) := by
  cases a <;> cases b <;> simp [letterPoly, noiseLegMap, noiseLetterMap]

private theorem trace_map (f : A → X) (C : X → X → ℝ) (n : ℕ) (s : Sym2 (Leg A Y)) :
    letterTrace n C (noiseLetterMap f s) = letterTrace n (fun a b => C (f a) (f b)) s := by
  induction s using Sym2.ind with
  | _ a b =>
    change (n : ℝ) * legCov C (noiseLegMap f a) (noiseLegMap f b) = _
    rw [legCov_noiseMap]
    rfl

private theorem join_map (f : A → X) (C : X → X → ℝ) (s t : Sym2 (Leg A Y)) :
    MvPolynomial.rename (noiseLetterMap f) (letterJoin (fun a b => C (f a) (f b)) s t) =
      letterJoin C (noiseLetterMap f s) (noiseLetterMap f t) := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      simp only [letterJoin, Sym2.lift₂_mk, map_add, map_smul, rename_letter,
        noiseLetterMap, Sym2.map_mk, legCov_noiseMap]

private theorem vars_map {I J : Type} (f : I → J) (hf : Function.Injective f)
    (p : MvPolynomial I ℝ) : (MvPolynomial.rename f p).vars = p.vars.image f := by
  rw [MvPolynomial.vars_def, MvPolynomial.vars_def, MvPolynomial.degrees_rename_of_injective hf]
  ext t
  simp

private theorem heat_map (f : A → X) (hf : Function.Injective f) (C : X → X → ℝ)
    (n : ℕ) (p : MvPolynomial (Sym2 (Leg A Y)) ℝ) :
    MvPolynomial.rename (noiseLetterMap f) (gramHeat n (fun a b => C (f a) (f b)) p) =
      gramHeat n C (MvPolynomial.rename (noiseLetterMap f) p) := by
  classical
  let _ : DecidableEq (Sym2 (Leg X Y)) := Classical.decEq _
  let l : Sym2 (Leg A Y) → Sym2 (Leg X Y) := noiseLetterMap f
  have hl : Function.Injective l := Sym2.map.injective (noiseLegMap_injective hf)
  unfold gramHeat
  rw [vars_map l hl p]
  simp only [map_add, map_sum, map_smul, map_mul]
  congr 1
  · symm
    calc
      _ = ∑ s ∈ p.vars, letterTrace n C (l s) •
          MvPolynomial.pderiv (l s) (MvPolynomial.rename l p) :=
        Finset.sum_image (g := l) (s := p.vars) (fun _ _ _ _ h => hl h)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        rw [trace_map f C n s, MvPolynomial.pderiv_rename hl]
  · congr 1
    symm
    calc
      _ = ∑ s ∈ p.vars, ∑ t ∈ p.vars.image l,
          letterJoin C (l s) t * MvPolynomial.pderiv (l s)
            (MvPolynomial.pderiv t (MvPolynomial.rename l p)) :=
        Finset.sum_image (g := l) (s := p.vars) (fun _ _ _ _ h => hl h)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        calc
          _ = ∑ t ∈ p.vars, letterJoin C (l s) (l t) * MvPolynomial.pderiv (l s)
              (MvPolynomial.pderiv (l t) (MvPolynomial.rename l p)) :=
            Finset.sum_image (g := l) (s := p.vars) (fun _ _ _ _ h => hl h)
          _ = _ := by
            apply Finset.sum_congr rfl
            intro t _
            rw [join_map f C s t, MvPolynomial.pderiv_rename hl, MvPolynomial.pderiv_rename hl]

private theorem outer_map (f : A → X) (s : Sym2 (Leg A Y)) :
    IsOuter (noiseLetterMap f s) ↔ IsOuter s := by
  induction s using Sym2.ind with
  | _ a b => cases a <;> cases b <;> simp [IsOuter, noiseLegMap, noiseLetterMap]

open Classical in
private noncomputable def outerEval (I J : Type) :
    MvPolynomial (Sym2 (Leg I J)) ℝ →ₐ[ℝ] MvPolynomial (Sym2 (Leg I J)) ℝ :=
  MvPolynomial.aeval (fun s => if IsOuter s then MvPolynomial.X s else 0)

private theorem outerEval_map (f : A → X) (p : MvPolynomial (Sym2 (Leg A Y)) ℝ) :
    MvPolynomial.rename (noiseLetterMap f) (outerEval A Y p) =
      outerEval X Y (MvPolynomial.rename (noiseLetterMap f) p) := by
  have h : (MvPolynomial.rename (noiseLetterMap f)).comp (outerEval A Y) =
      (outerEval X Y).comp (MvPolynomial.rename (noiseLetterMap f)) := by
    classical
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, outerEval, MvPolynomial.aeval_X,
      MvPolynomial.rename_X, outer_map]
    split_ifs <;> simp
  exact AlgHom.congr_fun h p

private theorem heat_iter_map (f : A → X) (hf : Function.Injective f) (C : X → X → ℝ)
    (n k : ℕ) (p : MvPolynomial (Sym2 (Leg A Y)) ℝ) :
    MvPolynomial.rename (noiseLetterMap f) ((gramHeat n (fun a b => C (f a) (f b)))^[k] p) =
      (gramHeat n C)^[k] (MvPolynomial.rename (noiseLetterMap f) p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', heat_map f hf C, ih,
      Function.iterate_succ_apply']

private theorem totalDegree_map {I J : Type} [Nonempty I] (f : I → J)
    (hf : Function.Injective f) (p : MvPolynomial I ℝ) :
    (MvPolynomial.rename f p).totalDegree = p.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_rename_le f p)
  have h := MvPolynomial.totalDegree_rename_le (Function.invFun f) (MvPolynomial.rename f p)
  rw [MvPolynomial.rename_rename, Function.leftInverse_invFun hf |>.comp_eq_id,
    MvPolynomial.rename_id_apply] at h
  exact h

/-- Wick contraction before or after an injective noise relabeling gives the same polynomial. -/
theorem polyMean_noiseMap (f : A → X) (hf : Function.Injective f) (C : X → X → ℝ)
    (n : ℕ) (p : MvPolynomial (Sym2 (Leg A Y)) ℝ) :
    MvPolynomial.rename (noiseLetterMap f) (polyMean n (fun a b => C (f a) (f b)) p) =
      polyMean n C (MvPolynomial.rename (noiseLetterMap f) p) := by
  classical
  let _ : Nonempty (Sym2 (Leg A Y)) := ⟨s(Leg.pole, Leg.pole)⟩
  change MvPolynomial.rename (noiseLetterMap f) (outerEval A Y _) = outerEval X Y _
  rw [outerEval_map]
  congr 1
  rw [totalDegree_map (noiseLetterMap f) (Sym2.map.injective (noiseLegMap_injective hf)) p]
  simp only [map_sum, map_smul, heat_iter_map f hf C]

end SigmaModel.WindowRetained
