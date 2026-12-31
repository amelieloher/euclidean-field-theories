module

public import SigmaModel.Statements.Step.Formal
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Relabeling the formal series for FormalSymmetry (L1093, L1924–L1934)
The coefficient algebra is equivariant under permutations of the fine and coarse labels.
-/

@[expose] public section

namespace SigmaModel.StepSymmetry

variable {X X' : Type}

/-- Relabel noise and external legs, keeping the pole. -/
def legEquiv (e : X ≃ X) (f : X' ≃ X') : Leg X X' ≃ Leg X X' where
  toFun
    | .pole => .pole
    | .out y => .out (f y)
    | .noise x => .noise (e x)
  invFun
    | .pole => .pole
    | .out y => .out (f.symm y)
    | .noise x => .noise (e.symm x)
  left_inv a := by cases a <;> simp
  right_inv a := by cases a <;> simp

def letterEquiv (e : X ≃ X) (f : X' ≃ X') : Sym2 (Leg X X') ≃ Sym2 (Leg X X') where
  toFun := Sym2.map (legEquiv e f)
  invFun := Sym2.map (legEquiv e f).symm
  left_inv a := by
    induction a using Sym2.ind with
    | _ x y => simp [Sym2.map_mk]
  right_inv a := by
    induction a using Sym2.ind with
    | _ x y => simp [Sym2.map_mk]

def monomialEquiv (e : X ≃ X) (f : X' ≃ X') :
    (Sym2 (Leg X X') →₀ ℕ) ≃ (Sym2 (Leg X X') →₀ ℕ) :=
  Finsupp.equivCongrLeft (letterEquiv e f)

noncomputable def renameGram (e : X ≃ X) (f : X' ≃ X') :
    Gram X X' ≃ₐ[ℝ] Gram X X' :=
  MvPowerSeries.renameEquiv ℝ (letterEquiv e f)

noncomputable def renameFormal (e : X ≃ X) (f : X' ≃ X') :
    Formal X X' →ₐ[ℝ] Formal X X' :=
  PowerSeries.mapAlgHom (renameGram e f).toAlgHom

theorem renameGram_coeff (e : X ≃ X) (f : X' ≃ X') (F : Gram X X')
    (m : Sym2 (Leg X X') →₀ ℕ) :
    MvPowerSeries.coeff (monomialEquiv e f m) (renameGram e f F) =
      MvPowerSeries.coeff m F := by
  change MvPowerSeries.coeff (Finsupp.equivMapDomain (letterEquiv e f) m)
    (MvPowerSeries.rename (letterEquiv e f) F) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  change MvPowerSeries.coeff (Finsupp.mapDomain (letterEquiv e f).toEmbedding m)
    (MvPowerSeries.rename (letterEquiv e f).toEmbedding F) = _
  rw [← Finsupp.embDomain_eq_mapDomain, MvPowerSeries.coeff_embDomain_rename]

theorem renameFormal_coeff (e : X ≃ X) (f : X' ≃ X') (F : Formal X X') (j : ℕ) :
    PowerSeries.coeff j (renameFormal e f F) = renameGram e f (PowerSeries.coeff j F) :=
  PowerSeries.coeff_map _ _ _

theorem renameGram_sum {ι : Type*} (e : X ≃ X) (f : X' ≃ X') (U : ι → Gram X X') :
    renameGram e f (gramSum U) = gramSum (fun i => renameGram e f (U i)) := by
  ext m
  obtain ⟨m, rfl⟩ := (monomialEquiv e f).surjective m
  rw [renameGram_coeff]
  change (∑' i, MvPowerSeries.coeff m (U i)) =
    ∑' i, MvPowerSeries.coeff (monomialEquiv e f m) (renameGram e f (U i))
  simp only [renameGram_coeff]

theorem renameFormal_sum {ι : Type*} (e : X ≃ X) (f : X' ≃ X') (U : ι → Formal X X') :
    renameFormal e f (formalSum U) = formalSum (fun i => renameFormal e f (U i)) := by
  apply PowerSeries.ext
  intro j
  simp only [renameFormal_coeff, formalSum, PowerSeries.coeff_mk, renameGram_sum]

theorem formalSum_reindex {ι κ : Type*} (g : ι ≃ κ) (U : κ → Formal X X') :
    formalSum (fun i => U (g i)) = formalSum U := by
  apply PowerSeries.ext
  intro j
  apply MvPowerSeries.ext
  intro m
  simp only [formalSum, PowerSeries.coeff_mk, gramSum, MvPowerSeries.coeff_apply]
  exact g.tsum_eq (fun i => MvPowerSeries.coeff m (PowerSeries.coeff j (U i)))

theorem gramSum_reindex {ι κ : Type*} (g : ι ≃ κ) (U : κ → Gram X X') :
    gramSum (fun i => U (g i)) = gramSum U := by
  apply MvPowerSeries.ext
  intro m
  simp only [gramSum, MvPowerSeries.coeff_apply]
  exact g.tsum_eq (fun i => MvPowerSeries.coeff m (U i))

theorem formalSum_smul {ι : Type*} (t : ℝ) (U : ι → Formal X X') :
    formalSum (fun i => t • U i) = t • formalSum U := by
  apply PowerSeries.ext
  intro j
  apply MvPowerSeries.ext
  intro m
  simp only [formalSum, PowerSeries.coeff_mk, gramSum, PowerSeries.coeff_smul,
    MvPowerSeries.coeff_apply]
  exact tsum_mul_left

theorem renameFormal_g (e : X ≃ X) (f : X' ≃ X') :
    renameFormal e f formalG = formalG := PowerSeries.map_X _

theorem rename_letterPoly (e : X ≃ X) (f : X' ≃ X') (a b : Leg X X') :
    MvPolynomial.rename (letterEquiv e f) (letterPoly a b) =
      letterPoly (legEquiv e f a) (legEquiv e f b) := by
  cases a <;> cases b <;> simp [letterPoly, legEquiv, letterEquiv]

theorem renameGram_letter (e : X ≃ X) (f : X' ≃ X') (a b : Leg X X') :
    renameGram e f (letter a b) = letter (legEquiv e f a) (legEquiv e f b) := by
  change MvPowerSeries.rename (letterEquiv e f) (letter a b) = _
  rw [letter, MvPowerSeries.rename_coe, rename_letterPoly, letter]

theorem renameFormal_letter (e : X ≃ X) (f : X' ≃ X') (a b : Leg X X') :
    renameFormal e f (PowerSeries.C (letter a b)) =
      PowerSeries.C (letter (legEquiv e f a) (legEquiv e f b)) := by
  change PowerSeries.map (renameGram e f).toRingHom _ = _
  rw [PowerSeries.map_C]
  exact congrArg PowerSeries.C (renameGram_letter e f a b)

end SigmaModel.StepSymmetry
