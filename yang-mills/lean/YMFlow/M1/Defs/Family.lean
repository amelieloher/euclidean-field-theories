module

public import YMFlow.M1.Defs.FlowData
public import YMFlow.Defs.Deriv

/-!
# Families of terms on `ℤ⁴` and their torus sums

the working note for M1, Statement 2.17(a): the family `(ē_Y)` indexed by finite sets `Y` of links of `ℤ⁴`,
its invariance under the symmetries which fix the origin, the affine fields on `Y`, and the terms
`ē_Y ∘ θ_x` of its torus sum.

* `PointSym.imageSet σ Y` is `σ·Y`, the image of `Y` under the signed link map of `σ` with the signs
  forgotten (note, proof of Statement 2.17). `pull_dependsOn` shows that `V ↦ f(V^σ)` depends only on
  the links of `σ·Y` when `f` depends only on those of `Y`.
* `IsAffineZ A`: a Lie algebra valued field on a set `Y` of links of `ℤ⁴` whose components are affine
  functions of the base point (the `ℤ⁴` version of the Core's `IsAffineLift`).
* `torusImage x Y` is the set of links of a torus on which `U ↦ ē_Y(θ_x U)` depends, and
  `torusTerm f x` that function; `torusTerm_dependsOn` proves the dependence.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ}

/-- `σ·Y`: the image of the set `Y` of links of `ℤ⁴` under the link map of the point symmetry `σ`,
with the orientation signs forgotten (note, proof of Statement 2.17: "the image of `X` under the
signed link map of `g` with the signs forgotten"). -/
def PointSym.imageSet (σ : PointSym) (Y : Finset (Link ℤ)) : Finset (Link ℤ) :=
  Y.image fun e => ((σ.toSym : Sym ℤ).applyLink e).1

/-- If `f` depends only on the links of `Y`, then `V ↦ f(V^σ)` depends only on the links of `σ·Y`. -/
theorem PointSym.pull_dependsOn (σ : PointSym) {Y : Finset (Link ℤ)} {f : Field ℤ (SU N) → ℝ}
    (hf : DependsOn f (Y : Set (Link ℤ))) :
    DependsOn (fun V => f ((σ.toSym : Sym ℤ).pull V)) (σ.imageSet Y : Set (Link ℤ)) := by
  intro V V' h
  apply hf
  intro e he
  have hm : ((σ.toSym : Sym ℤ).applyLink e).1 ∈ σ.imageSet Y :=
    Finset.mem_image_of_mem _ (Finset.mem_coe.mp he)
  have hv := h _ (Finset.mem_coe.mpr hm)
  simp only [Sym.pull, hv]

/-- A Lie algebra valued field on the links of a finite set `Y ⊂ ℤ⁴` whose components are affine
functions of the base point: `A_(x,i) = v_i + Σ_k x_k w_{i,k}` (note, Statement 2.17(a): "pairs of
fields whose components are affine on `Y`"; Definition d.admissible(iii) in the Core:
`IsAffineLift`). -/
def IsAffineZ {Y : Finset (Link ℤ)} (A : Y → Lie N) : Prop :=
  ∃ (v : Dir → Lie N) (w : Dir → Dir → Lie N), ∀ e : Y, A e = v e.1.2 + ∑ k, ((e.1.1 k : ℤ) : ℝ) • w e.1.2 k

/-- The constant fields are affine. -/
theorem isAffineZ_const {Y : Finset (Link ℤ)} (v : Dir → Lie N) :
    IsAffineZ (fun e : Y => v e.1.2) :=
  ⟨v, 0, fun e => by simp⟩

/-- The set of links of the torus of side `L` on which `U ↦ f(θ_x U)` depends when `f` depends on the
links of `Y ⊂ ℤ⁴`: the links `(π(y) + x, i)`, `(y, i) ∈ Y`, with `π : ℤ⁴ → Λ` the projection. -/
def torusImage {L : ℕ+} (x : Pt (Torus L)) (Y : Finset (Link ℤ)) : Finset (Link (Torus L)) :=
  Y.image fun f => (proj L f.1 + x, f.2)

/-- The term `U ↦ f(θ_x U)` of a torus sum, `U` regarded as a periodic field (as in `LocalTerms.onTorus`,
note Statement 2.17(a): "the terms `ē_Y ∘ θ_x`, `x ∈ Λ_m`"). -/
def torusTerm {L : ℕ+} (f : Field ℤ (SU N) → ℝ) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) : ℝ :=
  f (translate (liftPt x) (periodic L U))

/-- The term `ē_Y ∘ θ_x` depends only on the links of `torusImage x Y`. -/
theorem torusTerm_dependsOn {L : ℕ+} {Y : Finset (Link ℤ)} {f : Field ℤ (SU N) → ℝ}
    (hf : DependsOn f (Y : Set (Link ℤ))) (x : Pt (Torus L)) :
    DependsOn (torusTerm f x) (torusImage x Y : Set (Link (Torus L))) := by
  intro U U' h
  unfold torusTerm
  apply hf
  intro e he
  have hm : (proj L e.1 + x, e.2) ∈ torusImage x Y :=
    Finset.mem_image_of_mem _ (Finset.mem_coe.mp he)
  have hv := h _ (Finset.mem_coe.mpr hm)
  have hx : proj L (e.1 + liftPt x) = proj L e.1 + x := by
    funext k
    simp [proj, liftPt]
  simp only [translate, periodic, projLink, hx, hv]

/-! ## The cover family of `W̃_m` (Statement 2.16) -/

/-- The inverse of a point symmetry: the permutation `σ.1⁻¹` and the flips `σ.2 ∘ σ.1`
(`inversePointSym_apply`). -/
def inversePointSym (σ : PointSym) : PointSym := (σ.1.symm, fun i => σ.2 (σ.1 i))

theorem inversePointSym_apply (σ : PointSym) (x : Pt ℤ) :
    ((inversePointSym σ).toSym : Sym ℤ).apply ((σ.toSym : Sym ℤ).apply x) = x := by
  funext k
  simp only [inversePointSym, PointSym.toSym, Sym.apply, Sym.sgn, Pi.zero_apply, add_zero,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  split_ifs <;> ring

/-- The kernel of the form `A ↦ ⟨A^σ, K A^σ⟩` (`Kern.pull σ` is that of `A ↦ ⟨A^{σ⁻¹}, K A^{σ⁻¹}⟩`). -/
def pullFormKernel (σ : PointSym) (K : Kern) : Kern := Kern.pull (inversePointSym σ) K

/-- The term `ρ(U(p))` of Wilson's action, for a field of `ℤ⁴`. -/
def wilsonCoverTerm (p : Plaq ℤ) (U : Field ℤ (SU N)) : ℝ := rho (hol U p)

/-- The canonical family of Statement 2.16 for `m = 0`: `a_X(U) = ρ(U(p))` if `X` is the set of the
four links of a plaquette `p` with base point `0`, and `a_X = 0` otherwise. Its torus sum is Wilson's
action `Σ_p ρ(U(p))`. -/
def canonicalWilsonTerm (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) : ℝ :=
  ∑ ij : {ij : Dir × Dir // ij.1 < ij.2},
    if Finset.univ.image (Plaq.links (((0 : Pt ℤ), ij) : Plaq ℤ)) = X then
      wilsonCoverTerm (((0 : Pt ℤ), ij) : Plaq ℤ) U else 0

/-- The normalized family of the proof of Statement 2.16: centering `a⁰_X = a_X - a_X(1)` and the
average `a'_Y(U) = (1/384) Σ_σ a⁰_{σ⁻¹·Y}(U^σ)` over the point symmetries. -/
def normalizeFamily (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (U : Field ℤ (SU N)) : ℝ :=
  (Fintype.card PointSym : ℝ)⁻¹ * ∑ σ : PointSym,
    (a ((inversePointSym σ).imageSet Y) ((σ.toSym : Sym ℤ).pull U) -
      a ((inversePointSym σ).imageSet Y) 1)

namespace Flow

variable {ε : ℝ} {K : Construction N ε}

/-- **The cover family `(a'_Y)` of `W̃_m`** (Statement 2.16 and the paragraph after it): for `m = 0`
the normalized canonical Wilson family, for `m ≥ 1` the normalized family of the admissible data fixed
for the flow. `W̃_m` is the torus sum `Σ_x Σ_Y a'_Y ∘ θ_x` (`Flow.Wt` is its value), and `K̃_m` is the
second derivative at the flat field of the formal cover sum `Σ_{x ∈ ℤ⁴} Σ_Y a'_Y ∘ θ_x`,
differentiated term by term. -/
def Wterm (F : Flow K) : (m : ℕ) → F.Def m → Finset (Link ℤ) → Field ℤ (SU N) → ℝ
  | 0, _ => normalizeFamily canonicalWilsonTerm
  | m + 1, hm => normalizeFamily (F.data m hm).W.a

end Flow

end YMFlow
