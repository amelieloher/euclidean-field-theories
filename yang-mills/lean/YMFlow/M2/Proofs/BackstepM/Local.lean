module

public import YMFlow.Lib.Poly.Poly01
public import YMFlow.M2.Proofs.BackstepM.Restr

/-!
# BackstepM, helper: `f̃` as a local polynomial in the fields of the torus (Step 3)

"Then `f̃_k(A) = f_k(A)`, and `f̃_k` is also a polynomial in the fields on `Λ_{m'}`. By Lemma
l.treepoly(i), it is `C` times a polynomial of degree at most `d+n` which is local at the origin with rate
`ν/2`" (12:162). For a polynomial `Q` on `ℤ⁴` of degree at most `D` with `‖Q‖°_ν ≤ 1` and a finite set `X`
of links, `(N²-1)^{-D}` times the M1 polynomial of `zres X Q` read in the fine field of the torus
(M1 `Poly.toLocal`, through `YMFlow.Lib.Taylor.toPoly`) is local at `{0}` with rate `ν`, has degree at most
`D`, and its value at a fine field `A` which vanishes on the tree is `(N²-1)^{-D} f̃(per A)`. The proof is
that of M1 Statement 8.2 (PolyLocal), by the lemmas of `YMFlow.Lib.Poly`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow

variable {N : ℕ}

/-- The local polynomial of `f̃ = zres X Q`. -/
noncomputable def locPoly (b : ℕ) (Lc Lf : ℕ+) (X : Finset (Link ℤ)) (Q : ZPoly N) {D : ℕ}
    (hd : Q.DegLE D) (hS : Q.IsSymm) : MvPolynomial (LocalVar b Lc Lf N) ℝ :=
  ((((N : ℝ) ^ 2 - 1) ^ D)⁻¹) •
    (YMFlow.Lib.Taylor.toPoly (zres X Q) (zres_degLE X hd) (zres_symm X hS)).toLocal b Lc Lf X

theorem toPoly_zres_coef (X : Finset (Link ℤ)) {Q : ZPoly N} {D : ℕ} (hd : Q.DegLE D)
    (hS : Q.IsSymm) (l : ℕ) (es : Fin l → Link ℤ) (h : ∃ i : Fin l, es i ∉ X) :
    (YMFlow.Lib.Taylor.toPoly (zres X Q) (zres_degLE X hd) (zres_symm X hS)).coef l es = 0 := by
  change CKern.toForm (zres X Q l) es = 0
  rw [toForm_zres, if_neg]
  push Not
  exact h

theorem summable_zres (X : Finset (Link ℤ)) (Q : ZPoly N) (l : ℕ) :
    Summable fun s : Fin l → Link ℤ × LieIdx N => |zres X Q l s| := by
  classical
  refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ => X ×ˢ Finset.univ) fun s hs => ?_
  have h : ¬ ∀ i, (s i).1 ∈ X := fun h =>
    hs (Fintype.mem_piFinset.2 fun i => Finset.mem_product.2 ⟨h i, Finset.mem_univ _⟩)
  simp only [zres, if_neg h, abs_zero]

/-- **`f̃` is local** (M1 Statement 8.2 for `f̃`, 12:162). -/
theorem locPoly_spec {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) {ν : ℝ} (hν : 0 ≤ ν)
    (X : Finset (Link ℤ)) {Q : ZPoly N} {D : ℕ} (hd : Q.DegLE D) (hS : Q.IsSymm)
    (hQ : ZPoly.wnorm ν Q ≤ 1) :
    IsLocalAt h (locPoly b Lc Lf X Q hd hS) {0} ν ∧ (locPoly b Lc Lf X Q hd hS).totalDegree ≤ D ∧
      ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e, inTreeT b e → A e = 0) →
        localEval (locPoly b Lc Lf X Q hd hS) A B =
          (((N : ℝ) ^ 2 - 1) ^ D)⁻¹ * (zres X Q).eval (periodic Lf A) := by
  set P := YMFlow.Lib.Taylor.toPoly (zres X Q) (zres_degLE X hd) (zres_symm X hS)
  have hX := toPoly_zres_coef X hd hS
  have hP : P.wnorm ν ≤ 1 :=
    ((YMFlow.Lib.Taylor.wnorm_toPoly _ _ _ ν).trans (wnorm_zres_le X Q ν)).trans hQ
  refine ⟨YMFlow.Lib.Poly.isLocalAt_bound hν h P X hP hX,
    (MvPolynomial.totalDegree_smul_le _ _).trans (YMFlow.Lib.Poly.totalDegree_toLocal_le P X),
    fun A B hA => ?_⟩
  rw [locPoly, localEval, MvPolynomial.smul_eval, ← localEval,
    YMFlow.Lib.Poly.localEval_eq P X hX A B hA]
  congr 1
  refine YMFlow.Lib.Taylor.eval_toPoly _ _ _ (summable_zres X Q) _ (∑ e', ‖A e'‖) fun e => ?_
  exact Finset.single_le_sum (f := fun e' => ‖A e'‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (projLink Lf e))

end YMFlow.M2.Proofs.BackstepM
