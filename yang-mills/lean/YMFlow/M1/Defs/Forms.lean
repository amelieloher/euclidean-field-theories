module

public import YMFlow.Defs.Symbol
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Forms, their weighted norms, norms of scalar kernels, and polynomials

the working note for M1, Definition 2.7 (the text of sections/06-linear.tex:12-17 quoted there): "A form of
degree `l` is an `l`-linear function of finitely supported fields on `ℤ⁴` with values in the Lie
algebra. Its coefficient `F(e_1,…,e_l)` at the links `e_1,…,e_l` is a multilinear function of `l`
elements of the Lie algebra", with the norm (e.formnorm); and Definition 4.2 (polynomials).

A form is stored by its coefficients; `|F(e_1,…,e_l)|` is the operator norm of the coefficient, which
is the note's "largest value of `|F(e_1,…,e_l)[X_1,…,X_l]|` over `|X_i| ≤ 1`" (note, Definition 2.7).
All norms are in `ℝ≥0∞`, so that a divergent sum has the value `∞`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ}

/-! ## Diameters of tuples of links -/

/-- The diameter of the links `e_1, …, e_l`: the largest distance `|e_s - e_t|` (note, Definition 2.7,
"where the diameter is the largest distance $|e_s-e_t|$"); `0` for `l ≤ 1`. -/
def tupleDiam {R : Type} [CommRing R] [CoordAbs R] {l : ℕ} (es : Fin l → Link R) : ℕ :=
  Finset.univ.sup fun st : Fin l × Fin l => ldist (es st.1) (es st.2)

/-- `max_i |e_i|`, the largest distance of a base point from the origin (note, Definition 4.2, the
weight of `‖P‖°_ν`); `0` for `l = 0` ("the maximum over the empty set of links is `0`"). -/
def tupleRadius {l : ℕ} (es : Fin l → Link ℤ) : ℕ :=
  Finset.univ.sup fun i => pdist (es i).1 0

/-! ## Forms -/

/-- A form of degree `l` on the fields of `ℤ⁴` with values in the Lie algebra, given by its
coefficients: for links `e_1, …, e_l` the multilinear function `F(e_1,…,e_l)` of `l` elements of the
Lie algebra (note, Definition 2.7). Continuity is automatic in finite dimension; it gives the
operator norm `‖F es‖`, which is the note's `|F(e_1,…,e_l)|`. -/
abbrev Form (N l : ℕ) : Type :=
  (Fin l → Link ℤ) → ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ

/-- The norm (e.formnorm) of a form (note, Definition 2.7):
`‖F‖_ν = sup_e max_i Σ_{e_1,…,e_l : e_i = e} exp(ν diam{e_1,…,e_l}) |F(e_1,…,e_l)|`, in `ℝ≥0∞`.
For `l = 0` the maximum over the empty set of indices is `0`. -/
def Form.wnorm {l : ℕ} (ν : ℝ) (F : Form N l) : ℝ≥0∞ :=
  ⨆ e : Link ℤ, ⨆ i : Fin l, ∑' es : {es : Fin l → Link ℤ // es i = e},
    ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)

/-- The value `F(A_1, …, A_l)` of a form on finitely supported fields (note, Definition 2.7): the
finite sum `Σ_{e_1,…,e_l} F(e_1,…,e_l)[A_1(e_1), …, A_l(e_l)]` over the supports. -/
def Form.evalFin {l : ℕ} (F : Form N l) (A : Fin l → (Link ℤ →₀ Lie N)) : ℝ :=
  ∑ es ∈ Fintype.piFinset (fun i => (A i).support), F es (fun i => A i (es i))

/-- The coefficient of a form is its value on the fields which are `X_i` at `e_i` and zero
elsewhere: `evalFin` is the form whose coefficients are those of `F`. -/
theorem Form.evalFin_single {l : ℕ} (F : Form N l) (es : Fin l → Link ℤ) (X : Fin l → Lie N) :
    F.evalFin (fun i => Finsupp.single (es i) (X i)) = F es X := by
  classical
  unfold Form.evalFin
  have hsub : Fintype.piFinset (fun i => (Finsupp.single (es i) (X i)).support) ⊆
      Fintype.piFinset (fun i => ({es i} : Finset (Link ℤ))) := by
    intro f hf
    simp only [Fintype.mem_piFinset] at hf ⊢
    exact fun i => Finsupp.support_single_subset (hf i)
  rw [Finset.sum_subset hsub, Fintype.piFinset_singleton, Finset.sum_singleton]
  · congr 1
    funext i
    simp
  · intro f _ hf
    obtain ⟨i, hi⟩ : ∃ i, f i ∉ (Finsupp.single (es i) (X i)).support := by
      by_contra h
      push Not at h
      exact hf (Fintype.mem_piFinset.2 h)
    exact (F f).map_coord_zero i (Finsupp.notMem_support_iff.1 hi)

/-- The gradient of a finitely supported function of the points, as a finitely supported field:
`(∇φ)_(x,i) = φ(x+e_i) - φ(x)` (the Core's `grad`; `gradFin_apply`). -/
def gradFin {M : Type} [AddCommGroup M] (φ : Pt ℤ →₀ M) : Link ℤ →₀ M :=
  Finsupp.onFinset
    ((φ.support ×ˢ (Finset.univ : Finset Dir)) ∪
      ((φ.support ×ˢ (Finset.univ : Finset Dir)).image fun e => (e.1 - unit e.2, e.2)))
    (grad (⇑φ))
    (by
      intro e he
      simp only [grad, Link.tgt] at he
      rw [Finset.mem_union, Finset.mem_image]
      by_cases h1 : φ e.1 = 0
      · right
        refine ⟨(e.1 + unit e.2, e.2), ?_, ?_⟩
        · simp only [Finset.mem_product, Finsupp.mem_support_iff, Finset.mem_univ, and_true]
          intro h2
          exact he (by rw [h1, h2, sub_zero])
        · simp
      · left
        simp [h1])

/-- `gradFin φ` is the gradient of `φ`. -/
theorem gradFin_apply {M : Type} [AddCommGroup M] (φ : Pt ℤ →₀ M) (e : Link ℤ) :
    gradFin φ e = grad (⇑φ) e := by
  simp [gradFin]

/-- A form vanishes on gradients if it vanishes whenever one argument is the gradient of a finitely
supported function (note, Definition 2.7, sections/06-linear.tex:15). -/
def Form.VanishesOnGrad {l : ℕ} (F : Form N l) : Prop :=
  ∀ (A : Fin l → (Link ℤ →₀ Lie N)) (i : Fin l) (φ : Pt ℤ →₀ Lie N),
    F.evalFin (Function.update A i (gradFin φ)) = 0

/-- A symmetric form: the coefficients are invariant under a common permutation of the links and
of the arguments (note, Definition 4.2, "symmetric form"). -/
def Form.IsSymm {l : ℕ} (F : Form N l) : Prop :=
  ∀ (σ : Equiv.Perm (Fin l)) (es : Fin l → Link ℤ) (X : Fin l → Lie N),
    F (es ∘ σ) (X ∘ σ) = F es X

/-! ## Scalar kernels -/

/-- The norm (e.formnorm) of a kernel `K(e,e')` which acts in the same way on each component (note,
Definition 2.7: "for an operator which acts in the same way on each component … it is the absolute
value of its real coefficient"), for `l = 2`:
`sup_e max(Σ_{e'} e^{ν|e-e'|} |K(e,e')|, Σ_{e'} e^{ν|e'-e|} |K(e',e)|)`, in `ℝ≥0∞`. Used in (e.class). -/
def Kern.wnorm (ν : ℝ) (K : Kern) : ℝ≥0∞ :=
  ⨆ e : Link ℤ, max
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞))
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖K e' e‖₊ : ℝ≥0∞))

/-- `‖F‖_(4) = sup_e Σ_{e'} (1 + |e-e'|)^4 |F(e,e')|` (note, Statement 4.6), in `ℝ≥0∞`. -/
def Kern.norm4 (K : Kern) : ℝ≥0∞ :=
  ⨆ e : Link ℤ, ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖K e e'‖₊ : ℝ≥0∞)

/-- The kernel is symmetric. -/
def Kern.IsSymm (K : Kern) : Prop := ∀ e e', K e e' = K e' e

/-- The kernel is invariant under the translations of `ℤ⁴`. -/
def Kern.TransInv (K : Kern) : Prop := ∀ (v : Pt ℤ) (e e' : Link ℤ), K (e.1 + v, e.2) (e'.1 + v, e'.2) = K e e'

/-- The kernel is invariant under the simultaneous shifts `(bv, bv)` of both links (`v ∈ ℤ⁴`), as for
`Γ` in 4.9(vi). In coarse/fine argument order `T̄` uses the shifts `(v, bv)`, and `J` in fine/coarse
order uses `(bv, v)`; no statement uses this predicate for `T̄` or `J`. -/
def Kern.TransInvBy (b : ℕ) (K : Kern) : Prop :=
  ∀ (v : Pt ℤ) (e e' : Link ℤ), K (e.1 + coarseZ b v, e.2) (e'.1 + coarseZ b v, e'.2) = K e e'

/-- The difference of two kernels. -/
instance : Sub Kern := ⟨fun K K' e e' => K e e' - K' e e'⟩

theorem Kern.sub_apply (K K' : Kern) (e e' : Link ℤ) : (K - K') e e' = K e e' - K' e e' := rfl

/-! ## Polynomials -/

/-- A polynomial of degree at most `d` in the fields on `ℤ⁴` with values in the Lie algebra (note,
Definition 4.2): `P(A) = Σ_{l ≤ d} P^{(l)}(A,…,A)`, `P^{(0)}` a number and `P^{(l)}` a symmetric form
of degree `l`. The coefficient of degree `0` is a multilinear map of no argument, that is a number
(`Poly.const`). -/
structure Poly (N d : ℕ) where
  /-- The form `P^{(l)}`. -/
  coef : ∀ l : ℕ, Form N l
  /-- The degree is at most `d`. -/
  coef_eq_zero : ∀ l, d < l → coef l = 0
  /-- Each `P^{(l)}` is symmetric. -/
  symm : ∀ l, (coef l).IsSymm

variable {d : ℕ}

/-- The value `P(A) = Σ_{l ≤ d} Σ_{e_1,…,e_l} P^{(l)}(e_1,…,e_l)[A_{e_1},…,A_{e_l}]` (note,
Definition 4.2). The inner sums are `tsum`s; they converge absolutely when `‖P‖°_0 < ∞` and `A` is
bounded (note, Definition 4.2), which is the case at every use; there `Poly.eval` is the note's
`P(A)`. For finitely supported `A` only finitely many terms are nonzero. -/
def Poly.eval (P : Poly N d) (A : Field ℤ (Lie N)) : ℝ :=
  ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ, P.coef l es (fun i => A (es i))

/-- `‖P‖°_ν = Σ_l Σ_{e_1,…,e_l} exp(ν max_i |e_i|) |P^{(l)}(e_1,…,e_l)|` (note, Definition 4.2), in
`ℝ≥0∞`. -/
def Poly.wnorm (ν : ℝ) (P : Poly N d) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ,
    ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞)

/-- The series of `P(A)` converge absolutely (a named absolute-convergence predicate): for
every degree `l` the terms `P^{(l)}(e_1,…,e_l)[A_{e_1},…,A_{e_l}]` are absolutely summable. Then
`Poly.eval P A` is the note's `P(A)` (and not a `tsum` default). `Poly.absConv_of_bounded`: this holds
for bounded `A` when `‖P‖°_0 < ∞`. -/
def Poly.AbsConv (P : Poly N d) (A : Field ℤ (Lie N)) : Prop :=
  ∀ l, Summable fun es : Fin l → Link ℤ => |P.coef l es (fun i => A (es i))|

theorem Poly.absConv_of_bounded (P : Poly N d) (hP : P.wnorm 0 ≠ ⊤) {A : Field ℤ (Lie N)} {M : ℝ}
    (hA : ∀ e, ‖A e‖ ≤ M) : P.AbsConv A := by
  intro l
  have hs : Summable fun es : Fin l → Link ℤ => ‖P.coef l es‖ := by
    by_cases hl : l ≤ d
    · have hle : (∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞)) ≤ P.wnorm 0 := by
        unfold Poly.wnorm
        have hmem : l ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
        refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ,
          ENNReal.ofReal (Real.exp (0 * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞))
          (fun _ _ => zero_le) hmem)
        simp
      have hne : (∑' es : Fin l → Link ℤ, (‖P.coef l es‖₊ : ℝ≥0∞)) ≠ ⊤ :=
        ne_top_of_le_ne_top hP hle
      have h1 := ENNReal.tsum_coe_ne_top_iff_summable.1 hne
      exact (NNReal.summable_coe.2 h1).congr fun _ => coe_nnnorm _
    · have h0 : ∀ es, ‖P.coef l es‖ = 0 := fun es => by
        rw [P.coef_eq_zero l (by omega)]
        exact ContinuousMultilinearMap.opNorm_zero
      exact (summable_zero : Summable fun _ : Fin l → Link ℤ => (0 : ℝ)).congr fun es => (h0 es).symm
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun es => ?_) (hs.mul_right (M ^ l))
  calc |P.coef l es (fun i => A (es i))| = ‖P.coef l es (fun i => A (es i))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖P.coef l es‖ * ∏ i, ‖A (es i)‖ := (P.coef l es).le_opNorm _
    _ ≤ ‖P.coef l es‖ * M ^ l := by
        gcongr
        calc ∏ i, ‖A (es i)‖ ≤ ∏ _i : Fin l, M :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hA _)
          _ = M ^ l := by simp
/-- The constant term `P(0) = P^{(0)}` (note, Definition 4.2). -/
def Poly.const (P : Poly N d) : ℝ :=
  P.coef 0 (fun i => i.elim0) (fun i => i.elim0)

/-- The constant term is the value at the zero field. -/
theorem Poly.eval_zero (P : Poly N d) : P.eval 0 = P.const := by
  unfold Poly.eval Poly.const
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · rw [zero_add, tsum_eq_single (fun i => i.elim0)]
    · congr 1
      funext i
      exact i.elim0
    · intro b hb
      exact absurd (funext fun i => i.elim0) hb
  · intro l _
    have h : ∀ es : Fin (l + 1) → Link ℤ,
        P.coef (l + 1) es (fun i => (0 : Field ℤ (Lie N)) (es i)) = 0 := by
      intro es
      exact (P.coef (l + 1) es).map_coord_zero 0 rfl
    simp only [h, tsum_zero]

/-- The polynomial vanishes on gradients if its forms do (note, Definition 4.2). -/
def Poly.VanishesOnGrad (P : Poly N d) : Prop := ∀ l, (P.coef l).VanishesOnGrad

/-- The polynomial has the parity of `j`: `P^{(l)} = 0` whenever `l - j` is odd (note, Definition 4.2). -/
def Poly.HasParity (P : Poly N d) (j : ℕ) : Prop := ∀ l : ℕ, Odd ((l : ℤ) - j) → P.coef l = 0

/-- A field on `ℤ⁴` grows at most polynomially: `|A_(x,i)| ≤ C (1+|x|)^q` (note, Definition 4.2). -/
def GrowsPoly {M : Type} [Norm M] (A : Field ℤ M) : Prop :=
  ∃ (C : ℝ) (q : ℕ), ∀ e : Link ℤ, ‖A e‖ ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q

/-- A function on the points of `ℤ⁴` grows at most polynomially (note, Definition 4.2). -/
def GrowsPolyPt {M : Type} [Norm M] (φ : Pt ℤ → M) : Prop :=
  ∃ (C : ℝ) (q : ℕ), ∀ x : Pt ℤ, ‖φ x‖ ≤ C * (1 + (pdist x 0 : ℝ)) ^ q

end YMFlow
