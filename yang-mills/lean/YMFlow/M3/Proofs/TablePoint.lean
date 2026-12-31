module

public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Table.Comp
import YMFlow.M3.Proofs.TablePoint.Ghost
import YMFlow.M3.Proofs.TablePoint.Rows
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# x.table.point: the pointwise identity and the rows of the table (B:1022-1096)

The soundness bridge of the certificate `M3/Table`. Helpers: `Poly` (evaluation of the polynomials, the certificate
as an identity of values), `Calc`, `Gens`, `GenJets`, `Lines` (jets of order two of the coefficients of the lines),
`Zp`, `LineEq`, `Factor`, `VFactor` (the operators `D^{(1)}`, `D^{(2)}` and the factors `L_b`), `Graph`, `Ghost` (the
colour factor, the seven graphs), `Rows` (the literals at `e₁`, `e₃`). Here: the six permutations, the integrand as
the sum of the 26 pieces, the claimed form, and the rows.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ} {R : ℝ} {x : Dir → ℝ}

/-! ## The six permutations -/

/-- A permutation, its word and its sign in Comp. -/
private structure Word (σ : Equiv.Perm (Fin 3)) (sN : ℕ → ℕ) (sg : ℚ) : Prop where
  word : ∀ b : Fin 3, sN b.val = (σ b).val
  sign : (sg : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem w012 : Word 1 s012 1 := ⟨by decide, by simp⟩

private theorem w021 : Word (Equiv.swap 1 2) s021 (-1) :=
  ⟨by decide, by rw [Equiv.Perm.sign_swap (by decide)]; norm_num⟩

private theorem w102 : Word (Equiv.swap 0 1) s102 (-1) :=
  ⟨by decide, by rw [Equiv.Perm.sign_swap (by decide)]; norm_num⟩

private theorem w210 : Word (Equiv.swap 0 2) s210 (-1) :=
  ⟨by decide, by rw [Equiv.Perm.sign_swap (by decide)]; norm_num⟩

private theorem w120 : Word (Equiv.swap 0 1 * Equiv.swap 1 2) s120 1 :=
  ⟨by decide, by rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; norm_num⟩

private theorem w201 : Word (Equiv.swap 1 2 * Equiv.swap 0 1) s201 1 :=
  ⟨by decide, by rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; norm_num⟩

private theorem univ_perm : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
      Equiv.swap 0 2} := by
  decide

private theorem sum_perm (f : Equiv.Perm (Fin 3) → ℝ) : ∑ σ, f σ = f 1 + f (Equiv.swap 1 2) + f (Equiv.swap 0 1) +
    f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) + f (Equiv.swap 0 2) := by
  rw [univ_perm, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem Vgraph_eq_sum (X : Lie N) (x : Dir → ℝ) (G : Fin 3 → MatLine N) :
    Vgraph X x G = ∑ σ, vgraphPerm X x G σ := by
  simp only [Vgraph, vgraphPerm, Finset.mul_sum, mul_assoc]

/-! ## The graphs and the integrand -/

private theorem perm_none (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ}
    {sg : ℚ} (w : Word σ sN sg)
    (G : Fin 3 → MatLine N) (hG : ∀ b, G b = fun t => Gcirc X t R) :
    vgraphPerm X x G σ = 4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval (envOf χ R x) (vgraph sN sg none) :=
  vgraphPerm_eq hC hN hX hχ hR hx σ sN w.word sg w.sign none G hG

private theorem perm_0 (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ}
    {sg : ℚ} (w : Word σ sN sg) :
    vgraphPerm X x ![fun t => GchiLine χ X t R x, fun t => Gcirc X t R, fun t => Gcirc X t R] σ =
      4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval (envOf χ R x) (vgraph sN sg (some 0)) :=
  vgraphPerm_eq hC hN hX hχ hR hx σ sN w.word sg w.sign (some 0) _ (by intro b; fin_cases b <;> rfl)

private theorem perm_1 (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ}
    {sg : ℚ} (w : Word σ sN sg) :
    vgraphPerm X x ![fun t => Gcirc X t R, fun t => GchiLine χ X t R x, fun t => Gcirc X t R] σ =
      4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval (envOf χ R x) (vgraph sN sg (some 1)) :=
  vgraphPerm_eq hC hN hX hχ hR hx σ sN w.word sg w.sign (some 1) _ (by intro b; fin_cases b <;> rfl)

private theorem perm_2 (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ}
    {sg : ℚ} (w : Word σ sN sg) :
    vgraphPerm X x ![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => GchiLine χ X t R x] σ =
      4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval (envOf χ R x) (vgraph sN sg (some 2)) :=
  vgraphPerm_eq hC hN hX hχ hR hx σ sN w.word sg w.sign (some 2) _ (by intro b; fin_cases b <;> rfl)

/-- The value of Comp's integrand, piece by piece. -/
private theorem peval_integrand (env : ℕ → ℝ) : peval env integrand =
    (peval env (var3 s012 1) + peval env (var3 s021 (-1)) + peval env (var3 s102 (-1)) + peval env (var3 s120 1) +
      peval env (var3 s201 1) + peval env (var3 s210 (-1)) + peval env ghostVaried) -
    2 * (peval env r2P * env 6) * (peval env (vgraph s012 1 none) + peval env (vgraph s021 (-1) none) +
      peval env (vgraph s102 (-1) none) + peval env (vgraph s120 1 none) + peval env (vgraph s201 1 none) +
      peval env (vgraph s210 (-1) none) + peval env ghostUnchanged) := by
  simp only [ud_integrand, ud_integrandOf, peval_padd, peval_psmul, peval_pmul, ud_sumIdx, peval_foldl_padd, ud_variedIdx,
    ud_unchangedIdx, ud_pieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getD_cons_zero,
    List.getD_cons_succ, peval_nil, var3, peval_pvar env 6 (by norm_num)]
  push_cast
  ring

/-- The value of Comp's claimed form. -/
private theorem peval_target (hx : x ∈ U0) : peval (envOf χ R x) target =
    (esq x ^ 2)⁻¹ * (T3 (varsig R x) (chiBr χ R 1 x) (chiBr χ R 2 x) + esq (perpV x) / esq x *
      (T1 (varsig R x) (chiBr χ R 1 x) (chiBr χ R 2 x) - T3 (varsig R x) (chiBr χ R 1 x) (chiBr χ R 2 x))) := by
  have h0 := (esq_pos hx).ne'
  simp only [ud_target, ud_rowE1, ud_rowE3, ud_chi1, ud_chi2, peval_padd, peval_pneg, peval_psmul, peval_pmul, peval_polyS,
    peval_r2, peval_pp, peval_pvar _ 4 (by norm_num : 4 < 9), peval_pvar _ 6 (by norm_num : 6 < 9),
    peval_pvar _ 7 (by norm_num : 7 < 9), envOf_4, envOf_5, envOf_6, envOf_7, T1, T3, chiBr_eq]
  push_cast
  field_simp
  ring

/-- **The pointwise identity.** -/
private theorem Aint_eq (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) : Aint χ X R x = pointForm N χ R x := by
  have hw : envOf χ R x 4 * r2E (envOf χ R x) = 1 := by
    rw [← peval_r2P, peval_r2, envOf_4]
    exact inv_mul_cancel₀ (esq_pos hx).ne'
  have hT := integrand_eq_target (envOf χ R x) hw
  rw [peval_integrand, peval_target hx, peval_r2, envOf_6] at hT
  have hG : ∀ b : Fin 3, (![fun t => Gcirc X t R, fun t => Gcirc X t R, fun t => Gcirc X t R] : Fin 3 → MatLine N) b =
      fun t => Gcirc X t R := by
    intro b
    fin_cases b <;> rfl
  have e0 := fun {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ} {sg : ℚ} (w : Word σ sN sg) => perm_none hC hN hX hχ hR hx w _ hG
  have a0 := fun {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ} {sg : ℚ} (w : Word σ sN sg) => perm_0 hC hN hX hχ hR hx w
  have a1 := fun {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ} {sg : ℚ} (w : Word σ sN sg) => perm_1 hC hN hX hχ hR hx w
  have a2 := fun {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ} {sg : ℚ} (w : Word σ sN sg) => perm_2 hC hN hX hχ hR hx w
  have g0 := ghost_unchanged_eq hC hN hX χ hR hx
  have g1 := ghost_varied_eq hC hN hX hχ hR hx
  have hk : 4 * (N : ℝ) ^ 4 / (4 * Real.pi ^ 2) ^ 3 = 4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 := by
    rw [Lib.Laplace.kap, one_div, inv_pow, div_eq_mul_inv]
  rw [pointForm, hk, ← hT, Aint, if_neg hx]
  simp only [Vgraph_eq_sum, sum_perm]
  rw [e0 w012, e0 w021, e0 w102, e0 w120, e0 w201, e0 w210, a0 w012, a0 w021, a0 w102, a0 w120, a0 w201, a0 w210,
    a1 w012, a1 w021, a1 w102, a1 w120, a1 w201, a1 w210, a2 w012, a2 w021, a2 w102, a2 w120, a2 w201, a2 w210, g0]
  simp only [var3, peval_padd]
  rw [chiBr_eq, pow_one]
  linear_combination g1

/-! ## The rows -/

private theorem norm_mul (hN : 2 ≤ N) (c : ℝ) : tableNorm N * (4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * c) = c := by
  have h1 : (N : ℝ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  have h2 := Real.pi_ne_zero
  rw [tableNorm, Lib.Laplace.kap]
  field_simp

private theorem tablePt_mem (top : Bool) : tablePt top ∈ U0 := by
  intro h
  cases top with
  | true => simpa [tablePt] using congrFun h 0
  | false => simpa [tablePt] using congrFun h 2

private theorem esq_tablePt (top : Bool) : esq (tablePt top) = 1 := by
  cases top <;> simp [esq, tablePt, Fin.sum_univ_four]

private theorem atPt (χ : ℝ → ℝ) (R : ℝ) (top : Bool) : AtPt (envOf χ R (tablePt top)) top where
  h4 := by rw [envOf_4, esq_tablePt, inv_one]
  h0 := by
    refine (envOf_x χ R _ 0).trans ?_
    cases top <;> simp [tablePt]
  h1 := by
    refine (envOf_x χ R _ 1).trans ?_
    cases top <;> simp [tablePt]
  h2 := by
    refine (envOf_x χ R _ 2).trans ?_
    cases top <;> simp [tablePt]
  h3 := by
    refine (envOf_x χ R _ 3).trans ?_
    cases top <;> simp [tablePt]

/-- A row from the values of the unchanged and of the varied graphs. -/
private theorem row_of {top : Bool} {r : Fin 4 → ℝ} {m mχ : ℝ} {pu pv : M3.Table.Poly} {u0 u1 u2 a0 a1 b0 b1 c0 c1 : ℚ}
    (hm : m = peval (envOf χ R (tablePt top)) pu) (hmχ : mχ = peval (envOf χ R (tablePt top)) pv)
    (hu : specT top pu = polyS u0 u1 u2) (hv : specT top pv = polyK a0 a1 b0 b1 c0 c1)
    (r0 : r 0 = u0 + u1 * varsig R (tablePt top) + u2 * (varsig R (tablePt top) * varsig R (tablePt top)))
    (r1 : r 1 = a0 + a1 * varsig R (tablePt top)) (r2 : r 2 = b0 + b1 * varsig R (tablePt top))
    (r3 : r 3 = c0 + c1 * varsig R (tablePt top)) : RowHolds χ R (tablePt top) r m mχ := by
  have hp := atPt χ R top
  refine ⟨?_, ?_⟩
  · rw [hm, ← peval_specT _ hp, hu, peval_polyS, r0, envOf_5]
  · rw [hmχ, ← peval_specT _ hp, hv, peval_polyK, r1, r2, r3, envOf_5, envOf_6, envOf_7, envOf_8]
    simp only [chiBr_eq, esq_tablePt, one_pow, one_mul]

private theorem cubicM_eq (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ}
    {sg : ℚ} (w : Word σ sN sg) :
    cubicM X R x σ = peval (envOf χ R x) (vgraph sN sg none) := by
  rw [cubicM, perm_none hC hN hX hχ hR hx w _ fun _ => rfl, norm_mul hN]

private theorem cubicMchi_eq (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ}
    {sg : ℚ} (w : Word σ sN sg) :
    cubicMchi χ X R x σ = peval (envOf χ R x) (var3 sN sg) := by
  simp only [cubicMchi]
  rw [perm_0 hC hN hX hχ hR hx w, perm_1 hC hN hX hχ hR hx w, perm_2 hC hN hX hχ hR hx w, ← mul_add, ← mul_add,
    norm_mul hN, var3, peval_padd, peval_padd]

private theorem ghost_row (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (top : Bool) :
    RowHolds χ R (tablePt top) (ghostRow top (varsig R (tablePt top))) (ghostM X R (tablePt top))
      (ghostMchi χ X R (tablePt top)) := by
  have hx := tablePt_mem top
  have hm : ghostM X R (tablePt top) = peval (envOf χ R (tablePt top)) ghostUnchanged := by
    rw [ghostM, ghost_unchanged_eq hC hN hX χ hR hx, norm_mul hN]
  have hmχ : ghostMchi χ X R (tablePt top) = peval (envOf χ R (tablePt top)) ghostVaried := by
    simp only [ghostMchi]
    rw [ghost_varied_eq hC hN hX hχ hR hx, norm_mul hN]
  have hu := uGhost top
  have hv := vGhost top
  cases top <;> refine row_of hm hmχ hu hv ?_ ?_ ?_ ?_ <;> simp [ghostRow] <;> ring

private theorem cubic_row (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1)
    (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (top : Bool) (σ : Equiv.Perm (Fin 3)) :
    RowHolds χ R (tablePt top) (cubicRow (σ 0, σ 1, σ 2) top (varsig R (tablePt top)))
      (cubicM X R (tablePt top) σ) (cubicMchi χ X R (tablePt top) σ) := by
  have hx := tablePt_mem top
  have hm := fun {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ} {sg : ℚ} (w : Word σ sN sg) => cubicM_eq hC hN hX hχ hR hx w
  have hmχ := fun {σ : Equiv.Perm (Fin 3)} {sN : ℕ → ℕ} {sg : ℚ} (w : Word σ sN sg) => cubicMchi_eq hC hN hX hχ hR hx w
  have hσ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))) := Finset.mem_univ σ
  rw [univ_perm] at hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show ((1 : Equiv.Perm (Fin 3)) 0, (1 : Equiv.Perm (Fin 3)) 1, (1 : Equiv.Perm (Fin 3)) 2) = (0, 1, 2) by decide]
    have hu := u012 top
    have hv := v012 top
    cases top <;> refine row_of (hm w012) (hmχ w012) hu hv ?_ ?_ ?_ ?_ <;> simp [cubicRow] <;> ring
  · rw [show (Equiv.swap (1 : Fin 3) 2 0, Equiv.swap (1 : Fin 3) 2 1, Equiv.swap (1 : Fin 3) 2 2) = (0, 2, 1) by decide]
    have hu := u021 top
    have hv := v021 top
    cases top <;> refine row_of (hm w021) (hmχ w021) hu hv ?_ ?_ ?_ ?_ <;> simp [cubicRow] <;> ring
  · rw [show (Equiv.swap (0 : Fin 3) 1 0, Equiv.swap (0 : Fin 3) 1 1, Equiv.swap (0 : Fin 3) 1 2) = (1, 0, 2) by decide]
    have hu := u102 top
    have hv := v102 top
    cases top <;> refine row_of (hm w102) (hmχ w102) hu hv ?_ ?_ ?_ ?_ <;> simp [cubicRow] <;> ring
  · rw [show ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0,
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1,
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2) = (1, 2, 0) by decide]
    have hu := u120 top
    have hv := v120 top
    cases top <;> refine row_of (hm w120) (hmχ w120) hu hv ?_ ?_ ?_ ?_ <;> simp [cubicRow] <;> ring
  · rw [show ((Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0,
      (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1,
      (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2) = (2, 0, 1) by decide]
    have hu := u201 top
    have hv := v201 top
    cases top <;> refine row_of (hm w201) (hmχ w201) hu hv ?_ ?_ ?_ ?_ <;> simp [cubicRow] <;> ring
  · rw [show (Equiv.swap (0 : Fin 3) 2 0, Equiv.swap (0 : Fin 3) 2 1, Equiv.swap (0 : Fin 3) 2 2) = (2, 1, 0) by decide]
    have hu := u210 top
    have hv := v210 top
    cases top <;> refine row_of (hm w210) (hmχ w210) hu hv ?_ ?_ ?_ ?_ <;> simp [cubicRow] <;> ring

/-- **x.table.point** (B:1022-1096): the pointwise identity of the integrand and the fourteen rows of the table. -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M3.Colour.Stmt N) → _root_.YMFlow.M3.Table.Point.Stmt N :=
  fun _ hC hN _ hX _ hχ _ hR =>
    ⟨fun _ hx => Aint_eq hC hN hX hχ.1 hR hx, fun top =>
      ⟨ghost_row hC hN hX hχ.1 hR top, fun σ => cubic_row hC hN hX hχ.1 hR top σ⟩⟩

end YMFlow.M3.Proofs.TablePoint
