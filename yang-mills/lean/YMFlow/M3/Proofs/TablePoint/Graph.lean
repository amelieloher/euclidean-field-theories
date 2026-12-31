module

public import YMFlow.M3.Proofs.TablePoint.VFactor
public import YMFlow.M3.Statements.Slope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# x.table.point, helper: the colour factor and the cubic graphs

Lemma l.colour for three lines represented by Comp's `𝔷`-vectors gives `4N⁴κ³` times the value of `colour`; summed
over the indices, the graph `vgraphPerm` of a permutation is `4N⁴κ³` times the value of Comp's `vgraph`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

open scoped ContDiff

variable {N : ℕ}

theorem peval_perpP (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) (i : Fin 4) :
    peval (envOf χ R x) (perpP i.val) = perpV x i := by
  have h0 : peval (envOf χ R x) (xP 0) = x 0 := (peval_xP _ 0 (by norm_num)).trans (envOf_x χ R x 0)
  have h1 : peval (envOf χ R x) (xP 1) = x 1 := (peval_xP _ 1 (by norm_num)).trans (envOf_x χ R x 1)
  rw [perpV_eq]
  fin_cases i
  · simpa [ud_perpP_0] using h1
  · simpa [ud_perpP_1, peval_pneg] using h0
  · simp [ud_perpP_2]
  · simp [ud_perpP_3]

/-- **l.colour for represented lines.** -/
theorem colour_zrep (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1) {env : ℕ → ℝ}
    {L0 L1 L2 : ℝ → LieEnd N} {P0 P1 P2 : ZP} (h0 : ZRep X env L0 P0) (h1 : ZRep X env L1 P1)
    (h2 : ZRep X env L2 P2) :
    taylorCoeff 2 (fun t => cPair (L0 t) (L1 t) (L2 t)) =
      4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval env (colour P0 P1 P2) := by
  obtain ⟨l0, e0, a0, a1, a2⟩ := h0
  obtain ⟨l1, e1, b0, b1, b2⟩ := h1
  obtain ⟨l2, e2, c0, c1, c2⟩ := h2
  have h := hC hN X hX 2 ![fun n => Lib.Laplace.kap * l0 n, fun n => Lib.Laplace.kap * l1 n, fun n => Lib.Laplace.kap * l2 n]
  have e : (fun t => cPair (L0 t) (L1 t) (L2 t)) = fun t =>
      cPair (∑ n ∈ Finset.range 5, (Lib.Laplace.kap * l0 n) • zfrak X t ^ n)
        (∑ n ∈ Finset.range 5, (Lib.Laplace.kap * l1 n) • zfrak X t ^ n) (∑ n ∈ Finset.range 5, (Lib.Laplace.kap * l2 n) • zfrak X t ^ n) := by
    funext t
    rw [e0, e1, e2]
  rw [e]
  refine h.trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a0, a1, a2, b0, b1, b2, c0, c1, c2, ud_colour,
    peval_padd, peval_pneg, peval_psmul, peval_pmul]
  push_cast
  ring

/-- The line of a slot: `G̊^χ_x` if it is varied, else `G̊_R`. -/
def lineV (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) (v : Bool) : MatLine N :=
  if v then fun t => GchiLine χ X t R x else fun t => Gcirc X t R

/-- The jets of the line of a slot. -/
def jetV (v : Bool) (oi ok : Option ℕ) (a a' : ℕ) : ZV :=
  if v then (lines oi ok).Gx a a' else (lines oi ok).G a a'

variable {χ : ℝ → ℝ} {R : ℝ} {x : Dir → ℝ}

theorem kitV (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (hx : x ∈ U0) (X : Lie N) (v : Bool) :
    Kit X (envOf χ R x) x (lineV χ X R x v) (if v then GxF χ R x else GcF R) (jetV v) := by
  cases v with
  | false =>
    exact ⟨fun t a a' => Gcirc_zp X t R a a', fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun i k a a' n => jet_Gc χ R i k hR hx a a' n⟩
  | true =>
    exact ⟨fun t a a' => GchiLine_zp X t R χ x a a', fun _ _ _ _ => by simp [GxF, GhF, GdF],
      fun _ _ _ _ => by simp [GxF, GhF, GdF], fun i k a a' n => jet_Gx R i k hχ hx a a' n⟩

theorem vfactor_jetV (v : Bool) (sN : ℕ → ℕ) (b σb : Fin 3) (hσ : sN b.val = σb.val) (i j i' j' : Fin 4) :
    vfactor sN b.val v i.val j.val i'.val j'.val = vsel (jetV v) b σb i j i' j' := by
  cases v with
  | false => exact vfactor_G sN b σb hσ i j i' j'
  | true => exact vfactor_Gx sN b σb hσ i j i' j'

/-- The value of Comp's `vgraph`. -/
theorem peval_vgraph (env : ℕ → ℝ) (sN : ℕ → ℕ) (sg : ℚ) (var : Option ℕ) :
    peval env (vgraph sN sg var) = -(sg : ℝ) / 2 * ∑ i : Fin 4, ∑ j : Fin 4, ∑ i' : Fin 4, ∑ j' : Fin 4,
      peval env (colour (vfactor sN 0 (var == some 0) i j i' j') (vfactor sN 1 (var == some 1) i j i' j')
        (vfactor sN 2 (var == some 2) i j i' j')) := by
  unfold vgraph
  rw [peval_psmul]
  push_cast
  congr 1
  let c : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j i' j' =>
    peval env (colour (vfactor sN 0 (var == some 0) i j i' j') (vfactor sN 1 (var == some 1) i j i' j')
        (vfactor sN 2 (var == some 2) i j i' j'))
  refine (peval_foldl_idx4 env _ (fun i => ∑ j : Fin 4, ∑ i' : Fin 4, ∑ j' : Fin 4, c i j i' j') ?_ []).trans ?_
  · intro acc i
    refine peval_foldl_idx4 env _ (fun j => ∑ i' : Fin 4, ∑ j' : Fin 4, c i j i' j') ?_ acc
    intro acc j
    refine peval_foldl_idx4 env _ (fun i' => ∑ j' : Fin 4, c i j i' j') ?_ acc
    intro acc i'
    refine peval_foldl_idx4 env _ (fun j' => c i j i' j') ?_ acc
    intro acc j'
    exact peval_padd env _ _
  · rw [peval_nil, zero_add]

/-- **The cubic graph of a permutation** is `4N⁴κ³` times the value of Comp's `vgraph`. -/
theorem vgraphPerm_eq (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1) (hχ : ContDiff ℝ ∞ χ)
    (hR : 0 < R) (hx : x ∈ U0) (σ : Equiv.Perm (Fin 3)) (sN : ℕ → ℕ) (hσ : ∀ b : Fin 3, sN b.val = (σ b).val)
    (sg : ℚ) (hsg : (sg : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ)) (var : Option ℕ) (G : Fin 3 → MatLine N)
    (hG : ∀ b : Fin 3, G b = lineV χ X R x (var == some b.val)) :
    vgraphPerm X x G σ = 4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval (envOf χ R x) (vgraph sN sg var) := by
  rw [peval_vgraph, vgraphPerm, ← hsg]
  have key : ∀ i j i' j' : Fin 4, taylorCoeff 2 (fun t =>
      cPair (vgraphFactor X (G 0) 0 σ i j i' j' t x) (vgraphFactor X (G 1) 1 σ i j i' j' t x)
        (vgraphFactor X (G 2) 2 σ i j i' j' t x)) = 4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval (envOf χ R x)
      (colour (vfactor sN 0 (var == some 0) i j i' j') (vfactor sN 1 (var == some 1) i j i' j')
        (vfactor sN 2 (var == some 2) i j i' j')) := by
    intro i j i' j'
    have F : ∀ b : Fin 3, ZRep X (envOf χ R x) (fun t => vgraphFactor X (G b) b σ i j i' j' t x)
        (vfactor sN b.val (var == some b.val) i j i' j') := by
      intro b
      rw [hG b, vfactor_jetV _ sN b (σ b) (hσ b)]
      exact kit_factor (kitV hχ hR hx X _) hx (peval_perpP χ R x) b σ i j i' j'
    exact colour_zrep hC hN hX (F 0) (F 1) (F 2)
  simp only [key, ← Finset.mul_sum]
  ring

/-- **The ghost graph** is `4N⁴κ³` times the value of Comp's `ghost`. -/
theorem Ngraph_eq (hC : YMFlow.M3.Colour.Stmt N) (hN : 2 ≤ N) {X : Lie N} (hX : ‖X‖ = 1) {env : ℕ → ℝ}
    {N' Nr : VecLine N} {G : MatLine N} {col row : ℕ → ZP} {mat : ℕ → ℕ → ZP}
    (h0 : ∀ i : Fin 4, ZRep X env (fun t => N' t i x) (col i))
    (h1 : ∀ i i' : Fin 4, ZRep X env (fun t => G t i i' x) (mat i i'))
    (h2 : ∀ i : Fin 4, ZRep X env (fun t => Nr t i x) (row i)) :
    Ngraph x N' G Nr = 4 * (N : ℝ) ^ 4 * Lib.Laplace.kap ^ 3 * peval env (ghost col mat row) := by
  have e : peval env (ghost col mat row) = -(1 / 2) * ∑ i : Fin 4, ∑ i' : Fin 4,
      peval env (colour (col i) (mat i i') (row i')) := by
    unfold ghost
    rw [peval_psmul]
    refine congrArg₂ _ (by push_cast; ring) ?_
    refine (peval_foldl_idx4 env _ (fun i => ∑ i' : Fin 4, peval env (colour (col i) (mat i i') (row i'))) ?_
      []).trans (by rw [peval_nil, zero_add])
    intro acc i
    refine peval_foldl_idx4 env _ (fun i' => peval env (colour (col i) (mat i i') (row i'))) ?_ acc
    intro acc i'
    exact peval_padd env _ _
  rw [e, Ngraph]
  simp only [fun i i' : Fin 4 => colour_zrep hC hN hX (h0 i) (h1 i i') (h2 i'), ← Finset.mul_sum]
  ring

end YMFlow.M3.Proofs.TablePoint
