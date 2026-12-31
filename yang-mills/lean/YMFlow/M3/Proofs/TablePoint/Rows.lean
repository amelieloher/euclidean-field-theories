module

public import YMFlow.M3.Proofs.TablePoint.Poly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# x.table.point, helper: the pieces at `e₁` and `e₃`

At `e₁` (and `e₃`) one coordinate and `w` are `1` and the other three coordinates vanish. `spec a b c d` drops the
monomials with a factor `x_b`, `x_c` or `x_d` and removes the primes of `x_a` and `w`; the value does not change. The
specialised literals of the certificate are the rows of the table (`decide +kernel`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow.M3.Table

/-- Remove the powers of `p` from `m` (at most `f` of them). -/
def strip (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if m % p == 0 then strip p f (m / p) else m

/-- The specialisation `x_a = w = 1`, `x_b = x_c = x_d = 0`. -/
def spec (a b c d : ℕ) (p : Poly) : Poly :=
  p.foldr (fun t acc => if t.1 % unitM b == 0 || t.1 % unitM c == 0 || t.1 % unitM d == 0 then acc
    else ins (strip (unitM a) 16 (strip 11 16 t.1)) t.2 acc) []

variable (env : ℕ → ℝ)

theorem monoEval_strip (v : ℕ) (hv : v < 9) (h1 : env v = 1) (f m : ℕ) :
    monoEval env (strip (unitM v) f m) = monoEval env m := by
  induction f generalizing m with
  | zero => rfl
  | succ f ih =>
    simp only [strip]
    split_ifs with h
    · have hm : unitM v * (m / unitM v) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h))
      rw [ih]
      conv_rhs => rw [← hm, monoEval_mul, monoEval_unitM env v hv, h1, one_mul]
    · rfl

theorem monoEval_drop (v : ℕ) (hv : v < 9) (h0 : env v = 0) (m : ℕ) (h : m % unitM v = 0) : monoEval env m = 0 := by
  have hm : unitM v * (m / unitM v) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
  rw [← hm, monoEval_mul, monoEval_unitM env v hv, h0, zero_mul]

theorem peval_spec {a b c d : ℕ} (ha : a < 9) (hb : b < 9) (hc : c < 9) (hd : d < 9) (h4 : env 4 = 1)
    (ha1 : env a = 1) (hb0 : env b = 0) (hc0 : env c = 0) (hd0 : env d = 0) (p : Poly) :
    peval env (spec a b c d p) = peval env p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have e : spec a b c d (t :: p) = if t.1 % unitM b == 0 || t.1 % unitM c == 0 || t.1 % unitM d == 0 then
        spec a b c d p else ins (strip (unitM a) 16 (strip 11 16 t.1)) t.2 (spec a b c d p) := rfl
    rw [e, peval_cons]
    split_ifs with h
    · have h0 : monoEval env t.1 = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with (h | h) | h
        · exact monoEval_drop env b hb hb0 _ h
        · exact monoEval_drop env c hc hc0 _ h
        · exact monoEval_drop env d hd hd0 _ h
      rw [h0, ih]
      ring
    · rw [peval_ins, ih, monoEval_strip env a ha ha1]
      have := monoEval_strip env 4 (by norm_num) h4 16 t.1
      rw [show unitM 4 = 11 from rfl] at this
      rw [this]

/-- The specialisation at `e₁` (`top`) or `e₃`. -/
def specT (top : Bool) (p : Poly) : Poly := if top then spec 0 1 2 3 p else spec 2 0 1 3 p

/-- The values of the variables at `e₁` (`top`) or `e₃`. -/
structure AtPt (top : Bool) : Prop where
  h4 : env 4 = 1
  h0 : env 0 = if top then 1 else 0
  h1 : env 1 = 0
  h2 : env 2 = if top then 0 else 1
  h3 : env 3 = 0

theorem peval_specT {top : Bool} (h : AtPt env top) (p : Poly) : peval env (specT top p) = peval env p := by
  obtain ⟨h4, h0, h1, h2, h3⟩ := h
  cases top with
  | true => exact peval_spec env (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4 h0 h1 h2 h3 p
  | false => exact peval_spec env (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4 h2 h0 h1 h3 p

/-- `c₀k₁ + …`: the row `(a₀ + a₁s)k₁ + (b₀ + b₁s)k₂ + (c₀ + c₁s)k₃`. -/
def polyK (a0 a1 b0 b1 c0 c1 : ℚ) : Poly :=
  padd (pmul (polyS a0 a1 0) (pvar 6)) (padd (pmul (polyS b0 b1 0) (pvar 7)) (pmul (polyS c0 c1 0) (pvar 8)))

theorem peval_polyS (c0 c1 c2 : ℚ) : peval env (polyS c0 c1 c2) = c0 + c1 * env 5 + c2 * (env 5 * env 5) := by
  simp only [ud_polyS, peval_padd, peval_psmul, peval_pmul, peval_pconst, peval_pvar env 5 (by norm_num)]
  ring

theorem peval_polyK (a0 a1 b0 b1 c0 c1 : ℚ) : peval env (polyK a0 a1 b0 b1 c0 c1) =
    (a0 + a1 * env 5) * env 6 + (b0 + b1 * env 5) * env 7 + (c0 + c1 * env 5) * env 8 := by
  simp only [polyK, peval_padd, peval_pmul, peval_polyS, peval_pvar env 6 (by norm_num),
    peval_pvar env 7 (by norm_num), peval_pvar env 8 (by norm_num)]
  push_cast
  ring

/-- The sum of the three varied cubic graphs. -/
def var3 (s : ℕ → ℕ) (sg : ℚ) : Poly :=
  padd (padd (vgraph s sg (some 0)) (vgraph s sg (some 1))) (vgraph s sg (some 2))

/-! ## The rows, checked by the kernel on the literals -/

theorem u012 (top : Bool) : specT top (vgraph s012 1 none) = if top then polyS 0 4 0 else polyS (4 / 3) 2 0 := by
  rw [piece_0]
  revert top
  decide +kernel

theorem v012 (top : Bool) : specT top (var3 s012 1) =
    if top then polyK (20 / 3) 6 (13 / 6) 10 (1 / 6) 2 else polyK (16 / 3) 6 (11 / 6) 2 (1 / 6) 0 := by
  rw [var3, piece_1, piece_2, piece_3]
  revert top
  decide +kernel

theorem u021 (top : Bool) : specT top (vgraph s021 (-1) none) =
    if top then polyS (-1 / 2) (-3 / 2) 1 else polyS (-2 / 3) (-3 / 2) (-1) := by
  rw [piece_4]
  revert top
  decide +kernel

theorem v021 (top : Bool) : specT top (var3 s021 (-1)) =
    if top then polyK (-83 / 12) (-4) (-67 / 24) (-10) (-1 / 6) (-2)
    else polyK (-31 / 12) (-6) (-29 / 24) (-2) (-1 / 6) 0 := by
  rw [var3, piece_5, piece_6, piece_7]
  revert top
  decide +kernel

theorem u102 (top : Bool) : specT top (vgraph s102 (-1) none) =
    if top then polyS (15 / 32) (1 / 24) 0 else polyS (-1 / 96) (-1 / 24) 0 := by
  rw [piece_8]
  revert top
  decide +kernel

theorem v102 (top : Bool) : specT top (var3 s102 (-1)) =
    if top then polyK (25 / 12) 4 (5 / 6) 2 0 0 else polyK (23 / 12) 2 (1 / 3) 0 0 0 := by
  rw [var3, piece_9, piece_10, piece_11]
  revert top
  decide +kernel

theorem u120 (top : Bool) : specT top (vgraph s120 1 none) =
    if top then polyS (-7 / 32) (-25 / 24) 0 else polyS (1 / 96) (1 / 24) 0 := by
  rw [piece_12]
  revert top
  decide +kernel

theorem v120 (top : Bool) : specT top (var3 s120 1) =
    if top then polyK (-7 / 12) (-1) (2 / 3) 0 0 0 else polyK (1 / 12) 1 (-1 / 3) 0 0 0 := by
  rw [var3, piece_13, piece_14, piece_15]
  revert top
  decide +kernel

theorem u201 (top : Bool) : specT top (vgraph s201 1 none) =
    if top then polyS (-7 / 32) (-25 / 24) 0 else polyS (1 / 96) (1 / 24) 0 := by
  rw [piece_16]
  revert top
  decide +kernel

theorem v201 (top : Bool) : specT top (var3 s201 1) =
    if top then polyK (-7 / 12) (-1) (2 / 3) 0 0 0 else polyK (1 / 12) 1 (-1 / 3) 0 0 0 := by
  rw [var3, piece_17, piece_18, piece_19]
  revert top
  decide +kernel

theorem u210 (top : Bool) : specT top (vgraph s210 (-1) none) =
    if top then polyS (17 / 24) (13 / 6) 0 else polyS (-7 / 8) (11 / 6) 0 := by
  rw [piece_20]
  revert top
  decide +kernel

theorem v210 (top : Bool) : specT top (var3 s210 (-1)) =
    if top then polyK (1 / 3) 0 (-5 / 3) 0 0 0 else polyK (-1 / 3) 0 (1 / 3) 0 0 0 := by
  rw [var3, piece_21, piece_22, piece_23]
  revert top
  decide +kernel

theorem uGhost (top : Bool) : specT top ghostUnchanged =
    if top then polyS (-15 / 32) (-1 / 24) 0 else polyS (1 / 96) (1 / 24) 0 := by
  rw [piece_24]
  revert top
  decide +kernel

theorem vGhost (top : Bool) : specT top ghostVaried =
    if top then polyK (13 / 6) 6 (1 / 2) 2 0 0 else polyK (1 / 6) 0 0 0 0 0 := by
  rw [piece_25]
  revert top
  decide +kernel

end YMFlow.M3.Proofs.TablePoint
