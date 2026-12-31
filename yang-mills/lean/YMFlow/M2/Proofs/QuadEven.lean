module
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc29
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Torus.Torus01

/-!
# x.quadeven: `|F̂(k,-k)| ≤ C|k|²` for an even form which vanishes on gradients

Plan. The symbol is a sum over `t = (i, i', z)`. The inversion `x ↦ -x` with a
translation maps the term `t` to the term `ι t = (i, i', e_i - e_{i'} - z)` with the same coefficient; the
pair of plane waves is `2 e^{-ia} cos θ`, `a = (k_i - k_{i'})/2`, `θ = k·z - a`. The gradient relation
gives `Σ_z F((0,i),(z,i')) = 0` (`sum_zero`), so `2F̂ = Σ 2 u (cos θ - 1)` and `1 - cos θ ≤ θ²/2`
with `|θ| ≤ 4|k|(1 + |z|)` and the second moment give the bound.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.QuadEven

open YMFlow YMFlow.M2.QuadEven

variable {N : ℕ}

/-- The index set of the symbol of a form of degree two. -/
private abbrev Idx : Type := (Fin 2 → Dir) × (Fin 1 → Pt ℤ)

/-- The links of the term `t` of the symbol. -/
private def lk (t : Idx) : Fin 2 → Link ℤ :=
  Fin.cons (((0 : Pt ℤ), t.1 0) : Link ℤ) fun s : Fin 1 => ((t.2 s, t.1 s.succ) : Link ℤ)

private lemma lk_eq (t : Idx) : lk t = ![((0 : Pt ℤ), t.1 0), (t.2 0, t.1 1)] := by
  funext s
  fin_cases s <;> rfl

/-- The inversion of the terms, `z ↦ e_i - e_{i'} - z`. -/
private def iota (t : Idx) : Idx := (t.1, fun _ => unit (t.1 0) - unit (t.1 1) - t.2 0)

private lemma iota_invol : Function.Involutive iota := by
  intro t
  refine Prod.ext rfl (funext fun s => ?_)
  simp [iota, Fin.fin_one_eq_zero s]

/-- The invariance under `x ↦ -x`: `F(e_1,e_2) = F(-e_1, -e_2)`, the reversed links. -/
private lemma inv_coef (F : Form N 2) (hinv : F.pull inversion = F) (es : Fin 2 → Link ℤ) :
    F (fun s => (-(es s).1 - unit (es s).2, (es s).2)) = F es := by
  have hap : ∀ x : Pt ℤ, ({ perm := 1, flip := fun _ => true, shift := 0 } : Sym ℤ).apply x = -x := by
    intro x
    funext j
    simp [Sym.apply, Sym.sgn]
    rfl
  have h := congrFun hinv es
  simp only [Form.pull, inversion, PointSym.toSym, Sym.linkSign, Sym.applyLink,
    Fin.prod_univ_two] at h
  simpa [hap] using h

private lemma coef_iota (F : Form N 2) (hT : F.TransInv) (hinv : F.pull inversion = F) (t : Idx) :
    F (lk (iota t)) = F (lk t) := by
  have h1 := hT (unit (t.1 0)) fun s => (-(lk t s).1 - unit (lk t s).2, (lk t s).2)
  rw [inv_coef F hinv] at h1
  rw [← h1]
  congr 1
  funext s
  fin_cases s
  · simp [lk_eq, iota]
  · simp only [lk_eq, iota]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Prod.mk.injEq,
      and_true]
    abel

/-- The weight `‖F(e_t)‖ (1 + |z|)²` of the term `t`. -/
private def gW (F : Form N 2) (t : Idx) : ℝ := ‖F (lk t)‖ * (1 + (pdist (0 : Pt ℤ) (t.2 0) : ℝ)) ^ 2

private lemma gW_nonneg (F : Form N 2) (t : Idx) : 0 ≤ gW F t :=
  mul_nonneg (ContinuousMultilinearMap.opNorm_nonneg _) (by positivity)

private lemma norm_le_gW (F : Form N 2) (t : Idx) : ‖F (lk t)‖ ≤ gW F t := by
  have h1 : 1 ≤ (1 + (pdist (0 : Pt ℤ) (t.2 0) : ℝ)) ^ 2 := by
    nlinarith [(pdist (0 : Pt ℤ) (t.2 0)).cast_nonneg (α := ℝ)]
  have h0 := ContinuousMultilinearMap.opNorm_nonneg (F (lk t))
  unfold gW
  nlinarith

private lemma summable_gW (F : Form N 2) (hF : secondMoment F ≠ ⊤) : Summable (gW F) := by
  refine (summable_prod_of_nonneg (gW_nonneg F)).2 ⟨fun d => ?_, Summable.of_finite⟩
  have hinj : Function.Injective fun y : Fin 1 → Pt ℤ => ((y 0, d 1) : Link ℤ) := by
    intro a b h
    funext s
    rw [Fin.fin_one_eq_zero s]
    simpa using h
  refine ((Lib.Misc.summable_row F hF ((0 : Pt ℤ), d 0)).comp_injective hinj).congr fun y => ?_
  simp only [Function.comp_apply, gW, lk_eq]
  rfl

private lemma kdot_iota (k : Dir → ℝ) (i i' : Dir) (z : Pt ℤ) :
    kdot k (unit i - unit i' - z) = k i - k i' - kdot k z := by
  unfold kdot
  simp [unit, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

/-- The pair of plane waves of `t` and `ι t`: `2 e^{-ia} cos θ`. -/
private lemma ewave_pair (k : Dir → ℝ) (i i' : Dir) (z : Pt ℤ) :
    ewave (-k) z + ewave (-k) (unit i - unit i' - z) =
      2 * Complex.exp (((-((k i - k i') / 2) : ℝ) : ℂ) * Complex.I) *
        (Real.cos (kdot k z - (k i - k i') / 2) : ℂ) := by
  unfold ewave
  rw [Lib.Torus.kdot_neg_left, Lib.Torus.kdot_neg_left, kdot_iota, Complex.ofReal_cos, Complex.cos]
  have h1 : ((-(k i - k i' - kdot k z) : ℝ) : ℂ) * Complex.I =
      ((-((k i - k i') / 2) : ℝ) : ℂ) * Complex.I + ((kdot k z - (k i - k i') / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : ((-kdot k z : ℝ) : ℂ) * Complex.I =
      ((-((k i - k i') / 2) : ℝ) : ℂ) * Complex.I + -(((kdot k z - (k i - k i') / 2 : ℝ) : ℂ) *
        Complex.I) := by
    push_cast; ring
  have h3 : -((kdot k z - (k i - k i') / 2 : ℝ) : ℂ) * Complex.I =
      -(((kdot k z - (k i - k i') / 2 : ℝ) : ℂ) * Complex.I) := by ring
  rw [h1, h2, h3, Complex.exp_add, Complex.exp_add]
  ring

/-- `|θ| ≤ 4|k|(1 + |z|)`, squared. -/
private lemma theta_sq_le (k : Dir → ℝ) (i i' : Dir) (z : Pt ℤ) :
    (kdot k z - (k i - k i') / 2) ^ 2 ≤ 16 * kEuc k ^ 2 * (1 + (pdist (0 : Pt ℤ) z : ℝ)) ^ 2 := by
  set E := kEuc k
  set d : ℝ := (pdist (0 : Pt ℤ) z : ℝ)
  have hk : ∀ j, |k j| ≤ E := fun j => Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg (k j)) (Finset.mem_univ j))
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hz : |kdot k z| ≤ 4 * (E * d) := by
    unfold kdot
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |k j * (z j : ℝ)| ≤ ∑ _j : Dir, E * d := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hk j) (Lib.Taylor.abs_coord_le_QuadEven z j) (abs_nonneg _) hE
      _ = 4 * (E * d) := by simp
  have hθ : |kdot k z - (k i - k i') / 2| ≤ 4 * E * (1 + d) := by
    have h1 := hk i
    have h2 := hk i'
    rw [abs_le] at hz h1 h2 ⊢
    constructor <;> nlinarith
  calc (kdot k z - (k i - k i') / 2) ^ 2 = |kdot k z - (k i - k i') / 2| ^ 2 := (sq_abs _).symm
    _ ≤ (4 * E * (1 + d)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hθ 2
    _ = 16 * E ^ 2 * (1 + d) ^ 2 := by ring

/-- The term of the symbol `F̂(k,-k)`. -/
private def term (F : Form N 2) (k : Dir → ℝ) (v : Fin 2 → Dir → ℂ) (Xs : Fin 2 → Lie N) (t : Idx) :
    ℂ :=
  ((F (lk t) Xs : ℝ) : ℂ) * (∏ s, v s (t.1 s)) * ∏ s : Fin 1, ewave (-k) (t.2 s)

/-- The symmetrized term without the cosine: `F(e_t)[X] v_{0,i} v_{1,i'} e^{-ia}`. -/
private def uterm (F : Form N 2) (k : Dir → ℝ) (v : Fin 2 → Dir → ℂ) (Xs : Fin 2 → Lie N) (t : Idx) :
    ℂ :=
  ((F (lk t) Xs : ℝ) : ℂ) * ((∏ s, v s (t.1 s)) *
    Complex.exp (((-((k (t.1 0) - k (t.1 1)) / 2) : ℝ) : ℂ) * Complex.I))

private lemma abs_coef_le (F : Form N 2) (Xs : Fin 2 → Lie N) (t : Idx) :
    ‖((F (lk t) Xs : ℝ) : ℂ)‖ ≤ ‖F (lk t)‖ * ∏ s, ‖Xs s‖ := by
  rw [Complex.norm_real]
  exact (F (lk t)).le_opNorm Xs

private lemma norm_vprod_le (v : Fin 2 → Dir → ℂ) (t : Idx) : ‖∏ s, v s (t.1 s)‖ ≤ ∏ s, ‖v s‖ := by
  rw [norm_prod]
  exact Finset.prod_le_prod (fun s _ => norm_nonneg _) fun s _ => norm_le_pi_norm (v s) (t.1 s)

private lemma norm_uterm_le (F : Form N 2) (k : Dir → ℝ) (v : Fin 2 → Dir → ℂ) (Xs : Fin 2 → Lie N)
    (t : Idx) : ‖uterm F k v Xs t‖ ≤ (∏ s, ‖v s‖) * (∏ s, ‖Xs s‖) * ‖F (lk t)‖ := by
  unfold uterm
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 := abs_coef_le F Xs t
  have h2 := norm_vprod_le v t
  calc _ ≤ (‖F (lk t)‖ * ∏ s, ‖Xs s‖) * ∏ s, ‖v s‖ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma norm_term_le (F : Form N 2) (k : Dir → ℝ) (v : Fin 2 → Dir → ℂ) (Xs : Fin 2 → Lie N)
    (t : Idx) : ‖term F k v Xs t‖ ≤ (∏ s, ‖v s‖) * (∏ s, ‖Xs s‖) * ‖F (lk t)‖ := by
  unfold term
  rw [norm_mul, norm_mul, Fin.prod_univ_one]
  unfold ewave
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 := abs_coef_le F Xs t
  have h2 := norm_vprod_le v t
  calc _ ≤ (‖F (lk t)‖ * ∏ s, ‖Xs s‖) * ∏ s, ‖v s‖ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Step 2: the pair `t, ι t`. -/
private lemma term_pair (F : Form N 2) (hT : F.TransInv) (hinv : F.pull inversion = F) (k : Dir → ℝ)
    (v : Fin 2 → Dir → ℂ) (Xs : Fin 2 → Lie N) (t : Idx) :
    term F k v Xs t + term F k v Xs (iota t) = 2 * uterm F k v Xs t *
      (Real.cos (kdot k (t.2 0) - (k (t.1 0) - k (t.1 1)) / 2) : ℂ) := by
  have hc : F (lk (iota t)) Xs = F (lk t) Xs := by rw [coef_iota F hT hinv]
  have hw := ewave_pair k (t.1 0) (t.1 1) (t.2 0)
  unfold term uterm
  rw [hc, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [iota]
  rw [← mul_add, hw]
  ring

/-- Step 4: the sum of the symmetrized terms vanishes. -/
private lemma tsum_uterm (F : Form N 2) (hF : secondMoment F ≠ ⊤) (hV : F.VanishesOnGrad)
    (k : Dir → ℝ) (v : Fin 2 → Dir → ℂ) (Xs : Fin 2 → Lie N)
    (hu : Summable (uterm F k v Xs)) : ∑' t, uterm F k v Xs t = 0 := by
  rw [Summable.tsum_prod' hu fun d => hu.prod_factor d]
  refine (tsum_congr fun d => ?_).trans tsum_zero
  simp only [uterm]
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  have hXs : Xs = ![Xs 0, Xs 1] := by
    funext s
    fin_cases s <;> rfl
  have h0 : ∑' z : Fin 1 → Pt ℤ, F (lk (d, z)) Xs = 0 := by
    rw [← (Equiv.funUnique (Fin 1) (Pt ℤ)).symm.tsum_eq]
    refine (tsum_congr fun y => ?_).trans (Lib.Misc.sum_zero F hF hV (d 0) (d 1) (Xs 0) (Xs 1))
    rw [lk_eq, hXs]
    rfl
  rw [h0, Complex.ofReal_zero, zero_mul]

private lemma norm_cos_sub_one_le (k : Dir → ℝ) (t : Idx) :
    ‖((Real.cos (kdot k (t.2 0) - (k (t.1 0) - k (t.1 1)) / 2) : ℂ) - 1)‖ ≤
      8 * kEuc k ^ 2 * (1 + (pdist (0 : Pt ℤ) (t.2 0) : ℝ)) ^ 2 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := kdot k (t.2 0) - (k (t.1 0) - k (t.1 1)) / 2)
  have h2 := Real.cos_le_one (kdot k (t.2 0) - (k (t.1 0) - k (t.1 1)) / 2)
  have h3 := theta_sq_le k (t.1 0) (t.1 1) (t.2 0)
  rw [abs_le]
  constructor <;> nlinarith

/-- The bound `‖F̂(k,-k)‖ ≤ 8 Σ_t g_t |k|² Π|v_s| Π|X_s|`. -/
private lemma symbol_bound (F : Form N 2) (hT : F.TransInv) (hV : F.VanishesOnGrad)
    (hinv : F.pull inversion = F) (hF : secondMoment F ≠ ⊤) (k : Dir → ℝ) (v : Fin 2 → Dir → ℂ)
    (Xs : Fin 2 → Lie N) :
    ‖Form.symbol (l := 1) F (fun _ => -k) v Xs‖ ≤
      8 * (∑' t, gW F t) * kEuc k ^ 2 * (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖ := by
  set P : ℝ := (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖ with hP
  have hP0 : 0 ≤ P := by positivity
  have hg := summable_gW F hF
  have hbd : ∀ t, (∏ s, ‖v s‖) * (∏ s, ‖Xs s‖) * ‖F (lk t)‖ ≤ P * gW F t := fun t =>
    mul_le_mul_of_nonneg_left (norm_le_gW F t) hP0
  have hf : Summable (term F k v Xs) :=
    (hg.mul_left P).of_norm_bounded fun t => (norm_term_le F k v Xs t).trans (hbd t)
  have hu : Summable (uterm F k v Xs) :=
    (hg.mul_left P).of_norm_bounded fun t => (norm_uterm_le F k v Xs t).trans (hbd t)
  have hfi : Summable fun t => term F k v Xs (iota t) := hf.comp_injective iota_invol.injective
  have hS : Form.symbol (l := 1) F (fun _ => -k) v Xs = ∑' t, term F k v Xs t := rfl
  have hw : ∀ t, term F k v Xs t + term F k v Xs (iota t) - 2 * uterm F k v Xs t =
      2 * uterm F k v Xs t *
        ((Real.cos (kdot k (t.2 0) - (k (t.1 0) - k (t.1 1)) / 2) : ℂ) - 1) := by
    intro t
    rw [term_pair F hT hinv]
    ring
  have hio : ∑' t, term F k v Xs (iota t) = ∑' t, term F k v Xs t :=
    (Function.Involutive.toPerm iota iota_invol).tsum_eq (term F k v Xs)
  have hsum : ∑' t, (term F k v Xs t + term F k v Xs (iota t) - 2 * uterm F k v Xs t) =
      2 * ∑' t, term F k v Xs t := by
    rw [Summable.tsum_sub (hf.add hfi) (hu.mul_left 2), Summable.tsum_add hf hfi,
      Summable.tsum_mul_left _ hu, tsum_uterm F hF hV k v Xs hu, hio]
    ring
  have hnw : ∀ t, ‖term F k v Xs t + term F k v Xs (iota t) - 2 * uterm F k v Xs t‖ ≤
      16 * kEuc k ^ 2 * P * gW F t := by
    intro t
    rw [hw, norm_mul, norm_mul, Complex.norm_ofNat]
    have h1 := norm_uterm_le F k v Xs t
    have h2 := norm_cos_sub_one_le k t
    calc 2 * ‖uterm F k v Xs t‖ * _ ≤ 2 * (P * ‖F (lk t)‖) *
          (8 * kEuc k ^ 2 * (1 + (pdist (0 : Pt ℤ) (t.2 0) : ℝ)) ^ 2) := by
          gcongr
      _ = 16 * kEuc k ^ 2 * P * gW F t := by
          unfold gW
          ring
  have h2S : ‖2 * Form.symbol (l := 1) F (fun _ => -k) v Xs‖ ≤
      16 * kEuc k ^ 2 * P * ∑' t, gW F t := by
    rw [hS, ← hsum]
    exact tsum_of_norm_bounded (hg.hasSum.mul_left (16 * kEuc k ^ 2 * P)) hnw
  rw [norm_mul, Complex.norm_ofNat] at h2S
  have hR : 8 * (∑' t, gW F t) * kEuc k ^ 2 * (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖ =
      8 * kEuc k ^ 2 * P * ∑' t, gW F t := by
    rw [hP]
    ring
  rw [hR]
  linarith

/-- **x.quadeven**: `|F̂(k,-k)| ≤ C|k|²` for a translation invariant form of degree two which vanishes on
gradients, is invariant under `x ↦ -x` and has `‖F‖_ν < ∞` for some `ν > 0` or a finite second moment. -/
theorem proof : ∀ (N : ℕ), _root_.YMFlow.M2.QuadEven.Stmt N := by
  intro N F hT hV hinv hF
  exact ⟨8 * ∑' t, gW F t, fun k v Xs =>
    symbol_bound F hT hV hinv (Lib.Misc.secondMoment_ne_top F hF) k v Xs⟩

end YMFlow.M2.Proofs.QuadEven
