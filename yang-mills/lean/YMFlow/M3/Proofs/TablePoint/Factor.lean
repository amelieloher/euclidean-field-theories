module

public import YMFlow.M3.Proofs.TablePoint.LineEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# x.table.point, helper: the factors of the graphs as polynomials in `𝔷`

`ZRep X env L P`: `L(t) = Σ_{n<5} κl_n•𝔷ⁿ` for all `t`, with `l₀, l₁, l₂` the values of `P.p0, P.p1, P.p2`. A line
`F_t = κ•Σ c_n•𝔷ⁿ` whose coefficients have the jets `zvC Z n` at `x` gives `ZRep` for its value (`val Z`), for
`D^{(1)}_iF` (`d1 i Z`), `D^{(2)}_kF` (`d2 k Z`) and `D^{(1)}_iD^{(2)}_kF` (`d12 i k Z`) at `x`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow YMFlow.M3.Table

open scoped ContDiff

variable {N : ℕ}

/-- `L` is `Σ_{n<5} κl_n•𝔷ⁿ` with `l₀, l₁, l₂` the values of `P`. -/
def ZRep (X : Lie N) (env : ℕ → ℝ) (L : ℝ → LieEnd N) (P : ZP) : Prop :=
  ∃ l : ℕ → ℝ, (∀ t, L t = ∑ n ∈ Finset.range 5, (Lib.Laplace.kap * l n) • zfrak X t ^ n) ∧
    l 0 = peval env P.p0 ∧ l 1 = peval env P.p1 ∧ l 2 = peval env P.p2

theorem Sm_perp (k : Dir) : Sm (fun y => perpV y k) := by
  have h : ∀ y, perpV y k = if k = 0 then y 1 else if k = 1 then ((-1 : ℚ) : ℝ) * y 0 else 0 := fun y => by
    rw [perpV_eq]
    push_cast
    rw [neg_one_mul]
  refine Sm.congr ?_ fun y _ => h y
  fin_cases k
  · exact Sm_coord 1
  · exact Sm.const_mul _ (Sm_coord 0)
  · exact Sm.const 0
  · exact Sm.const 0

theorem Dd_perp (u y : Dir → ℝ) (k : Dir) : Dd u (fun y => perpV y k) y = perpV u k := by
  have h : ∀ y, perpV y k = if k = 0 then y 1 else if k = 1 then ((-1 : ℚ) : ℝ) * y 0 else 0 := fun y => by
    rw [perpV_eq]
    push_cast
    rw [neg_one_mul]
  have e : (fun y => perpV y k) = fun y => if k = 0 then y 1 else if k = 1 then ((-1 : ℚ) : ℝ) * y 0 else 0 :=
    funext h
  rw [e, h u]
  fin_cases k
  · simp only
    exact Dd_coord 1
  · simp only [Fin.mk_one, one_ne_zero, if_false, if_true]
    rw [Dd_const_mul _ (diff_coord 0), Dd_coord]
  · simp only [Fin.reduceFinMk, Fin.reduceEq, if_false]
    exact Dd_const 0
  · simp only [Fin.reduceFinMk, Fin.reduceEq, if_false]
    exact Dd_const 0

theorem perpV_single (i k : Fin 4) : perpV (Pi.single i 1) k = ((om k.val i.val : ℚ) : ℝ) := by
  rw [om_eq]
  fin_cases i <;> fin_cases k <;> simp [perpV, OmegaM, Matrix.mulVec, dotProduct]

theorem Dd_sub {f g : (Dir → ℝ) → ℝ} {y v : Dir → ℝ} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    Dd v (fun y => f y - g y) y = Dd v f y - Dd v g y := by
  unfold Dd
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

theorem Dd_neg {f : (Dir → ℝ) → ℝ} {y v : Dir → ℝ} (hf : DifferentiableAt ℝ f y) :
    Dd v (fun y => -f y) y = -Dd v f y := by
  unfold Dd
  rw [hf.hasFDerivAt.fun_neg.fderiv]
  rfl

theorem Sm_shf {c : ℕ → (Dir → ℝ) → ℝ} (hc : ∀ n, Sm (c n)) (n : ℕ) : Sm (shf c n) := by
  cases n with
  | zero => exact Sm.const 0
  | succ n => exact hc n

theorem Sm_d2c {c : ℕ → (Dir → ℝ) → ℝ} (hc : ∀ n, Sm (c n)) (k : Dir) (n : ℕ) : Sm (d2c c k n) :=
  ((hc n).dd _).neg.sub ((Sm.const_mul _ (Sm_perp k)).mul (Sm_shf hc n))

variable {X : Lie N} {env : ℕ → ℝ} {x : Dir → ℝ} {F : ℝ → (Dir → ℝ) → LieEnd N} {c : ℕ → (Dir → ℝ) → ℝ}
  {Z : ZV}

theorem zrep_val {u v : Dir → ℝ} (hx : x ∈ U0) (hF : ∀ t, IsZp X t (F t) c)
    (hJ : ∀ n, JetOf env x u v (c n) (zvC Z n)) : ZRep X env (fun t => F t x) (val Z) := by
  refine ⟨fun n => c n x, fun t => ?_, (hJ 0).a, (hJ 1).a, (hJ 2).a⟩
  beta_reduce
  rw [hF t x hx, Finset.smul_sum]
  simp only [smul_smul]

theorem zrep_d1 {v : Dir → ℝ} (hx : x ∈ U0) (hperp : ∀ i : Fin 4, peval env (perpP i.val) = perpV x i)
    (hF : ∀ t, IsZp X t (F t) c) (h4 : ∀ y ∈ U0, c 4 y = 0) (i : Fin 4)
    (hJ : ∀ n, JetOf env x (optDir (some i)) v (c n) (zvC Z n)) :
    ZRep X env (fun t => Dop1 X t (F t) i x) (d1 i.val Z) := by
  have hc := fun n => (hJ n).sm
  have a0 : c 0 x = peval env Z.z0.a := (hJ 0).a
  have a1 : c 1 x = peval env Z.z1.a := (hJ 1).a
  have u0 : Dd (Pi.single i 1) (c 0) x = peval env Z.z0.u := (hJ 0).du
  have u1 : Dd (Pi.single i 1) (c 1) x = peval env Z.z1.u := (hJ 1).du
  have u2 : Dd (Pi.single i 1) (c 2) x = peval env Z.z2.u := (hJ 2).du
  refine ⟨fun n => Dd (Pi.single i 1) (c n) x - (1 / 2 : ℝ) * perpV x i * shf c n x, fun t => ?_, ?_, ?_, ?_⟩
  · beta_reduce
    rw [Dop1_zp (hF t) hc (h4 x hx) hx, Finset.smul_sum]
    simp only [smul_smul]
  · simp only [ud_d1, shf, u0]
    ring
  · simp only [ud_d1, shf, peval_padd, peval_psmul, peval_pmul, hperp, u1, a0]
    push_cast
    ring
  · simp only [ud_d1, shf, peval_padd, peval_psmul, peval_pmul, hperp, u2, a1]
    push_cast
    ring

theorem zrep_d2 {u : Dir → ℝ} (hx : x ∈ U0) (hperp : ∀ i : Fin 4, peval env (perpP i.val) = perpV x i)
    (hF : ∀ t, IsZp X t (F t) c) (h4 : ∀ y ∈ U0, c 4 y = 0) (k : Fin 4)
    (hJ : ∀ n, JetOf env x u (optDir (some k)) (c n) (zvC Z n)) :
    ZRep X env (fun t => Dop2 X t (F t) k x) (d2 k.val Z) := by
  have hc := fun n => (hJ n).sm
  have a0 : c 0 x = peval env Z.z0.a := (hJ 0).a
  have a1 : c 1 x = peval env Z.z1.a := (hJ 1).a
  have v0 : Dd (Pi.single k 1) (c 0) x = peval env Z.z0.v := (hJ 0).dv
  have v1 : Dd (Pi.single k 1) (c 1) x = peval env Z.z1.v := (hJ 1).dv
  have v2 : Dd (Pi.single k 1) (c 2) x = peval env Z.z2.v := (hJ 2).dv
  refine ⟨fun n => d2c c k n x, fun t => ?_, ?_, ?_, ?_⟩
  · beta_reduce
    rw [Dop2_zp (hF t) hc (h4 x hx) hx, Finset.smul_sum]
    simp only [smul_smul, d2c]
  · simp only [ud_d2, d2c, shf, peval_pneg, v0]
    ring
  · simp only [ud_d2, d2c, shf, peval_padd, peval_psmul, peval_pmul, peval_pneg, hperp, v1, a0]
    push_cast
    ring
  · simp only [ud_d2, d2c, shf, peval_padd, peval_psmul, peval_pmul, peval_pneg, hperp, v2, a1]
    push_cast
    ring

/-- The derivative in `e_i` of a coefficient of `D^{(2)}_kF`. -/
theorem Dd_d2c (hc : ∀ n, Sm (c n)) (hx : x ∈ U0) (i k : Fin 4) (n : ℕ) :
    Dd (Pi.single i 1) (d2c c k n) x = -Dd (Pi.single i 1) (Dd (Pi.single k 1) (c n)) x -
      (1 / 2 : ℝ) * (perpV x k * Dd (Pi.single i 1) (shf c n) x + shf c n x * ((om k.val i.val : ℚ) : ℝ)) := by
  have hp := (Sm.const_mul (1 / 2 : ℝ) (Sm_perp k)).diff hx
  have h1 : DifferentiableAt ℝ (fun y => -Dd (Pi.single k 1) (c n) y) x := (((hc n).dd _).diff hx).neg
  have h2 : DifferentiableAt ℝ (fun y => 1 / 2 * perpV y k * shf c n y) x := hp.mul ((Sm_shf hc n).diff hx)
  unfold d2c
  rw [Dd_sub h1 h2, Dd_neg (((hc n).dd _).diff hx),
    Dd_mul hp ((Sm_shf hc n).diff hx), Dd_const_mul _ ((Sm_perp k).diff hx), Dd_perp, perpV_single]
  ring

theorem zrep_d12 (hx : x ∈ U0) (hperp : ∀ i : Fin 4, peval env (perpP i.val) = perpV x i)
    (hF : ∀ t, IsZp X t (F t) c) (h3 : ∀ y ∈ U0, c 3 y = 0) (h4 : ∀ y ∈ U0, c 4 y = 0) (i k : Fin 4)
    (hJ : ∀ n, JetOf env x (optDir (some i)) (optDir (some k)) (c n) (zvC Z n)) :
    ZRep X env (fun t => Dop1 X t (fun y => Dop2 X t (F t) k y) i x) (d12 i.val k.val Z) := by
  have hc := fun n => (hJ n).sm
  have hG := fun t => Dop2_isZp (hF t) hc h4 k
  have hd4 : d2c c k 4 x = 0 := by
    have e : Dd (Pi.single k 1) (c 4) x = 0 := by
      rw [Dd_congr (g := fun _ => 0) h4 hx, Dd_const]
    simp only [d2c, shf, e, h3 x hx]
    ring
  have a0 : c 0 x = peval env Z.z0.a := (hJ 0).a
  have a1 : c 1 x = peval env Z.z1.a := (hJ 1).a
  have u0 : Dd (Pi.single i 1) (c 0) x = peval env Z.z0.u := (hJ 0).du
  have u1 : Dd (Pi.single i 1) (c 1) x = peval env Z.z1.u := (hJ 1).du
  have v0 : Dd (Pi.single k 1) (c 0) x = peval env Z.z0.v := (hJ 0).dv
  have v1 : Dd (Pi.single k 1) (c 1) x = peval env Z.z1.v := (hJ 1).dv
  have w0 : Dd (Pi.single i 1) (Dd (Pi.single k 1) (c 0)) x = peval env Z.z0.uv := (hJ 0).duv
  have w1 : Dd (Pi.single i 1) (Dd (Pi.single k 1) (c 1)) x = peval env Z.z1.uv := (hJ 1).duv
  have w2 : Dd (Pi.single i 1) (Dd (Pi.single k 1) (c 2)) x = peval env Z.z2.uv := (hJ 2).duv
  refine ⟨fun n => Dd (Pi.single i 1) (d2c c k n) x - (1 / 2 : ℝ) * perpV x i * shf (d2c c k) n x, fun t => ?_,
    ?_, ?_, ?_⟩
  · beta_reduce
    rw [Dop1_zp (hG t) (Sm_d2c hc k) hd4 hx, Finset.smul_sum]
    simp only [smul_smul]
  · simp only [ud_d12, ud_d2, shf, Dd_d2c hc hx, peval_pneg, Dd_const, w0]
    ring
  · simp only [ud_d12, ud_d2, d2c, shf, Dd_d2c hc hx, peval_padd, peval_psmul, peval_pmul, peval_pneg, hperp, w1, a0, u0,
      v0]
    push_cast
    ring
  · simp only [ud_d12, ud_d2, d2c, shf, Dd_d2c hc hx, peval_padd, peval_psmul, peval_pmul, peval_pneg, hperp, w2, a1, u1,
      v1, a0]
    push_cast
    ring

end YMFlow.M3.Proofs.TablePoint
