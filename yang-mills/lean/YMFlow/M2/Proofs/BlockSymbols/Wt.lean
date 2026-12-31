module

public import YMFlow.M2.Proofs.BlockSymbols.Cls

/-!
# x.blocksymbols, Step 4: the weighted calculus (11:391-403)

`P` is a constant projection, `P₁ = P`, `P₀ = 1 - P`, and `ϖ = ⟨k⟩P + (1-P)`. A bound `‖ϖ^{-σ}∂^αFϖ^{-τ}‖ ≤ C⟨k⟩^{p-|α|}` is
the statement that the blocks `P_sFP_t` have the orders `p + σs + τt` (`W e P σ τ n p F`); `σ = τ = 1` is the class of `□̂_n`,
`σ = τ = -1` that of `𝒪̂_n`. "Inserting `ϖϖ⁻¹` between adjacent factors" is the product rule `W.mul`; `ad_X` commutes with
`P`, so the brackets lower the order as in l.slope (`W.moyal1`, `W.moyal2`); `W.inv` is the rule for the derivatives of an
inverse. `G_orders` are the bounds of 11:392 for `𝒢 = 𝒯⁻¹`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 YMFlow.Lib.Torus
open scoped ContDiff Matrix

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι] {e : Λ → ℝ} {P : Matrix ι ι ℂ}

/-- `P₁ = P`, `P₀ = 1 - P`. -/
def pj (P : Matrix ι ι ℂ) (s : Bool) : Matrix ι ι ℂ := if s then P else 1 - P

/-- The weight of a block. -/
def wz (s : Bool) : ℤ := if s then 1 else 0

theorem wz_le (s : Bool) : wz s ≤ 1 := by cases s <;> decide

omit [Fintype ι] in
theorem pj_sum (P : Matrix ι ι ℂ) : pj P true + pj P false = 1 := by simp [pj]

theorem pj_idem (hP : P * P = P) (s : Bool) : pj P s * pj P s = pj P s := by
  cases s <;> simp [pj, hP, Matrix.mul_sub, Matrix.sub_mul]

theorem pj_comm {M : Matrix ι ι ℂ} (h : M * P = P * M) (s : Bool) : M * pj P s = pj P s * M := by
  cases s <;> simp [pj, h, Matrix.mul_sub, Matrix.sub_mul]

/-- `‖ϖ^{-σ}∂^αFϖ^{-τ}‖ = O(⟨k⟩^{p-|α|})` for `|α| ≤ n`, block by block. -/
def W (e : Λ → ℝ) (P : Matrix ι ι ℂ) (σ τ : ℤ) (n : ℕ) (p : ℤ) (F : Λ → MF ι ι) : Prop :=
  (∀ l, Sm (F l)) ∧ ∀ s t, OS e n (p + σ * wz s + τ * wz t) fun l k => pj P s * F l k * pj P t

variable {σ τ τ' ρ p q : ℤ} {n : ℕ} {F G : Λ → MF ι ι}

theorem W.congr (h : W e P σ τ n p F) (hG : ∀ l k, G l k = F l k) : W e P σ τ n p G := by
  rw [show G = F from funext fun l => funext fun k => hG l k]; exact h

theorem W.add (h : W e P σ τ n p F) (h' : W e P σ τ n p G) : W e P σ τ n p fun l k => F l k + G l k :=
  ⟨fun l => (h.1 l).add (h'.1 l), fun s t => ((h.2 s t).add (h'.2 s t)).congr fun l k => by
    rw [Matrix.mul_add, Matrix.add_mul]⟩

theorem W.smul (c : ℂ) (h : W e P σ τ n p F) : W e P σ τ n p fun l k => c • F l k :=
  ⟨fun l => (h.1 l).smul c, fun s t => ((h.2 s t).smul c).congr fun l k => by
    rw [Matrix.mul_smul, Matrix.smul_mul]⟩

theorem W.neg (h : W e P σ τ n p F) : W e P σ τ n p fun l k => -F l k :=
  (h.smul (-1)).congr fun l k => by simp

theorem W.sub (h : W e P σ τ n p F) (h' : W e P σ τ n p G) : W e P σ τ n p fun l k => F l k - G l k :=
  (h.add h'.neg).congr fun l k => by rw [sub_eq_add_neg]

theorem W.mono (he : EOk e) (h : W e P σ τ n p F) (hq : q ≤ p) : W e P σ τ n q F :=
  ⟨h.1, fun s t => (h.2 s t).mono he (by omega)⟩

theorem W.pred (h : W e P σ τ (n + 1) p F) : W e P σ τ n p F := ⟨h.1, fun s t => (h.2 s t).pred⟩

theorem momDeriv_sand {f : MF ι ι} (hf : Sm f) (M M' : Matrix ι ι ℂ) (j : Dir) :
    momDeriv (fun k => M * f k * M') j = fun k => M * momDeriv f j k * M' := by
  rw [momDeriv_mul ((sm_const M).mul hf) (sm_const M') j, momDeriv_mul (sm_const M) hf j, momDeriv_const,
    momDeriv_const]
  funext k; simp

theorem W.deriv (h : W e P σ τ (n + 1) p F) (j : Dir) : W e P σ τ n (p - 1) fun l => momDeriv (F l) j := by
  refine ⟨fun l => (h.1 l).deriv j, fun s t => ?_⟩
  have := (h.2 s t).deriv j
  simp only [momDeriv_sand (h.1 _)] at this
  rwa [show p + σ * wz s + τ * wz t - 1 = p - 1 + σ * wz s + τ * wz t by ring] at this

theorem W.mk' (h : W e P σ τ 0 p F) (hd : ∀ j, W e P σ τ n (p - 1) fun l => momDeriv (F l) j) :
    W e P σ τ (n + 1) p F := by
  refine ⟨h.1, fun s t => OS.mk' (h.2 s t) fun j => ?_⟩
  have := (hd j).2 s t
  simp only [momDeriv_sand (h.1 _)]
  rwa [show p + σ * wz s + τ * wz t - 1 = p - 1 + σ * wz s + τ * wz t by ring]

/-- Insertion of `ϖϖ⁻¹` between adjacent factors. -/
theorem W.mul (he : EOk e) (hP : P * P = P) (hτ : τ + τ' = 0) (h : W e P σ τ n p F) (h' : W e P τ' ρ n q G) :
    W e P σ ρ n (p + q) fun l k => F l k * G l k := by
  refine ⟨fun l => (h.1 l).mul (h'.1 l), fun s t => ?_⟩
  have hu : ∀ u, OS e n (p + q + σ * wz s + ρ * wz t)
      fun l k => (pj P s * F l k * pj P u) * (pj P u * G l k * pj P t) := fun u => by
    have := (h.2 s u).mul he (h'.2 u t)
    rwa [show p + σ * wz s + τ * wz u + (q + τ' * wz u + ρ * wz t) = p + q + σ * wz s + ρ * wz t by
      rw [show τ' = -τ by omega]; ring] at this
  refine ((hu true).add (hu false)).congr fun l k => ?_
  have e1 : ∀ u, (pj P s * F l k * pj P u) * (pj P u * G l k * pj P t) =
      pj P s * F l k * pj P u * (G l k * pj P t) := fun u => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pj P u) (pj P u), pj_idem hP]
  rw [e1, e1, ← Matrix.add_mul, ← Matrix.mul_add, pj_sum, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- `ad_X` commutes with the weights. -/
theorem W.ad (he : EOk e) {A : Λ → Matrix ι ι ℝ} {B : ℝ}
    (hA : ∀ l, YMFlow.Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B)
    (hc : ∀ l, (A l).map ((↑) : ℝ → ℂ) * P = P * (A l).map ((↑) : ℝ → ℂ)) (h : W e P σ τ n p F) :
    W e P σ τ n p fun l k => (A l).map ((↑) : ℝ → ℂ) * F l k := by
  refine ⟨fun l => (sm_const _).mul (h.1 l), fun s t => ?_⟩
  have := (OS.const (e := e) _ hA n).mul he (h.2 s t)
  rw [zero_add] at this
  refine this.congr fun l k => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pj_comm (hc l) s]
  simp only [Matrix.mul_assoc]

theorem W.moyal1 (he : EOk e) (hP : P * P = P) (hτ : τ + τ' = 0) {A : Λ → Matrix ι ι ℝ} {B : ℝ}
    (hA : ∀ l, YMFlow.Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B)
    (hc : ∀ l, (A l).map ((↑) : ℝ → ℂ) * P = P * (A l).map ((↑) : ℝ → ℂ))
    (h : W e P σ τ (n + 1) p F) (h' : W e P τ' ρ (n + 1) q G) :
    W e P σ ρ n (p + q - 2) fun l => YMFlow.moyal1 (A l) (F l) (G l) := by
  have h1 := (h.deriv 0).mul he hP hτ (h'.deriv 1)
  have h2 := (h.deriv 1).mul he hP hτ (h'.deriv 0)
  have := ((h1.sub h2).ad he hA hc).smul (-(1 / 2 : ℂ))
  rwa [show p - 1 + (q - 1) = p + q - 2 by ring] at this

theorem W.moyal2 (he : EOk e) (hP : P * P = P) (hτ : τ + τ' = 0) {A : Λ → Matrix ι ι ℝ} {B : ℝ}
    (hA : ∀ l, YMFlow.Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B)
    (hc : ∀ l, (A l).map ((↑) : ℝ → ℂ) * P = P * (A l).map ((↑) : ℝ → ℂ))
    (h : W e P σ τ (n + 2) p F) (h' : W e P τ' ρ (n + 2) q G) :
    W e P σ ρ n (p + q - 4) fun l => YMFlow.moyal2 (A l) (F l) (G l) := by
  have h1 := ((h.deriv 0).deriv 0).mul he hP hτ ((h'.deriv 1).deriv 1)
  have h2 := ((h.deriv 1).deriv 1).mul he hP hτ ((h'.deriv 0).deriv 0)
  have h3 := ((h.deriv 0).deriv 1).mul he hP hτ ((h'.deriv 0).deriv 1)
  have := ((((h1.add h2).sub (h3.smul 2)).ad he hA hc).ad he hA hc).smul (1 / 8 : ℂ)
  rw [show p - 1 - 1 + (q - 1 - 1) = p + q - 4 by ring] at this
  refine this.congr fun l k => ?_
  simp only [YMFlow.moyal2, adLeftC, two_smul]

/-- The derivatives of an inverse. -/
theorem W.inv (he : EOk e) (hP : P * P = P) (hF : W e P 1 1 n 0 F) (hG : W e P (-1) (-1) 0 0 G)
    (h : ∀ l k, F l k * G l k = 1) : W e P (-1) (-1) n 0 G := by
  induction n with
  | zero => exact hG
  | succ n ih =>
    refine W.mk' hG fun j => ?_
    have hi := ih hF.pred
    have h1 := (hi.mul he hP (by norm_num) ((hF.deriv j).mul he hP (by norm_num) hi)).neg
    rw [show (0 : ℤ) + (0 - 1 + 0) = 0 - 1 by ring] at h1
    simpa only [momDeriv_inv (hF.1 _) (hG.1 _) (h _)] using h1

/-- A uniformly bounded family in the class of `□̂`. -/
theorem W.of_bdd (he : EOk e) (h : OS (one1 Λ) n q F) (hp : p ≤ -2) : W e P 1 1 n p F := by
  refine ⟨h.1, fun s t => ?_⟩
  have := ((OS.const (e := e) (fun _ => pj P s) (fun _ => le_rfl) n).mul he
    (os_lift he (q := 0) le_rfl h)).mul he (OS.const (e := e) (fun _ => pj P t) (fun _ => le_rfl) n)
  have h1 := wz_le s
  have h2 := wz_le t
  exact this.mono he (by omega)

/-- The trace of a matrix with opposite weights. -/
theorem W.trace (he : EOk e) (hP : P * P = P) (h : W e P (-1) 1 0 p F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ∀ k ∈ kbox, ‖(F l k).trace‖ ≤ C * jw (e l) k ^ p := by
  have h1 := (h.2 true true).zero
  have h2 := (h.2 false false).zero
  rw [show p + -1 * wz true + 1 * wz true = p by ring] at h1
  rw [show p + -1 * wz false + 1 * wz false = p by ring] at h2
  obtain ⟨C, hC0, hC⟩ := (h1.add h2).nonneg he
  refine ⟨C, hC0, fun l k hk => le_trans ?_ (hC l k hk)⟩
  have e1 : ∀ s, (pj P s * F l k * pj P s).trace = (pj P s * F l k).trace := fun s => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, pj_idem hP]
  have : (F l k).trace = (pj P true * F l k * pj P true + pj P false * F l k * pj P false).trace := by
    rw [Matrix.trace_add, e1, e1, ← Matrix.trace_add, ← Matrix.add_mul, pj_sum, Matrix.one_mul]
  rw [this]
  exact norm_trace_le _

/-! ## The orders of the inverse (11:392-403) -/

theorem G_orders (he : EOk e) (hP : P * P = P) {A : Λ → Matrix ι ι ℝ} {B : ℝ}
    (hA : ∀ l, YMFlow.Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B)
    (hc : ∀ l, (A l).map ((↑) : ℝ → ℂ) * P = P * (A l).map ((↑) : ℝ → ℂ)) {T Gk : Λ → TKernel ι ι}
    {Tz Gz : Λ → Pt ℤ → Fin 3 → Matrix ι ι ℝ} (hT : ∀ l, (T l).IsCovariantWith (A l) (A l) (Tz l))
    (hG : ∀ l, (Gk l).IsCovariantWith (A l) (A l) (Gz l)) (hTG : ∀ l, (T l).mul (Gk l) = TKernel.one)
    (h0 : W e P 1 1 2 0 fun l => tSymbol (Tz l) 0) (h1 : OS (one1 Λ) 1 0 fun l => tSymbol (Tz l) 1)
    (h2 : OS (one1 Λ) 0 0 fun l => tSymbol (Tz l) 2)
    (hG0 : W e P (-1) (-1) 0 0 fun l => tSymbol (Gz l) 0) :
    (W e P (-1) (-1) 2 0 fun l => tSymbol (Gz l) 0) ∧ (W e P (-1) (-1) 1 (-2) fun l => tSymbol (Gz l) 1) ∧
      W e P (-1) (-1) 0 (-4) fun l => tSymbol (Gz l) 2 := by
  have hr := fun l k => inv_rec (hT l) (hG l) (hTG l) k
  have g0 := h0.inv he hP hG0 fun l k => (hr l k).1
  have t1 : W e P 1 1 1 (-2) fun l => tSymbol (Tz l) 1 := W.of_bdd he h1 le_rfl
  have t2 : W e P 1 1 0 (-4) fun l => tSymbol (Tz l) 2 := W.of_bdd he h2 (by norm_num)
  have z : (1 : ℤ) + -1 = 0 := by norm_num
  have z' : (-1 : ℤ) + 1 = 0 := by norm_num
  have g1 : W e P (-1) (-1) 1 (-2) fun l => tSymbol (Gz l) 1 := by
    have m1 := t1.mul he hP z g0.pred
    have m2 := h0.moyal1 he hP z hA hc g0
    have := (g0.pred.mul he hP z' (m1.add m2)).neg
    exact this.congr fun l k => (hr l k).2.1
  refine ⟨g0, g1, ?_⟩
  have m1 := t1.pred.mul he hP z g1.pred
  have m2 := t2.mul he hP z g0.pred.pred
  have m3 := h0.pred.moyal1 he hP z hA hc g1
  have m4 := t1.moyal1 he hP z hA hc g0.pred
  have m5 := h0.moyal2 he hP z hA hc g0
  have := (g0.pred.pred.mul he hP z' ((((m1.add m2).add m3).add m4).add m5)).neg
  exact this.congr fun l k => (hr l k).2.2

end YMFlow.M2.Proofs.BlockSymbols
