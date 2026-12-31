module

public import YMFlow.M2.Proofs.GraphsTorus.Inputs
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series06

/-!
# GraphsTorus: the constants and the comparison of the outputs for one kernel of the class

For `K = Kq` of the class, `Γ = Γ[Kq]`, `J = J[Kq]`: the context `Ctx` (l.fluctuation (i), (vi), the translation
invariance of `Kq`), the bounds of the recursion at the rate `2r` (seeds: x.vertices `PartNorm`), the trace error
(x.heatops `TraceErr`), the periodisation of the recursion (`per_induct`) and the comparison `heatOut_close`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- The bound of the trace error kernel. -/
def gEc (c₁ C₁ : ℝ) : ℝ := C₁ * Lib.Misc.Sp c₁

/-- The bounds of the recursion at the rate `2r`. -/
def B2c (n : ℕ) (c₁ C₁ r M₀ : ℝ) (k : ℕ) : ℝ := Lib.Resolvent.bnd n C₁ (Lib.Misc.mc c₁ C₁ (2 * r)) M₀ k

/-- The bounds of the trace errors (times `e^{-r L_f/2}`). -/
def Ekc (n : ℕ) (c₁ C₁ r M₀ CTE : ℝ) (k : ℕ) : ℝ := |CTE| * B2c n c₁ C₁ r M₀ k

/-- The bound of the periodisation errors (times `e^{-r L_f/2}`). -/
def eSc (n : ℕ) (c₁ C₁ r M₀ CTE : ℝ) : ℝ :=
  eB n C₁ (gEc c₁ C₁) (Lib.Misc.mc c₁ C₁ r) (B2c n c₁ C₁ r M₀) (Ekc n c₁ C₁ r M₀ CTE) (2 * n)

/-- The constant of the coefficients. -/
def C2c (n : ℕ) (c₁ C₁ r M₀ CTE : ℝ) : ℝ :=
  ((n + 2).factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) *
    ((1 + Lib.Misc.mc c₁ C₁ r) ^ (n + 2) * (B2c n c₁ C₁ r M₀ (2 * n) + 2 * eSc n c₁ C₁ r M₀ CTE)))

/-- The constant of the statement. -/
def Cc (N n : ℕ) (c₁ C₁ r M₀ CTE : ℝ) : ℝ :=
  (((Fintype.card (LieIdx N) : ℕ) : ℝ) + 1) ^ (n + 2) * C2c n c₁ C₁ r M₀ CTE

theorem C2c_nonneg {n : ℕ} {c₁ C₁ r M₀ CTE : ℝ} (hC : 0 ≤ C₁) (hM : 0 ≤ M₀) : 0 ≤ C2c n c₁ C₁ r M₀ CTE := by
  have hm : ∀ ρ, 0 ≤ Lib.Misc.mc c₁ C₁ ρ := fun ρ => by have := Lib.Misc.Sp_nonneg (c₁ - ρ); unfold Lib.Misc.mc; positivity
  have hB : ∀ k, 0 ≤ B2c n c₁ C₁ r M₀ k := fun k => Lib.Resolvent.bnd_nonneg hC (hm _) hM k
  have hE : ∀ k, 0 ≤ Ekc n c₁ C₁ r M₀ CTE k := fun k => mul_nonneg (abs_nonneg _) (hB k)
  have hgE : 0 ≤ gEc c₁ C₁ := mul_nonneg hC (Lib.Misc.Sp_nonneg _)
  have he := eB_nonneg (n := n) hC hgE (hm r) hB hE (2 * n)
  have := hB (2 * n)
  have := hm r
  unfold C2c eSc
  positivity

theorem const_le {n l : ℕ} (hl : l ≤ n + 2) {mS B e x : ℝ} (hmS : 1 ≤ mS) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hx : 0 ≤ x) :
    (l.factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * (mS ^ l * ((B + 2 * e) * x))) ≤
      ((n + 2).factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * (mS ^ (n + 2) * (B + 2 * e))) * x := by
  have h1 : (l.factorial : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.factorial_le hl
  have h2 : mS ^ l ≤ mS ^ (n + 2) := pow_le_pow_right₀ hmS hl
  have h3 : 0 ≤ (B + 2 * e) * x := by positivity
  have h4 : 0 ≤ mS ^ l := by positivity
  calc (l.factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * (mS ^ l * ((B + 2 * e) * x)))
      ≤ ((n + 2).factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * (mS ^ (n + 2) * ((B + 2 * e) * x))) := by
        gcongr
    _ = _ := by ring

/-- The context of the comparison for `Γ[Kq]`, `J[Kq]`. -/
theorem ctx_of (hO : HeatOps.Stmt N) (K : Construction N ε) {η ν c₁ C₁ r : ℝ} (hc₁ : 0 < c₁) (hr : 0 < r)
    (hrc : r < c₁) {Kq : Kern} (hKq : InClass η ν Kq) (hFl : Fluctuation.Body K.params η ν c₁ C₁ Kq)
    {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) :
    Ctx N K.b Lc Lf c₁ C₁ r C₁ (gEc c₁ C₁) (Lib.Misc.mc c₁ C₁ r) (Kq.gamma K.params) (Kq.jmap K.params)
      (gammaT K.params Lc Lf Kq) (jmapT K.params Lc Lf Kq) := by
  obtain ⟨hI, -, -, -, -, hVI⟩ := hFl
  have per := perData_of K hKq.transInv hc₁ hI hVI hL
  have hC := Lib.Series.nonneg_C₁ hI
  have hΓ := per.2.2.1
  have hneg : ∀ e e' : Link ℤ, -(c₁ * (ldist e e' : ℝ)) ≤ 0 := fun e e' => by
    have := mul_nonneg hc₁.le (Nat.cast_nonneg (α := ℝ) (ldist e e')); linarith
  have hm0 : 0 ≤ Lib.Misc.mc c₁ C₁ r := by have := Lib.Misc.Sp_nonneg (c₁ - r); unfold Lib.Misc.mc; positivity
  exact ⟨hO, hL, hr.le, per, hC, fun x y => Lib.Series.abs_le_of_decay hneg hΓ x.1 y.1, mul_nonneg hC (Lib.Misc.Sp_nonneg _),
    perErr_le Lf hc₁ hΓ, hm0, Lib.Series.lineNorm_gam_le hrc hΓ⟩

/-- The hypothesis of x.heatops `TraceErr` at the rate `r`, for the decay of `l.fluctuation`. -/
def TEHyp (N : ℕ) (c₁ C₁ r CTE : ℝ) : Prop :=
  ∀ (b : ℕ) (Lf : ℕ+) (Γ : Link ℤ → Link ℤ → ℝ) (d : ℕ) (F : MKern (FineZ b) (Link ℤ) N (d + 2)),
    (∀ e e', |Γ e e'| ≤ C₁ * Real.exp (-(c₁ * ldist e e'))) →
      kernANorm (posZ b) r (MKern.trace (perErr b Lf Γ) F) ≤
        ENNReal.ofReal (CTE * Real.exp (-(r * (Lf : ℝ) / 2))) * kernANorm (posZ b) (2 * r) F

/-- **The outputs on the torus and on `ℤ⁴`** of one weight `1 ≤ j ≤ n` and degree `l ≥ 1`. -/
theorem torus_close (hO : HeatOps.Stmt N) {K : Construction N ε} (hV : Vertices.Stmt N ε K) {n : ℕ}
    {η ν c₁ C₁ r CTE M₀ : ℝ} (hν : 0 < ν) (hc₁ : 0 < c₁) (hr : 0 < r) (hrc : 2 * r < c₁) (hCTE : TEHyp N c₁ C₁ r CTE)
    (hM₀ : 0 ≤ M₀) (hseed : ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l),
      GraphsInput q n η ν G → ∀ j, 1 ≤ j → j ≤ n → ∀ d,
        kernANorm (posZ K.b) (2 * r) (seedZ K H q G j d) ≤ ENNReal.ofReal M₀)
    {H : HaarChart N} {q : ℕ} {Kq : Kern} {G : ℕ → (l : ℕ) → Form N l} {Lc Lf : ℕ+} (hKq : InClass η ν Kq)
    (hFl : Fluctuation.Body K.params η ν c₁ C₁ Kq) (hG : GraphsInput q n η ν G) (hL : (Lf : ℕ) = K.b * Lc)
    {jj l : ℕ} (hj : 1 ≤ jj) (hjn : jj ≤ n) (hl : 1 ≤ l) (s : Fin l → Link ℤ × LieIdx N)
    (hs : 2 * tupleDiam (fun i => (s i).1) ≤ (Lc : ℕ)) :
    |heatOut (gammaTor K Kq Lc Lf) (jTor K Kq Lc Lf) (seedT K H q G Lc Lf) jj l
        (fun i => (projLink Lc (s i).1, (s i).2)) - heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) jj l s| ≤
      (l.factorial : ℝ) * ((((2 * n : ℕ) : ℝ) + 1) * ((1 + Lib.Misc.mc c₁ C₁ r) ^ l *
        ((B2c n c₁ C₁ r M₀ (2 * n) + 2 * eSc n c₁ C₁ r M₀ CTE) * Real.exp (-(r * (Lf : ℝ) / 2))))) := by
  have X := ctx_of hO K hc₁ hr (by linarith) hKq hFl hL
  have hC := Lib.Series.nonneg_C₁ hFl.1
  have hΓ := X.per.2.2.1
  have hm2 : 0 ≤ Lib.Misc.mc c₁ C₁ (2 * r) := by have := Lib.Misc.Sp_nonneg (c₁ - 2 * r); unfold Lib.Misc.mc; positivity
  have hB : ∀ k, 0 ≤ B2c n c₁ C₁ r M₀ k := fun k => Lib.Resolvent.bnd_nonneg hC hm2 hM₀ k
  have hE0 : ∀ k, 0 ≤ Ekc n c₁ C₁ r M₀ CTE k := fun k => mul_nonneg (abs_nonneg _) (hB k)
  have hdom := domain_of (K := K) hν.le hG hL
  have hPer := hV.2.2.2.2.2.1 H q n G Lc Lf hdom
  have hY := (hV.1 H q G).1
  have hYT := (hV.1 H q G).2 Lc Lf
  have hU2 := Lib.Resolvent.norm_heatU hO (posZ K.b) (by linarith : (0 : ℝ) ≤ 2 * r) hC hm2 hM₀ (gamF K.b (Kq.gamma K.params))
    X.hg (Lib.Series.lineNorm_gam_le hrc hΓ) hY n (hseed H q G hG)
  have hU : ∀ k, ∀ a ≤ k, ∀ j, 1 ≤ j → j ≤ n → ∀ d,
      kernANorm (posZ K.b) r (heatU (gamF K.b (Kq.gamma K.params)) (seedZ K H q G) j a d) ≤
        ENNReal.ofReal (B2c n c₁ C₁ r M₀ k) := fun k a ha j hj hjn d =>
    (Lib.Series.kernANorm_mono_rate _ hr.le (by linarith) _).trans (hU2 k a ha j hj hjn d)
  have hseed' : ∀ j, 1 ≤ j → j ≤ n → ∀ d, 1 ≤ d → Good K.b Lc Lf r (seedZ K H q G j d) ∧
      seedT K H q G Lc Lf j d = perMK K.b Lc Lf (seedZ K H q G j d) := fun j hj hjn d hd =>
    ⟨⟨(hPer j d hj hjn hd).1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Lib.Series.kernANorm_mono_rate _ hr.le (by linarith) _).trans (hseed H q G hG j hj hjn d))⟩, (hPer j d hj hjn hd).2.2⟩
  set x := Real.exp (-(r * (Lf : ℝ) / 2))
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (Lf : ℕ)); linarith)
  have hE : ∀ k j, 1 ≤ j → j ≤ n → ∀ d, kernANorm (posZ K.b) r (MKern.trace (perErr K.b Lf (Kq.gamma K.params))
      (heatU (gamF K.b (Kq.gamma K.params)) (seedZ K H q G) j k (d + 2))) ≤
        ENNReal.ofReal (Ekc n c₁ C₁ r M₀ CTE k * x) := fun k j hj hjn d => by
    refine (hCTE K.b Lf _ d _ hΓ).trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self CTE) hx0)) (hU2 k k le_rfl j hj hjn (d + 2))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold Ekc B2c
    ring
  have hind := per_induct X n hY hYT hseed' hB hE0 hx0 hx1 hU hE
  have hb : K.b ≠ 0 := K.b_odd.pos.ne'
  have hmS := Lib.Series.lineNorm_slotS_le hb (by linarith : r < c₁) X.per.2.2.2.1
  have hm0 : 0 ≤ Lib.Misc.mc c₁ C₁ r := X.hm0
  have he := eB_nonneg (n := n) hC X.hgE0 hm0 hB hE0 (2 * n)
  exact heatOut_close X (by positivity) hmS hl (Kc := 2 * n) (by unfold heatKmax; omega) (hB _) he
    (fun a ha => hind (2 * n) a ha jj hj hjn l hl) (fun a ha => hU (2 * n) a ha jj hj hjn l) s hs

end YMFlow.M2.Proofs.GraphsTorus
