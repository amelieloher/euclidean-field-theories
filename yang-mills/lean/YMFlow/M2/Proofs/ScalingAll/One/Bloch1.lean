module

public import YMFlow.M2.Proofs.ScalingAll.One.CjB
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series01

/-!
# Part (i) of l.scaling: the symbol of `J^*F` through `𝓕`

`Ĝ(k)[v,X] = Σ_ps 𝓕(ps)[X] u₀(p₀) ∏_{s≥1} U_s(p_s)` with `u₀(p) = Σ_d curl(J1_{(0,d)})(p) v₀(d)` and
`U_s(p) = Σ_e curl(J1_e)(p) v_s(e_dir) e^{ik_s·e_pt}`: insert `J^*F = Σ_ps ∏ Cj 𝓕` into the symbol and
exchange the sums (absolutely convergent).
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

attribute [local instance] Lib.Resolvent.normSMulCML

/-- The reindexing of the sum in `Form.symbol`. -/
@[expose] def symEquiv (m : ℕ) : (Fin (m + 1) → Dir) × (Fin m → Pt ℤ) ≃ Dir × (Fin m → Link ℤ) where
  toFun t := (t.1 0, fun s => (t.2 s, t.1 s.succ))
  invFun x := (Fin.cons x.1 fun s => (x.2 s).2, fun s => (x.2 s).1)
  left_inv t := Prod.ext (Fin.cons_self_tail t.1) rfl
  right_inv x := by simp

/-- The links `((0,d), w_1, …, w_m)`. -/
@[expose] def fx {m : ℕ} (x : Dir × (Fin m → Link ℤ)) : Fin (m + 1) → Link ℤ :=
  Fin.cons ((0 : Pt ℤ), x.1) x.2

@[simp] theorem fx_zero {m : ℕ} (x : Dir × (Fin m → Link ℤ)) : fx x 0 = ((0 : Pt ℤ), x.1) := rfl

@[simp] theorem fx_succ {m : ℕ} (x : Dir × (Fin m → Link ℤ)) (s : Fin m) : fx x s.succ = x.2 s := rfl

theorem symbol_reindex {m : ℕ} (G : Form N (m + 1)) (ks : Fin m → Dir → ℝ) (v : Fin (m + 1) → Dir → ℂ)
    (Xs : Fin (m + 1) → Lie N) :
    Form.symbol G ks v Xs = ∑' x : Dir × (Fin m → Link ℤ),
      ((G (fx x) Xs : ℝ) : ℂ) * (v 0 x.1 * ∏ s, v s.succ (x.2 s).2) *
        ∏ s, ewave (ks s) (x.2 s).1 := by
  unfold Form.symbol
  rw [← (symEquiv m).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp [symEquiv, fx, Fin.prod_univ_succ]

theorem summable_curl_series {l : ℕ} (i : Fin l) (J : Kern) (𝓕 : PForm N l) {M W : ℝ≥0∞}
    (hM : ∀ p f, ENNReal.ofReal |Cj J p f| ≤ M) (hMt : M ≠ ⊤)
    (hW : ∀ p, ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ W) (hWt : W ≠ ⊤)
    (fs : Fin l → Link ℤ) (h1 : ∑' p, ENNReal.ofReal |Cj J p (fs i)| ≠ ⊤) :
    Summable fun ps => ‖(∏ s, Cj J (ps s) (fs s)) • 𝓕 ps‖ := by
  refine summable_of_tsum_ofReal_ne_top _ (fun _ => ContinuousMultilinearMap.opNorm_nonneg _) ?_
  refine ne_top_of_le_ne_top (b := M ^ (Finset.univ.erase i).card *
    ((∑' p, ENNReal.ofReal |Cj J p (fs i)|) * W)) (by finiteness) ?_
  refine le_trans (le_of_eq (tsum_congr fun ps => ?_))
    (tsum_prod_F_le i 𝓕 (fun s p => ENNReal.ofReal |Cj J p (fs s)|) (fun s p => hM p (fs s)) hW)
  rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _), Lib.Series.coe_nnnorm_real',
    Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]

/-- `J^*F(fs)[X] = Σ_ps ∏_s Cj(p_s,f_s) 𝓕(ps)[X]`. -/
theorem eval_pull {l : ℕ} {J : Kern} {F : Form N l} {𝓕 : PForm N l} (hF : PForm.Factorises F 𝓕)
    (fs : Fin l → Link ℤ) (hsum : Summable fun x : (Fin l → Link ℤ) × (Fin l → Plaq ℤ) =>
      ‖(∏ s, J (x.1 s) (fs s) * cc (x.2 s) (x.1 s)) • 𝓕 x.2‖)
    (hs : Summable fun ps => ‖(∏ s, Cj J (ps s) (fs s)) • 𝓕 ps‖) (Xs : Fin l → Lie N) :
    formPullK J F fs Xs = ∑' ps, (∏ s, Cj J (ps s) (fs s)) * 𝓕 ps Xs := by
  rw [pull_curl hF fs hsum, ContinuousMultilinearMap.tsum_eval
    (Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) hs)]
  rfl

/-- `Σ_x ∏_s g_s((0,d) :: w)_s = (Σ_d g_0(0,d)) ∏_s Σ_e g_{s+1}(e)`. -/
theorem tsum_x_prod {m : ℕ} (g : Fin (m + 1) → Link ℤ → ℝ≥0∞) :
    ∑' x : Dir × (Fin m → Link ℤ), ∏ s, g s (fx x s) =
      (∑' d : Dir, g 0 ((0 : Pt ℤ), d)) * ∏ s : Fin m, ∑' e, g s.succ e := by
  rw [ENNReal.tsum_prod' (f := fun x : Dir × (Fin m → Link ℤ) => ∏ s, g s (fx x s)),
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun d => ?_
  simp_rw [Fin.prod_univ_succ, fx_zero, fx_succ]
  rw [ENNReal.tsum_mul_left, Lib.Series.tsum_pi_prod m (fun s e => g s.succ e)]

/-- The terms of the double series of the symbol. -/
@[expose] def aT {m : ℕ} (J : Kern) (𝓕 : PForm N (m + 1)) (ks : Fin m → Dir → ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N) (x : Dir × (Fin m → Link ℤ))
    (ps : Fin (m + 1) → Plaq ℤ) : ℂ :=
  (((∏ s, Cj J (ps s) (fx x s)) * 𝓕 ps Xs : ℝ) : ℂ) *
    (v 0 x.1 * ∏ s, v s.succ (x.2 s).2) * ∏ s, ewave (ks s) (x.2 s).1

theorem norm_aT_le {m : ℕ} (J : Kern) (𝓕 : PForm N (m + 1)) (ks : Fin m → Dir → ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N) (x : Dir × (Fin m → Link ℤ))
    (ps : Fin (m + 1) → Plaq ℤ) :
    ENNReal.ofReal ‖aT J 𝓕 ks v Xs x ps‖ ≤
      (∏ s, ENNReal.ofReal |Cj J (ps s) (fx x s)|) * ‖𝓕 ps‖₊ *
        ENNReal.ofReal ((∏ s, ‖Xs s‖) * ∏ s, ‖v s‖) := by
  have hX := (𝓕 ps).le_opNorm Xs
  have hv : ‖v 0 x.1 * ∏ s, v s.succ (x.2 s).2‖ ≤ ∏ s, ‖v s‖ := by
    rw [Fin.prod_univ_succ, norm_mul, norm_prod]
    exact mul_le_mul (norm_le_pi_norm (v 0) _)
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun s _ => norm_le_pi_norm (v s.succ) _)
      (by positivity) (norm_nonneg _)
  have he : ‖∏ s, ewave (ks s) (x.2 s).1‖ = 1 := by
    rw [norm_prod]; simp [norm_ewave]
  unfold aT
  rw [norm_mul, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, Finset.abs_prod,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _), ← Lib.Series.coe_nnnorm_real',
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ ∏ s, |Cj J (ps s) (fx x s)| := by positivity
  calc (∏ s, |Cj J (ps s) (fx x s)|) * |(𝓕 ps) Xs| *
        ‖v 0 x.1 * ∏ s, v s.succ (x.2 s).2‖
      ≤ (∏ s, |Cj J (ps s) (fx x s)|) * (‖𝓕 ps‖ * ∏ s, ‖Xs s‖) *
          ∏ s, ‖v s‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.le.trans hX
    _ = _ := by ring

theorem tsum_slot_le {l : ℕ} (i : Fin l) (𝓕 : PForm N l) (g : Plaq ℤ → ℝ≥0∞) {W : ℝ≥0∞}
    (hW : ∀ p, ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ W) :
    ∑' ps : Fin l → Plaq ℤ, g (ps i) * ‖𝓕 ps‖₊ ≤ (∑' p, g p) * W := by
  rw [tsum_plaq_fiber i, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  calc ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, g (x.1 i) * ‖𝓕 x.1‖₊
      = ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, g p * ‖𝓕 x.1‖₊ :=
        tsum_congr fun x => by rw [x.2]
    _ ≤ g p * W := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (hW p) _

theorem tsum_slot0_ne_top (J : Kern) {L1 : ℝ≥0∞}
    (hL : ∀ d : Dir, ∑' p, ENNReal.ofReal |Cj J p ((0 : Pt ℤ), d)| ≤ L1) (hLt : L1 ≠ ⊤) :
    ∑' p, ∑' d : Dir, ENNReal.ofReal |Cj J p ((0 : Pt ℤ), d)| ≠ ⊤ := by
  rw [ENNReal.tsum_comm, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun d _ => ne_top_of_le_ne_top hLt (hL d)

/-- **Absolute convergence of the double series of the symbol.** -/
theorem summable_aT {m : ℕ} (J : Kern) (𝓕 : PForm N (m + 1)) (ks : Fin m → Dir → ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N) {R L1 W : ℝ≥0∞}
    (hR : ∀ p, ∑' e, ENNReal.ofReal |Cj J p e| ≤ R) (hRt : R ≠ ⊤)
    (hL : ∀ d : Dir, ∑' p, ENNReal.ofReal |Cj J p ((0 : Pt ℤ), d)| ≤ L1) (hLt : L1 ≠ ⊤)
    (hW : ∀ p, ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ W) (hWt : W ≠ ⊤) :
    Summable fun z : (Dir × (Fin m → Link ℤ)) × (Fin (m + 1) → Plaq ℤ) =>
      ‖aT J 𝓕 ks v Xs z.1 z.2‖ := by
  refine summable_of_tsum_ofReal_ne_top _ (fun _ => norm_nonneg _) ?_
  set K := ENNReal.ofReal ((∏ s, ‖Xs s‖) * ∏ s, ‖v s‖)
  set a0 : Plaq ℤ → ℝ≥0∞ := fun p => ∑' d : Dir, ENNReal.ofReal |Cj J p ((0 : Pt ℤ), d)|
  have h0 : ∑' p, a0 p ≠ ⊤ := tsum_slot0_ne_top J hL hLt
  refine ne_top_of_le_ne_top (b := R ^ m * K * ((∑' p, a0 p) * W)) (by finiteness) ?_
  rw [ENNReal.tsum_prod' (f := fun z : (Dir × (Fin m → Link ℤ)) × (Fin (m + 1) → Plaq ℤ) =>
    ENNReal.ofReal ‖aT J 𝓕 ks v Xs z.1 z.2‖), ENNReal.tsum_comm]
  calc ∑' ps, ∑' x, ENNReal.ofReal ‖aT J 𝓕 ks v Xs x ps‖
      ≤ ∑' ps, ∑' x, (∏ s, ENNReal.ofReal |Cj J (ps s) (fx x s)|) * ‖𝓕 ps‖₊ * K :=
        ENNReal.tsum_le_tsum fun ps => ENNReal.tsum_le_tsum fun x => norm_aT_le J 𝓕 ks v Xs x ps
    _ = ∑' ps, (a0 (ps 0) * ∏ s : Fin m, ∑' e, ENNReal.ofReal |Cj J (ps s.succ) e|) * ‖𝓕 ps‖₊ * K := by
        refine tsum_congr fun ps => ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
          tsum_x_prod (fun s e => ENNReal.ofReal |Cj J (ps s) e|)]
    _ ≤ ∑' ps, (a0 (ps 0) * R ^ m) * ‖𝓕 ps‖₊ * K := by
        refine ENNReal.tsum_le_tsum fun ps => ?_
        gcongr
        calc ∏ s : Fin m, ∑' e, ENNReal.ofReal |Cj J (ps s.succ) e| ≤ ∏ _s : Fin m, R :=
              Finset.prod_le_prod' fun s _ => hR _
          _ = R ^ m := by simp
    _ = R ^ m * K * ∑' ps : Fin (m + 1) → Plaq ℤ, a0 (ps 0) * ‖𝓕 ps‖₊ := by
        rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun ps => ?_; ring
    _ ≤ R ^ m * K * ((∑' p, a0 p) * W) := mul_le_mul_right (tsum_slot_le 0 𝓕 a0 hW) _

/-- `u₀(p) = Σ_d curl(J1_{(0,d)})(p) v₀(d)`. -/
@[expose] def u0 (J : Kern) (v0 : Dir → ℂ) (p : Plaq ℤ) : ℂ := ∑ d, (Cj J p ((0 : Pt ℤ), d) : ℂ) * v0 d

/-- `U(p) = Σ_e curl(J1_e)(p) w(e_dir) e^{ik·e_pt}`. -/
@[expose] def Uw (J : Kern) (k : Dir → ℝ) (w : Dir → ℂ) (p : Plaq ℤ) : ℂ :=
  ∑' e : Link ℤ, (Cj J p e : ℂ) * w e.2 * ewave k e.1

/-- The summand `𝓕(ps)[X] u₀(p₀) ∏ U_s(p_s)`. -/
@[expose] def Hs {m : ℕ} (J : Kern) (𝓕 : PForm N (m + 1)) (ks : Fin m → Dir → ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N) (ps : Fin (m + 1) → Plaq ℤ) : ℂ :=
  ((𝓕 ps Xs : ℝ) : ℂ) * u0 J (v 0) (ps 0) * ∏ s, Uw J (ks s) (v s.succ) (ps s.succ)

theorem aT_eq {m : ℕ} (J : Kern) (𝓕 : PForm N (m + 1)) (ks : Fin m → Dir → ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N) (x : Dir × (Fin m → Link ℤ))
    (ps : Fin (m + 1) → Plaq ℤ) :
    aT J 𝓕 ks v Xs x ps = ((𝓕 ps Xs : ℝ) : ℂ) * (((Cj J (ps 0) ((0 : Pt ℤ), x.1) : ℂ) * v 0 x.1) *
      ∏ s, (Cj J (ps s.succ) (x.2 s) : ℂ) * v s.succ (x.2 s).2 * ewave (ks s) (x.2 s).1) := by
  unfold aT
  rw [Fin.prod_univ_succ]
  simp only [fx_zero, fx_succ]
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem summable_Uw_term {J : Kern} {p : Plaq ℤ} (hs : Summable fun e => |Cj J p e|) (k : Dir → ℝ)
    (w : Dir → ℂ) : Summable fun e : Link ℤ => ‖(Cj J p e : ℂ) * w e.2 * ewave k e.1‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_) (hs.mul_right ‖w‖)
  rw [norm_mul, norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w _) (abs_nonneg _)

/-- The inner sum over the links: `Σ_x a(x,ps) = Hs(ps)`. -/
theorem tsum_aT {m : ℕ} (J : Kern) (𝓕 : PForm N (m + 1)) (ks : Fin m → Dir → ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N)
    (hs : ∀ p, Summable fun e => |Cj J p e|) (ps : Fin (m + 1) → Plaq ℤ) :
    ∑' x, aT J 𝓕 ks v Xs x ps = Hs J 𝓕 ks v Xs ps := by
  simp_rw [aT_eq]
  rw [tsum_mul_left]
  set b : Fin m → Link ℤ → ℂ := fun s e =>
    (Cj J (ps s.succ) e : ℂ) * v s.succ e.2 * ewave (ks s) e.1
  obtain ⟨hg, hprod⟩ := pi_prod_tsum m b fun s => summable_Uw_term (hs _) _ _
  have h := tsum_mul_tsum_of_summable_norm (f := fun d : Dir => (Cj J (ps 0) ((0 : Pt ℤ), d) : ℂ) * v 0 d)
    (g := fun w : Fin m → Link ℤ => ∏ s, b s (w s)) (Summable.of_finite) hg
  rw [← h, hprod, tsum_fintype]
  unfold Hs u0 Uw
  ring

theorem summable_Hs {m : ℕ} (J : Kern) (𝓕 : PForm N (m + 1)) (ks : Fin m → Dir → ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N)
    (hs : ∀ p, Summable fun e => |Cj J p e|)
    (hS : Summable fun z : (Dir × (Fin m → Link ℤ)) × (Fin (m + 1) → Plaq ℤ) =>
      ‖aT J 𝓕 ks v Xs z.1 z.2‖) :
    Summable fun ps => ‖Hs J 𝓕 ks v Xs ps‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ps => ?_) hS.prod_symm.prod
  rw [← tsum_aT J 𝓕 ks v Xs hs ps]
  exact norm_tsum_le_tsum_norm (hS.comp_injective (i := fun x => (x, ps))
    fun _ _ h => (Prod.mk.inj h).1)

/-- **The symbol of `J^*F` through `𝓕`.** -/
theorem symbol_eq_Hs {m : ℕ} {J : Kern} {F : Form N (m + 1)} {𝓕 : PForm N (m + 1)}
    (hF : PForm.Factorises F 𝓕) (ks : Fin m → Dir → ℝ) (v : Fin (m + 1) → Dir → ℂ)
    (Xs : Fin (m + 1) → Lie N)
    (hsumJ : ∀ fs : Fin (m + 1) → Link ℤ, Summable fun x : (Fin (m + 1) → Link ℤ) ×
      (Fin (m + 1) → Plaq ℤ) => ‖(∏ s, J (x.1 s) (fs s) * cc (x.2 s) (x.1 s)) • 𝓕 x.2‖)
    {M R L1 W : ℝ≥0∞} (hM : ∀ p f, ENNReal.ofReal |Cj J p f| ≤ M) (hMt : M ≠ ⊤)
    (hR : ∀ p, ∑' e, ENNReal.ofReal |Cj J p e| ≤ R) (hRt : R ≠ ⊤)
    (hL : ∀ d : Dir, ∑' p, ENNReal.ofReal |Cj J p ((0 : Pt ℤ), d)| ≤ L1) (hLt : L1 ≠ ⊤)
    (hW : ∀ p, ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ W) (hWt : W ≠ ⊤) :
    Form.symbol (formPullK J F) ks v Xs = ∑' ps, Hs J 𝓕 ks v Xs ps := by
  have hs : ∀ p, Summable fun e => |Cj J p e| := fun p =>
    summable_of_tsum_ofReal_ne_top _ (fun _ => abs_nonneg _) (ne_top_of_le_ne_top hRt (hR p))
  have hS := summable_aT J 𝓕 ks v Xs hR hRt hL hLt hW hWt
  rw [symbol_reindex]
  have hA : ∀ x : Dir × (Fin m → Link ℤ), ((formPullK J F (fx x) Xs : ℝ) : ℂ) *
      (v 0 x.1 * ∏ s, v s.succ (x.2 s).2) * ∏ s, ewave (ks s) (x.2 s).1 =
        ∑' ps, aT J 𝓕 ks v Xs x ps := by
    intro x
    rw [eval_pull hF (fx x) (hsumJ _) (summable_curl_series 0 J 𝓕 hM hMt hW hWt (fx x)
      (ne_top_of_le_ne_top hLt (hL x.1))) Xs, Complex.ofReal_tsum, ← tsum_mul_right,
      ← tsum_mul_right]
    rfl
  rw [tsum_congr hA, ← (Summable.of_norm hS : Summable (Function.uncurry (aT J 𝓕 ks v Xs))).tsum_comm]
  exact tsum_congr fun ps => tsum_aT J 𝓕 ks v Xs hs ps

end YMFlow.M2.Proofs.ScalingAll
