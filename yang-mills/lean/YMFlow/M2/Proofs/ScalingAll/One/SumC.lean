module

public import YMFlow.M2.Proofs.ScalingAll.One.PullC
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series01

/-!
# Part (i) of l.scaling: absolute convergence of the series through `𝓕`
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

attribute [local instance] Lib.Resolvent.normSMulCML

theorem links_injective (o : Lib.OneStep.PI) (k : Fin 4) :
    Function.Injective fun x : Pt ℤ => Plaq.links ((x, o) : Plaq ℤ) k := by
  intro x x' h
  have := congrArg Prod.fst h
  fin_cases k <;> simpa [Plaq.links] using this

/-- `Σ_p g(p_k) ≤ 6 Σ_e g(e)`: each link is the `k`-th link of one plaquette of each orientation. -/
theorem tsum_plaq_links (g : Link ℤ → ℝ≥0∞) (k : Fin 4) :
    ∑' p : Plaq ℤ, g (p.links k) ≤ (Fintype.card Lib.OneStep.PI : ℝ≥0∞) * ∑' e, g e := by
  rw [ENNReal.tsum_prod' (f := fun p : Pt ℤ × Lib.OneStep.PI => g (Plaq.links p k)), ENNReal.tsum_comm,
    tsum_fintype]
  calc ∑ o : Lib.OneStep.PI, ∑' x : Pt ℤ, g (Plaq.links ((x, o) : Plaq ℤ) k) ≤ ∑ _o : Lib.OneStep.PI, ∑' e, g e :=
        Finset.sum_le_sum fun o _ => ENNReal.tsum_comp_le_tsum_of_injective (links_injective o k) g
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem abs_cc_le (p : Plaq ℤ) (e : Link ℤ) :
    |cc p e| ≤ ∑ k : Fin 4, if p.links k = e then (1 : ℝ) else 0 := by
  unfold cc curl unitField
  simp only [Fin.sum_univ_four, Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply]
  refine (abs_four_le _ _ _ _).trans (le_of_eq ?_)
  congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> split_ifs <;> simp_all [eq_comm]

/-- `Σ_e |J(e,f)||cc(p,e)| ≤ Σ_k |J(p_k, f)|`. -/
theorem tsum_J_cc_le (J : Kern) (p : Plaq ℤ) (f : Link ℤ) :
    ∑' e, ENNReal.ofReal (|J e f| * |cc p e|) ≤ ∑ k : Fin 4, ENNReal.ofReal |J (p.links k) f| := by
  have h1 : ∀ e, ENNReal.ofReal (|J e f| * |cc p e|) ≤
      ∑ k : Fin 4, if p.links k = e then ENNReal.ofReal |J (p.links k) f| else 0 := by
    intro e
    calc ENNReal.ofReal (|J e f| * |cc p e|)
        ≤ ENNReal.ofReal (|J e f| * ∑ k : Fin 4, if p.links k = e then (1 : ℝ) else 0) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_cc_le p e) (abs_nonneg _))
      _ = ∑ k : Fin 4, if p.links k = e then ENNReal.ofReal |J (p.links k) f| else 0 := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h
          · rw [h, mul_one]
          · simp
  refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (fun b : Link ℤ => if p.links k = b then ENNReal.ofReal |J (p.links k) f| else 0) =
      fun b => if b = p.links k then ENNReal.ofReal |J (p.links k) f| else 0 :=
    funext fun b => by simp only [eq_comm]
  rw [e, tsum_ite_eq]

theorem tsum_plaq_fiber {l : ℕ} (i : Fin l) (h : (Fin l → Plaq ℤ) → ℝ≥0∞) :
    ∑' ps, h ps = ∑' p, ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, h x.1 := by
  rw [← (Equiv.sigmaFiberEquiv fun ps : Fin l → Plaq ℤ => ps i).tsum_eq, ENNReal.tsum_sigma']
  rfl

/-- `Σ_ps ∏_s a_s(p_s) |𝓕(ps)| < ∞` for `a_s ≤ M` and `Σ_p a_i(p) < ∞`. -/
theorem tsum_prod_F_ne_top {l : ℕ} (i : Fin l) (𝓕 : PForm N l) (a : Fin l → Plaq ℤ → ℝ≥0∞)
    {M W : ℝ≥0∞} (hM : ∀ s p, a s p ≤ M) (hMt : M ≠ ⊤) (h0 : ∑' p, a i p ≠ ⊤)
    (hW : ∀ p, ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ W) (hWt : W ≠ ⊤) :
    ∑' ps, (∏ s, a s (ps s)) * (‖𝓕 ps‖₊ : ℝ≥0∞) ≠ ⊤ := by
  have h1 : ∀ ps : Fin l → Plaq ℤ, (∏ s, a s (ps s)) * (‖𝓕 ps‖₊ : ℝ≥0∞) ≤
      M ^ (Finset.univ.erase i).card * (a i (ps i) * ‖𝓕 ps‖₊) := by
    intro ps
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    calc a i (ps i) * (∏ t ∈ Finset.univ.erase i, a t (ps t)) * ‖𝓕 ps‖₊
        ≤ a i (ps i) * (∏ t ∈ Finset.univ.erase i, M) * ‖𝓕 ps‖₊ := by
          gcongr with t ht; exact hM _ _
      _ = _ := by rw [Finset.prod_const]; ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  rw [ENNReal.tsum_mul_left, tsum_plaq_fiber i]
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top hMt) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top h0 hWt) ?_)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  calc ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, a i (x.1 i) * ‖𝓕 x.1‖₊
      = ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, a i p * ‖𝓕 x.1‖₊ :=
        tsum_congr fun x => by rw [x.2]
    _ ≤ a i p * W := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (hW p) _

/-- **Absolute convergence of the double series** over `(e_s)`, `(p_s)`. -/
theorem hsum_of {l : ℕ} (i : Fin l) (J : Kern) (𝓕 : PForm N l) {M W : ℝ≥0∞}
    (hM : ∀ e f, ENNReal.ofReal |J e f| ≤ M) (hMt : M ≠ ⊤)
    (hcol : ∀ f, ∑' e, ENNReal.ofReal |J e f| ≠ ⊤)
    (hW : ∀ p, ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ W) (hWt : W ≠ ⊤)
    (fs : Fin l → Link ℤ) :
    Summable fun x : (Fin l → Link ℤ) × (Fin l → Plaq ℤ) =>
      ‖(∏ s, J (x.1 s) (fs s) * cc (x.2 s) (x.1 s)) • 𝓕 x.2‖ := by
  refine summable_of_tsum_ofReal_ne_top _ (fun x => ContinuousMultilinearMap.opNorm_nonneg _) ?_
  have e : ∀ x : (Fin l → Link ℤ) × (Fin l → Plaq ℤ),
      ENNReal.ofReal ‖(∏ s, J (x.1 s) (fs s) * cc (x.2 s) (x.1 s)) • 𝓕 x.2‖ =
        (∏ s, ENNReal.ofReal (|J (x.1 s) (fs s)| * |cc (x.2 s) (x.1 s)|)) * ‖𝓕 x.2‖₊ := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _), Lib.Series.coe_nnnorm_real',
      Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
    simp only [abs_mul]
  rw [tsum_congr e, ENNReal.tsum_prod' (f := fun x : (Fin l → Link ℤ) × (Fin l → Plaq ℤ) =>
    (∏ s, ENNReal.ofReal (|J (x.1 s) (fs s)| * |cc (x.2 s) (x.1 s)|)) * ‖𝓕 x.2‖₊), ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right]
  have e2 : ∀ ps : Fin l → Plaq ℤ, ∑' es : Fin l → Link ℤ,
      ∏ s, ENNReal.ofReal (|J (es s) (fs s)| * |cc (ps s) (es s)|) =
        ∏ s, ∑' e, ENNReal.ofReal (|J e (fs s)| * |cc (ps s) e|) := fun ps =>
    Lib.Series.tsum_pi_prod l (fun s e => ENNReal.ofReal (|J e (fs s)| * |cc (ps s) e|))
  simp_rw [e2]
  set a : Fin l → Plaq ℤ → ℝ≥0∞ := fun s p => ∑ k : Fin 4, ENNReal.ofReal |J (p.links k) (fs s)|
  have h1 : ∀ ps : Fin l → Plaq ℤ, (∏ s, ∑' e, ENNReal.ofReal (|J e (fs s)| * |cc (ps s) e|)) *
      (‖𝓕 ps‖₊ : ℝ≥0∞) ≤ (∏ s, a s (ps s)) * ‖𝓕 ps‖₊ := fun ps => by
    gcongr with s
    exact tsum_J_cc_le J (ps s) (fs s)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  refine tsum_prod_F_ne_top i 𝓕 a (M := 4 * M) (fun s p => ?_) (by finiteness) ?_ hW hWt
  · calc a s p ≤ ∑ _k : Fin 4, M := Finset.sum_le_sum fun k _ => hM _ _
      _ = 4 * M := by simp
  · simp only [a]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine ENNReal.sum_ne_top.2 fun k _ => ne_top_of_le_ne_top ?_
      (tsum_plaq_links (fun e => ENNReal.ofReal |J e (fs i)|) k)
    exact ENNReal.mul_ne_top (by simp) (hcol (fs i))

end YMFlow.M2.Proofs.ScalingAll
