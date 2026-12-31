module

public import YMFlow.M2.Proofs.ScalingAll.Kernel
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series01

/-!
# l.scaling, Step 1: the norm (e.formnorm) of forms pulled back by kernels

For coarse links `f_s` at the scale `L` (`L f` is `coarseZ L f`) and fine links `e_s`,
`diam{f_s} ≤ diam{e_s} + Σ_s ρ(e_s,f_s)` with `ρ(e,f) = |e - Lf|/L`. If `‖G(f)‖ ≤ Σ_s Σ_e Π_t |K_{s,t}(e_t,f_t)| ‖F(e)‖`
and the weighted row and column sums of `K_{s,t}` (weight `e^{νρ}`) are at most `B_{s,t}`, then
`‖G‖_ν ≤ (Σ_s Π_t B_{s,t}) ‖F‖_ν`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- `ρ(e,f) = |e - Lf| / L`. -/
def rho (L : ℕ) (e f : Link ℤ) : ℝ := (pdist e.1 (coarseZ L f.1) : ℝ) / L

theorem rho_nonneg (L : ℕ) (e f : Link ℤ) : 0 ≤ rho L e f := by
  unfold rho; positivity

theorem pdist_coarse_le (L : ℕ) (hL : 1 ≤ L) (x y : Pt ℤ) (e e' : Pt ℤ) :
    (pdist x y : ℝ) ≤ pdist e e' / L + (pdist e (coarseZ L x) : ℝ) / L + (pdist e' (coarseZ L y) : ℝ) / L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := Lib.OneStep.pdist_coarse_ge L x y
  have h2 := Lib.LatticeSym.pdist_triangle (coarseZ L x) e (coarseZ L y)
  have h3 := Lib.LatticeSym.pdist_triangle e e' (coarseZ L y)
  have h4 := Lib.LatticeSym.pdist_comm' (coarseZ L x) e
  have h5 : L * pdist x y ≤ pdist e (coarseZ L x) + (pdist e e' + pdist e' (coarseZ L y)) := by
    omega
  have h6 : (L : ℝ) * pdist x y ≤ pdist e (coarseZ L x) + (pdist e e' + pdist e' (coarseZ L y)) := by
    exact_mod_cast h5
  rw [← add_div, ← add_div, le_div_iff₀ hL0]
  linarith

theorem tupleDiam_coarse_le {l : ℕ} (L : ℕ) (hL : 1 ≤ L) (es fs : Fin l → Link ℤ) :
    (tupleDiam fs : ℝ) ≤ tupleDiam es + ∑ t, rho L (es t) (fs t) := by
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd0 : (0 : ℝ) ≤ tupleDiam es := Nat.cast_nonneg _
  have hs0 : 0 ≤ ∑ t, rho L (es t) (fs t) := Finset.sum_nonneg fun t _ => rho_nonneg L _ _
  have key : ∀ t u : Fin l, (ldist (fs t) (fs u) : ℝ) ≤ tupleDiam es + ∑ t, rho L (es t) (fs t) := by
    intro t u
    by_cases htu : t = u
    · subst htu
      have : ldist (fs t) (fs t) = 0 := by simp [ldist, pdist, CoordAbs.cabs]
      rw [this, Nat.cast_zero]; positivity
    · have hdiam : (ldist (es t) (es u) : ℝ) ≤ tupleDiam es := by
        exact_mod_cast Finset.le_sup (f := fun st : Fin l × Fin l => ldist (es st.1) (es st.2))
          (Finset.mem_univ (t, u))
      have h1 : (pdist (fs t).1 (fs u).1 : ℝ) ≤
          pdist (es t).1 (es u).1 / L + rho L (es t) (fs t) + rho L (es u) (fs u) :=
        pdist_coarse_le L hL (fs t).1 (fs u).1 (es t).1 (es u).1
      have h2 : (pdist (es t).1 (es u).1 : ℝ) / L ≤ pdist (es t).1 (es u).1 :=
        div_le_self (Nat.cast_nonneg _) hL0
      have h3 : rho L (es t) (fs t) + rho L (es u) (fs u) ≤ ∑ v, rho L (es v) (fs v) := by
        calc rho L (es t) (fs t) + rho L (es u) (fs u) = ∑ v ∈ {t, u}, rho L (es v) (fs v) :=
              (Finset.sum_pair (f := fun v => rho L (es v) (fs v)) htu).symm
          _ ≤ ∑ v, rho L (es v) (fs v) := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun v _ _ => rho_nonneg L _ _
      simp only [ldist] at hdiam ⊢
      linarith
  unfold tupleDiam
  exact Lib.Resolvent.cast_sup_le _ _ _ (by positivity) fun st _ => key st.1 st.2

/-- A sum over all tuples of a function of one coordinate, split by the value of that coordinate. -/
theorem tsum_fiber {l : ℕ} (i : Fin l) (h : (Fin l → Link ℤ) → ℝ≥0∞) :
    ∑' es, h es = ∑' e, ∑' x : {es : Fin l → Link ℤ // es i = e}, h x.1 := by
  rw [← (Equiv.sigmaFiberEquiv fun es : Fin l → Link ℤ => es i).tsum_eq, ENNReal.tsum_sigma']
  rfl

/-- The weighted entry `|K(e,f)| e^{νρ(e,f)}`. -/
def wk (L : ℕ) (ν : ℝ) (K : Kern) (e f : Link ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (|K e f| * Real.exp (ν * rho L e f))

theorem exp_diam_le {l : ℕ} (L : ℕ) (hL : 1 ≤ L) {ν : ℝ} (hν : 0 ≤ ν) (es fs : Fin l → Link ℤ) :
    ENNReal.ofReal (Real.exp (ν * tupleDiam fs)) ≤
      ENNReal.ofReal (Real.exp (ν * tupleDiam es)) *
        ∏ t, ENNReal.ofReal (Real.exp (ν * rho L (es t) (fs t))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (tupleDiam_coarse_le L hL es fs) hν

theorem fiberD_le {N l : ℕ} (F : Form N l) (ν : ℝ) (i : Fin l) (e : Link ℤ) :
    ∑' x : {es : Fin l → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (ν * tupleDiam x.1)) * (‖F x.1‖₊ : ℝ≥0∞) ≤ F.wnorm ν := by
  unfold Form.wnorm
  exact le_trans (le_iSup (fun i => ∑' es : {es : Fin l → Link ℤ // es i = e},
    ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) i)
    (le_iSup (fun e => ⨆ i : Fin l, ∑' es : {es : Fin l → Link ℤ // es i = e},
    ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e)

/-- The pointwise majorant of `wnorm_le_of_major`. -/
theorem major_pt {N l : ℕ} (L : ℕ) (hL : 1 ≤ L) {ν : ℝ} (hν : 0 ≤ ν) {σ : Type}
    (S : Finset σ) (Ks : σ → Fin l → Kern) (F G : Form N l)
    (hG : ∀ fs, (‖G fs‖₊ : ℝ≥0∞) ≤
      ∑ s ∈ S, ∑' es, (∏ t, ENNReal.ofReal |Ks s t (es t) (fs t)|) * ‖F es‖₊)
    (fs : Fin l → Link ℤ) :
    ENNReal.ofReal (Real.exp (ν * tupleDiam fs)) * (‖G fs‖₊ : ℝ≥0∞) ≤
      ∑ s ∈ S, ∑' es, (ENNReal.ofReal (Real.exp (ν * tupleDiam es)) * (‖F es‖₊ : ℝ≥0∞)) *
        ∏ t, wk L ν (Ks s t) (es t) (fs t) := by
  refine (mul_le_mul_right (hG fs) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es => ?_
  have h1 := exp_diam_le L hL hν es fs
  calc ENNReal.ofReal (Real.exp (ν * tupleDiam fs)) *
        ((∏ t, ENNReal.ofReal |Ks s t (es t) (fs t)|) * (‖F es‖₊ : ℝ≥0∞))
      ≤ (ENNReal.ofReal (Real.exp (ν * tupleDiam es)) *
        ∏ t, ENNReal.ofReal (Real.exp (ν * rho L (es t) (fs t)))) *
        ((∏ t, ENNReal.ofReal |Ks s t (es t) (fs t)|) * (‖F es‖₊ : ℝ≥0∞)) :=
        mul_le_mul_left h1 _
    _ = (ENNReal.ofReal (Real.exp (ν * tupleDiam es)) * (‖F es‖₊ : ℝ≥0∞)) *
          ∏ t, wk L ν (Ks s t) (es t) (fs t) := by
        simp only [wk]
        simp_rw [ENNReal.ofReal_mul (abs_nonneg _), Finset.prod_mul_distrib]
        ring

/-- The slot `i` of `wnorm_le_of_major` is fixed. -/
theorem major_slot {l : ℕ} (L : ℕ) (ν : ℝ) {σ : Type} (Ks : σ → Fin l → Kern) (B : σ → Fin l → ℝ≥0∞)
    (hrow : ∀ s t e, ∑' f, wk L ν (Ks s t) e f ≤ B s t) (i : Fin l) (f : Link ℤ) (s : σ)
    (es : Fin l → Link ℤ) :
    ∑' fs : Fin l → Link ℤ, Set.indicator {fs | fs i = f}
      (fun fs => ∏ t, wk L ν (Ks s t) (es t) (fs t)) fs ≤
      wk L ν (Ks s i) (es i) f * ∏ t ∈ Finset.univ.erase i, B s t := by
  classical
  set V : Fin l → Link ℤ → ℝ≥0∞ := fun t f' =>
    if t = i then (if f' = f then wk L ν (Ks s t) (es t) f' else 0) else wk L ν (Ks s t) (es t) f'
  have hV : ∀ fs : Fin l → Link ℤ, Set.indicator {fs | fs i = f}
      (fun fs => ∏ t, wk L ν (Ks s t) (es t) (fs t)) fs = ∏ t, V t (fs t) := by
    intro fs
    by_cases hfs : fs i = f
    · rw [Set.indicator_of_mem (by simpa using hfs)]
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases ht : t = i
      · subst ht; simp [V, hfs]
      · simp [V, ht]
    · rw [Set.indicator_of_notMem (by simpa using hfs)]
      refine (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [V, hfs])).symm
  simp_rw [hV]
  rw [Lib.Series.tsum_pi_prod l V, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  refine mul_le_mul' (le_of_eq ?_) (Finset.prod_le_prod' fun t ht => ?_)
  · simp only [V, if_true]
    rw [tsum_ite_eq]
  · have hti : t ≠ i := Finset.ne_of_mem_erase ht
    simp only [V, hti, if_false]
    exact hrow s t (es t)

/-- Exchange of the sums in `wnorm_le_of_major`. -/
theorem major_swap {l : ℕ} {σ : Type} (S : Finset σ) (i : Fin l) (f : Link ℤ)
    (D : (Fin l → Link ℤ) → ℝ≥0∞) (P : σ → (Fin l → Link ℤ) → (Fin l → Link ℤ) → ℝ≥0∞) :
    ∑' fs : Fin l → Link ℤ, Set.indicator {fs | fs i = f}
      (fun fs => ∑ s ∈ S, ∑' es, D es * P s es fs) fs =
      ∑ s ∈ S, ∑' es, D es * ∑' fs : Fin l → Link ℤ, Set.indicator {fs | fs i = f}
        (fun fs => P s es fs) fs := by
  have : ∀ fs : Fin l → Link ℤ, Set.indicator {fs | fs i = f}
      (fun fs => ∑ s ∈ S, ∑' es, D es * P s es fs) fs =
      ∑ s ∈ S, ∑' es, D es * Set.indicator {fs | fs i = f}
        (fun fs => P s es fs) fs := by
    intro fs
    by_cases hfs : fs ∈ {fs : Fin l → Link ℤ | fs i = f}
    · simp only [Set.indicator_of_mem hfs]
    · simp only [Set.indicator_of_notMem hfs, mul_zero, tsum_zero, Finset.sum_const_zero]
  simp_rw [this]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun es => ?_
  rw [ENNReal.tsum_mul_left]

/-- The norm of a form majorised by pulled back forms. -/
theorem wnorm_le_of_major {N l : ℕ} (L : ℕ) (hL : 1 ≤ L) {ν : ℝ} (hν : 0 ≤ ν) {σ : Type}
    (S : Finset σ) (Ks : σ → Fin l → Kern) (B : σ → Fin l → ℝ≥0∞)
    (hrow : ∀ s t e, ∑' f, wk L ν (Ks s t) e f ≤ B s t)
    (hcol : ∀ s t f, ∑' e, wk L ν (Ks s t) e f ≤ B s t)
    (F G : Form N l)
    (hG : ∀ fs, (‖G fs‖₊ : ℝ≥0∞) ≤
      ∑ s ∈ S, ∑' es, (∏ t, ENNReal.ofReal |Ks s t (es t) (fs t)|) * ‖F es‖₊) :
    G.wnorm ν ≤ (∑ s ∈ S, ∏ t, B s t) * F.wnorm ν := by
  classical
  set D : (Fin l → Link ℤ) → ℝ≥0∞ := fun es =>
    ENNReal.ofReal (Real.exp (ν * tupleDiam es)) * (‖F es‖₊ : ℝ≥0∞) with hD
  have hDle : ∀ (i : Fin l) (e : Link ℤ),
      ∑' x : {es : Fin l → Link ℤ // es i = e}, D x.1 ≤ F.wnorm ν := fun i e => fiberD_le F ν i e
  unfold Form.wnorm
  refine iSup_le fun f => iSup_le fun i => ?_
  have hpt : ∀ fs : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleDiam fs)) * (‖G fs‖₊ : ℝ≥0∞) ≤
      ∑ s ∈ S, ∑' es, D es * ∏ t, wk L ν (Ks s t) (es t) (fs t) := major_pt L hL hν S Ks F G hG
  have hslot := major_slot L ν Ks B hrow i f
  calc ∑' fs : {fs : Fin l → Link ℤ // fs i = f},
        ENNReal.ofReal (Real.exp (ν * tupleDiam fs.1)) * (‖G fs.1‖₊ : ℝ≥0∞)
      = ∑' fs : Fin l → Link ℤ, Set.indicator {fs | fs i = f}
          (fun fs => ENNReal.ofReal (Real.exp (ν * tupleDiam fs)) * (‖G fs‖₊ : ℝ≥0∞)) fs :=
        tsum_subtype {fs : Fin l → Link ℤ | fs i = f}
          (fun fs => ENNReal.ofReal (Real.exp (ν * tupleDiam fs)) * (‖G fs‖₊ : ℝ≥0∞))
    _ ≤ ∑' fs : Fin l → Link ℤ, Set.indicator {fs | fs i = f}
          (fun fs => ∑ s ∈ S, ∑' es, D es * ∏ t, wk L ν (Ks s t) (es t) (fs t)) fs :=
        ENNReal.tsum_le_tsum fun fs => Set.indicator_le_indicator (hpt fs)
    _ = ∑ s ∈ S, ∑' es, D es * ∑' fs : Fin l → Link ℤ, Set.indicator {fs | fs i = f}
          (fun fs => ∏ t, wk L ν (Ks s t) (es t) (fs t)) fs := by
        exact major_swap S i f D fun s es fs => ∏ t, wk L ν (Ks s t) (es t) (fs t)
    _ ≤ ∑ s ∈ S, ∑' es, D es * (wk L ν (Ks s i) (es i) f * ∏ t ∈ Finset.univ.erase i, B s t) :=
        Finset.sum_le_sum fun s _ => ENNReal.tsum_le_tsum fun es => mul_le_mul_right (hslot s es) _
    _ = ∑ s ∈ S, (∏ t ∈ Finset.univ.erase i, B s t) *
          ∑' e, wk L ν (Ks s i) e f * ∑' x : {es : Fin l → Link ℤ // es i = e}, D x.1 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [tsum_fiber i, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        rw [x.2]
        ring
    _ ≤ ∑ s ∈ S, (∏ t ∈ Finset.univ.erase i, B s t) * (B s i * F.wnorm ν) := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_right ?_ _
        calc ∑' e, wk L ν (Ks s i) e f * ∑' x : {es : Fin l → Link ℤ // es i = e}, D x.1
            ≤ ∑' e, wk L ν (Ks s i) e f * F.wnorm ν :=
              ENNReal.tsum_le_tsum fun e => mul_le_mul_right (hDle i e) _
          _ = (∑' e, wk L ν (Ks s i) e f) * F.wnorm ν := ENNReal.tsum_mul_right
          _ ≤ B s i * F.wnorm ν := mul_le_mul_left (hcol s i f) _
    _ = (∑ s ∈ S, ∏ t, B s t) * F.wnorm ν := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        unfold Form.wnorm
        ring

end YMFlow.M2.Proofs.ScalingAll
