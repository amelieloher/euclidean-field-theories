module

public import YMFlow.M3.Proofs.FieldEnergyS.Leib
public import YMFlow.M3.Proofs.FieldEnergyS.Clause9

/-!
# l.fieldenergy, stage A3: decay of the derivatives of `𝒩` at the flat field in the labels

Along a list `l` of `n` (link, direction) pairs the derivatives at the flat field of `𝔨(τ,i)` and `(𝔨𝒟)⁻¹(φ,τ)` are
at most `K e^{-c_n|τ - i|} Π_l e^{-c_n|τ - x|}|Y|` and `K e^{-c_n|φ - τ|} Π_l e^{-c_n|φ - x|}|Y|` (`IsGaugeCondOn`,
`Ins.abs_k_dir`, `Chart.exp_diam_le`, `c_n = c/(n+1)`); by the Leibniz bound (`Leib.dD_mul_le`) those of the products
are at most `2ⁿK² e^{-a(|φ - τ| + |τ - i|)} Π_l e^{-a|φ - x|}|Y|` with `a = c_n/(n+1)`, and summed over the
target labels (`Target.summable_target`, `Clause7.clause7_gen`) those of `𝒩(φ,i)` are at most
`K' e^{-a|φ - i|/2} Π_l e^{-a|φ - x|}|Y|`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

theorem wt_nonneg (a : ℝ) (y : Pt ℤ) (x : Link ℤ × Lie N) : 0 ≤ YMFlow.Lib.Critical.wt a y x := by unfold YMFlow.Lib.Critical.wt; positivity

theorem wt_mono {a a' : ℝ} (h : a' ≤ a) (y : Pt ℤ) (x : Link ℤ × Lie N) : YMFlow.Lib.Critical.wt a y x ≤ YMFlow.Lib.Critical.wt a' y x := by
  unfold YMFlow.Lib.Critical.wt
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have : (0 : ℝ) ≤ pdist y x.1.1 := Nat.cast_nonneg _
  nlinarith

/-- Moving the point of view from `y` to `z` costs `e^{a|z - y|}`. -/
theorem wt_move {a : ℝ} (ha : 0 ≤ a) (y z : Pt ℤ) (x : Link ℤ × Lie N) :
    YMFlow.Lib.Critical.wt a y x ≤ Real.exp (a * (pdist z y : ℝ)) * YMFlow.Lib.Critical.wt a z x := by
  unfold YMFlow.Lib.Critical.wt
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have h : (pdist z x.1.1 : ℝ) ≤ pdist z y + pdist y x.1.1 := by
    exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle z y x.1.1
  nlinarith

/-- The constants of the derivatives of the kernels up to the order `n`. -/
def kc (C : ℕ → ℝ) (N n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), (Fintype.card (LieIdx N) : ℝ) ^ m * |C m|

theorem kc_nonneg (C : ℕ → ℝ) (N n : ℕ) : 0 ≤ kc C N n := Finset.sum_nonneg fun _ _ => by positivity

theorem le_kc (C : ℕ → ℝ) (N : ℕ) {m n : ℕ} (h : m ≤ n) :
    (Fintype.card (LieIdx N) : ℝ) ^ m * |C m| ≤ kc C N n :=
  Finset.single_le_sum (f := fun m => (Fintype.card (LieIdx N) : ℝ) ^ m * |C m|) (fun _ _ => by positivity)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- From the bound of `IsGaugeCondOn` (with the diameter) to the product form. -/
theorem conv_bound {n : ℕ} (hc : 0 ≤ c) (C : ℕ → ℝ) (y z : Link ℤ) (l : YMFlow.Lib.Critical.DL N) (hl : l.length ≤ n) {X : ℝ}
    (hX : |X| ≤ (Fintype.card (LieIdx N) : ℝ) ^ l.length * (C l.length *
      Real.exp (-(c * (tupleDiam (Matrix.vecCons y (Matrix.vecCons z fun r : Fin l.length => l[r.1].1)) : ℝ)))) *
      ∏ r : Fin l.length, ‖l[r.1].2‖) :
    |X| ≤ (kc C N n * Real.exp (-(c / (n + 1) * (pdist y.1 z.1 : ℝ)))) * (l.map (YMFlow.Lib.Critical.wt (c / (n + 1)) y.1)).prod := by
  set m := l.length
  have hE := exp_diam_le hc y z (fun r : Fin m => l[r.1].1)
  have hcn : c / (n + 1) ≤ c / (m + 1) :=
    div_le_div_of_nonneg_left hc (by positivity) (by exact_mod_cast Nat.succ_le_succ hl)
  have hmono : ∀ d : ℝ, 0 ≤ d → Real.exp (-(c / (m + 1) * d)) ≤ Real.exp (-(c / (n + 1) * d)) := fun d hd =>
    Real.exp_le_exp.2 (by nlinarith)
  have hP : 0 ≤ ∏ r : Fin m, ‖l[r.1].2‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hEx := Real.exp_pos (-(c * (tupleDiam (Matrix.vecCons y (Matrix.vecCons z fun r : Fin m => l[r.1].1)) : ℝ)))
  have h1 : |X| ≤ (Fintype.card (LieIdx N) : ℝ) ^ m * |C m| *
      Real.exp (-(c * (tupleDiam (Matrix.vecCons y (Matrix.vecCons z fun r : Fin m => l[r.1].1)) : ℝ))) *
      ∏ r : Fin m, ‖l[r.1].2‖ := by
    refine hX.trans (mul_le_mul_of_nonneg_right ?_ hP)
    rw [mul_assoc ((Fintype.card (LieIdx N) : ℝ) ^ m)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hEx.le) (by positivity)
  refine h1.trans ?_
  have h2 : Real.exp (-(c * (tupleDiam (Matrix.vecCons y (Matrix.vecCons z fun r : Fin m => l[r.1].1)) : ℝ))) ≤
      Real.exp (-(c / (n + 1) * (pdist y.1 z.1 : ℝ))) *
        ∏ r : Fin m, Real.exp (-(c / (n + 1) * (pdist y.1 (l[r.1].1).1 : ℝ))) := by
    refine hE.trans (mul_le_mul (hmono _ (Nat.cast_nonneg _))
      (Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun r _ => hmono _ (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le)
  have h3 : (l.map (YMFlow.Lib.Critical.wt (c / (n + 1)) y.1)).prod =
      (∏ r : Fin m, Real.exp (-(c / (n + 1) * (pdist y.1 (l[r.1].1).1 : ℝ)))) * ∏ r : Fin m, ‖l[r.1].2‖ := by
    rw [← Finset.prod_mul_distrib, ← Fin.prod_univ_fun_getElem l (YMFlow.Lib.Critical.wt (c / (n + 1)) y.1)]
    rfl
  rw [h3]
  calc (Fintype.card (LieIdx N) : ℝ) ^ m * |C m| *
        Real.exp (-(c * (tupleDiam (Matrix.vecCons y (Matrix.vecCons z fun r : Fin m => l[r.1].1)) : ℝ))) *
        ∏ r : Fin m, ‖l[r.1].2‖
      ≤ kc C N n * (Real.exp (-(c / (n + 1) * (pdist y.1 z.1 : ℝ))) *
        ∏ r : Fin m, Real.exp (-(c / (n + 1) * (pdist y.1 (l[r.1].1).1 : ℝ)))) * ∏ r : Fin m, ‖l[r.1].2‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_kc C N hl) h2 hEx.le (kc_nonneg C N n)) hP
    _ = _ := by ring

variable (hG : IsGaugeCondOn coarse tg δ c C G) (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hc : 0 < c)
include hG hN hδ hc

/-- The derivatives of `𝔨(τ,i)` at the flat field along a list. -/
theorem k_dD (n : ℕ) (τ : T) (i : FLab N) (l : YMFlow.Lib.Critical.DL N) (hl : l.length ≤ n) :
    |YMFlow.Lib.Taylor.dD (fun B => G.k (expField B) τ i) 0 l| ≤
      (kc C N n * Real.exp (-(c / (n + 1) * (pdist (tg.site τ) i.1.1 : ℝ)))) *
        (l.map (YMFlow.Lib.Critical.wt (c / (n + 1)) (tg.site τ))).prod := by
  rw [YMFlow.Lib.Critical.dD_eq_dirDeriv]
  exact conv_bound hc.le C (tg.site τ, (0 : Dir)) i.1 l hl (abs_k_dir hG hN hδ τ i _ _)

/-- The derivatives of `(𝔨𝒟)⁻¹(φ,τ)` at the flat field along a list. -/
theorem inv_dD (n : ℕ) (φ : GLab N) (τ : T) (l : YMFlow.Lib.Critical.DL N) (hl : l.length ≤ n) :
    |YMFlow.Lib.Taylor.dD (fun B => G.inv (expField B) φ τ) 0 l| ≤
      (kc C N n * Real.exp (-(c / (n + 1) * (pdist φ.1 (tg.site τ) : ℝ)))) *
        (l.map (YMFlow.Lib.Critical.wt (c / (n + 1)) φ.1)).prod := by
  rw [YMFlow.Lib.Critical.dD_eq_dirDeriv]
  exact conv_bound hc.le C (φ.1, (0 : Dir)) (tg.site τ, (0 : Dir)) l hl (abs_inv_dir hG hN hδ φ τ _ _)

/-- The derivatives of a term `(𝔨𝒟)⁻¹(φ,τ)𝔨(τ,i)` at the flat field along a list. -/
theorem term_dD (n : ℕ) (φ : GLab N) (τ : T) (i : FLab N) (l : YMFlow.Lib.Critical.DL N) (hl : l.length = n) :
    |YMFlow.Lib.Taylor.dD (fun B => G.inv (expField B) φ τ * G.k (expField B) τ i) 0 l| ≤
      2 ^ n * kc C N n ^ 2 * Real.exp (-(c / (n + 1) / (n + 1) *
        ((pdist φ.1 (tg.site τ) : ℝ) + pdist (tg.site τ) i.1.1))) *
        (l.map (YMFlow.Lib.Critical.wt (c / (n + 1) / (n + 1)) φ.1)).prod := by
  set cn := c / (n + 1) with hcn
  set a := cn / (n + 1) with ha
  have hcn0 : 0 ≤ cn := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hacn : a ≤ cn := div_le_self hcn0 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h1 : (1 : ℝ) ≤ Real.exp (a * (pdist φ.1 (tg.site τ) : ℝ)) := Real.one_le_exp (by positivity)
  have hU : ∀ p : Plaq ℤ, absSU (hol (1 : Field ℤ (SU N)) p) ≤ δ := flat_small hN hδ
  have hsF : SmoothSlicesAt n (fun B => G.inv (expField B) φ τ) 0 := by
    have := slice_inv hG hU φ τ n; simp only [YMFlow.Lib.Critical.expMul_one] at this; exact this
  have hsG : SmoothSlicesAt n (fun B => G.k (expField B) τ i) 0 := by
    have := slice_k hG hU τ i n; simp only [YMFlow.Lib.Critical.expMul_one] at this; exact this
  have h := dD_mul_le (w := YMFlow.Lib.Critical.wt a φ.1) (lam := Real.exp (a * (pdist φ.1 (tg.site τ) : ℝ)))
    (fun l' hl' => inv_dD hG hN hδ hc n φ τ l' hl') (fun l' hl' => k_dD hG hN hδ hc n τ i l' hl')
    (wt_nonneg _ _) (wt_nonneg _ _) (wt_mono hacn _) (fun x => (wt_mono hacn _ x).trans (wt_move ha0 _ _ x))
    h1 (mul_nonneg (kc_nonneg C N n) (Real.exp_pos _).le) (mul_nonneg (kc_nonneg C N n) (Real.exp_pos _).le)
    l hl (smL_of _ _ hsF l) (smL_of _ _ hsG l)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _)))
  have hd1 : (0 : ℝ) ≤ pdist φ.1 (tg.site τ) := Nat.cast_nonneg _
  have hd2 : (0 : ℝ) ≤ pdist (tg.site τ) i.1.1 := Nat.cast_nonneg _
  have e1 : Real.exp (-(cn * (pdist φ.1 (tg.site τ) : ℝ))) * Real.exp (a * (pdist φ.1 (tg.site τ) : ℝ)) ^ n =
      Real.exp (-(a * (pdist φ.1 (tg.site τ) : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have : cn = a * (n + 1) := by rw [ha]; field_simp
    rw [this]; ring
  have e2 : Real.exp (-(cn * (pdist (tg.site τ) i.1.1 : ℝ))) ≤ Real.exp (-(a * (pdist (tg.site τ) i.1.1 : ℝ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc 2 ^ n * (kc C N n * Real.exp (-(cn * (pdist φ.1 (tg.site τ) : ℝ))) *
        (kc C N n * Real.exp (-(cn * (pdist (tg.site τ) i.1.1 : ℝ)))) *
        Real.exp (a * (pdist φ.1 (tg.site τ) : ℝ)) ^ n)
      = 2 ^ n * kc C N n ^ 2 * (Real.exp (-(cn * (pdist φ.1 (tg.site τ) : ℝ))) *
        Real.exp (a * (pdist φ.1 (tg.site τ) : ℝ)) ^ n) * Real.exp (-(cn * (pdist (tg.site τ) i.1.1 : ℝ))) := by
        ring
    _ ≤ 2 ^ n * kc C N n ^ 2 * Real.exp (-(a * (pdist φ.1 (tg.site τ) : ℝ))) *
        Real.exp (-(a * (pdist (tg.site τ) i.1.1 : ℝ))) := by
        rw [e1]
        exact mul_le_mul_of_nonneg_left e2 (by have := kc_nonneg C N n; positivity)
    _ = 2 ^ n * kc C N n ^ 2 * Real.exp (-(a * ((pdist φ.1 (tg.site τ) : ℝ) + pdist (tg.site τ) i.1.1))) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- **The derivatives of `𝒩(φ,i)` at the flat field along a list of length `n`.** -/
theorem nz_dD (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (H : HaarChart N) (hδ0 : 0 < δ) (n : ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (φ : GLab N) (i : FLab N) (l : YMFlow.Lib.Critical.DL N), l.length = n →
      |YMFlow.Lib.Taylor.dD (fun B => gaugeNZ tg G b (expField B) φ i) 0 l| ≤
        K' * Real.exp (-(c / (n + 1) / (n + 1) / 2 * (pdist φ.1 i.1.1 : ℝ))) *
          (l.map (YMFlow.Lib.Critical.wt (c / (n + 1) / (n + 1)) φ.1)).prod := by
  obtain ⟨M, hM⟩ := summable_target hb htg (tg := tg)
  set a := c / (n + 1) / (n + 1) with ha
  have ha0 : 0 < a := by positivity
  set K := 2 ^ n * kc C N n ^ 2 with hK
  have hK0 : 0 ≤ K := by have := kc_nonneg C N n; positivity
  refine ⟨M * K * Lib.Misc.Sp (a / 2), by have := Lib.Misc.Sp_nonneg (a / 2); positivity, fun φ i l hl => ?_⟩
  set P := (l.map (YMFlow.Lib.Critical.wt a φ.1)).prod with hP
  have hP0 : 0 ≤ P := YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _)
  have hR0 : 0 ≤ M * K * Lib.Misc.Sp (a / 2) * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) * P := by
    have := Lib.Misc.Sp_nonneg (a / 2); positivity
  rw [YMFlow.Lib.Critical.dD_eq_dirDeriv]
  obtain ⟨hsum, heq⟩ := clause7_gen hb htg hG hc H (by omega) hδ0 (fun r : Fin l.length => l[r.1].1)
    (fun r => l[r.1].2) φ i
  rw [heq]
  by_cases hφ : InCoarseZ b φ.1
  · rw [if_pos hφ, abs_zero]; exact hR0
  rw [if_neg hφ]
  set g : Pt ℤ → ℝ := fun x => K * Real.exp (-(a * ((pdist φ.1 x : ℝ) + pdist x i.1.1))) * P with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => by simp only [hg]; positivity
  have hgle : ∀ x, g x ≤ K * P * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) *
      Real.exp (-(a / 2 * (pdist φ.1 x : ℝ))) := fun x => by
    have := exp_two_le ha0.le φ.1 x i.1.1
    calc g x = K * P * Real.exp (-(a * ((pdist φ.1 x : ℝ) + pdist x i.1.1))) := by simp only [hg]; ring
      _ ≤ K * P * (Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) * Real.exp (-(a / 2 * (pdist φ.1 x : ℝ)))) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hK0 hP0)
      _ = _ := by ring
  have he : Summable fun x : Pt ℤ => Real.exp (-(a / 2 * (pdist φ.1 x : ℝ))) := by
    simpa only [YMFlow.Lib.LatticeSym.pdist_comm' φ.1] using YMFlow.Lib.Ward.summable_exp_pdist (half_pos ha0) φ.1
  have hgs : Summable g := (he.mul_left _).of_nonneg_of_le hg0 hgle
  obtain ⟨hvs, hvb⟩ := hM g hgs hg0
  have hterm : ∀ τ : T, |dirDeriv (fun B => if tg.comp τ then G.inv (expField B) φ τ * G.k (expField B) τ i
      else 0) 0 (fun r : Fin l.length => l[r.1].1) (fun r => l[r.1].2)| ≤
      if tg.comp τ then g (tg.site τ) else 0 := by
    intro τ
    by_cases hτ : tg.comp τ
    · simp only [hτ, if_true]
      rw [← YMFlow.Lib.Critical.dD_eq_dirDeriv]
      exact term_dD hG hN hδ hc n φ τ i l hl
    · simp only [hτ, if_false]
      rw [dirDeriv_of_forall_zero (fun _ => rfl), abs_zero]
  calc |∑' τ, dirDeriv (fun B => if tg.comp τ then G.inv (expField B) φ τ * G.k (expField B) τ i else 0) 0
        (fun r : Fin l.length => l[r.1].1) (fun r => l[r.1].2)|
      ≤ ∑' τ, |dirDeriv (fun B => if tg.comp τ then G.inv (expField B) φ τ * G.k (expField B) τ i else 0) 0
        (fun r : Fin l.length => l[r.1].1) (fun r => l[r.1].2)| := by
        exact norm_tsum_le_tsum_norm (f := fun τ : T => dirDeriv (fun B => if tg.comp τ then
          G.inv (expField B) φ τ * G.k (expField B) τ i else 0) 0 (fun r : Fin l.length => l[r.1].1)
          (fun r => l[r.1].2)) hsum
    _ ≤ ∑' τ : T, (if tg.comp τ then g (tg.site τ) else 0) := hsum.tsum_le_tsum hterm hvs
    _ ≤ M * ∑' x, g x := hvb
    _ ≤ M * (K * P * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) * Lib.Misc.Sp (a / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← tsum_exp_at (a / 2) φ.1, ← tsum_mul_left]
        exact hgs.tsum_le_tsum hgle (he.mul_left _)
    _ = M * K * Lib.Misc.Sp (a / 2) * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) * P := by ring

end YMFlow.M3.Proofs.FieldEnergyS
