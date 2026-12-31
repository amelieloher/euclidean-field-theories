module

public import YMFlow.M3.Proofs.FieldEnergyS.DecayP

/-!
# l.fieldenergy, stage A3: the derivatives of `Π_𝔨` and the third clause of `F2AbsConvS`

`Π_𝔨(i,j) = δ_{ij} - Σ_{φ at the ends of the link of i} 𝒟(0)(i,φ)𝒩(φ,j)` (`DKer.clause8_gen`); the Leibniz bound
(`Leib.dD_mul_le`) with `DecayP.dker_dD` and `DecayN.nz_dD` bounds its derivatives at the flat field along a list of
length `n` by `K e^{-a|i - j|/2} Π_l e^{-a|i - x|}|Y|`. Inserting a field of linear growth (`Ã^{(1)}`) the sum
over the links is finite (`summable_es`), which is clause 3.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

/-- The rate of the bounds at the order `n`. -/
def rt (c : ℝ) (n : ℕ) : ℝ := c / (n + 1) / (n + 1)

theorem rt_pos (hc : 0 < c) (n : ℕ) : 0 < rt c n := by unfold rt; positivity

theorem rt_anti (hc : 0 ≤ c) {m n : ℕ} (h : m ≤ n) : rt c n ≤ rt c m := by
  unfold rt
  have h1 : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ h
  have h2 : (0 : ℝ) < m + 1 := by positivity
  rw [div_div, div_div]
  exact div_le_div_of_nonneg_left hc (by positivity) (mul_le_mul h1 h1 h2.le (by positivity))

theorem card_ends_le (i : FLab N) : ((ends i).card : ℝ) ≤ 2 * Fintype.card (LieIdx N) := by
  have : (ends i).card ≤ 2 * Fintype.card (LieIdx N) := by
    rw [ends, Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans (by simp))
  exact_mod_cast this

theorem pdist_ends_le {i : FLab N} {φ : GLab N} (hφ : φ ∈ ends i) : (pdist i.1.1 φ.1 : ℝ) ≤ 1 := by
  have h : φ.1 = i.1.1 ∨ φ.1 = i.1.tgt := by simpa [ends] using (Finset.mem_product.1 hφ).1
  rw [YMFlow.Lib.LatticeSym.pdist_comm']
  exact_mod_cast pdist_end_le i.1 h

/-- **Sums over the labels of an inserted field of linear growth.** -/
theorem summable_es {a : ℝ} (ha : 0 < a) (y : Pt ℤ) (A : Field ℤ (Lie N)) {α β : ℝ} (hα : 0 ≤ α)
    (hA : ∀ e, ‖A e‖ ≤ α * (pdist e.1 0 : ℝ) + β) (k : ℕ) {F : (Fin k → Link ℤ) → ℝ} {K : ℝ}
    (hF : ∀ es, |F es| ≤ K * ((List.ofFn fun r => (es r, A (es r))).map (YMFlow.Lib.Critical.wt a y)).prod) :
    Summable fun es => |F es| := by
  set g : Link ℤ → ℝ := fun e => YMFlow.Lib.Critical.wt a y (e, A e) with hg
  have hprod : ∀ es : Fin k → Link ℤ,
      ((List.ofFn fun r => (es r, A (es r))).map (YMFlow.Lib.Critical.wt a y)).prod = ∏ r, g (es r) := by
    intro es; rw [List.map_ofFn, List.prod_ofFn]; rfl
  have hg0 : ∀ e, 0 ≤ g e := fun e => wt_nonneg _ _ _
  set D0 : ℝ := (pdist y 0 : ℝ) with hD0
  set M : ℝ := α + α * D0 + |β| with hM
  have hgle : ∀ e : Link ℤ, g e ≤ M * ((1 + (pdist y e.1 : ℝ)) ^ 1 * Real.exp (-(a * (pdist y e.1 : ℝ))) * 1) := by
    intro e
    have h1 : (pdist e.1 0 : ℝ) ≤ pdist y e.1 + D0 := by
      have := YMFlow.Lib.LatticeSym.pdist_triangle e.1 y 0
      rw [YMFlow.Lib.LatticeSym.pdist_comm' e.1 y] at this
      rw [hD0]; exact_mod_cast this
    have hd : (0 : ℝ) ≤ pdist y e.1 := Nat.cast_nonneg _
    have hD : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
    have hE := Real.exp_pos (-(a * (pdist y e.1 : ℝ)))
    have h2 : ‖A e‖ ≤ M * (1 + (pdist y e.1 : ℝ)) := by
      refine (hA e).trans ?_
      have := le_abs_self β
      rw [hM]
      nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_nonneg (mul_nonneg hα hD) hd, mul_nonneg (abs_nonneg β) hd]
    simp only [hg, YMFlow.Lib.Critical.wt, pow_one, mul_one]
    calc Real.exp (-(a * (pdist y e.1 : ℝ))) * ‖A e‖ ≤ Real.exp (-(a * (pdist y e.1 : ℝ))) *
          (M * (1 + (pdist y e.1 : ℝ))) := mul_le_mul_of_nonneg_left h2 hE.le
      _ = _ := by ring
  have hs : Summable fun e : Link ℤ => (1 + (pdist y e.1 : ℝ)) ^ 1 * Real.exp (-(a * (pdist y e.1 : ℝ))) * 1 :=
    Summable.mul_of_nonneg (YMFlow.Lib.Series.summable_row ha 1 y) (Summable.of_finite (f := fun _ : Dir => (1 : ℝ)))
      (fun x => by positivity) (fun _ => zero_le_one)
  have hgs : Summable g := (hs.mul_left M).of_nonneg_of_le hg0 hgle
  refine ((YMFlow.Lib.Series.summable_pi_prod_TaylorRules _ hgs hg0 k).mul_left K).of_nonneg_of_le (fun _ => abs_nonneg _) fun es => ?_
  rw [← hprod]
  exact hF es

variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)
include hb htg hG hN hc H hδ0

/-- **The derivatives of `Π_𝔨(i,j)` at the flat field along a list of length `n`.** -/
theorem proj_dD (n : ℕ) : ∃ KP : ℝ, 0 ≤ KP ∧ ∀ (i j : FLab N) (l : YMFlow.Lib.Critical.DL N), l.length = n →
    |YMFlow.Lib.Taylor.dD (fun B => gaugeProjZ tg G b (expField B) i j) 0 l| ≤
      KP * Real.exp (-(rt c n / 2 * (pdist i.1.1 j.1.1 : ℝ))) * (l.map (YMFlow.Lib.Critical.wt (rt c n) i.1.1)).prod := by
  choose K hK0 hK using fun m => nz_dD hG hN hδ0.le hc hb htg H hδ0 m
  set a := rt c n with ha
  have ha0 : 0 < a := rt_pos hc n
  set KS := ∑ m ∈ Finset.range (n + 1), K m with hKS
  have hKS0 : 0 ≤ KS := Finset.sum_nonneg fun m _ => hK0 m
  -- the bounds of `𝒩` along the sublists
  have hN' : ∀ (φ : GLab N) (j : FLab N) (l' : YMFlow.Lib.Critical.DL N), l'.length ≤ n →
      |YMFlow.Lib.Taylor.dD (fun B => gaugeNZ tg G b (expField B) φ j) 0 l'| ≤
        (KS * Real.exp (-(a / 2 * (pdist φ.1 j.1.1 : ℝ)))) * (l'.map (YMFlow.Lib.Critical.wt a φ.1)).prod := by
    intro φ j l' hl'
    have hm := hK l'.length φ j l' rfl
    have hra : a ≤ c / (l'.length + 1) / (l'.length + 1) := rt_anti hc.le hl'
    refine hm.trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul (Finset.single_le_sum (f := K) (fun m _ => hK0 m)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl'))) (mul_le_mul (Real.exp_le_exp.2 ?_)
        (YMFlow.Lib.Critical.prod_map_le _ (wt_nonneg _ _) (wt_mono hra _)) (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _)) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))) hKS0
    have : (0 : ℝ) ≤ pdist φ.1 j.1.1 := Nat.cast_nonneg _
    nlinarith
  set BB := 2 ^ n * (mds N n * (KS * Real.exp (a / 2)) * Real.exp a ^ n) with hBB
  have hBB0 : 0 ≤ BB := by
    have hm0 : 0 ≤ mds N n := Finset.sum_nonneg fun m _ => md_nonneg N m
    exact mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (mul_nonneg hm0 (mul_nonneg hKS0
      (Real.exp_pos _).le)) (pow_nonneg (Real.exp_pos _).le _))
  refine ⟨1 + 2 * Fintype.card (LieIdx N) * BB, by positivity, fun i j l hl => ?_⟩
  set E := Real.exp (-(a / 2 * (pdist i.1.1 j.1.1 : ℝ))) with hE
  set P := (l.map (YMFlow.Lib.Critical.wt a i.1.1)).prod with hP
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hP0 : 0 ≤ P := YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _)
  -- the terms
  have hterm : ∀ φ ∈ ends i, ¬ InCoarseZ b φ.1 →
      |YMFlow.Lib.Taylor.dD (fun B => gaugeDKer (expField B) 0 i φ * gaugeNZ tg G b (expField B) φ j) 0 l| ≤
        BB * E * P := by
    intro φ hφ _
    have hd := pdist_ends_le hφ
    have hlam : (1 : ℝ) ≤ Real.exp a := Real.one_le_exp ha0.le
    have h := dD_mul_le (w := YMFlow.Lib.Critical.wt a i.1.1) (lam := Real.exp a)
      (fun l' hl' => dker_dD n i φ l' hl') (fun l' hl' => hN' φ j l' hl')
      (YMFlow.Lib.Critical.wlink_nonneg _) (wt_nonneg _ _) (YMFlow.Lib.Critical.wlink_le_wt a i.1) (fun x => (wt_move ha0.le φ.1 i.1.1 x).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (wt_nonneg _ _ _)))
      hlam (Finset.sum_nonneg fun m _ => md_nonneg N m) (by positivity) l hl
      (smL_of _ _ (smooth_dker n i φ) l)
      (smL_of _ _ (fun _ es Ys => contDiffAt_nz hb htg hG hc H (by omega) hδ0 es Ys φ j n) l)
    refine h.trans ?_
    have hjd : Real.exp (-(a / 2 * (pdist φ.1 j.1.1 : ℝ))) ≤ Real.exp (a / 2) * E := by
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : (pdist i.1.1 j.1.1 : ℝ) ≤ pdist i.1.1 φ.1 + pdist φ.1 j.1.1 := by
        exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle i.1.1 φ.1 j.1.1
      nlinarith
    have hm0 : 0 ≤ mds N n := Finset.sum_nonneg fun m _ => md_nonneg N m
    calc 2 ^ n * (mds N n * (KS * Real.exp (-(a / 2 * (pdist φ.1 j.1.1 : ℝ)))) * Real.exp a ^ n) * P
        ≤ 2 ^ n * (mds N n * (KS * (Real.exp (a / 2) * E)) * Real.exp a ^ n) * P := by
          gcongr
      _ = BB * E * P := by rw [hBB]; ring
  -- the series of `Π_𝔨`
  obtain ⟨hsum, heq⟩ := clause8_gen hb htg hG hc H (by omega) hδ0 (fun r : Fin l.length => l[r.1].1)
    (fun r => l[r.1].2) i j
  rw [YMFlow.Lib.Critical.dD_eq_dirDeriv, heq]
  have hz : ∀ φ ∉ ends i, dirDeriv (fun B => if InCoarseZ b φ.1 then 0 else
      gaugeDKer (expField B) 0 i φ * gaugeNZ tg G b (expField B) φ j) 0 (fun r : Fin l.length => l[r.1].1)
      (fun r => l[r.1].2) = 0 := fun φ hφ =>
    dirDeriv_of_forall_zero (fun B => by simp only [dker_eq_zero_of_not_mem _ _ i hφ, zero_mul, ite_self]) _ _ _
  rw [tsum_eq_sum (s := ends i) hz]
  have hS : |∑ φ ∈ ends i, dirDeriv (fun B => if InCoarseZ b φ.1 then 0 else
      gaugeDKer (expField B) 0 i φ * gaugeNZ tg G b (expField B) φ j) 0 (fun r : Fin l.length => l[r.1].1)
      (fun r => l[r.1].2)| ≤ 2 * Fintype.card (LieIdx N) * (BB * E * P) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (BB * E * P) fun φ hφ => ?_).trans ?_
    · by_cases hc' : InCoarseZ b φ.1
      · simp only [hc', if_true]
        rw [dirDeriv_of_forall_zero (fun _ => rfl), abs_zero]; positivity
      · simp only [hc', if_false]
        rw [← YMFlow.Lib.Critical.dD_eq_dirDeriv]
        exact hterm φ hφ hc'
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_ends_le i) (by positivity)
  have h1 : |(if l.length = 0 ∧ i = j then (1 : ℝ) else 0)| ≤ E * P := by
    split_ifs with h
    · obtain ⟨h1, rfl⟩ := h
      rw [List.length_eq_zero_iff] at h1
      subst h1
      rw [hE, hP, YMFlow.Lib.LatticeSym.pdist_self']
      simp
    · rw [abs_zero]; positivity
  calc |(if l.length = 0 ∧ i = j then (1 : ℝ) else 0) - _| ≤ _ + _ := abs_sub _ _
    _ ≤ E * P + 2 * Fintype.card (LieIdx N) * (BB * E * P) := add_le_add h1 hS
    _ = (1 + 2 * Fintype.card (LieIdx N) * BB) * E * P := by ring

/-- **Clause 3 of `F2AbsConvS`**, for an inserted field `A` of linear growth. -/
theorem clause3_gen (k : ℕ) (A : Field ℤ (Lie N)) {α β : ℝ} (hα : 0 ≤ α)
    (hA : ∀ e, ‖A e‖ ≤ α * (pdist e.1 0 : ℝ) + β) (i j : FLab N) :
    Summable fun es : Fin k → Link ℤ =>
      |dirDeriv (fun B => gaugeProjZ tg G b (expField B) i j) 0 es (fun r => A (es r))| := by
  obtain ⟨KP, hKP0, hKP⟩ := proj_dD hb htg hG hN hc H hδ0 k
  refine summable_es (rt_pos hc k) i.1.1 A hα hA k
    (K := KP * Real.exp (-(rt c k / 2 * (pdist i.1.1 j.1.1 : ℝ)))) fun es => ?_
  rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
  exact hKP i j _ (List.length_ofFn)

end YMFlow.M3.Proofs.FieldEnergyS
