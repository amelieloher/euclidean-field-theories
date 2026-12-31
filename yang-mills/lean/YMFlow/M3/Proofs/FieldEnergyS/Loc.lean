module

public import YMFlow.M3.Proofs.FieldEnergyS.DecayPi

/-!
# l.fieldenergy, stage A3: functions with localised derivatives at the flat field

`LocB F y n`: `F` is `C^n` along every finite slice at the flat field, and its derivatives along a list `l` of at
most `n` (link, direction) pairs are at most `K Π_l e^{-a|y - x|}|Y|` for some `K ≥ 0`, `a > 0`. The class is closed
under moving the centre `y`, sums, products and constants; it contains `𝒩(φ,i)` (centre `φ`), `𝒟_B(i,φ)` and
`𝒟(0)(i,φ)` (centre the link of `i`). For such `F` the derivatives in the directions of a field of linear growth
are summable over the links (`summable_es`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical Topology
open Filter

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

theorem LocB.congr {F F' : Field ℤ (Lie N) → ℝ} {y : Pt ℤ} {n : ℕ} (h : YMFlow.Lib.Critical.LocB F y n) (e : ∀ B, F B = F' B) :
    YMFlow.Lib.Critical.LocB F' y n := by
  have : F = F' := funext e
  exact this ▸ h

theorem LocB.move {F : Field ℤ (Lie N) → ℝ} {y : Pt ℤ} {n : ℕ} (h : YMFlow.Lib.Critical.LocB F y n) (y' : Pt ℤ) : YMFlow.Lib.Critical.LocB F y' n := by
  obtain ⟨hs, K, a, hK, ha, hb⟩ := h
  set lam := Real.exp (a * (pdist y' y : ℝ))
  have hl1 : 1 ≤ lam := Real.one_le_exp (by positivity)
  refine ⟨hs, K * lam ^ n, a, by positivity, ha, fun l hl => (hb l hl).trans ?_⟩
  have h1 := prod_map_le_pow l (wt_nonneg a y) (fun x => wt_move ha.le y y' x) (lam := lam)
  have h2 : lam ^ l.length ≤ lam ^ n := pow_le_pow_right₀ hl1 hl
  calc K * (l.map (YMFlow.Lib.Critical.wt a y)).prod ≤ K * (lam ^ l.length * (l.map (YMFlow.Lib.Critical.wt a y')).prod) :=
        mul_le_mul_of_nonneg_left h1 hK
    _ ≤ K * (lam ^ n * (l.map (YMFlow.Lib.Critical.wt a y')).prod) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))) hK
    _ = K * lam ^ n * (l.map (YMFlow.Lib.Critical.wt a y')).prod := by ring

/-- The bounds of `LocB` at any smaller rate. -/
theorem LocB.at_rate {F : Field ℤ (Lie N) → ℝ} {y : Pt ℤ} {n : ℕ} (h : YMFlow.Lib.Critical.LocB F y n) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∃ K, 0 ≤ K ∧ ∀ l : YMFlow.Lib.Critical.DL N, l.length ≤ n →
      |YMFlow.Lib.Taylor.dD F 0 l| ≤ K * (l.map (YMFlow.Lib.Critical.wt a y)).prod := by
  obtain ⟨-, K, a₀, hK, ha₀, hb⟩ := h
  exact ⟨a₀, ha₀, fun a _ haa => ⟨K, hK, fun l hl => (hb l hl).trans (mul_le_mul_of_nonneg_left
    (YMFlow.Lib.Critical.prod_map_le _ (wt_nonneg _ _) (wt_mono haa _)) hK)⟩⟩

theorem LocB.mul {F F' : Field ℤ (Lie N) → ℝ} {y : Pt ℤ} {n : ℕ} (h : YMFlow.Lib.Critical.LocB F y n) (h' : YMFlow.Lib.Critical.LocB F' y n) :
    YMFlow.Lib.Critical.LocB (fun B => F B * F' B) y n := by
  obtain ⟨a₁, ha₁, h1⟩ := (LocB.at_rate h)
  obtain ⟨a₂, ha₂, h2⟩ := (LocB.at_rate h')
  set a := min a₁ a₂
  have ha : 0 < a := lt_min ha₁ ha₂
  obtain ⟨K₁, hK₁, hb₁⟩ := h1 a ha (min_le_left _ _)
  obtain ⟨K₂, hK₂, hb₂⟩ := h2 a ha (min_le_right _ _)
  refine ⟨fun k es Ys => (h.1 k es Ys).mul (h'.1 k es Ys), 2 ^ n * (K₁ * K₂), a, by positivity, ha,
    fun l hl => ?_⟩
  have hm := dD_mul_le (n := l.length) (lam := 1) (w := YMFlow.Lib.Critical.wt a y) (fun l' hl' => hb₁ l' (hl'.trans hl))
    (fun l' hl' => hb₂ l' (hl'.trans hl)) (wt_nonneg a y) (wt_nonneg a y) (fun _ => le_rfl)
    (fun x => by rw [one_mul]) le_rfl hK₁ hK₂ l rfl
    (smL_of _ _ (fun k es Ys => (h.1 k es Ys).of_le (by exact_mod_cast hl)) l)
    (smL_of _ _ (fun k es Ys => (h'.1 k es Ys).of_le (by exact_mod_cast hl)) l)
  refine hm.trans ?_
  rw [one_pow, mul_one, mul_assoc (2 ^ n), mul_assoc (2 ^ l.length)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl) ?_
  exact mul_nonneg (mul_nonneg hK₁ hK₂) (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))

theorem LocB.add {F F' : Field ℤ (Lie N) → ℝ} {y : Pt ℤ} {n : ℕ} (h : YMFlow.Lib.Critical.LocB F y n) (h' : YMFlow.Lib.Critical.LocB F' y n) :
    YMFlow.Lib.Critical.LocB (fun B => F B + F' B) y n := by
  obtain ⟨a₁, ha₁, h1⟩ := (LocB.at_rate h)
  obtain ⟨a₂, ha₂, h2⟩ := (LocB.at_rate h')
  set a := min a₁ a₂
  have ha : 0 < a := lt_min ha₁ ha₂
  obtain ⟨K₁, hK₁, hb₁⟩ := h1 a ha (min_le_left _ _)
  obtain ⟨K₂, hK₂, hb₂⟩ := h2 a ha (min_le_right _ _)
  refine ⟨fun k es Ys => (h.1 k es Ys).add (h'.1 k es Ys), K₁ + K₂, a, by positivity, ha, fun l hl => ?_⟩
  have e : YMFlow.Lib.Taylor.dD (fun B => F B + F' B) 0 l =
      YMFlow.Lib.Taylor.dD F 0 l + YMFlow.Lib.Taylor.dD F' 0 l := by
    rw [YMFlow.Lib.Critical.dD_eq_dirDeriv, YMFlow.Lib.Critical.dD_eq_dirDeriv, YMFlow.Lib.Critical.dD_eq_dirDeriv]
    unfold dirDeriv
    have := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := l.length) (x := (0 : Fin l.length → ℝ))
      ((h.1 _ (fun r : Fin l.length => l[r.1].1) (fun r => l[r.1].2)).of_le (by exact_mod_cast hl))
      ((h'.1 _ (fun r : Fin l.length => l[r.1].1) (fun r => l[r.1].2)).of_le (by exact_mod_cast hl))
    exact congrArg (fun L => L fun r => Pi.single r 1) this
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := add_le_add (hb₁ l hl) (hb₂ l hl)
  linarith

theorem LocB.const (c0 : ℝ) (y : Pt ℤ) (n : ℕ) : YMFlow.Lib.Critical.LocB (N := N) (fun _ => c0) y n := by
  refine ⟨fun _ _ _ => contDiffAt_const, |c0|, 1, abs_nonneg _, one_pos, fun l _ => ?_⟩
  rw [YMFlow.Lib.Critical.dD_eq_dirDeriv]
  unfold dirDeriv
  rcases Nat.eq_zero_or_pos l.length with h | h
  · rw [List.length_eq_zero_iff] at h
    subst h
    simp
  · rw [iteratedFDeriv_const_of_ne h.ne']
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _))

theorem LocB.sum {ι : Type} (S : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} {y : Pt ℤ} {n : ℕ}
    (h : ∀ s ∈ S, YMFlow.Lib.Critical.LocB (F s) y n) : YMFlow.Lib.Critical.LocB (fun B => ∑ s ∈ S, F s B) y n := by
  induction S using Finset.induction_on with
  | empty => simpa using LocB.const (N := N) 0 y n
  | insert s S hs ih =>
    refine (LocB.congr ((LocB.add (h s (Finset.mem_insert_self _ _))) (ih fun s' hs' => h s' (Finset.mem_insert_of_mem hs'))))
      fun B => ?_
    rw [Finset.sum_insert hs]

theorem LocB.prod {ι : Type} (S : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} {y : Pt ℤ} {n : ℕ}
    (h : ∀ s ∈ S, YMFlow.Lib.Critical.LocB (F s) y n) : YMFlow.Lib.Critical.LocB (fun B => ∏ s ∈ S, F s B) y n := by
  induction S using Finset.induction_on with
  | empty => simpa using LocB.const (N := N) 1 y n
  | insert s S hs ih =>
    refine (LocB.congr ((LocB.mul (h s (Finset.mem_insert_self _ _))) (ih fun s' hs' => h s' (Finset.mem_insert_of_mem hs'))))
      fun B => ?_
    rw [Finset.prod_insert hs]

/-- **Summability** over the links of the derivatives in the directions of a field of linear growth. -/
theorem LocB.summable {F : Field ℤ (Lie N) → ℝ} {y : Pt ℤ} {k : ℕ} (h : YMFlow.Lib.Critical.LocB F y k) (A : Field ℤ (Lie N))
    {α β : ℝ} (hα : 0 ≤ α) (hA : ∀ e, ‖A e‖ ≤ α * (pdist e.1 0 : ℝ) + β) :
    Summable fun es : Fin k → Link ℤ => |dirDeriv F 0 es (fun r => A (es r))| := by
  obtain ⟨-, K, a, -, ha, hb⟩ := h
  refine summable_es ha y A hα hA k (K := K) fun es => ?_
  rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
  exact hb _ (by simp)

/-! ## The kernels -/

/-- `𝒟_B(i,φ)` (`gaugeDDerivZ` at `exp B`). -/
theorem locB_dder {l' : ℕ} (js : Fin l' → FLab N) (i : FLab N) (φ : GLab N) (n : ℕ) :
    YMFlow.Lib.Critical.LocB (fun B => gaugeDDerivZ (expField B) js i φ) i.1.1 n := by
  obtain ⟨u, v, hK⟩ := gaugeDKer_eq_gK i φ
  set w : Fin l' → Lie N × Lie N := fun r => (if (js r).1 = i.1 then lieBasis N (js r).2 else 0, 0)
  set Hf : Lie N → ℝ := fun β => iteratedFDeriv ℝ l' (gK u v (lieBasis N i.2)) (0, β) w with hHf
  have heq : ∀ B, gaugeDDerivZ (expField B) js i φ = Hf (B i.1) := fun B => by
    rw [gaugeDDerivZ_eq' hK js B, hHf]
    exact iter_partial (contDiffAt_gK_at u v _ (B i.1) l') _
  have hc : ContDiffAt ℝ n Hf 0 := by
    have h2 : ContDiffAt ℝ n (iteratedFDeriv ℝ l' (gK u v (lieBasis N i.2))) ((0 : Lie N), (0 : Lie N)) :=
      (contDiffAt_gK u v _ (n + l')).iteratedFDeriv_right (by exact_mod_cast le_rfl)
    have h3 : ContDiffAt ℝ n (fun β : Lie N => iteratedFDeriv ℝ l' (gK u v (lieBasis N i.2)) ((0 : Lie N), β))
        (0 : Lie N) :=
      ContDiffAt.comp (g := iteratedFDeriv ℝ l' (gK u v (lieBasis N i.2))) (0 : Lie N) h2
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l' => Lie N × Lie N) ℝ w).contDiff.contDiffAt.comp
      (0 : Lie N) h3
  exact (LocB.congr (YMFlow.Lib.Critical.locB_link hc i.1)) fun B => (heq B).symm

variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)
include hb htg hG hN hc H hδ0

/-- `𝒩(φ,i)`. -/
theorem locB_nz (φ : GLab N) (i : FLab N) (n : ℕ) : YMFlow.Lib.Critical.LocB (fun B => gaugeNZ tg G b (expField B) φ i) φ.1 n := by
  choose K hK0 hK using fun m => nz_dD hG hN hδ0.le hc hb htg H hδ0 m
  refine ⟨fun _ es Ys => contDiffAt_nz hb htg hG hc H (by omega) hδ0 es Ys φ i n,
    ∑ m ∈ Finset.range (n + 1), K m, rt c n, Finset.sum_nonneg fun m _ => hK0 m, rt_pos hc n, fun l hl => ?_⟩
  refine (hK l.length φ i l rfl).trans ?_
  have hra : rt c n ≤ c / (l.length + 1) / (l.length + 1) := rt_anti hc.le hl
  calc K l.length * Real.exp (-(c / (l.length + 1) / (l.length + 1) / 2 * (pdist φ.1 i.1.1 : ℝ))) *
        (l.map (YMFlow.Lib.Critical.wt (c / (l.length + 1) / (l.length + 1)) φ.1)).prod
      ≤ (∑ m ∈ Finset.range (n + 1), K m) * 1 * (l.map (YMFlow.Lib.Critical.wt (rt c n) φ.1)).prod := by
        refine mul_le_mul (mul_le_mul (Finset.single_le_sum (f := K) (fun m _ => hK0 m)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le
          (Finset.sum_nonneg fun m _ => hK0 m)) (YMFlow.Lib.Critical.prod_map_le _ (wt_nonneg _ _) (wt_mono hra _))
          (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _)) (by rw [mul_one]; exact Finset.sum_nonneg fun m _ => hK0 m)
        have : (0 : ℝ) ≤ c / (l.length + 1) / (l.length + 1) / 2 := by positivity
        have : (0 : ℝ) ≤ pdist φ.1 i.1.1 := Nat.cast_nonneg _
        nlinarith
    _ = _ := by ring

end YMFlow.M3.Proofs.FieldEnergyS
