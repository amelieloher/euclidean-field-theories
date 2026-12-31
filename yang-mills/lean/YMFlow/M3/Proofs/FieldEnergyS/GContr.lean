module

public import YMFlow.M3.Proofs.FieldEnergyS.GComb

/-!
# l.fieldenergy, Part B: the contraction of a connected graph on a sequence of tori (B:41, B:67)

`contr_tendsto`: if the vertices of a connected valid graph with lines satisfy `VGood` and the lines have decaying coefficients
which converge, then the coefficients of the contraction with the point of the slot `0` in a bounded set converge to the
sum over the labels of `ℤ⁴` of the `coefProdN` of the limits.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {L : ℕ → ℕ+} {n q : ℕ}

/-- One constant for the orders `≤ 2`. -/
theorem VGood.vb3 {d : ℕ} {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop} {μ κ : ℝ}
    {V : ∀ m, ℝ → (Fin d → FLabT (L m) N) → ℝ} {VZ : ℕ → (Fin d → FLab N) → ℝ} (h : YMFlow.Lib.Critical.VGood hL μ κ V VZ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ i ≤ 2, ∀ is, |taylorCoeff i fun s => V m s is| ≤
      C * Real.exp (μ * YMFlow.Lib.Critical.vpT is - κ * YMFlow.Lib.Critical.vlT is) := by
  have h' : ∀ i : Fin 3, YMFlow.Lib.Critical.VBT μ κ fun m is => taylorCoeff i fun s => V m s is := fun i => h.vb i (by omega)
  choose C hC hb using h'
  refine ⟨∑ i, C i, Finset.sum_nonneg fun _ _ => hC _, ?_⟩
  filter_upwards [eventually_all.2 hb] with m hm i hi is
  have h1 := hm ⟨i, by omega⟩ is
  rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun _ _ => hC _) (Finset.mem_univ _))
    (Real.exp_pos _).le)

/-- The bound of a `coefProdN`. -/
theorem abs_coefProdN_le {ι : Type} [Fintype ι] {f : ι → ℕ → ℝ} {F : ι → ℝ} (h : ∀ i ≤ 2, ∀ k, |f k i| ≤ F k) {j : ℕ}
    (hj : j ≤ 2) : |coefProdN f j| ≤ Nat.card (ι → Fin (j + 1)) * ∏ k, F k := by
  have h0 : ∀ k, 0 ≤ F k := fun k => (abs_nonneg _).trans (h 0 (by omega) k)
  unfold coefProdN
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (∏ k, F k) fun c _ => ?_).trans ?_)
  · split_ifs
    · rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => h _ (by omega) k
    · rw [abs_zero]; exact Finset.prod_nonneg fun k _ => h0 k
  · rw [nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]

section Graph

variable (Γ : VacGraph n q)

/-- The factors of the contraction on the tori. -/
def fT (V : ∀ v : Fin n, ∀ m, ℝ → (Fin (Γ.deg v) → FLabT (L m) N) → ℝ) (LT : ∀ m, ℝ → FLabT (L m) N → FLabT (L m) N → ℝ)
    (m : ℕ) (ℓ : Fin q → FLabT (L m) N) : Fin n ⊕ Fin q → ℝ → ℝ
  | .inl v => fun s => V v m s fun r => ℓ (Γ.slots v r)
  | .inr t => fun s => if t < Γ.pair t then LT m s (ℓ t) (ℓ (Γ.pair t)) else 1

/-- The coefficients of the factors on `ℤ⁴`. -/
def fZ (VZ : ∀ v : Fin n, ℕ → (Fin (Γ.deg v) → FLab N) → ℝ) (LZ : ℕ → FLab N → FLab N → ℝ) (ℓ : Fin q → FLab N) :
    Fin n ⊕ Fin q → ℕ → ℝ
  | .inl v => fun i => VZ v i fun r => ℓ (Γ.slots v r)
  | .inr t => fun i => if t < Γ.pair t then LZ i (ℓ t) (ℓ (Γ.pair t)) else if i = 0 then 1 else 0

/-- The distances of the labels of the slots. -/
def dS {L : ℕ+} (ℓ : Fin q → FLabT L N) (s s' : Fin q) : ℝ := (pdist (ℓ s).1.1 (ℓ s').1.1 : ℝ)

theorem dS_met {L : ℕ+} (ℓ : Fin q → FLabT L N) : PMet (dS ℓ) where
  nn _ _ := Nat.cast_nonneg _
  symm _ _ := by unfold dS; exact_mod_cast YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps _ _
  tri _ _ _ := by unfold dS; exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps _ _ _

/-- The exponent of the bound of a factor. -/
def fW (μ κ : ℝ) {L : ℕ+} (ℓ : Fin q → FLabT L N) : Fin n ⊕ Fin q → ℝ
  | .inl v => μ * YMFlow.Lib.Critical.vpT (fun r => ℓ (Γ.slots v r)) - κ * YMFlow.Lib.Critical.vlT fun r => ℓ (Γ.slots v r)
  | .inr t => μ * (pdist (ℓ t).1.1 0 : ℝ) - κ * if t < Γ.pair t then dS ℓ t (Γ.pair t) else 0

theorem vpT_slots_le {L : ℕ+} (ℓ : Fin q → FLabT L N) (v : Fin n) : YMFlow.Lib.Critical.vpT (fun r => ℓ (Γ.slots v r)) ≤ YMFlow.Lib.Critical.vpT ℓ := by
  unfold YMFlow.Lib.Critical.vpT
  rw [← Finset.sum_image (f := fun s => (pdist (ℓ s).1.1 0 : ℝ)) (s := Finset.univ) (g := Γ.slots v)
    fun a _ b _ h => slots_injective Γ v h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _

theorem sum_fW_le {μ κ : ℝ} (hμ : 0 ≤ μ) {L : ℕ+} (ℓ : Fin q → FLabT L N) :
    ∑ k, fW Γ μ κ ℓ k ≤ μ * (n + 1) * YMFlow.Lib.Critical.vpT ℓ - κ * slen Γ (dS ℓ) := by
  rw [Fintype.sum_sum_type]
  simp only [fW, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ v, YMFlow.Lib.Critical.vpT (fun r => ℓ (Γ.slots v r)) ≤ n * YMFlow.Lib.Critical.vpT ℓ := by
    refine (Finset.sum_le_card_nsmul _ _ (YMFlow.Lib.Critical.vpT ℓ) fun v _ => vpT_slots_le Γ ℓ v).trans (by simp)
  have h2 : slen Γ (dS ℓ) = ∑ v, YMFlow.Lib.Critical.vlT (fun r => ℓ (Γ.slots v r)) + ∑ t, if t < Γ.pair t then dS ℓ t (Γ.pair t) else 0 := rfl
  have h3 : YMFlow.Lib.Critical.vpT ℓ = ∑ t, (pdist (ℓ t).1.1 0 : ℝ) := rfl
  have h4 := mul_le_mul_of_nonneg_left h1 hμ
  rw [h2, ← h3]
  linarith

/-- **The weight of the labels.** -/
theorem weight_le {μ κ α k B : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α) (s₀ : Fin q)
    (hk : ∀ D : Fin q → Fin q → ℝ, PMet D → ∑ s, D s s₀ ≤ k * slen Γ D) (hκ : (μ * (n + 1) + α) * k ≤ κ) {L : ℕ+}
    (ℓ : Fin q → FLabT L N) (hB : (pdist (ℓ s₀).1.1 0 : ℝ) ≤ B) :
    ∑ k, fW Γ μ κ ℓ k ≤ (μ * (n + 1) + α) * (q * B) - α * YMFlow.Lib.Critical.vpT ℓ := by
  have h1 := sum_fW_le Γ (κ := κ) hμ ℓ
  have h2 := hk _ (dS_met ℓ)
  have h3 : YMFlow.Lib.Critical.vpT ℓ ≤ ∑ s, dS ℓ s s₀ + q * B := by
    have : YMFlow.Lib.Critical.vpT ℓ ≤ ∑ s, (dS ℓ s s₀ + B) := Finset.sum_le_sum fun s _ => by
      have h : (pdist (ℓ s).1.1 0 : ℝ) ≤ dS ℓ s s₀ + pdist (ℓ s₀).1.1 0 := by
        unfold dS; exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps _ _ _
      linarith
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]; simp
  have h4 : 0 ≤ μ * (n + 1) + α := by positivity
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left h2 _)) h4
  have h6 := mul_le_mul_of_nonneg_right hκ ((dS_met ℓ).slen_nonneg Γ)
  linarith

variable {Γ} {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop} {μ κ : ℝ}
  {V : ∀ v : Fin n, ∀ m, ℝ → (Fin (Γ.deg v) → FLabT (L m) N) → ℝ} {VZ : ∀ v : Fin n, ℕ → (Fin (Γ.deg v) → FLab N) → ℝ}
  {LT : ∀ m, ℝ → FLabT (L m) N → FLabT (L m) N → ℝ} {LZ : ℕ → FLab N → FLab N → ℝ} {a θ M : ℝ}

theorem fT_smooth (hV : ∀ v, YMFlow.Lib.Critical.VGood hL μ κ (V v) (VZ v)) (hs : ∀ᶠ m in atTop, ∀ i j, ContDiffAt ℝ 2 (fun s => LT m s i j) 0) :
    ∀ᶠ m in atTop, ∀ ℓ k, ContDiffAt ℝ 2 (fT Γ V LT m ℓ k) 0 := by
  filter_upwards [eventually_all.2 fun v => (hV v).smooth, hs] with m h1 h2 ℓ k
  rcases k with v | t
  · exact h1 v _
  · unfold fT
    by_cases h : t < Γ.pair t
    · simp only [if_pos h]; exact h2 _ _
    · simp only [if_neg h]; exact contDiffAt_const

theorem fT_bound (hμ : 0 ≤ μ) (hV : ∀ v, YMFlow.Lib.Critical.VGood hL μ κ (V v) (VZ v))
    (hd : YMFlow.Lib.Critical.Dec (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) a θ M fun m i x y => taylorCoeff i fun s => LT m s x y) (hM : M * θ ≤ μ)
    (hκ : κ + M * θ ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ i ≤ 2, ∀ (ℓ : Fin q → FLabT (L m) N) k,
      |taylorCoeff i (fT Γ V LT m ℓ k)| ≤ C * Real.exp (fW Γ μ κ ℓ k) := by
  have h := fun v => VGood.vb3 (hV v)
  choose Cv hC hb using h
  obtain ⟨D, hD, hd⟩ := hd
  have hS : 0 ≤ ∑ v, Cv v := Finset.sum_nonneg fun _ _ => hC _
  refine ⟨1 + ∑ v, Cv v + D, by positivity, ?_⟩
  filter_upwards [eventually_all.2 hb, hd] with m h1 h2 i hi ℓ k
  rcases k with v | t
  · refine (h1 v i hi _).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have := Finset.single_le_sum (f := Cv) (fun _ _ => hC _) (Finset.mem_univ v)
    linarith
  · by_cases h : t < Γ.pair t
    · simp only [fT, fW, if_pos h]
      refine (h2 i hi (ℓ t) (ℓ (Γ.pair t))).trans (mul_le_mul (by linarith) ?_ (YMFlow.Lib.Critical.wE_pos _ _ _ _ _).le (by positivity))
      unfold YMFlow.Lib.Critical.wE
      rw [Real.exp_le_exp]
      have e1 := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) (pdist (ℓ t).1.1 0))
      have e2 := mul_le_mul_of_nonneg_right hκ ((dS_met ℓ).nn t (Γ.pair t))
      have e3 : YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) m (ℓ t) (ℓ (Γ.pair t)) = dS ℓ t (Γ.pair t) := rfl
      have e4 : (YMFlow.Lib.Critical.fSys N hL).nT m (ℓ t) = (pdist (ℓ t).1.1 0 : ℝ) := rfl
      rw [e3, e4]
      linarith
    · simp only [fT, fW, if_neg h, mul_zero, sub_zero]
      rw [YMFlow.Lib.Misc.tc_const]
      have e1 : 1 ≤ Real.exp (μ * (pdist (ℓ t).1.1 0 : ℝ)) := Real.one_le_exp (mul_nonneg hμ (Nat.cast_nonneg _))
      have e2 : |if i = 0 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> simp
      exact e2.trans (one_le_mul_of_one_le_of_one_le (by linarith) e1)

theorem fT_tendsto (hV : ∀ v, YMFlow.Lib.Critical.VGood hL μ κ (V v) (VZ v))
    (hc : YMFlow.Lib.Critical.Cvg (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) (fun m i x y => taylorCoeff i fun s => LT m s x y) LZ) (ℓ : Fin q → FLab N) {i : ℕ}
    (hi : i ≤ 2) (k) :
    Tendsto (fun m => taylorCoeff i (fT Γ V LT m (fun t => (YMFlow.Lib.Critical.fSys N hL).pr m (ℓ t)) k)) atTop (𝓝 (fZ Γ VZ LZ ℓ k i)) := by
  rcases k with v | t
  · exact (hV v).lim i hi _
  · by_cases h : t < Γ.pair t
    · simp only [fT, fZ, if_pos h]; exact hc i hi _ _
    · simp only [fT, fZ, if_neg h, YMFlow.Lib.Misc.tc_const]; exact tendsto_const_nhds

/-- The contraction with the point of the slot `s₀` in the set `χ`. -/
def ctrT (Γ : VacGraph n q) (V : ∀ v : Fin n, ∀ m, ℝ → (Fin (Γ.deg v) → FLabT (L m) N) → ℝ)
    (LT : ∀ m, ℝ → FLabT (L m) N → FLabT (L m) N → ℝ) (χ : ∀ m, Pt (Torus (L m)) → Prop) (s₀ : Fin q) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ ℓ : Fin q → FLabT (L m) N, if χ m (ℓ s₀).1.1 then ∏ k, fT Γ V LT m ℓ k s else 0

/-- **The contraction on the tori.** -/
theorem contr_tendsto (hμ : 0 ≤ μ) (hV : ∀ v, YMFlow.Lib.Critical.VGood hL μ κ (V v) (VZ v))
    (hs : ∀ᶠ m in atTop, ∀ i j, ContDiffAt ℝ 2 (fun s => LT m s i j) 0)
    (hd : YMFlow.Lib.Critical.Dec (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) a θ M fun m i x y => taylorCoeff i fun s => LT m s x y)
    (hc : YMFlow.Lib.Critical.Cvg (YMFlow.Lib.Critical.fSys N hL) (YMFlow.Lib.Critical.fSys N hL) (fun m i x y => taylorCoeff i fun s => LT m s x y) LZ) (hM : M * θ ≤ μ)
    (hκ : κ + M * θ ≤ a) {α k B : ℝ} (hα : 0 < α) (s₀ : Fin q)
    (hk : ∀ D : Fin q → Fin q → ℝ, PMet D → ∑ s, D s s₀ ≤ k * slen Γ D) (hκ' : (μ * (n + 1) + α) * k ≤ κ)
    {χ : ∀ m, Pt (Torus (L m)) → Prop} {χZ : Pt ℤ → Prop} (hχ : ∀ x, ∀ᶠ m in atTop, (χ m (proj (L m) x) ↔ χZ x))
    (hB : ∀ᶠ m in atTop, ∀ x, χ m x → (pdist x 0 : ℝ) ≤ B) {j : ℕ} (hj : j ≤ 2) :
    (∀ᶠ m in atTop, ContDiffAt ℝ 2 (ctrT Γ V LT χ s₀ m) 0) ∧
    Tendsto (fun m => taylorCoeff j (ctrT Γ V LT χ s₀ m)) atTop
      (𝓝 (∑' ℓ : Fin q → FLab N, if χZ (ℓ s₀).1.1 then coefProdN (fZ Γ VZ LZ ℓ) j else 0)) := by
  have hsm := fT_smooth (LT := LT) hV hs
  obtain ⟨C, hC, hb⟩ := fT_bound (Γ := Γ) (V := V) (LT := LT) hμ hV hd hM hκ
  have hterm : ∀ᶠ m in atTop, ∀ ℓ : Fin q → FLabT (L m) N,
      ContDiffAt ℝ 2 (fun s => if χ m (ℓ s₀).1.1 then ∏ k, fT Γ V LT m ℓ k s else 0) 0 ∧
      taylorCoeff j (fun s => if χ m (ℓ s₀).1.1 then ∏ k, fT Γ V LT m ℓ k s else 0) =
        if χ m (ℓ s₀).1.1 then coefProdN (fun k i => taylorCoeff i (fT Γ V LT m ℓ k)) j else 0 := by
    filter_upwards [hsm] with m hm ℓ
    by_cases h : χ m (ℓ s₀).1.1
    · simp only [if_pos h]
      exact ⟨contDiffAt_prod fun k _ => hm ℓ k, tc_prod (hm ℓ) hj⟩
    · simp only [if_neg h]
      exact ⟨contDiffAt_const, YMFlow.Lib.Taylor.taylorCoeff_zero_fun j⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hterm] with m hm
    exact ContDiffAt.sum fun ℓ _ => (hm ℓ).1
  set E : ℝ := Nat.card (Fin n ⊕ Fin q → Fin (j + 1)) * (C ^ (n + q) * Real.exp ((μ * (n + 1) + α) * (q * B)))
  have hE : 0 ≤ E := by positivity
  have hw : Summable fun ℓ : Fin q → FLab N => E * ∏ s, Real.exp (-(α * (pdist (ℓ s).1.1 0 : ℝ))) :=
    (YMFlow.Lib.Series.summable_pi_prod_TaylorRules _ ((YMFlow.Lib.Critical.fSys N hL).sm α hα) (fun _ => (Real.exp_pos _).le) q).mul_left E
  have ht := (Lft.pi (YMFlow.Lib.Critical.fSys N hL).toLft q).tannery hw (fun _ => mul_nonneg hE (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    (F := fun m ℓ => if χ m (ℓ s₀).1.1 then coefProdN (fun k i => taylorCoeff i (fT Γ V LT m ℓ k)) j else 0)
    (F' := fun ℓ => if χZ (ℓ s₀).1.1 then coefProdN (fZ Γ VZ LZ ℓ) j else 0) ?_ ?_
  · refine ht.congr' ?_
    filter_upwards [hterm] with m hm
    unfold ctrT
    rw [tsum_fintype, YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun ℓ _ => (hm ℓ).1.of_le (by exact_mod_cast hj)]
    exact Finset.sum_congr rfl fun ℓ _ => (hm ℓ).2.symm
  · filter_upwards [hb, hB] with m h1 h2 ℓ
    have e0 : ∏ s, Real.exp (-(α * (pdist ((Lft.pi (YMFlow.Lib.Critical.fSys N hL).toLft q).lf m ℓ s).1.1 0 : ℝ))) = Real.exp (-(α * YMFlow.Lib.Critical.vpT ℓ)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      congr 3
      exact Finset.sum_congr rfl fun s _ => (YMFlow.Lib.Critical.fSys N hL).nT_lf m (ℓ s)
    rw [e0]
    split_ifs with h
    swap
    · rw [abs_zero]; positivity
    refine (abs_coefProdN_le (fun i hi k => h1 i hi ℓ k) hj).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    simp only [E]
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hC _)) (Nat.cast_nonneg _)
    rw [← sub_eq_add_neg]
    exact weight_le Γ hμ hα.le s₀ hk hκ' ℓ (h2 _ h)
  · intro ℓ
    have h1 : Tendsto (fun m => coefProdN (fun k i => taylorCoeff i (fT Γ V LT m (fun t => (YMFlow.Lib.Critical.fSys N hL).pr m (ℓ t)) k)) j) atTop
        (𝓝 (coefProdN (fZ Γ VZ LZ ℓ) j)) := by
      unfold coefProdN
      refine tendsto_finsetSum _ fun c _ => ?_
      split_ifs
      · exact tendsto_finsetProd _ fun k _ => fT_tendsto hV hc ℓ (by omega) k
      · exact tendsto_const_nhds
    by_cases h : χZ (ℓ s₀).1.1
    · rw [if_pos h]
      refine h1.congr' ?_
      filter_upwards [hχ (ℓ s₀).1.1] with m hm
      exact (if_pos (hm.2 h)).symm
    · rw [if_neg h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ (ℓ s₀).1.1] with m hm
      exact (if_neg fun h' => h (hm.1 h')).symm

end Graph

end YMFlow.M3.Proofs.FieldEnergyS
