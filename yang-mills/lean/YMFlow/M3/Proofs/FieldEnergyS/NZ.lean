module

public import YMFlow.M3.Proofs.FieldEnergyS.KNear
public import YMFlow.M3.Proofs.FieldEnergyS.Target
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Ward.RL1

/-!
# l.fieldenergy, stage A2: `𝒩 = (𝔨𝒟(0))⁻¹𝔨` along a finite slice near the flat field

The terms `(𝔨𝒟(0))⁻¹(φ,τ)𝔨(τ,i)` of `gaugeNZ` along a slice are `C^n` on a ball with derivatives at most
`A e^{-c_n(|φ - τ| + |τ - i|)}` (Leibniz, `KNear`); summed over the target labels (`Target`) the series is `C^n` there,
its derivatives are the sums of the derivatives of the terms, and they are at most `A' e^{-c_n|φ - i|/2}`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

/-- Leibniz's bound at a point of an open set where both factors are `C^n`. -/
theorem norm_iter_mul_le_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {s : Set E}
    (hs : IsOpen s) {n : ℕ} (hf : ∀ x ∈ s, ContDiffAt ℝ n f x) (hg : ∀ x ∈ s, ContDiffAt ℝ n g x) {x : E}
    (hx : x ∈ s) {m : ℕ} (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (m - j) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le (fun y hy => (hf y hy).contDiffWithinAt)
    (fun y hy => (hg y hy).contDiffWithinAt) hs.uniqueDiffOn hx (n := m) (by exact_mod_cast hm)
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hx] using h

/-- `Σ_j C(m,j) j! (m-j)! = (m+1)!`. -/
theorem sum_choose_fact (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
      ((m + 1).factorial : ℝ) := by
  have h : ∀ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
      (m.factorial : ℝ) := fun j hj => by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ]
  push_cast; ring

/-- The product of two functions with derivatives at most `j! a D^j` and `j! b D^j`. -/
theorem mul_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {s : Set E}
    (hs : IsOpen s) {n : ℕ} (hf : ∀ x ∈ s, ContDiffAt ℝ n f x) (hg : ∀ x ∈ s, ContDiffAt ℝ n g x) {x : E}
    (hx : x ∈ s) {a b D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hfb : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ j.factorial * a * D ^ j)
    (hgb : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ j.factorial * b * D ^ j) {m : ℕ} (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ (m + 1).factorial * (a * b) * D ^ m := by
  refine (norm_iter_mul_le_open hs hf hg hx hm).trans ?_
  calc ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (m - j) g x‖
      ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (j.factorial * a * D ^ j) *
          ((m - j).factorial * b * D ^ (m - j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb j (hjm.trans hm)) (by positivity))
          (hgb (m - j) ((Nat.sub_le m j).trans hm)) (norm_nonneg _) (by positivity)
    _ = (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) *
          (a * b) * D ^ m := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have : D ^ m = D ^ j * D ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' hjm]
        rw [this]; ring
    _ = (m + 1).factorial * (a * b) * D ^ m := by rw [sum_choose_fact]

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ} {G : GaugeKernels ℤ N T} {b : ℕ}

/-- The slice `B(t) = Σ_r t_r (Y_r at e_r)`. -/
def sl {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (t : Fin k → ℝ) : Field ℤ (Lie N) :=
  0 + ∑ r, t r • atLink (es r) (Ys r)

/-- The term `τ` of `𝒩(φ,i)` along the slice. -/
def nzTerm (tg : GaugeTarget ℤ N T) (G : GaugeKernels ℤ N T) {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N)
    (φ : GLab N) (i : FLab N) (τ : T) (t : Fin k → ℝ) : ℝ :=
  if tg.comp τ then G.inv (expField (sl es Ys t)) φ τ * G.k (expField (sl es Ys t)) τ i else 0

/-- **The terms of `𝒩` along a slice.** -/
theorem nz_terms (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) (H : HaarChart N) (hN : 0 < N) (hδ : 0 < δ)
    {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (φ : GLab N) (i : FLab N) (τ : T),
      ∀ t ∈ Metric.ball (0 : Fin k → ℝ) ρ, ContDiffAt ℝ n (nzTerm tg G es Ys φ i τ) t ∧
        ∀ m ≤ n, ‖iteratedFDeriv ℝ m (nzTerm tg G es Ys φ i τ) t‖ ≤
          if tg.comp τ then A * Real.exp (-(c / (n + 1) *
            ((pdist φ.1 (tg.site τ) : ℝ) + (pdist (tg.site τ) i.1.1 : ℝ)))) else 0 := by
  obtain ⟨ρ₁, hρ₁, D₁, hD₁, h₁⟩ := near_inv hG hc H hN hδ es Ys n
  obtain ⟨ρ₂, hρ₂, D₂, hD₂, h₂⟩ := near_k hG hc H hN hδ es Ys n
  set D := max (max D₁ D₂) 1 with hDdef
  have hD1 : 1 ≤ D := le_max_right _ _
  set K := kSum c C N n with hK
  have hK0 : 0 ≤ K := kSum_nonneg c C N n
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, (n + 1).factorial * (K * K) * D ^ n, by positivity,
    fun φ i τ t ht => ?_⟩
  have hball : Metric.ball (0 : Fin k → ℝ) (min ρ₁ ρ₂) ⊆ Metric.ball 0 ρ₁ ∩ Metric.ball 0 ρ₂ :=
    fun x hx => ⟨Metric.ball_subset_ball (min_le_left _ _) hx, Metric.ball_subset_ball (min_le_right _ _) hx⟩
  by_cases hτ : tg.comp τ
  · have hfun : nzTerm tg G es Ys φ i τ = fun t =>
        G.inv (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) φ τ *
          G.k (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) τ i := by
      funext t; simp [nzTerm, sl, hτ]
    rw [hfun]
    have hf : ∀ x ∈ Metric.ball (0 : Fin k → ℝ) (min ρ₁ ρ₂), ContDiffAt ℝ n
        (fun t : Fin k → ℝ => G.inv (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) φ τ) x :=
      fun x hx => (h₁ φ τ x (hball hx).1).1
    have hg : ∀ x ∈ Metric.ball (0 : Fin k → ℝ) (min ρ₁ ρ₂), ContDiffAt ℝ n
        (fun t : Fin k → ℝ => G.k (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) τ i) x :=
      fun x hx => (h₂ τ i x (hball hx).2).1
    refine ⟨(hf t ht).mul (hg t ht), fun m hm => ?_⟩
    rw [if_pos hτ]
    set e₁ := Real.exp (-(c / (n + 1) * (pdist φ.1 (tg.site τ) : ℝ)))
    set e₂ := Real.exp (-(c / (n + 1) * (pdist (tg.site τ) i.1.1 : ℝ)))
    have hb := mul_bound Metric.isOpen_ball hf hg ht (a := K * e₁) (b := K * e₂) (D := D) (by positivity)
      (by positivity) (fun j hj => ?_) (fun j hj => ?_) hm
    · refine hb.trans ?_
      have he : Real.exp (-(c / (n + 1) * ((pdist φ.1 (tg.site τ) : ℝ) + (pdist (tg.site τ) i.1.1 : ℝ)))) =
          e₁ * e₂ := by rw [← Real.exp_add]; ring_nf
      rw [he]
      have h1 : ((m + 1).factorial : ℝ) ≤ (n + 1).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have h2 : D ^ m ≤ D ^ n := pow_le_pow_right₀ hD1 hm
      have h3 : K * e₁ * (K * e₂) = K * K * (e₁ * e₂) := by ring
      rw [h3]
      calc ((m + 1).factorial : ℝ) * (K * K * (e₁ * e₂)) * D ^ m
          ≤ (n + 1).factorial * (K * K * (e₁ * e₂)) * D ^ n := by gcongr
        _ = (n + 1).factorial * (K * K) * D ^ n * (e₁ * e₂) := by ring
    · refine ((h₁ φ τ t (hball ht).1).2 j hj).trans ?_
      have : D₁ ^ j ≤ D ^ j := pow_le_pow_left₀ hD₁ ((le_max_left _ _).trans (le_max_left _ _)) j
      calc (j.factorial : ℝ) * (K * e₁) * D₁ ^ j ≤ j.factorial * (K * e₁) * D ^ j := by gcongr
        _ = _ := rfl
    · refine ((h₂ τ i t (hball ht).2).2 j hj).trans ?_
      have : D₂ ^ j ≤ D ^ j := pow_le_pow_left₀ hD₂ ((le_max_right _ _).trans (le_max_left _ _)) j
      calc (j.factorial : ℝ) * (K * e₂) * D₂ ^ j ≤ j.factorial * (K * e₂) * D ^ j := by gcongr
        _ = _ := rfl
  · have hfun : nzTerm tg G es Ys φ i τ = 0 := by funext t; simp [nzTerm, hτ]
    rw [hfun, if_neg hτ]
    exact ⟨contDiffAt_const, fun m _ => by simp⟩

theorem tsum_exp_at (a : ℝ) (z : Pt ℤ) :
    ∑' x : Pt ℤ, Real.exp (-(a * (pdist z x : ℝ))) = Lib.Misc.Sp a := by
  have e := (Equiv.subRight z).tsum_eq (fun x : Pt ℤ => Real.exp (-(a * (pdist x 0 : ℝ))))
  unfold Lib.Misc.Sp
  rw [← e]
  refine tsum_congr fun x => ?_
  simp [YMFlow.Lib.Series.pdist_eq_sub z x]

/-- The triangle inequality splits the weight of a term of `𝒩`. -/
theorem exp_two_le {a : ℝ} (ha : 0 ≤ a) (x y z : Pt ℤ) :
    Real.exp (-(a * ((pdist x y : ℝ) + (pdist y z : ℝ)))) ≤
      Real.exp (-(a / 2 * (pdist x z : ℝ))) * Real.exp (-(a / 2 * (pdist x y : ℝ))) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : (pdist x z : ℝ) ≤ pdist x y + pdist y z := by
    exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle x y z
  have h0 : (0 : ℝ) ≤ pdist y z := Nat.cast_nonneg _
  nlinarith

/-- **`𝒩` along a slice**: the series over the target labels is `C^n` on a ball, its derivatives are the sums
of the derivatives of the terms, absolutely, and they are at most `A' e^{-c_n|φ - i|/2}`. -/
theorem nz_slice (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
    (hc : 0 < c) (H : HaarChart N) (hN : 0 < N) (hδ : 0 < δ) {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N)
    (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A' : ℝ, 0 ≤ A' ∧ ∀ (φ : GLab N) (i : FLab N),
      (∀ t ∈ Metric.ball (0 : Fin k → ℝ) ρ, ContDiffAt ℝ n (fun t => ∑' τ, nzTerm tg G es Ys φ i τ t) t) ∧
      ∀ m ≤ n, ∀ t ∈ Metric.ball (0 : Fin k → ℝ) ρ,
        Summable (fun τ => ‖iteratedFDeriv ℝ m (nzTerm tg G es Ys φ i τ) t‖) ∧
        iteratedFDeriv ℝ m (fun t => ∑' τ, nzTerm tg G es Ys φ i τ t) t =
          ∑' τ, iteratedFDeriv ℝ m (nzTerm tg G es Ys φ i τ) t ∧
        ‖iteratedFDeriv ℝ m (fun t => ∑' τ, nzTerm tg G es Ys φ i τ t) t‖ ≤
          A' * Real.exp (-(c / (n + 1) / 2 * (pdist φ.1 i.1.1 : ℝ))) := by
  obtain ⟨ρ, hρ, A, hA, hterm⟩ := nz_terms hG hc H hN hδ es Ys n
  obtain ⟨M, hM⟩ := summable_target hb htg
  set a := c / (n + 1) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨ρ, hρ, M * A * Lib.Misc.Sp (a / 2), by have := Lib.Misc.Sp_nonneg (a / 2); positivity, fun φ i => ?_⟩
  set f : Pt ℤ → ℝ := fun x => A * Real.exp (-(a * ((pdist φ.1 x : ℝ) + (pdist x i.1.1 : ℝ)))) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have hfle : ∀ x, f x ≤ A * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) *
      Real.exp (-(a / 2 * (pdist φ.1 x : ℝ))) := fun x => by
    rw [hf, mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_two_le ha0.le φ.1 x i.1.1) hA
  have he : Summable fun x : Pt ℤ => Real.exp (-(a / 2 * (pdist φ.1 x : ℝ))) := by
    simpa only [YMFlow.Lib.LatticeSym.pdist_comm' φ.1] using YMFlow.Lib.Ward.summable_exp_pdist (half_pos ha0) φ.1
  have hfs : Summable f := (he.mul_left
    (A * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))))).of_nonneg_of_le hf0 hfle
  obtain ⟨hvs, hvb⟩ := hM f hfs hf0
  set v : ℕ → T → ℝ := fun _ τ => if tg.comp τ then f (tg.site τ) else 0 with hv
  have hb' : ∀ m ≤ n, ∀ τ, ∀ t ∈ Metric.ball (0 : Fin k → ℝ) ρ,
      ‖iteratedFDeriv ℝ m (nzTerm tg G es Ys φ i τ) t‖ ≤ v m τ := fun m hm τ t ht => by
    refine ((hterm φ i τ t ht).2 m hm).trans (le_of_eq ?_)
    simp only [hv, hf]
  have hcd : ∀ τ, ∀ t ∈ Metric.ball (0 : Fin k → ℝ) ρ, ContDiffAt ℝ n (nzTerm tg G es Ys φ i τ) t :=
    fun τ t ht => (hterm φ i τ t ht).1
  have hT := YMFlow.Lib.Series.iteratedFDeriv_tsum_local Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hρ) hcd (u := v) (fun _ _ => hvs) hb'
  have hC := YMFlow.Lib.Series.contDiffOn_tsum_local Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hρ) hcd (u := v) (fun _ _ => hvs) hb'
  refine ⟨fun t ht => hC.contDiffAt (Metric.isOpen_ball.mem_nhds ht), fun m hm t ht => ?_⟩
  have hsum : Summable (fun τ => ‖iteratedFDeriv ℝ m (nzTerm tg G es Ys φ i τ) t‖) :=
    hvs.of_nonneg_of_le (fun _ => norm_nonneg _) fun τ => hb' m hm τ t ht
  refine ⟨hsum, hT m hm t ht, ?_⟩
  rw [hT m hm t ht]
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum (fun τ => hb' m hm τ t ht) hvs).trans ?_)
  refine hvb.trans ?_
  have h2 : ∑' x, f x ≤ A * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) * Lib.Misc.Sp (a / 2) := by
    rw [← tsum_exp_at (a / 2) φ.1, ← tsum_mul_left]
    exact hfs.tsum_le_tsum hfle (he.mul_left _)
  calc (M : ℝ) * ∑' x, f x ≤ M * (A * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) * Lib.Misc.Sp (a / 2)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = M * A * Lib.Misc.Sp (a / 2) * Real.exp (-(a / 2 * (pdist φ.1 i.1.1 : ℝ))) := by ring

end YMFlow.M3.Proofs.FieldEnergyS
