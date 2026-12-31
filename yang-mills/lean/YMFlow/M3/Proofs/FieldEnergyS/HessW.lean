module

public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Critical.RY1

/-!
# l.fieldenergy, stage A5: the local terms of the second derivative of `Φ` at `Ũ^{(t)}`

The coefficients `[tⁿ]` of `t ↦ 𝒦̃(Ũ^{(t)})(e,e')` (the second derivative of `W_{∞,0}` at `Ũ^{(t)}`, `actionHess`)
are at most `C (1 + |e|)ⁿ e^{-c|e - e'|/2}` (`tc_actionHess_le`), and `t ↦ 𝒦̃(Ũ^{(t)})(e,e')` is `Cⁿ` near `0`
(`contDiffAt_actionHess`). Only the terms `a_S ∘ θ_x` with both links in `S + x` contribute; their weights are
summed over `x` and `S` with `e^{c d(S)}` (the weighted sums `hWg`, `MWg`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Weighted sums over the terms of a local action -/

theorem MWg_nonneg (W : LocalTerms N c Cj) (k j : ℕ) : 0 ≤ YMFlow.Lib.Critical.MWg W k j :=
  tsum_nonneg fun σ => YMFlow.Lib.Critical.hWg_nonneg W k j σ.1

/-- `(1 + d(S))^k ‖a_S‖_{C^j}` on the terms with `e - x, e' - x ∈ S`. -/
def wtg (W : LocalTerms N c Cj) (k j : ℕ) (e e' : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2 then
    (1 + (dOrigin q.2 : ℝ)) ^ k * (cNorm (W.a q.2) q.2 j).toReal else 0

theorem wtg_nonneg (W : LocalTerms N c Cj) (k j : ℕ) (e e' : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) :
    0 ≤ wtg W k j e e' q := by
  unfold wtg; split_ifs <;> positivity

theorem wtg_le (W : LocalTerms N c Cj) (k j : ℕ) (e e' : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) :
    wtg W k j e e' q ≤ Real.exp (-(c / 2 * pdist e.1 e'.1)) * YMFlow.Lib.Critical.hQg W k j e q := by
  unfold wtg YMFlow.Lib.Critical.hQg
  by_cases h : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2
  · rw [if_pos h, if_pos h.1]
    have hd := YMFlow.Lib.Taylor.pdist_le_dOrigin_CovOps h.1 h.2
    have he : pdist e.1 e'.1 = pdist (e.1 - q.1) (e'.1 - q.1) := by
      simp only [sub_eq_add_neg]; rw [YMFlow.Lib.Series.pdist_add_right]
    rw [← he] at hd
    have hd' : (pdist e.1 e'.1 : ℝ) ≤ dOrigin q.2 := by exact_mod_cast hd
    have hc := W.c_pos
    have h1 : 1 ≤ Real.exp (-(c / 2 * pdist e.1 e'.1)) * Real.exp (c / 2 * dOrigin q.2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    unfold YMFlow.Lib.Critical.hWg
    have hN : 0 ≤ (1 + (dOrigin q.2 : ℝ)) ^ k * (cNorm (W.a q.2) q.2 j).toReal := by positivity
    calc (1 + (dOrigin q.2 : ℝ)) ^ k * (cNorm (W.a q.2) q.2 j).toReal
        ≤ (Real.exp (-(c / 2 * pdist e.1 e'.1)) * Real.exp (c / 2 * dOrigin q.2)) *
          ((1 + (dOrigin q.2 : ℝ)) ^ k * (cNorm (W.a q.2) q.2 j).toReal) := le_mul_of_one_le_left hN h1
      _ = _ := by ring
  · rw [if_neg h]
    exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> [exact YMFlow.Lib.Critical.hWg_nonneg W k j _; exact le_rfl])

theorem wtg_sum (W : LocalTerms N c Cj) (k j : ℕ) (e e' : Link ℤ) :
    Summable (wtg W k j e e') ∧ ∑' q, wtg W k j e e' q ≤ YMFlow.Lib.Critical.MWg W k j * Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
  obtain ⟨hs, hle⟩ := YMFlow.Lib.Critical.hQg_sum W k j e
  have hs' := hs.mul_left (Real.exp (-(c / 2 * pdist e.1 e'.1)))
  have hw : Summable (wtg W k j e e') :=
    Summable.of_nonneg_of_le (wtg_nonneg W k j e e') (wtg_le W k j e e') hs'
  refine ⟨hw, ?_⟩
  calc ∑' q, wtg W k j e e' q ≤ ∑' q, Real.exp (-(c / 2 * pdist e.1 e'.1)) * YMFlow.Lib.Critical.hQg W k j e q :=
        hw.tsum_le_tsum (wtg_le W k j e e') hs'
    _ = Real.exp (-(c / 2 * pdist e.1 e'.1)) * ∑' q, YMFlow.Lib.Critical.hQg W k j e q := tsum_mul_left
    _ ≤ Real.exp (-(c / 2 * pdist e.1 e'.1)) * YMFlow.Lib.Critical.MWg W k j := by gcongr
    _ = _ := by ring


/-! ## The W-part of the second derivative at `Ũ^{(t)}` -/

section WPart

open YMFlow.Lib.Taylor

variable {ε : ℝ}

/-- A term `a_S ∘ θ_x` with a direction outside `S + x` has no derivative in it. -/
theorem phiT_β2_eq_zero {f : Field ℤ (SU N) → ℝ} {S : Finset (Link ℤ)} {U₀ : Field ℤ (SU N)} {p : Pt ℤ}
    {e e' : Link ℤ} (Y Y' : Lie N)
    (h : ((e.1 - p, e.2) : Link ℤ) ∉ S ∨ ((e'.1 - p, e'.2) : Link ℤ) ∉ S) (v : S → Lie N) :
    phiT f S U₀ (β2 S p e e' Y Y') v = 0 := by
  unfold phiT β2
  rcases h with h | h
  · rw [rv_eq_zero S p e Y h]
    exact (iteratedFDeriv ℝ 2 _ _).map_coord_zero (0 : Fin 2) (by simp)
  · rw [rv_eq_zero S p e' Y' h]
    exact (iteratedFDeriv ℝ 2 _ _).map_coord_zero (1 : Fin 2) (by simp)

/-- The bound of the coefficient of one term. -/
theorem abs_tc_term_le (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalTerms N c Cj)
    {n : ℕ} {Cw : ℝ} (hCw : 0 ≤ Cw) (hφ : ∀ (e e' : Link ℤ) (Y Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)), ∀ j ≤ n,
      ContDiffAt ℝ j (phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) 0 ∧
      ‖iteratedFDeriv ℝ j (phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) 0‖ ≤
        Cw * (‖Y‖ * ‖Y'‖) * wq W (2 + n) (4 * (2 + n)) e q)
    (e e' : Link ℤ) (Y Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) :
    |taylorCoeff n (fun t => phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (t • rB q.2 q.1 (aT K.b X)))| ≤
      (n.factorial : ℝ)⁻¹ * (Cw * (‖Y‖ * ‖Y'‖) * 3 ^ n * (1 + (pdist e.1 0 : ℝ)) ^ n) *
        wtg W (4 * (2 + n) + n) (2 + n) e e' q := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hf0 : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := by positivity
  have hpe : (0 : ℝ) ≤ (pdist e.1 0 : ℝ) := Nat.cast_nonneg _
  by_cases hin : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2
  · set w := rB q.2 q.1 (aT K.b X)
    set φ := phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')
    obtain ⟨hc, hbd⟩ := hφ e e' Y Y' q n le_rfl
    have e1 : (fun t : ℝ => φ (t • w)) = fun s => φ ((s - 0) • w) := by funext s; simp
    have h1 := abs_iteratedDeriv_line_le hc w 0 (le_refl n)
    rw [← e1] at h1
    have hw := norm_rB_aT_le K.b hb X hX q.2 q.1 e hin.1
    have hwq : wq W (2 + n) (4 * (2 + n)) e q =
        (1 + (dOrigin q.2 : ℝ)) ^ (4 * (2 + n)) * (cNorm (W.a q.2) q.2 (2 + n)).toReal := if_pos hin.1
    have hwt : wtg W (4 * (2 + n) + n) (2 + n) e e' q =
        (1 + (dOrigin q.2 : ℝ)) ^ (4 * (2 + n) + n) * (cNorm (W.a q.2) q.2 (2 + n)).toReal := if_pos hin
    rw [hwq] at hbd
    rw [hwt]
    have hd0 : (0 : ℝ) ≤ dOrigin q.2 := Nat.cast_nonneg _
    have hcn : 0 ≤ (cNorm (W.a q.2) q.2 (2 + n)).toReal := ENNReal.toReal_nonneg
    have hwn : ‖w‖ ^ n ≤ 3 ^ n * (1 + (pdist e.1 0 : ℝ)) ^ n * (1 + (dOrigin q.2 : ℝ)) ^ n := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (hw.trans (le_of_eq ?_)) n
      ring
    unfold taylorCoeff
    rw [abs_div, Nat.abs_cast, div_eq_inv_mul, mul_assoc ((n.factorial : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) hf0
    calc ‖iteratedFDeriv ℝ n φ 0‖ * ‖w‖ ^ n
        ≤ (Cw * (‖Y‖ * ‖Y'‖) * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * (2 + n)) * (cNorm (W.a q.2) q.2 (2 + n)).toReal)) *
          (3 ^ n * (1 + (pdist e.1 0 : ℝ)) ^ n * (1 + (dOrigin q.2 : ℝ)) ^ n) :=
          mul_le_mul hbd hwn (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; ring
  · have h0 : (fun t : ℝ => phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (t • rB q.2 q.1 (aT K.b X))) =
        fun _ => 0 := by
      funext t
      refine phiT_β2_eq_zero Y Y' ?_ _
      by_contra h'
      push Not at h'
      exact hin h'
    rw [h0]
    have : taylorCoeff n (fun _ : ℝ => (0 : ℝ)) = 0 := by
      unfold taylorCoeff
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_fun_zero]
      simp
    rw [this, abs_zero]
    exact mul_nonneg (mul_nonneg hf0 (by positivity)) (wtg_nonneg _ _ _ _ _ _)

/-- **The coefficients of the W-part**: `|[tⁿ] 𝒦̃(Ũ^{(t)})(e,e')| ≤ C ‖Y‖‖Y'‖ (1+|e|)ⁿ e^{-c|e-e'|/2}`. -/
theorem tc_actionHess_le (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalAction N c Cj) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e e' : Link ℤ) (Y Y' : Lie N),
      |taylorCoeff n (fun t => actionHess W.toLocalTerms (magTilde K.b X t) e e' Y Y')| ≤
        C * (‖Y‖ * ‖Y'‖) * (1 + (pdist e.1 0 : ℝ)) ^ n * Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
  obtain ⟨Cw, hCw, hφ⟩ := phi2_bound (N := N) (c := c) (Cj := Cj) n
  set M := YMFlow.Lib.Critical.MWg W.toLocalTerms (4 * (2 + n) + n) (2 + n)
  refine ⟨(n.factorial : ℝ)⁻¹ * Cw * 3 ^ n * M,
    mul_nonneg (by positivity) (MWg_nonneg _ _ _), fun e e' Y Y' => ?_⟩
  rw [← exact_W2 K X hX W e e' Y Y' n]
  set T := fun q : Pt ℤ × Finset (Link ℤ) =>
    taylorCoeff n (fun t => phiT (W.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y') (t • rB q.2 q.1 (aT K.b X)))
  set A : ℝ := (n.factorial : ℝ)⁻¹ * (Cw * (‖Y‖ * ‖Y'‖) * 3 ^ n * (1 + (pdist e.1 0 : ℝ)) ^ n)
  have hA : 0 ≤ A := by positivity
  have hT : ∀ q, |T q| ≤ A * wtg W.toLocalTerms (4 * (2 + n) + n) (2 + n) e e' q := fun q =>
    abs_tc_term_le K X hX W.toLocalTerms hCw (fun e e' Y Y' q j hj => hφ W.toLocalTerms e e' Y Y' q j hj)
      e e' Y Y' q
  obtain ⟨hs, hle⟩ := wtg_sum W.toLocalTerms (4 * (2 + n) + n) (2 + n) e e'
  have hsA := hs.mul_left A
  have hsT : Summable fun q => ‖T q‖ :=
    Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => by rw [Real.norm_eq_abs]; exact hT q) hsA
  calc |∑' q, T q| = ‖∑' q, T q‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' q, ‖T q‖ := norm_tsum_le_tsum_norm hsT
    _ ≤ ∑' q, A * wtg W.toLocalTerms (4 * (2 + n) + n) (2 + n) e e' q :=
        hsT.tsum_le_tsum (fun q => by rw [Real.norm_eq_abs]; exact hT q) hsA
    _ = A * ∑' q, wtg W.toLocalTerms (4 * (2 + n) + n) (2 + n) e e' q := tsum_mul_left
    _ ≤ A * (M * Real.exp (-(c / 2 * pdist e.1 e'.1))) := mul_le_mul_of_nonneg_left hle hA
    _ = _ := by simp only [A]; ring

/-- A sum of functions of `t` which near every `t₀` are functions of `(t - t₀) w_q` with summable derivatives is smooth. -/
theorem contDiffAt_tsum_lines {κ : Type} {V : κ → Type} [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
    {g : κ → ℝ → ℝ} {φ : ∀ q, ℝ → V q → ℝ} {w : ∀ q, V q} {b : ℕ → κ → ℝ} {n : ℕ}
    (hrep : ∀ q t₀, g q =ᶠ[𝓝 t₀] fun t => φ q t₀ ((t - t₀) • w q)) (hc : ∀ q t₀, ContDiffAt ℝ n (φ q t₀) 0)
    (hb : ∀ i ≤ n, ∀ q t₀, ‖iteratedFDeriv ℝ i (φ q t₀) 0‖ * ‖w q‖ ^ i ≤ b i q) (hs : ∀ i ≤ n, Summable (b i)) (t₁ : ℝ) :
    ContDiffAt ℝ n (fun t => ∑' q, g q t) t₁ := by
  refine (YMFlow.Lib.Series.contDiffOn_tsum' isOpen_univ isPreconnected_univ univ_nonempty (fun q => ?_) b hs ?_).1.contDiffAt
    univ_mem
  · exact fun t₀ _ => ((contDiffAt_line (hc q t₀) (w q) t₀).congr_of_eventuallyEq (hrep q t₀)).contDiffWithinAt
  · intro i hi q t₀ _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, (hrep q t₀).iteratedDeriv_eq i]
    exact (abs_iteratedDeriv_line_le (hc q t₀) (w q) t₀ hi).trans (hb i hi q t₀)

/-- A term of the second derivative at `Ũ^{(t)}` near `t₀`, in the coordinates at `Ũ^{(t₀)}`. -/
theorem hterm_line (K : Construction N ε) (X : Lie N) (W : LocalTerms N c Cj) (e e' : Link ℤ) (Y Y' : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ) :
    (fun t => hterm (W.a q.2) q.1 (magTilde K.b X t) e e' Y Y') =ᶠ[𝓝 t₀] fun t =>
      phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X t₀)) (β2 q.2 q.1 e e' Y Y') ((t - t₀) • rB q.2 q.1 (aT K.b X)) := by
  obtain ⟨δ, C, hδ, -, hJ⟩ := jet_bound (N := N) 2
  have hG := ((hJ q.2 (W.a q.2) (W.dep q.2) (W.smooth q.2) (translate q.1 (magTilde K.b X t₀)) 0
    (by rwa [norm_zero])).1).eventually (by simp)
  have hl : ContinuousAt (fun t : ℝ => ((0 : q.2 → Lie N), (t - t₀) • rB q.2 q.1 (aT K.b X))) t₀ := by fun_prop
  have h0 : ((0 : q.2 → Lie N), (t₀ - t₀) • rB q.2 q.1 (aT K.b X)) = (0, 0) := by rw [sub_self, zero_smul]
  unfold ContinuousAt at hl
  beta_reduce at hl
  rw [h0] at hl
  refine (hl.eventually hG).mono fun t ht => ?_
  beta_reduce at ht ⊢
  rw [← rB_smul] at ht ⊢
  rw [magTilde_shift K.b X t t₀]
  exact hterm_eq_phiT _ _ (W.dep q.2) _ _ _ _ _ _ _ ht

/-- Powers of the field `Ã^{(1)}` on the links of a term go into its weight. -/
theorem wq_mul_rB_pow (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalTerms N c Cj) (k m i : ℕ) (e : Link ℤ)
    (q : Pt ℤ × Finset (Link ℤ)) :
    wq W k m e q * ‖rB q.2 q.1 (aT K.b X)‖ ^ i ≤ (3 * (pdist e.1 0 : ℝ) + 3) ^ i * wq W k (m + i) e q := by
  unfold wq
  split_ifs with he
  · have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_rB_aT_le K.b (lt_of_lt_of_le (by norm_num) K.three_le_b) X hX q.2 q.1 e he) i
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, pow_add]; ring
  · simp

/-- **The W-part is smooth in `t`**. -/
theorem contDiffAt_actionHess (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalAction N c Cj)
    (e e' : Link ℤ) (Y Y' : Lie N) (n : ℕ) :
    ContDiffAt ℝ n (fun t => actionHess W.toLocalTerms (magTilde K.b X t) e e' Y Y') 0 := by
  obtain ⟨δ, C, hδ, hC, hW⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 2 n
  have hT := fun (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ) => hW W.toLocalTerms q.2 (translate q.1 (magTilde K.b X t₀))
    (β2 q.2 q.1 e e' Y Y') 0 (by rwa [norm_zero])
  refine contDiffAt_tsum_lines (b := fun i q => C * (‖Y‖ * ‖Y'‖) * ((3 * (pdist e.1 0 : ℝ) + 3) ^ i *
    wq W.toLocalTerms (2 + n) (4 * (2 + n) + i) e q)) (hterm_line K X W.toLocalTerms e e' Y Y') (fun q t₀ => (hT q t₀ n le_rfl).1)
    (fun i hi q t₀ => ?_) (fun i _ => ((summable_wq _ _ _ e).mul_left _).mul_left _) 0
  have h1 := (hT q t₀ i hi).2.trans (rv2_weight_le W.toLocalTerms q e e' Y Y' _ _ hC)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [mul_assoc (C * (‖Y‖ * ‖Y'‖))]
  exact mul_le_mul_of_nonneg_left (wq_mul_rB_pow K X hX W.toLocalTerms _ _ i e q) (by positivity)

end WPart

end YMFlow.M3.Proofs.FieldEnergyS
