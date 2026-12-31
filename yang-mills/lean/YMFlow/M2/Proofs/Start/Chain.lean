module

public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Taylor.Taylor13

/-!
# l.start, Step 0: the chain rule for a function of `exp(sA)` (M1 6.4(e), unconditional form)

For `g` depending on the links of a finite set `Y ⊂ ℤ⁴` and `0 < s ≤ 1`, the slice
`t ↦ g(exp(s(A + Σ t_i X_i δ_{e_i})))` is, near `t = 0`, the chart `a ↦ g(exp(a) exp(sA))` composed with
`t ↦ (log(exp(s(A_y + ℓ_y t)) exp(-sA_y)))_y`. With the bound `C s^i` on the derivatives of the logarithm
(`Lib.Misc.log_bound`, for every `A`) this gives `‖D^j slice(0)‖ ≤ j! Σ_{1≤i≤j} ‖D^ig(exp(sA))‖ (Cm k r s)^j`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow Filter Topology

variable {N : ℕ}

/-- A constant for the derivatives of the logarithm of order `1, …, n`. -/
theorem exists_logC (n : ℕ) : ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n →
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s A) 0 ∧
        ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i := by
  induction n with
  | zero => exact ⟨1, le_rfl, fun i h1 h2 => absurd (h1.trans h2) (by omega)⟩
  | succ n ih =>
    obtain ⟨C₀, hC₀, h₀⟩ := ih
    obtain ⟨C₁, hC₁, h₁⟩ := YMFlow.Lib.Misc.log_bound (N := N) (n + 1) (by omega)
    refine ⟨C₀ + C₁, by linarith, fun i hi1 hin s hs0 hs1 A => ?_⟩
    have hsi : 0 ≤ s ^ i := by positivity
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · obtain ⟨a, b⟩ := h₀ i hi1 (by omega) s hs0 hs1 A
      exact ⟨a, b.trans (by nlinarith)⟩
    · have hi : i = n + 1 := by omega
      subst hi
      obtain ⟨a, b⟩ := h₁ s hs0 hs1 A
      exact ⟨a, b.trans (by nlinarith)⟩

private theorem logExp_at_zero (s : ℝ) (A : Lie N) : YMFlow.Lib.Misc.logExp s A 0 = 0 := by
  unfold YMFlow.Lib.Misc.logExp
  rw [add_zero, YMFlow.Lib.SUChart.expSU_mul_neg, YMFlow.Lib.SUChart.logSU_one]

/-- Near a zero of a continuous `B`, `exp(log(exp(s(A + B t)) exp(-sA))) exp(sA) = exp(s(A + B t))`. -/
theorem eventually_exp_logExp_mul {E : Type} [TopologicalSpace E] (B : E → Lie N) (t₀ : E)
    (hB : ContinuousAt B t₀) (hB0 : B t₀ = 0) (s : ℝ) (A : Lie N) :
    ∀ᶠ t in 𝓝 t₀, expSU (YMFlow.Lib.Misc.logExp s A (B t)) * expSU (s • A) = expSU (s • (A + B t)) := by
  set M : E → SU N := fun t => expSU (s • (A + B t)) * expSU (-(s • A)) with hM
  have hMc : ContinuousAt M t₀ :=
    ((YMFlow.Lib.SUChart.continuous_expSU.continuousAt.comp
      ((continuousAt_const.add hB).const_smul s))).mul continuousAt_const
  have hM0 : M t₀ = 1 := by
    simp only [hM, hB0, add_zero]
    exact YMFlow.Lib.SUChart.expSU_mul_neg _
  have hT : Tendsto (fun t => ((M t : SU N) : YMFlow.Lib.SUChart.Mat N)) (𝓝 t₀)
      (𝓝 (1 : YMFlow.Lib.SUChart.Mat N)) := by
    have h : ContinuousAt (fun t => ((M t : SU N) : YMFlow.Lib.SUChart.Mat N)) t₀ :=
      (continuous_subtype_val.continuousAt (x := M t₀)).comp hMc
    have h2 : ((M t₀ : SU N) : YMFlow.Lib.SUChart.Mat N) = 1 := by rw [hM0]; rfl
    rw [← h2]
    exact h
  filter_upwards [hT.eventually YMFlow.Lib.Taylor.eventually_expSU_logSU] with t ht
  have h1 : expSU (logSU (M t)) = M t := ht (M t).2
  have h2 : YMFlow.Lib.Misc.logExp s A (B t) = logSU (M t) := rfl
  rw [h2, h1, hM, mul_assoc, YMFlow.Lib.SUChart.expSU_neg_mul, mul_one]

/-- The slice of `A ↦ g(exp(sA))` at `A` in the directions `X_i` at the links `e_i`. -/
@[expose] def expSlice (g : Field ℤ (SU N) → ℝ) (s : ℝ) (A : Field ℤ (Lie N)) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) (t : Fin k → ℝ) : ℝ :=
  g (expField (s • (A + ∑ i, t i • atLink (es i) (Xs i))))

/-- The slice is, near `0`, the chart of `g` at `exp(sA)` composed with the logarithmic coordinates. -/
theorem expSlice_eventuallyEq (g : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hY : DependsOn g (Y : Set (Link ℤ))) (s : ℝ) (A : Field ℤ (Lie N)) {k : ℕ}
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    expSlice g s A es Xs =ᶠ[𝓝 0]
      chart g Y (expField (s • A)) ∘
        YMFlow.Lib.SUChart.hmap s (fun y : Y => A y.1)
          (fun y : Y => YMFlow.Lib.Misc.ellMap id es Xs y.1) := by
  have hall : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ y : Y,
      expSU (YMFlow.Lib.Misc.logExp s (A y.1) (YMFlow.Lib.Misc.ellMap id es Xs y.1 t)) *
        expSU (s • A y.1) =
      expSU (s • (A y.1 + YMFlow.Lib.Misc.ellMap id es Xs y.1 t)) := by
    rw [Filter.eventually_all]
    intro y
    exact eventually_exp_logExp_mul (fun t => YMFlow.Lib.Misc.ellMap id es Xs y.1 t) 0
      (YMFlow.Lib.Misc.ellMap id es Xs y.1).continuous.continuousAt (map_zero _) s (A y.1)
  filter_upwards [hall] with t ht
  simp only [expSlice, Function.comp_apply, chart]
  apply hY
  intro e he
  have he' : e ∈ Y := he
  have h1 := ht ⟨e, he'⟩
  have h2 : YMFlow.Lib.Misc.ellMap id es Xs e t = (∑ i, t i • atLink (es i) (Xs i)) e :=
    YMFlow.Lib.Misc.ellMap_apply id es Xs e t
  simp only [expMul, extendZero, dif_pos he', YMFlow.Lib.SUChart.hmap, expField, Pi.smul_apply,
    Pi.add_apply]
  rw [h1, h2]

private theorem norm_iteratedFDeriv_hmap_le {ι : Type} [Fintype ι] {k : ℕ} {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    {i : ℕ} (hi1 : 1 ≤ i) {s : ℝ} (hs0 : 0 < s) (A : ι → Lie N)
    (ℓ : ι → (Fin k → ℝ) →L[ℝ] Lie N) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ y, ‖ℓ y‖ ≤ ρ)
    (hlog : ∀ y, ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s (A y)) 0 ∧
      ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s (A y)) 0‖ ≤ Cm * s ^ i) :
    ‖iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.hmap s A ℓ) 0‖ ≤ (Cm * ρ * s) ^ i := by
  have hcomp : ∀ y, ContDiffAt ℝ i (fun t => YMFlow.Lib.Misc.logExp s (A y) (ℓ y t)) 0 := fun y =>
    ContDiffAt.comp (g := YMFlow.Lib.Misc.logExp s (A y)) (f := ℓ y) 0
      (by simpa using (hlog y).1) (ℓ y).contDiff.contDiffAt
  have hh : ContDiffAt ℝ i (YMFlow.Lib.SUChart.hmap s A ℓ) 0 := contDiffAt_pi.2 hcomp
  have key : ∀ y, ‖iteratedFDeriv ℝ i (fun t => YMFlow.Lib.Misc.logExp s (A y) (ℓ y t)) 0‖ ≤
      (Cm * ρ * s) ^ i := by
    intro y
    have c1 : ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s (A y)) (ℓ y 0) := by
      simpa using (hlog y).1
    have e1 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_right_of_contDiffAt (ℓ y) c1 le_rfl
    have e1' : iteratedFDeriv ℝ i (fun t => YMFlow.Lib.Misc.logExp s (A y) (ℓ y t)) 0 =
        (iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s (A y)) (ℓ y 0)).compContinuousLinearMap
          fun _ => ℓ y := e1
    rw [e1']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_zero]
    have h3 := (hlog y).2
    have h4 : ‖ℓ y‖ ^ i ≤ ρ ^ i := by gcongr; exact hρ y
    have h5 : Cm ≤ Cm ^ i := by
      calc Cm = Cm ^ 1 := (pow_one _).symm
        _ ≤ Cm ^ i := pow_le_pow_right₀ hCm1 hi1
    calc ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s (A y)) 0‖ * ‖ℓ y‖ ^ i
        ≤ (Cm * s ^ i) * ρ ^ i := by gcongr
      _ ≤ (Cm ^ i * s ^ i) * ρ ^ i := by gcongr
      _ = (Cm * ρ * s) ^ i := by ring
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => ?_
  have e3 := ContinuousLinearMap.iteratedFDeriv_comp_left (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι => Lie N) y) hh (x := 0) (i := i) le_rfl
  have e4 : (iteratedFDeriv ℝ i (YMFlow.Lib.SUChart.hmap s A ℓ) 0 m) y =
      iteratedFDeriv ℝ i (fun t => YMFlow.Lib.Misc.logExp s (A y) (ℓ y t)) 0 m :=
    (congrArg (fun F => F m) e3).symm
  rw [e4]
  exact (ContinuousMultilinearMap.le_opNorm _ m).trans (by gcongr; exact key y)

/-- **The chain rule bound** for the slice of `A ↦ g(exp(sA))`, `g` a function of the links of `Y`, of
class `C^j` at `exp(sA)` along `Y`, `0 < s ≤ 1`, directions of size at most `r`, `Cm` a constant of
`exists_logC` for the orders up to `j`. -/
theorem expSlice_bound (g : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hY : DependsOn g (Y : Set (Link ℤ))) {j : ℕ} (hj1 : 1 ≤ j) {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s A) 0 ∧
        ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (A : Field ℤ (Lie N))
    (hg : ContDiffAt ℝ j (chart g Y (expField (s • A))) 0) {k : ℕ} (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) {r : ℝ} (hr : 0 ≤ r) (hXs : ∀ i, ‖Xs i‖ ≤ r) :
    ContDiffAt ℝ j (expSlice g s A es Xs) 0 ∧
      ‖iteratedFDeriv ℝ j (expSlice g s A es Xs) 0‖ ≤
        j.factorial * (∑ i ∈ Finset.Icc 1 j, ‖derivX g Y (expField (s • A)) i‖) *
          (Cm * (k * r) * s) ^ j := by
  set A' : Y → Lie N := fun y => A y.1
  set ℓ : Y → (Fin k → ℝ) →L[ℝ] Lie N := fun y => YMFlow.Lib.Misc.ellMap id es Xs y.1
  have hev := expSlice_eventuallyEq g Y hY s A es Xs
  have hρ : ∀ y, ‖ℓ y‖ ≤ k * r := fun y => YMFlow.Lib.Misc.norm_ellMap_le id es Xs hXs y.1
  have hρ0 : (0 : ℝ) ≤ k * r := by positivity
  have h0 : YMFlow.Lib.SUChart.hmap s A' ℓ 0 = 0 := by
    funext y
    simp [YMFlow.Lib.SUChart.hmap, logExp_at_zero]
  have hh : ContDiffAt ℝ j (YMFlow.Lib.SUChart.hmap s A' ℓ) 0 := by
    refine contDiffAt_pi.2 fun y => ?_
    exact ContDiffAt.comp (g := YMFlow.Lib.Misc.logExp s (A' y)) (f := ℓ y) 0
      (by simpa using (hCm j hj1 le_rfl s hs0 hs1 (A' y)).1) (ℓ y).contDiff.contDiffAt
  have hg' : ContDiffAt ℝ j (chart g Y (expField (s • A))) (YMFlow.Lib.SUChart.hmap s A' ℓ 0) := by
    rwa [h0]
  have hc : ContDiffAt ℝ j (chart g Y (expField (s • A)) ∘ YMFlow.Lib.SUChart.hmap s A' ℓ) 0 :=
    ContDiffAt.comp (x := 0) hg' hh
  refine ⟨hc.congr_of_eventuallyEq hev, ?_⟩
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  refine YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_of_contDiffAt hj1 hg' hh
    (C := ∑ i ∈ Finset.Icc 1 j, ‖derivX g Y (expField (s • A)) i‖) (D := Cm * (k * r) * s)
    (fun i hi1 hij => ?_) (fun i hi1 hij => ?_)
  · rw [h0]
    exact Finset.single_le_sum (f := fun i => ‖derivX g Y (expField (s • A)) i‖)
      (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨hi1, hij⟩)
  · exact norm_iteratedFDeriv_hmap_le hCm1 hi1 hs0 A' ℓ hρ0 hρ fun y =>
      hCm i hi1 hij s hs0 hs1 (A' y)

end YMFlow.M2.Proofs.Start
