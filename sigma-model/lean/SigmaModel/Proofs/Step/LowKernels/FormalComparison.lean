module

public import SigmaModel.Proofs.Step.LowKernels.RegularBounds
public import SigmaModel.Proofs.Step.LowKernels.Orders
public import SigmaModel.Proofs.Tools.GramNorm.Gram

/-! Absolute bounds of the connected coefficient differences (L2050–L2056). -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical FormalContraction

/-- A kernel is bounded by its reference kernel and their difference. -/
theorem kernel_add_difference {I J : Type} {A B : I → J → ℝ} {d : I → J → ℝ}
    {c R T : ℝ} (hB : KernelLe d c B R R)
    (hD : KernelLe d c (fun i j => A i j - B i j) T T) :
    KernelLe d c A (R + T) (R + T) := by
  have h := ObsEnergy.kernel_add hB hD
  have he : (fun i j => B i j + (A i j - B i j)) = A := by
    funext i j
    ring
  rwa [he] at h

private theorem smallOn_comparison {g : StepGrid} {O U : StepOps Lattice Lattice} {c B t : ℝ}
    (hO : O.SmallOn g Periods.plane Periods.plane c B)
    (hD : (U.sub O).SmallOn g Periods.plane Periods.plane c t) :
    U.SmallOn g Periods.plane Periods.plane c (B + t) :=
  ⟨kernel_add_difference hO.cov hD.cov, kernel_add_difference hO.pred hD.pred,
    kernel_add_difference hO.avg hD.avg, kernel_add_difference hO.root hD.root,
    kernel_add_difference hO.root' hD.root', kernel_add_difference hO.isoM hD.isoM,
    kernel_add_difference hO.isoN hD.isoN⟩

private theorem zero_inBox (σ : ℕ × ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    InBox σ (fun _ => t) 0 := by
  intro p hp S
  simpa using ht

private theorem weight_ge_one (g : StepGrid) {c : ℝ} (hc : 0 ≤ c) (Y : Lattice) :
    ∀ a, (1 : ℝ) ≤ anchorWeight g Periods.plane Periods.plane c Y a := by
  intro a
  cases a with
  | pole => rfl
  | out Z => exact Real.one_le_exp (mul_nonneg hc (plane_dist_nonneg _ _))
  | noise x => exact Real.one_le_exp (mul_nonneg hc (plane_dist_nonneg _ _))

/-- Combine the comparison of the seven input rows with the formal coefficient bound.
The input polynomial families are literally identical. -/
theorem coefficient_comparison (hBounds : FormalBounds.Stmt) (n L : ℕ) (c₀ c B : ℝ)
    (σ : ℕ × ℕ → ℝ) (hc : 0 < c) (hσ : ∀ p, 0 < σ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : StepData, X.g.IsLawful → X.g.side = L →
      X.sym.Nonempty → X.S.c₀ = c₀ → InBox σ (fun _ => B) X.poly →
      X.O.SmallOn X.g Periods.plane Periods.plane c B →
      ∀ t : ℝ, 0 ≤ t → B / 2 + t ≤ B →
      X.O.SmallOn X.g Periods.plane Periods.plane c (B / 2) →
      (X.shortO.sub X.O).SmallOn X.g Periods.plane Periods.plane c t →
      ∀ Y j, j < 6 →
        ((X.shortIn n).lowCoef j Y - (X.formalIn n).lowCoef j Y).NormLe (fun _ => 1) (K*t) := by
  obtain ⟨c', K, hc', hK, h⟩ := hBounds n L c₀ c B σ hc hσ
  refine ⟨K, hK, ?_⟩
  intro X hg hside hs hc₀ hp hO t ht htB hHalf hD Y j hj
  have hShort := smallOn_bound_mono (smallOn_comparison hHalf hD) htB
  obtain ⟨_, _, hcomp⟩ := h X.g X.sym hg hside hs Lattice Lattice
    Periods.plane Periods.plane (plane_coarse X.g) X.shortO X.poly hShort hp
  have hz : InBox σ (fun _ => t) (X.poly - X.poly) := by
    rw [sub_self]
    exact zero_inBox σ ht
  have hnorm := (hcomp X.O X.poly t ht hO hp hD hz Y).2.1 j (by omega)
  apply Tools.normLe_weight_mono (ω := anchorWeight X.g Periods.plane Periods.plane c' Y)
    (hF := ?_) (fun _ => zero_le_one) (weight_ge_one X.g hc'.le Y)
  simpa [StepData.shortIn, StepData.formalIn, formalInput, StepOps.fold_plane, hc₀] using hnorm

/-- Enlarging a single constant preserves a row comparison of exponential size. -/
theorem row_bound_mono {X : StepData} {K K' : ℝ} (hK : 1 ≤ K) (hKK : K ≤ K')
    (h : (X.shortO.sub X.O).SmallOn X.g Periods.plane Periods.plane K⁻¹
      (K * Real.exp (-K⁻¹ * X.M))) :
    (X.shortO.sub X.O).SmallOn X.g Periods.plane Periods.plane K'⁻¹
      (K' * Real.exp (-K'⁻¹ * X.M)) := by
  have hi := inv_anti₀ (zero_lt_one.trans_le hK) hKK
  apply smallOn_bound_mono (smallOn_rate_mono h hi)
  exact mul_le_mul hKK (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) X.M)]))
    (Real.exp_nonneg _) (zero_le_one.trans (hK.trans hKK))

/-- The exact orders and weighted differences, using common thresholds. -/
structure ConnectedCoefficients (n : ℕ) (X : StepData) (K : ℝ) : Prop where
  orders : ∀ Y j, j < 6 → (X.formalIn n).lowCoef j Y =
    if j = 2 then (X.formalIn n).second Y else if j = 4 then (X.formalIn n).fourth Y else 0
  comparison : ∀ Y j, j < 6 →
    ((X.shortIn n).lowCoef j Y - (X.formalIn n).lowCoef j Y).NormLe (fun _ => 1)
      (K * Real.exp (-K⁻¹ * X.M))

theorem ConnectedCoefficients.mono {n : ℕ} {X : StepData} {K K' : ℝ}
    (h : ConnectedCoefficients n X K) (hK : 1 ≤ K) (hKK : K ≤ K') :
    ConnectedCoefficients n X K' := by
  refine ⟨h.orders, fun Y j hj => ?_⟩
  have hi := inv_anti₀ (zero_lt_one.trans_le hK) hKK
  exact ⟨(h.comparison Y j hj).1, fun S => ((h.comparison Y j hj).2 S).trans
    (mul_le_mul hKK (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) X.M)]))
      (Real.exp_nonneg _) (zero_le_one.trans (hK.trans hKK)))⟩

theorem uniform_coefficients (hPred : Prediction.Stmt) (hRows : LowKernelRows.Stmt)
    (hOrders : FormalOrders.Stmt) (hBounds : FormalBounds.Stmt)
    (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => ConnectedCoefficients n X K := by
  have hR := Uniformly.mono (by omega : 2 ≤ n) (hRows n Cl hn hCl)
    (Q' := fun _ K X => (X.shortO.sub X.O).SmallOn X.g Periods.plane Periods.plane K⁻¹
      (K * Real.exp (-K⁻¹ * X.M))) (fun _ _ X _ _ h => by
        simpa [StepData.formalIn, StepData.shortIn, formalInput, StepOps.fold_plane] using h)
  obtain ⟨m, L₀, P₀, h⟩ := Uniformly.and (by omega) (regular_bounds hPred n Cl hn hCl) hR
    (fun _ _ _ _ _ _ _ hK hk h => h.mono hK hk)
    (fun _ _ _ _ _ _ _ hK hk h => row_bound_mono hK hk h)
  refine ⟨m, L₀, P₀, ?_⟩
  intro L hL σ a
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ a
  refine ⟨W₀, hW₀, ?_⟩
  intro W hW
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, ?_⟩
  intro Kc hKc
  obtain ⟨K, hK, h⟩ := h Kc hKc
  let B := 2 * (K + |a| + 1)
  have hKp := zero_lt_one.trans_le hK
  obtain ⟨K₁, hK₁, h1⟩ := coefficient_comparison hBounds n L Cl.c₀ K⁻¹
    B (positiveRates σ) (inv_pos.mpr hKp) (positiveRates_pos σ)
  obtain ⟨K₂, hK₂, h2⟩ := coefficient_comparison hBounds n (5 * L) Cl.c₀ K⁻¹
    B (positiveRates σ) (inv_pos.mpr hKp) (positiveRates_pos σ)
  let K' := max K (max K₁ K₂ * K)
  have hKK : K ≤ K' := le_max_left _ _
  have hK' : 1 ≤ K' := hK.trans hKK
  have hi := inv_anti₀ hKp hKK
  refine ⟨K', hK', ?_⟩
  intro P hP
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨H₀, ?_⟩
  intro H hH k hk X hX
  obtain ⟨hO, hD⟩ := h H hH k hk X hX
  let t := K * Real.exp (-K⁻¹ * X.M)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htK : t ≤ K := by
    dsimp [t]
    exact mul_le_of_le_one_right hKp.le (Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hKp.le))
        (Nat.cast_nonneg _)))
  have hB : K ≤ B / 2 := by dsimp [B]; linarith [abs_nonneg a]
  have hBt : B / 2 + t ≤ B := by linarith
  have hbox : InBox (positiveRates σ) (fun _ => B) X.poly := by
    intro p hp S
    exact ((coef_inBox hX.coef) p hp S).trans (by
      dsimp [B]; linarith [le_abs_self a])
  have hsym : X.sym.Nonempty := by
    rcases hX.sym with h | h
    · rw [h]; exact Finset.univ_nonempty
    · rw [h]; decide
  obtain ⟨ε, κ, C, hS, _, _⟩ := hX.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hfull := smallOn_bound_mono hO.small hB
  have hfull' : X.O.SmallOn X.g Periods.plane Periods.plane K⁻¹ B :=
    smallOn_bound_mono hO.small (hB.trans (by dsimp [B]; linarith [abs_nonneg a]))
  refine ⟨orders_at hOrders hX hCl, ?_⟩
  intro Y j hj
  have hnorm :
      ((X.shortIn n).lowCoef j Y - (X.formalIn n).lowCoef j Y).NormLe (fun _ => 1)
        (max K₁ K₂ * t) := by
    rcases hX.side with hs | hs
    · have h := h1 X hO.lawful hs hsym hc₀ hbox hfull' t ht hBt hfull hD Y j hj
      exact ⟨h.1, fun S => (h.2 S).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)⟩
    · have h := h2 X hO.lawful hs hsym hc₀ hbox hfull' t ht hBt hfull hD Y j hj
      exact ⟨h.1, fun S => (h.2 S).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)⟩
  refine ⟨hnorm.1, fun S => (hnorm.2 S).trans ?_⟩
  dsimp [t]
  rw [← mul_assoc]
  exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) X.M)]))
    (Real.exp_nonneg _) (zero_le_one.trans hK')

end SigmaModel.LowKernelEstimates

