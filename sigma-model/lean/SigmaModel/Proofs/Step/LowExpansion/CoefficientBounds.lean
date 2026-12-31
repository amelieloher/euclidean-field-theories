module

public import SigmaModel.Proofs.Step.LowKernels.FormalComparison
public import SigmaModel.Proofs.Step.LowKernels.Rows
public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.Orders.Proof
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! Absolute bounds and exact low orders of the ordinary exponent coefficients
in LowExpansionParts (L1949–L1960, L2040–L2048).
The uniform kernel comparison adapts this repository's
`Step/LowKernels/FormalComparison.lean` and `Step/LowKernels/Orders.lean`. -/

public section

namespace SigmaModel.LowExpansionAux

open Classical FormalContraction LowKernelEstimates StepSymmetry
open scoped Matrix

private theorem root_form_swap {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B : ℝ}
    (hε : ε.IsRoot κ c₀ c B) (hs : ε.swap = ε) (x : Lattice) :
    κ (swapAxes x) = κ x := by
  have hG := swapEdges.grad_move
  have hE := swap_root hs
  have hD := kernel_mul_move hE hG swapEdges.sign_sq
  have h1 := kernel_mul_move (kernel_transpose_move hG) hG swapEdges.sign_sq 0 x
  have h2 := kernel_mul_move (kernel_transpose_move hD) hD swapEdges.sign_sq 0 x
  have he := hε.form (swapAxes 0) (swapAxes x)
  have h0 := hε.form 0 x
  change kerMul (kerT (gradKer unitStep)) (gradKer unitStep) (swapAxes 0) (swapAxes x) =
    1 * 1 * kerMul (kerT (gradKer unitStep)) (gradKer unitStep) 0 x at h1
  change kerMul (kerT (kerMul (edgeKer ε) (gradKer unitStep)))
    (kerMul (edgeKer ε) (gradKer unitStep)) (swapAxes 0) (swapAxes x) =
      1 * 1 * kerMul (kerT (kerMul (edgeKer ε) (gradKer unitStep)))
      (kerMul (edgeKer ε) (gradKer unitStep)) 0 x at h2
  rw [h1, h2] at he
  simp only [one_mul] at he
  have h := he.symm.trans h0
  simpa [convKer, swapAxes] using h

theorem exponent_orders_at {X : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (h : X.IsRegular Cl n L σ a W Kc P H k) (hCl : Cl.IsValid) (Y : Lattice) :
    ∀ j < 4, PowerSeries.coeff j ((X.formalIn n).exponentAt Y) = 0 := by
  obtain ⟨ε, κ, C, hS, hO, hs⟩ := h.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hA : X.O.IsAdapted Cl X.g X.sym κ C (ε X.lvl) (ε (X.lvl + 1)) := by
    refine ⟨hCl, hO, ?_⟩
    rcases h.sym with hsym | hsym
    · obtain ⟨hg, hswap, hε, hε'⟩ := hs hsym
      exact Or.inr ⟨hsym, hg, root_form_swap hO.root hε, hε, hε', hswap⟩
    · exact Or.inl hsym
  have he := FormalOrders.proof Cl X.g X.O X.sym κ C _ _ hA n X.poly
    (positiveRates σ) a (positiveRates_pos σ) (coef_inBox h.coef) Lattice Lattice
    Periods.plane Periods.plane (plane_coarse X.g) Y
  rw [← hc₀] at he
  exact he.1

private theorem smallOn_add_difference {g : StepGrid} {O U : StepOps Lattice Lattice}
    {c B t : ℝ} (hO : O.SmallOn g Periods.plane Periods.plane c B)
    (hD : (U.sub O).SmallOn g Periods.plane Periods.plane c t) :
    U.SmallOn g Periods.plane Periods.plane c (B + t) :=
  ⟨kernel_add_difference hO.cov hD.cov, kernel_add_difference hO.pred hD.pred,
    kernel_add_difference hO.avg hD.avg, kernel_add_difference hO.root hD.root,
    kernel_add_difference hO.root' hD.root', kernel_add_difference hO.isoM hD.isoM,
    kernel_add_difference hO.isoN hD.isoN⟩

private theorem weight_ge_one (g : StepGrid) {c : ℝ} (hc : 0 ≤ c) (Y : Lattice) :
    ∀ a, (1 : ℝ) ≤ anchorWeight g Periods.plane Periods.plane c Y a := by
  intro a
  cases a with
  | pole => rfl
  | out Z => exact Real.one_le_exp (mul_nonneg hc (plane_dist_nonneg _ _))
  | noise x => exact Real.one_le_exp (mul_nonneg hc (plane_dist_nonneg _ _))

/-- The absolute coefficient norm of the short exponent and the error against exact kernels. -/
theorem exponent_coefficients_at (n L : ℕ) (c₀ c B : ℝ)
    (σ : ℕ × ℕ → ℝ) (hc : 0 < c) (hσ : ∀ p, 0 < σ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : StepData, X.g.IsLawful → X.g.side = L →
      X.sym.Nonempty → X.S.c₀ = c₀ → InBox σ (fun _ => B) X.poly →
      ∀ t : ℝ, 0 ≤ t → B / 2 + t ≤ B →
      X.O.SmallOn X.g Periods.plane Periods.plane c (B / 2) →
      (X.shortO.sub X.O).SmallOn X.g Periods.plane Periods.plane c t →
      ∀ Y j, j ≤ 7 →
        (PowerSeries.coeff j ((X.shortIn n).exponentAt Y)).NormLe (fun _ => 1) K ∧
        (PowerSeries.coeff j ((X.shortIn n).exponentAt Y -
          (X.formalIn n).exponentAt Y)).NormLe (fun _ => 1) (K * t) := by
  obtain ⟨c', K, hc', hK, h⟩ := FormalBounds.proof n L c₀ c B σ hc hσ
  refine ⟨K, hK, ?_⟩
  intro X hg hside hs hc₀ hp t ht htB hHalf hD Y j hj
  have hShort := smallOn_bound_mono (smallOn_add_difference hHalf hD) htB
  have hO : X.O.SmallOn X.g Periods.plane Periods.plane c B :=
    smallOn_bound_mono hHalf (by linarith)
  obtain ⟨_, hnorm, hcomp⟩ := h X.g X.sym hg hside hs Lattice Lattice
    Periods.plane Periods.plane (plane_coarse X.g) X.shortO X.poly hShort hp
  have hz : InBox σ (fun _ => t) (X.poly - X.poly) := by
    rw [sub_self]
    intro p hp S
    simpa using ht
  have hb := (hnorm Y).1 j hj
  have hd := (hcomp X.O X.poly t ht hO hp hD hz Y).1 j hj
  have hw := weight_ge_one X.g hc'.le Y
  refine ⟨?_, ?_⟩
  · have h' := Tools.normLe_weight_mono hb (fun _ => zero_le_one) hw
    simpa [StepData.shortIn, formalInput, StepOps.fold_plane, hc₀] using h'
  · have h' := Tools.normLe_weight_mono hd (fun _ => zero_le_one) hw
    simpa [StepData.shortIn, StepData.formalIn, formalInput, StepOps.fold_plane, hc₀] using h'

/-- The common short-coefficient budget, including the exponentially small first four
coefficients of the multiplied exponent. -/
structure ExponentCoefficientBounds (n : ℕ) (X : StepData) (K : ℝ) : Prop where
  norm : ∀ Y j, j ≤ 7 →
    (PowerSeries.coeff j ((X.shortIn n).exponentAt Y)).NormLe (fun _ => 1) K
  small : ∀ Y j, j < 4 →
    (PowerSeries.coeff j ((X.shortIn n).exponentAt Y)).NormLe (fun _ => 1)
      (K * Real.exp (-K⁻¹ * X.M))

theorem uniform_exponent_coefficients (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n)
    (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => ExponentCoefficientBounds n X K := by
  have hR := Uniformly.mono (by omega : 2 ≤ n) (LowKernelRows.proof n Cl hn hCl)
    (Q' := fun _ K X => (X.shortO.sub X.O).SmallOn X.g Periods.plane Periods.plane K⁻¹
      (K * Real.exp (-K⁻¹ * X.M))) (fun _ _ X _ _ h => by
        simpa [StepData.formalIn, StepData.shortIn, formalInput, StepOps.fold_plane] using h)
  obtain ⟨m, L₀, P₀, h⟩ :=
    Uniformly.and (by omega) (regular_bounds Prediction.proof n Cl hn hCl) hR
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
  obtain ⟨K₁, hK₁, h1⟩ := exponent_coefficients_at n L Cl.c₀ K⁻¹
    B (positiveRates σ) (inv_pos.mpr hKp) (positiveRates_pos σ)
  obtain ⟨K₂, hK₂, h2⟩ := exponent_coefficients_at n (5 * L) Cl.c₀ K⁻¹
    B (positiveRates σ) (inv_pos.mpr hKp) (positiveRates_pos σ)
  let K' := max K (max K₁ K₂ * K)
  have hKK : K ≤ K' := le_max_left _ _
  have hK' : 1 ≤ K' := hK.trans hKK
  have hi := inv_anti₀ hKp hKK
  have hlarge : max K₁ K₂ ≤ K' :=
    (le_mul_of_one_le_right (hK₁.le.trans (le_max_left K₁ K₂)) hK).trans
      (le_max_right _ _)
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
  have Hnorm (Y : Lattice) (j : ℕ) (hj : j ≤ 7) :
      (PowerSeries.coeff j ((X.shortIn n).exponentAt Y)).NormLe (fun _ => 1) (max K₁ K₂) ∧
      (PowerSeries.coeff j ((X.shortIn n).exponentAt Y -
        (X.formalIn n).exponentAt Y)).NormLe (fun _ => 1) (max K₁ K₂ * t) := by
    rcases hX.side with hs | hs
    · obtain ⟨hN, hD'⟩ := h1 X hO.lawful hs hsym hc₀ hbox t ht hBt hfull hD Y j hj
      exact ⟨⟨hN.1, fun S => (hN.2 S).trans (le_max_left _ _)⟩,
        ⟨hD'.1, fun S => (hD'.2 S).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)⟩⟩
    · obtain ⟨hN, hD'⟩ := h2 X hO.lawful hs hsym hc₀ hbox t ht hBt hfull hD Y j hj
      exact ⟨⟨hN.1, fun S => (hN.2 S).trans (le_max_right _ _)⟩,
        ⟨hD'.1, fun S => (hD'.2 S).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)⟩⟩
  refine ⟨fun Y j hj => ⟨(Hnorm Y j hj).1.1, fun S => ((Hnorm Y j hj).1.2 S).trans hlarge⟩,
    fun Y j hj => ?_⟩
  have hn' := (Hnorm Y j (by omega)).2
  rw [map_sub, exponent_orders_at hX hCl Y j hj, sub_zero] at hn'
  refine ⟨hn'.1, fun S => (hn'.2 S).trans ?_⟩
  dsimp [t]
  rw [← mul_assoc]
  exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) X.M)]))
    (Real.exp_nonneg _) (zero_le_one.trans hK')

end SigmaModel.LowExpansionAux
