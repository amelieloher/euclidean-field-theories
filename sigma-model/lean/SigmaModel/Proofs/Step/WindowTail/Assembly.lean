module

public import SigmaModel.Proofs.Step.WindowTail.Proof
public import SigmaModel.Proofs.Step.LowKernels.Rows
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! Uniform constants in LowWindowTailBound (L2050–L2060). -/

public section

namespace SigmaModel.WindowTail

open Classical FormalBoundsEstimates StepEvaluation FormalContraction LowKernelEstimates

private theorem kernel_join {I J : Type} {A B : I → J → ℝ} {d : I → J → ℝ}
    {c R T : ℝ} (hB : KernelLe d c B R R)
    (hD : KernelLe d c (fun i j => A i j - B i j) T T) :
    KernelLe d c A (R + T) (R + T) := by
  have h := ObsEnergy.kernel_add hB hD
  have he : (fun i j => B i j + (A i j - B i j)) = A := by
    funext i j
    ring
  rwa [he] at h

private theorem short_bounds (hR : LowKernelRows.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => X.g.IsLawful ∧
      X.shortO.SmallOn X.g Periods.plane Periods.plane K⁻¹ (2 * K) := by
  have h := Uniformly.and (by omega : 2 ≤ n) (regular_bounds Prediction.proof n Cl hn hCl)
    (hR n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hKK h => h.mono hK hKK)
    (fun _ _ K K' X _ _ hK hKK h => by
      have hi := inv_anti₀ (zero_lt_one.trans_le hK) hKK
      apply smallOn_bound_mono (smallOn_rate_mono h hi)
      exact mul_le_mul hKK (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) X.M)]))
        (Real.exp_nonneg _) (zero_le_one.trans (hK.trans hKK)))
  apply Uniformly.mono (by omega : 2 ≤ n) h
  intro _ K X hK _ H
  obtain ⟨hO, hD⟩ := H
  have hb : K * Real.exp (-K⁻¹ * X.M) ≤ K := by
    apply mul_le_of_le_one_right (zero_le_one.trans hK)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr (zero_le_one.trans hK))) (Nat.cast_nonneg _))
  have hd : (X.shortO.sub X.O).SmallOn X.g Periods.plane Periods.plane K⁻¹ K := by
    apply smallOn_bound_mono _ hb
    simpa [StepData.shortIn, StepData.formalIn, formalInput, StepOps.fold_plane] using hD
  refine ⟨hO.lawful, ?_⟩
  have hh : X.shortO.SmallOn X.g Periods.plane Periods.plane K⁻¹ (K + K) :=
    ⟨kernel_join hO.small.cov hd.cov, kernel_join hO.small.pred hd.pred,
      kernel_join hO.small.avg hd.avg, kernel_join hO.small.root hd.root,
      kernel_join hO.small.root' hd.root', kernel_join hO.small.isoM hd.isoM,
      kernel_join hO.small.isoN hd.isoN⟩
  simpa [two_mul] using hh

private theorem bounds_at_side (hF : FormalBounds.Stmt) (n L : ℕ)
    (c₀ c B : ℝ) (σ : ℕ × ℕ → ℝ) (hc : 0 < c) (hB : 0 ≤ B)
    (hσ : ∀ p, 0 < σ p) :
    ∃ q N : ℝ, 0 < q ∧ 0 < N ∧ ∀ X : StepData, X.g.IsLawful → X.g.side = L →
      X.sym.Nonempty → X.S.c₀ = c₀ → InBox σ (fun _ => B) X.poly →
      X.shortO.SmallOn X.g Periods.plane Periods.plane c B →
      TailBounds (X.shortIn n) 3000 q c B N := by
  obtain ⟨q, N, hq, hN, h⟩ := hF n L c₀ c B σ hc hσ
  refine ⟨q, N, hq, hN, ?_⟩
  intro X hg hL hsym hc₀ hpoly hO
  have ht := h X.g X.sym hg hL hsym Lattice Lattice Periods.plane Periods.plane
    (plane_coarse X.g) X.shortO X.poly hO hpoly
  refine ⟨hg, plane_coarse X.g, hq, hc, hB, hN.le, ?_, ?_, ?_⟩
  · simpa [StepData.shortIn, formalInput, StepOps.fold_plane] using hO.cov
  · intro Z j hj
    simpa [FormalInput.term, StepData.shortIn, formalInput, StepOps.fold_plane, hc₀] using
      (ht.2.1 Z).1 (j + 2) (by omega)
  · intro Z j hj
    exact exponent_degree (X.shortIn n) Z (j + 2)

private theorem tail_mono {X : StepData} {n : ℕ} {q q' c B N N' : ℝ}
    (h : TailBounds (X.shortIn n) 3000 q c B N)
    (hq : 0 < q') (hq' : q' ≤ q) (hN : N ≤ N') :
    TailBounds (X.shortIn n) 3000 q' c B N' := by
  refine ⟨h.lawful, h.coarse, hq, h.c_pos, h.B_nonneg, h.N_nonneg.trans hN,
    h.cov, ?_, h.degree⟩
  intro Z j hj
  apply normLe_mono _ hN
  apply Tools.normLe_weight_mono (h.terms Z j hj)
    (fun a => zero_le_one.trans (anchorWeight_one_le _ _ _ hq.le Z a))
  intro a
  cases a <;> simp only [anchorWeight]
  all_goals
    first | exact le_rfl
          | exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq' (Tools.dist_nonneg _ _ _))

end SigmaModel.WindowTail

namespace SigmaModel

open Classical WindowTail FormalContraction

/-- The short-window truncation and the two absolute evaluation witnesses. -/
theorem LowWindowTailBound.proof_of (hLarge : LargeStep.Stmt) :
    LowWindowTailBound.Stmt := by
  intro _ hF _ n Cl hn hCl
  obtain ⟨C, hC, hEval⟩ := noiseless_jet n 12000
  obtain ⟨_, L₀, P₀, hU⟩ := short_bounds LowKernelRows.proof n Cl hn hCl
  obtain ⟨P₁, hL⟩ := hLarge n 24003 Cl hn
  refine ⟨0, max L₀ 2, max P₀ P₁, ?_⟩
  intro L hL₁ σ a
  obtain ⟨W₀, hW₀, hU⟩ := hU L ((le_max_left _ _).trans hL₁) σ a
  refine ⟨W₀, hW₀, ?_⟩
  intro W hW
  obtain ⟨K₀, hK₀, hU⟩ := hU W hW
  refine ⟨K₀, hK₀, ?_⟩
  intro Kc hKc
  obtain ⟨K, hK, hU⟩ := hU Kc hKc
  let B := max (2 * K) a
  let c := K⁻¹
  let τ : ℕ × ℕ → ℝ := fun p => if 0 < σ p.1 p.2 then σ p.1 p.2 else 1
  have hτ : ∀ p, 0 < τ p := by intro p; dsimp [τ]; split <;> simp_all
  have hc : 0 < c := inv_pos.mpr (zero_lt_one.trans_le hK)
  have hB : 0 ≤ B := (by linarith : 0 ≤ 2 * K).trans (le_max_left _ _)
  obtain ⟨q₁, N₁, hq₁, hN₁, h₁⟩ := bounds_at_side hF n L Cl.c₀ c B τ hc hB hτ
  obtain ⟨q₂, N₂, hq₂, hN₂, h₂⟩ := bounds_at_side hF n (5 * L) Cl.c₀ c B τ hc hB hτ
  let q := min q₁ q₂
  let N := max N₁ N₂
  let s := min (q / 8) (c / 4)
  let A := FormalBoundsEstimates.wickConstant n 3000 B * N +
    6 * WindowTail.connectedConstant n 3000 3000 B * N ^ 2 *
      DriftHighPrediction.latticeExpSum s
  let K' := max 1024 (max (4 / s) (108 * A * C))
  have hq : 0 < q := lt_min hq₁ hq₂
  have hK' : 1 ≤ K' := (by norm_num : (1 : ℝ) ≤ 1024).trans (le_max_left _ _)
  refine ⟨K', hK', ?_⟩
  intro P hP
  obtain ⟨H₀, hU⟩ := hU P ((le_max_left _ _).trans hP)
  obtain ⟨H₁, hL⟩ := hL P ((le_max_right _ _).trans hP) L
    ((le_max_right _ _).trans hL₁) K' hK'
  refine ⟨max H₀ H₁, ?_⟩
  intro H hH k hk X hX 𝕜 _ D r δ κ hA Y
  obtain ⟨hg, hO⟩ := hU H ((le_max_left _ _).trans hH) k hk X hX
  have hLarge := hL H ((le_max_right _ _).trans hH) σ a W Kc k hk X hX
  obtain ⟨ε, κ', C', hS, hReg, _⟩ := hX.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hsym : X.sym.Nonempty := by
    rcases hX.sym with h | h
    · rw [h]; exact Finset.univ_nonempty
    · rw [h]; decide
  have hpoly : InBox τ (fun _ => B) X.poly := by
    intro p hp T
    obtain ⟨hpos, hbound⟩ := hX.coef p hp
    simp only [τ, ite_eq_left hpos]
    exact (hbound T).trans (le_max_right _ _)
  have hshort := smallOn_bound_mono hO (le_max_left (2 * K) a)
  have htail : TailBounds (X.shortIn n) 3000 q c B N := by
    rcases hX.side with h | h
    · exact tail_mono (h₁ X hg h hsym hc₀ hpoly hshort) hq
        (min_le_left _ _) (le_max_left _ _)
    · exact tail_mono (h₂ X hg h hsym hc₀ hpoly hshort) hq
        (min_le_right _ _) (le_max_right _ _)
  have hr : r ≤ 8 := by rcases hA.order with rfl | rfl <;> omega
  have hE : ∀ (V : Config Lattice n) (F : Gram Lattice Lattice) (A : ℝ),
      StepEvaluation.LetterDegree 12000 F → F.NormLe (fun _ => 1) A →
      JetAt 8 1 (fun v => F.eval (X.legs Y v 0)) V (A * (C * X.b ^ 24000)) := by
    intro V F A hdeg hnorm
    exact hEval X hLarge.normal.strength Y V F A hdeg hnorm
  simpa using plane_tail X D Y htail hC hE (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hLarge r hr

end SigmaModel
