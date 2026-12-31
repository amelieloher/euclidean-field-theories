module

public import SigmaModel.Proofs.Step.WindowTail.Assembly
public import SigmaModel.Proofs.Step.FormalBounds.Assembly

/-! Uniform weighted coefficient and covariance bounds used in the retained calculation,
L2040–L2060. Adapted from the threshold argument in this repository's
SigmaModel.Proofs.Step.WindowTail.Assembly. -/

public section

namespace SigmaModel.WindowRetained

open Classical WindowTail FormalBoundsEstimates StepEvaluation FormalContraction
  LowKernelEstimates

private theorem kernel_join {I J : Type} {A B : I → J → ℝ} {d : I → J → ℝ}
    {c R T : ℝ} (hB : KernelLe d c B R R)
    (hD : KernelLe d c (fun i j => A i j - B i j) T T) :
    KernelLe d c A (R + T) (R + T) := by
  have h := ObsEnergy.kernel_add hB hD
  have he : (fun i j => B i j + (A i j - B i j)) = A := by
    funext i j
    ring
  rwa [he] at h

theorem short_bounds (hR : LowKernelRows.Stmt) (n : ℕ) (Cl : StepClass)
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
    (FormalContraction.plane_coarse X.g) X.shortO X.poly hO hpoly
  refine ⟨hg, FormalContraction.plane_coarse X.g, hq, hc, hB, hN.le, ?_, ?_, ?_⟩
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

/-- The coefficient rate and covariance rate have positive lower thresholds, and
the two absolute budgets have upper thresholds. -/
@[expose] def RetainedFormalData (n : ℕ) (K : ℝ) (X : StepData) : Prop :=
  ∃ q c B N : ℝ, K⁻¹ ≤ q ∧ K⁻¹ ≤ c ∧ B ≤ K ∧ N ≤ K ∧
    TailBounds (X.shortIn n) 3000 q c B N

theorem RetainedFormalData.mono {n : ℕ} {X : StepData} {K K' : ℝ}
    (h : RetainedFormalData n K X) (hK : 1 ≤ K) (hKK : K ≤ K') :
    RetainedFormalData n K' X := by
  obtain ⟨q,c,B,N,hq,hc,hB,hN,h⟩ := h
  have hi := inv_anti₀ (zero_lt_one.trans_le hK) hKK
  exact ⟨q,c,B,N,hi.trans hq,hi.trans hc,hB.trans hKK,hN.trans hKK,h⟩

theorem uniform_retained_formal (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n)
    (hCl : Cl.IsValid) : Uniformly n Cl fun _ K X => RetainedFormalData n K X := by
  obtain ⟨m,L₀,P₀,hU⟩ := short_bounds LowKernelRows.proof n Cl hn hCl
  refine ⟨m,L₀,P₀,?_⟩
  intro L hL σ a
  obtain ⟨W₀,hW₀,hU⟩ := hU L hL σ a
  refine ⟨W₀,hW₀,?_⟩
  intro W hW
  obtain ⟨K₀,hK₀,hU⟩ := hU W hW
  refine ⟨K₀,hK₀,?_⟩
  intro Kc hKc
  obtain ⟨K,hK,hU⟩ := hU Kc hKc
  let B := max (2 * K) a
  let c := K⁻¹
  let τ : ℕ × ℕ → ℝ := fun p => if 0 < σ p.1 p.2 then σ p.1 p.2 else 1
  have hτ : ∀ p, 0 < τ p := by intro p; dsimp [τ]; split <;> simp_all
  have hc : 0 < c := inv_pos.mpr (zero_lt_one.trans_le hK)
  have hB : 0 ≤ B := (by linarith : 0 ≤ 2 * K).trans (le_max_left _ _)
  obtain ⟨q₁,N₁,hq₁,hN₁,h₁⟩ := bounds_at_side FormalBounds.proof n L Cl.c₀ c B τ hc hB hτ
  obtain ⟨q₂,N₂,hq₂,hN₂,h₂⟩ := bounds_at_side FormalBounds.proof n (5 * L) Cl.c₀ c B τ hc hB hτ
  let q := min q₁ q₂
  let N := max N₁ N₂
  let K' := max (max K B) (max q⁻¹ N)
  have hq : 0 < q := lt_min hq₁ hq₂
  have hKK : K ≤ K' := (le_max_left _ _).trans (le_max_left _ _)
  have hK' : 1 ≤ K' := hK.trans hKK
  refine ⟨K',hK',?_⟩
  intro P hP
  obtain ⟨H₀,hU⟩ := hU P hP
  refine ⟨H₀,?_⟩
  intro H hH k hk X hX
  obtain ⟨hg,hO⟩ := hU H hH k hk X hX
  obtain ⟨ε,κ,C,hS,hReg,_⟩ := hX.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  have hsym : X.sym.Nonempty := by
    rcases hX.sym with hs | hs
    · rw [hs]; exact Finset.univ_nonempty
    · rw [hs]; decide
  have hpoly : InBox τ (fun _ => B) X.poly := by
    intro p hp T
    obtain ⟨hpos,hbound⟩ := hX.coef p hp
    simp only [τ,ite_eq_left hpos]
    exact (hbound T).trans (le_max_right _ _)
  have hshort := smallOn_bound_mono hO (le_max_left (2 * K) a)
  have htail : TailBounds (X.shortIn n) 3000 q c B N := by
    rcases hX.side with hs | hs
    · exact tail_mono (h₁ X hg hs hsym hc₀ hpoly hshort) hq
        (min_le_left _ _) (le_max_left _ _)
    · exact tail_mono (h₂ X hg hs hsym hc₀ hpoly hshort) hq
        (min_le_right _ _) (le_max_right _ _)
  refine ⟨q,c,B,N,?_,inv_anti₀ (zero_lt_one.trans_le hK) hKK,
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_right _ _),htail⟩
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hq)
    ((le_max_left _ _).trans (le_max_right _ _) : q⁻¹ ≤ K')

end SigmaModel.WindowRetained
