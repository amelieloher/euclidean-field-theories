module

public import YMFlow.M3.Proofs.Annulus.LineAtoms

/-!
# l.annulus, helper: the smooth function of a cubic graph (B:976-984)

`gF χ ψ X F q r n R (x, U, U') = η_R(x)θ_R(U,U')ψ_R(x)[tⁿ]Π_b Σ_γ exp(φ_b 𝔷)_{q_bγ}F_b(x, x + U_b - U'_b)_{γr_b}`,
`φ_b = phase(x, U_b, U'_b)`, for line data `F_b` with `BdT OL (-2) 1` (the lattice lines in transport frames on
`|z| ≥ 1`: continuum line plus the remainder of l.kernels (i) or l.insert). It is `C³`, supported in `O_R`, with
`BdR ORg (-6 + 2n) 3`: the hypotheses of `TwoSum.two_sum` with `B₃ = C R^{-9+2n}(log R)³`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ}

/-- `[tⁿ]exp(tφ_b ad_X)_{qγ} = φ_bⁿ (ad_Xⁿ)_{qγ}/n!`. -/
def phT (X : Lie N) (b : Fin 3) (q γ : LieIdx N) (p : Sp3) : T3 :=
  T3.mk fun n => (adMat X ^ (n : ℕ)) q γ / ((n : ℕ).factorial : ℝ) * phaseF b p ^ (n : ℕ)

/-- The line data: for each slot, `R`, (separation, displacement) and colours, a series in `t`. -/
abbrev LineData (N : ℕ) : Type := Fin 3 → ℝ → (Dir → ℝ) × (Dir → ℝ) → LieIdx N → LieIdx N → T3

/-- The product of the three shifted lines. -/
def gL (X : Lie N) (F : LineData N) (q r : Fin 3 → LieIdx N) (R : ℝ) (p : Sp3) : T3 :=
  ∏ b, ∑ γ, phT X b (q b) γ p * F b R (legMap b p) γ (r b)

/-- The cutoffs `η_R(x)θ_R(U,U')`. -/
def cutF (χ : ℝ → ℝ) (R : ℝ) (p : Sp3) : ℝ := etaR χ R p.1 * thetaR χ R p.2.1 p.2.2

/-- **The smooth function of a cubic graph.** -/
def gF (χ : ℝ → ℝ) (ψ : ℝ → (Dir → ℝ) → ℝ) (X : Lie N) (F : LineData N) (q r : Fin 3 → LieIdx N) (n : Fin 3)
    (R : ℝ) (p : Sp3) : ℝ :=
  cutF χ R p * ψ R p.1 * gL X F q r R p n

lemma isOpen_ORg' : ∀ R : ℝ, 32 ≤ R → IsOpen (ORg R) := fun R _ => isOpen_ORg R

lemma bdT_phT (X : Lie N) (b : Fin 3) (q γ : LieIdx N) : BdT ORg 0 0 (fun _ => phT X b q γ) :=
  BdT.phase isOpen_ORg' (bdR_phaseF b) _

lemma bdT_leg {F : ℝ → (Dir → ℝ) × (Dir → ℝ) → T3} {e : ℤ} {k : ℕ} (hF : BdT OL e k F) (b : Fin 3) :
    BdT ORg e k (fun R p => F R (legMap b p)) := fun n => by
  have := (hF n).comp (legMap b) (by norm_num) (norm_legMap b)
  exact this.mono_set isOpen_ORg' fun R hR p hp => legMap_mem (by linarith) hp b

lemma bdT_gL (X : Lie N) {F : LineData N} (hF : ∀ b γ ρ, BdT OL (-2) 1 (fun R w => F b R w γ ρ))
    (q r : Fin 3 → LieIdx N) : BdT ORg (-6) 3 (gL X F q r) := by
  have hb : ∀ b : Fin 3, BdT ORg (-2) 1 (fun R p => ∑ γ, phT X b (q b) γ p * F b R (legMap b p) γ (r b)) := by
    intro b
    refine BdT.sum _ isOpen_ORg' fun γ _ => ?_
    have := (bdT_phT X b (q b) γ).mul (bdT_leg (hF b γ (r b)) b)
    simpa using this
  exact (BdT.prod3 (es := fun _ => -2) (ks := fun _ => 1) hb).mono (by norm_num) (by norm_num)

/-! ## The cutoffs -/

variable {χ : ℝ → ℝ}

lemma cutF_smul (R : ℝ) (hR : 0 < R) (p : Sp3) : cutF χ R p = cutF χ 1 (R⁻¹ • p) := by
  have e : p = R • (R⁻¹ • p) := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  conv_lhs => rw [e]
  simp only [cutF, Prod.smul_fst, Prod.smul_snd]
  rw [etaR_smul χ hR, thetaR_smul χ hR]

lemma cutF_zero (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {p : Sp3}
    (h : enorm4 p.1 ≤ R / 8 ∨ 8 * R ≤ enorm4 p.1 ∨ R / 64 ≤ ‖p.2.1‖ ∨ R / 64 ≤ ‖p.2.2‖) : cutF χ R p = 0 := by
  unfold cutF
  rcases h with h | h | h
  · rw [etaR_zero hχ hR (Or.inl h), zero_mul]
  · rw [etaR_zero hχ hR (Or.inr h), zero_mul]
  · rw [thetaR_zero hχ hR h, mul_zero]

lemma cd_cutF (hχ : IsCutoff χ) (R : ℝ) : ContDiff ℝ ∞ (cutF χ R) :=
  ((cd_etaR hχ R).comp contDiff_fst).mul ((cd_thetaR hχ R).comp contDiff_snd)

lemma hasCompactSupport_cutF (hχ : IsCutoff χ) : HasCompactSupport (cutF χ 1) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Sp3) 8) fun p hp => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hp
  refine cutF_zero hχ one_pos ?_
  rw [Prod.norm_def, Prod.norm_def] at hp
  rcases lt_max_iff.1 hp with h | h
  · exact Or.inr (Or.inl (by linarith [YMFlow.Lib.Poly.norm_le_enorm4 p.1]))
  · rcases lt_max_iff.1 h with h | h
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

lemma bdR_cutF (hχ : IsCutoff χ) : BdR ORg 0 0 (cutF χ) := by
  have := BdR.scaled (O := ORg) (cd3 (cd_cutF hχ 1)) (hasCompactSupport_cutF hχ) (ContinuousLinearMap.id ℝ Sp3)
    isOpen_ORg'
  exact this.congr fun R hR p _ => (cutF_smul R (by linarith) p).symm

lemma tsupport_cutF (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) : tsupport (cutF χ R) ⊆ ORg R := by
  have hc : IsClosed {p : Sp3 | R / 8 ≤ enorm4 p.1 ∧ enorm4 p.1 ≤ 8 * R ∧ ‖p.2.1‖ ≤ R / 64 ∧ ‖p.2.2‖ ≤ R / 64} := by
    have c := YMFlow.Lib.Misc.continuous_enorm4
    exact (isClosed_le continuous_const (c.comp continuous_fst)).inter ((isClosed_le (c.comp continuous_fst)
      continuous_const).inter ((isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_snd))
          continuous_const)))
  refine (closure_minimal (fun p hp => ?_) hc).trans fun p hp => ?_
  · by_contra h
    simp only [mem_setOf_eq, not_and_or, not_le] at h
    refine hp (cutF_zero hχ hR ?_)
    rcases h with h | h | h | h
    · exact Or.inl h.le
    · exact Or.inr (Or.inl h.le)
    · exact Or.inr (Or.inr (Or.inl h.le))
    · exact Or.inr (Or.inr (Or.inr h.le))
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A weight of the separation on `ORg`. -/
lemma bdR_fstORg {ψ : ℝ → (Dir → ℝ) → ℝ} {e : ℤ} {k : ℕ} (hψ : BdR (OA (1 / 9) 9) e k ψ) :
    BdR ORg e k (fun R p => ψ R p.1) := by
  have := hψ.comp (ContinuousLinearMap.fst ℝ (Dir → ℝ) ((Fin 3 → Dir → ℝ) × (Fin 3 → Dir → ℝ))) le_rfl
    (ContinuousLinearMap.norm_fst_le ℝ (Dir → ℝ) ((Fin 3 → Dir → ℝ) × (Fin 3 → Dir → ℝ)))
  refine this.mono_set isOpen_ORg' fun R _ p hp => ?_
  obtain ⟨h1, h2, -, -⟩ := hp
  show (1 / 9) * R < enorm4 p.1 ∧ enorm4 p.1 < 9 * R
  exact ⟨by linarith, h2⟩

/-! ## The smooth function -/

variable {ψ : ℝ → (Dir → ℝ) → ℝ} {X : Lie N} {F : LineData N}

lemma bdR_gF (hχ : IsCutoff χ) (hψ : BdR (OA (1 / 9) 9) 0 0 ψ)
    (hF : ∀ b γ ρ, BdT OL (-2) 1 (fun R w => F b R w γ ρ)) (q r : Fin 3 → LieIdx N) (n : Fin 3) :
    BdR ORg (-6 + 2 * (n : ℕ)) 3 (gF χ ψ X F q r n) := by
  have := ((bdR_cutF hχ).mul (bdR_fstORg hψ)).mul (bdT_gL X hF q r n)
  exact (this.of_eq (by ring)).of_eqk (by ring)

lemma tsupport_gF (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) (q r : Fin 3 → LieIdx N) (n : Fin 3) :
    tsupport (gF χ ψ X F q r n R) ⊆ ORg R := by
  refine (tsupport_mul_subset_left (f := fun p => cutF χ R p * ψ R p.1)).trans
    ((tsupport_mul_subset_left (f := cutF χ R)).trans (tsupport_cutF hχ hR))

/-- **The hypotheses of `two_sum`** for `gF`. -/
theorem gF_global (hχ : IsCutoff χ) (hψ : BdR (OA (1 / 9) 9) 0 0 ψ)
    (hF : ∀ b γ ρ, BdT OL (-2) 1 (fun R w => F b R w γ ρ)) (q r : Fin 3 → LieIdx N) (n : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R → ContDiff ℝ 3 (gF χ ψ X F q r n R) ∧
      (∀ p : Sp3, 9 * R < ‖p.1‖ → gF χ ψ X F q r n R p = 0) ∧
      (∀ p, |gF χ ψ X F q r n R p| ≤ C * (R ^ (-6 + 2 * (n : ℤ)) * Real.log R ^ 3)) ∧
      ∀ p, ‖iteratedFDeriv ℝ 3 (gF χ ψ X F q r n R) p‖ ≤
        C * (R ^ (-6 + 2 * (n : ℤ)) * Real.log R ^ 3) * R⁻¹ ^ 3 := by
  obtain ⟨C, hC, hb⟩ := bdR_gF hχ hψ hF q r n
  refine ⟨C, hC, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨hcd, hd⟩ := (hb R hR).global (BdR.inv_nonneg' hR) (tsupport_gF hχ hR0 q r n)
  refine ⟨hcd, fun p hp => ?_, fun p => ?_, fun p => ?_⟩
  · refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := (tsupport_gF hχ hR0 q r n h).2.1
    linarith [YMFlow.Lib.Poly.norm_le_enorm4 p.1]
  · have := hd p 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at this
    exact this.trans (le_of_eq (by ring_nf))
  · exact (hd p 3 le_rfl).trans (le_of_eq (by ring_nf))

end YMFlow.M3.Proofs.Annulus
