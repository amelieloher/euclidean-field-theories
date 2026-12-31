module

public import YMFlow.M2.Statements.Main

/-!
# t.xi.limit: the infinite-volume witness of Theorem t.xi

Step 3 of the proof of Theorem t.xi (05:250-270), along the Lean route: the bounds of
t.xi.cov on the large allowed tori feed M1 Witness, which gives a continuous gauge invariant witness
with the absolute floor divided by four.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace YMFlow.M2.Proofs.XiLimit

variable {N : ℕ} {ε : ℝ}

/-- The exit level is unique: `b^M ≤ R_e < b^{M'+1}` forces `M ≤ M'`. -/
private theorem exitLevel_le {K : Construction N ε} {θ δ β : ℝ} {M M' : ℕ}
    (hM : K.IsExitLevelTh θ δ β M) (hM' : K.IsExitLevelTh θ δ β M') : M ≤ M' := by
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (show 1 < K.b by have := K.three_le_b; omega)
  have h := (pow_lt_pow_iff_right₀ hb).1 (hM.1.trans_lt hM'.2)
  omega

/-- On every allowed torus of an exit setting there is an exit flow. -/
private theorem exists_flow_side {K : Construction N ε} {θ δ βbar β : ℝ} {j M : ℕ}
    (hS : K.ExitSettingTh θ δ j βbar) (hβ : βbar ≤ β) (hM : K.IsExitLevelTh θ δ β M)
    (L : ℕ+) (hL : ((K.sideA j M : ℕ+) : ℕ) ∣ (L : ℕ)) :
    ∃ F : Flow K, F.IsExitFlowTh θ j β M ∧ F.side 0 = L := by
  obtain ⟨-, -, hS⟩ := hS
  obtain ⟨M', hM', hlt, hle, hlo, hhi⟩ := hS β hβ
  have hMM : M' = M := le_antisymm (exitLevel_le hM' hM) (exitLevel_le hM hM')
  subst hMM
  obtain ⟨t, ht⟩ := hL
  have hb : 0 < K.b := K.b_pos
  have tpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have := L.pos
      rw [ht, h0, mul_zero] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  let L' : ℕ+ := ⟨K.L₀ * K.b ^ (j + M' - K.exitStepsTh θ β) * t,
    Nat.mul_pos (Nat.mul_pos K.L₀_pos (Nat.pow_pos hb)) tpos⟩
  obtain ⟨F, hn, hL', hβ0⟩ := Flow.exists_flow K (K.exitStepsTh θ β) (by omega) L'
    ⟨K.b ^ (j + M' - K.exitStepsTh θ β) * t, by simp only [L', PNat.mk_coe]; ring⟩ β hlo hhi
  have hside : F.side 0 = L := by
    apply PNat.eq
    have hpow : K.b ^ K.exitStepsTh θ β * K.b ^ (j + M' - K.exitStepsTh θ β) =
        K.b ^ j * K.b ^ M' := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    simp only [Flow.side, sideAt, PNat.mk_coe, hn, hL', L', Nat.sub_zero, ht,
      Construction.sideA]
    calc K.b ^ K.exitStepsTh θ β * (K.L₀ * K.b ^ (j + M' - K.exitStepsTh θ β) * t)
        = K.L₀ * (K.b ^ K.exitStepsTh θ β * K.b ^ (j + M' - K.exitStepsTh θ β)) * t := by ring
      _ = K.L₀ * K.b ^ j * K.b ^ M' * t := by rw [hpow]; ring
  refine ⟨F, ⟨hn, hβ0, ?_⟩, hside⟩
  show ((K.sideA j M' : ℕ+) : ℕ) ∣ ((F.side 0 : ℕ+) : ℕ)
  rw [hside, ht]
  exact dvd_mul_right _ _

/-- `Y_0` and its translate by `4h e_4` are disjoint when `h ≥ 1`. -/
private theorem disjoint_Y0 {h : ℕ} (hh : 1 ≤ h) :
    Disjoint (CondExp.Y0 h) (shiftLinks (Pi.single 3 (4 * (h : ℤ))) (CondExp.Y0 h)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he'
  simp only [CondExp.Y0, ballLinks, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Icc, Finset.mem_univ, and_true] at he hf
  have h1 := (he.1 3).2
  have h2 := (hf.1 3).1
  simp only [Pi.add_apply, Pi.single_eq_same] at h1
  have : (1 : ℤ) ≤ h := by exact_mod_cast hh
  omega

/-- `h = Rℓ_M/4 ≥ 1` for `R ≥ 4`. -/
private theorem one_le_xiHeight (K : Construction N ε) {R : ℕ} (hR : 4 ≤ R) (M : ℕ) :
    1 ≤ xiHeight K R M := by
  unfold xiHeight
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have : 1 ≤ K.b ^ M := Nat.one_le_pow _ _ K.b_pos
  nlinarith

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.XiCov.Stmt N ε K) → (_root_.YMFlow.M2.Exit.Stmt N ε K) →
    (_root_.YMFlow.Witness.Stmt N) → _root_.YMFlow.M2.XiLimit.Stmt N ε K := by
  intro N ε K hXC _ hW θ hθ Cx hCx
  obtain ⟨R, hR4, hR, c, -, -, β₁, hXC⟩ := hXC θ hθ Cx hCx
  refine ⟨R, hR4, hR, β₁, fun βss hβss δ j βbar hE => ?_⟩
  obtain ⟨a, ha, hXC⟩ := hXC βss hβss δ j βbar hE
  refine ⟨a / 4, by positivity, fun β hβ M hM μ hμ => ?_⟩
  obtain ⟨L, hLdvd, hLtop, hLconv⟩ := hμ
  obtain ⟨L₃, hXC⟩ := hXC β hβ M hM
  refine hW β (K.sideA j M) μ L hLdvd hLtop hLconv _ _
    (disjoint_Y0 (one_le_xiHeight K hR4 M)) a ha ?_
  filter_upwards [hLtop.eventually_ge_atTop L₃] with k hk
  obtain ⟨F, hF, hside⟩ := exists_flow_side hE.1 hβ hM (L k) (hLdvd k)
  generalize L k = Lk at hside hk ⊢
  subst hside
  obtain ⟨hMd, -, hcov, hcovEq, -, H, hHm, hH02, hHg, hF0, hFR⟩ := hXC F hF hk
  refine ⟨H, hHm, hH02, hHg, ?_⟩
  have e0 : CondExp.Fbar F M hMd 0 = fun U => H (InfVol.restr (CondExp.Y0 (xiHeight K R M))
      (periodic (F.side 0) U)) := funext hF0
  have eR : CondExp.Fbar F M hMd R = fun U => H (InfVol.restr (CondExp.Y0 (xiHeight K R M))
      (translate (Pi.single 3 (4 * (xiHeight K R M : ℤ))) (periodic (F.side 0) U))) := funext hFR
  rw [← e0, ← eR, hcovEq]
  exact hcov

end YMFlow.M2.Proofs.XiLimit
