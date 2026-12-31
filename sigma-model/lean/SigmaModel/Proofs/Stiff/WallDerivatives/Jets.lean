module

public import SigmaModel.Proofs.Stiff.Taylor.Terms
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# ConditionalWallDerivatives: jets of the spins with decay in the labels

P2:L2552–2562. The jet data of `ConditionalTaylor` with the decay rate half the prediction
rate and derivatives through order eight, for the spins and the coarse directions which the
history reads.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor

variable {K : Consts} {d : ℕ}

/-- The jet data: an additional open condition on the coarse variables, scale one, and the
rate half the prediction rate. -/
noncomputable def jets (P : Pt K d) (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O)
    (hV : P.p₀.1 ∈ O) : JetData P.Par P.g.Y where
  U := P.Q.U ∩ Prod.fst ⁻¹' O
  isOpen := P.Q.isOpen.inter (hO.preimage continuous_fst)
  p := P.p₀
  mem := ⟨P.Q.mem, hV⟩
  m := P.m
  dir := P.dir
  lab := P.lab
  δ := P.dist
  δ_nonneg _ _ := Nat.cast_nonneg _
  δ_triangle := P.Q.δ_triangle
  τ := 1
  τ_pos := one_pos
  τ_le := le_rfl
  r := K.a / 2
  r_nonneg := (half_pos K.a_pos).le

/-- Composition with a fixed function on a compact set, with scale one. -/
theorem bd_outer {E α F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : JetData E α} {z : α} {f : E → F} {g : F → G} {W : Set F}
    (hW : IsOpen W) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g W) (hfs : ContDiffOn ℝ (⊤ : ℕ∞) f R.U)
    (hm : MapsTo f R.U W) {Γ C V : ℝ} (hΓ : 0 ≤ Γ)
    (hgb : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k g (f R.p)‖ ≤ Γ) (hf : R.DJ z 8 f 0 C 0)
    (hC : 0 ≤ C) (hv : ‖g (f R.p)‖ ≤ V) (hV : 0 ≤ V) :
    R.Bd z 8 (fun p => g (f p)) 0 (max V (JetData.compConst 8 Γ C)) 0 :=
  JetData.bd_comp hW hg hfs hm hΓ hgb hf hC le_rfl (by rwa [zpow_zero, mul_one]) hV

/-- Derivative bounds of a linear reading which is supported at the labels of its anchor. -/
theorem dj_read (P : Pt K d) (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (z : P.g.Y) (L : P.Par →L[ℝ] F)
    (hL : ∀ i, ‖L (P.dir i)‖ ≤ 1 ∧ (L (P.dir i) ≠ 0 → P.lab i = z)) :
    (jets P O hO hV).DJ z 8 L 0 1 0 := by
  refine JetData.DJ_clm L zero_le_one fun i => ?_
  change ‖L (P.dir i)‖ ≤ 1 * (1 : ℝ)^((0 : ℤ)-1) * Real.exp (-(K.a/2) * P.dist z (P.lab i))
  rw [one_zpow, mul_one, one_mul]
  by_cases h : L (P.dir i) = 0
  · rw [h, norm_zero]
    exact Real.exp_nonneg _
  have h0 : P.dist z z = 0 := by
    change ((siteDist z z : ℕ) : ℝ) = 0
    rw [(Bg.PathGeometry.dist_zero_iff z z).mpr rfl, Nat.cast_zero]
  rw [(hL i).2 h, h0, mul_zero, Real.exp_zero]
  exact (hL i).1

/-- The bounds on the annulus for the radial projection. -/
theorem hat_jets (n : ℕ) : ∃ Γ : ℝ, 0 < Γ ∧ ∀ v : Amb n, 1/2 ≤ ‖v‖ → ‖v‖ ≤ 2 →
    ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (hat : Amb n → Amb n) v‖ ≤ Γ := by
  have hA : IsCompact {v : Amb n | 1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2} := by
    refine (isCompact_closedBall (0 : Amb n) 2).of_isClosed_subset ?_ fun v hv => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa using hv.2
  obtain ⟨Γ, h, b⟩ := JetData.compact_jets (isOpen_ne (x := (0 : Amb n))) hA
    (fun v hv => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hv.1)) (hat_contDiffOn n) 8
  exact ⟨Γ, h, fun v h1 h2 => b v ⟨h1, h2⟩⟩

/-- The normalized coarse spins. -/
theorem bd_Vh (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d) (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O) (Y : P.g.Y),
      (jets P O hO hV).Bd Y 8 (P.Vh Y) 0 C 0 := by
  obtain ⟨Γ, hΓ, hb⟩ := hat_jets (d+1)
  refine ⟨max 1 (JetData.compConst 8 Γ 1), zero_le_one.trans (le_max_left _ _),
    fun P O hO hV Y => ?_⟩
  set L : P.Par →L[ℝ] Amb (d+1) := (ContinuousLinearMap.proj Y).comp
    (ContinuousLinearMap.fst ℝ (P.g.Y → Amb (d+1)) (EuclidCoords P.g.X d)) with hL
  have hLp : L P.p₀ = P.V Y := rfl
  have h1 : ‖(P.V Y : Amb (d+1))‖ = 1 := norm_spin _
  refine bd_outer (R := jets P O hO hV) (f := L) (g := hat) (isOpen_ne (x := 0))
    (hat_contDiffOn (d+1)) L.contDiff.contDiffOn (fun p hp => P.V_ne hp.1 Y) hΓ.le
    (fun k hk => ?_) (dj_read P O hO hV Y L fun i => ?_) zero_le_one ?_ zero_le_one
  · refine hb (L P.p₀) ?_ ?_ k hk <;> rw [hLp, h1] <;> norm_num
  · refine ⟨(P.field_dir Y i).1, fun h => ?_⟩
    have := (P.field_dir Y i).2 h
    unfold Pt.lab
    rw [this]
    rfl
  · change ‖hat (L P.p₀)‖ ≤ 1
    rw [hLp, norm_hat (norm_pos_iff.mp (by rw [h1]; norm_num))]

/-- The kernel sum of the prediction with half of its decay removed. -/
theorem sum_P_half (P : Pt K d) (x : P.g.X) :
    ∑ Y, |P.g.P P.D.φ P.D.incoming.K x Y| *
      Real.exp ((K.a/2) * P.dist (P.g.index x) Y) ≤ K.B * K.S := by
  have h := mul_le_mul_of_nonneg_left (P.moment_le 0 (by norm_num) (P.g.index x)) K.B_pos.le
  rw [Finset.mul_sum] at h
  refine le_trans (Finset.sum_le_sum fun Y _ => ?_) h
  rw [pow_zero, one_mul]
  refine (mul_le_mul_of_nonneg_right (P.P_le x Y) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The unnormalized prediction. -/
theorem bd_PV (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d) (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O) (x : P.g.X),
      (jets P O hO hV).Bd (P.g.index x) 8 (P.PV x) 0 C 0 := by
  obtain ⟨C, hC, hv⟩ := bd_Vh K d
  refine ⟨C * (K.B * K.S), mul_nonneg hC
    (mul_nonneg K.B_pos.le (zero_le_one.trans K.S_pos)), fun P O hO hV x => ?_⟩
  have h := JetData.Bd.sum (Q := jets P O hO hV) (z := P.g.index x) (N := 8) (κ := 0) (ρ := 0)
    Finset.univ (f := fun Y p => P.g.P P.D.φ P.D.incoming.K x Y • P.Vh Y p)
    (c := fun Y => |P.g.P P.D.φ P.D.incoming.K x Y| *
      (C * Real.exp ((K.a/2) * P.dist (P.g.index x) Y)))
    fun Y _ => ((hv P O hO hV Y).anchor (P.g.index x)).const_smul _
  refine h.mono le_rfl le_rfl ?_
  have h2 := mul_le_mul_of_nonneg_left (sum_P_half P x) hC
  rw [Finset.mul_sum] at h2
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun Y _ => by ring)) h2

/-- The aligned spins. -/
theorem bd_Th (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d) (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O) (x : P.g.X),
      (jets P O hO hV).Bd (P.g.index x) 8 (P.Th x) 0 C 0 := by
  obtain ⟨Γ, hΓ, hb⟩ := hat_jets (d+1)
  obtain ⟨C, hC, hv⟩ := bd_PV K d
  refine ⟨max 1 (JetData.compConst 8 Γ C), zero_le_one.trans (le_max_left _ _),
    fun P O hO hV x => ?_⟩
  have h := hv P O hO hV x
  have hp : P.PV x P.p₀ = P.PV0 x := P.PV_base x
  have hn := P.PV0_norm x
  refine bd_outer (R := jets P O hO hV) (f := P.PV x) (g := hat) (isOpen_ne (x := 0))
    (hat_contDiffOn (d+1)) h.smooth (fun p hq => P.PV_ne hq.1 x) hΓ.le (fun k hk => ?_)
    h.toDJ hC ?_ zero_le_one
  · change ‖iteratedFDeriv ℝ k hat (P.PV x P.p₀)‖ ≤ Γ
    rw [hp]
    exact hb _ (le_trans (by norm_num) hn.1) (hn.2.trans (by norm_num)) k hk
  · change ‖hat (P.PV x P.p₀)‖ ≤ 1
    rw [hp, norm_hat (P.PV0_ne x)]

/-- The truncated coordinate, at one scale. -/
theorem bd_uu (K : Consts) (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d), P.τ = τ → ∀ (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O)
      (x : P.g.X), (jets P O hO hV).Bd (P.g.index x) 8 (P.uu x) 0 C 0 := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (cutCoord K.χ τ : Amb d → Amb d) := by
    have h : (cutCoord K.χ τ : Amb d → Amb d) = fun w => τ • cutMap K.χ (τ⁻¹ • w) := by
      funext w
      unfold cutCoord cutMap
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, ← div_eq_inv_mul, smul_comm,
        smul_smul τ, mul_inv_cancel₀ hτ.ne', one_smul]
    rw [h]
    exact ((cutMap_smooth _).comp (contDiff_id.const_smul _)).const_smul _
  have hsupp : HasCompactSupport (cutCoord K.χ τ : Amb d → Amb d) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (τ/16)) fun w hw => ?_
    rw [mem_closedBall_zero_iff, not_le] at hw
    unfold cutCoord
    rw [K.χ.zero _ (by rw [ge_iff_le, le_div_iff₀ hτ]; linarith), zero_smul]
  have hb : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ w : Amb d, ‖iteratedFDeriv ℝ k (cutCoord K.χ τ : Amb d → Amb d) w‖ ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (hsupp.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (hsm.continuous_iteratedFDeriv (by exact_mod_cast le_top (a := (k : ℕ∞))))
    exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩
  choose B hB0 hB using hb
  set Γ := ∑ k ∈ Finset.range 9, B k with hΓ
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun k _ => hB0 k
  refine ⟨max τ (JetData.compConst 8 Γ 1), hτ.le.trans (le_max_left _ _),
    fun P hP O hO hV x => ?_⟩
  have he : P.uu x = fun p => cutCoord K.χ τ (P.read x p) := by
    funext p
    unfold Pt.uu
    rw [P.trunc, ← hP]
    rfl
  rw [he]
  refine bd_outer (R := jets P O hO hV) (f := P.read x) isOpen_univ
    hsm.contDiffOn (P.read x).contDiff.contDiffOn (mapsTo_univ _ _) hΓ0 (fun k hk => ?_)
    (dj_read P O hO hV (P.g.index x) (P.read x) fun i => ?_) zero_le_one ?_ hτ.le
  · exact (hB k _).trans (Finset.single_le_sum (f := B) (fun k _ => hB0 k)
      (Finset.mem_range.mpr (by omega)))
  · refine ⟨(P.read_dir x i).1, fun h => ?_⟩
    have := (P.read_dir x i).2 h
    unfold Pt.lab
    rw [this]
    rfl
  · exact (norm_cutCoord_le _ hτ _).trans (by linarith)

/-- Transport from the base prediction to the moving one keeps the bounds. -/
theorem bd_transport (K : Consts) (d : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (P : Pt K d) (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O) (x : P.g.X)
      (F : P.Par → Amb (d+1)), (jets P O hO hV).Bd (P.g.index x) 8 F 0 C 0 →
      (jets P O hO hV).Bd (P.g.index x) 8
        (fun p => transport (P.T0 x) (P.Th x p) (F p)) 0 C' 0 := by
  obtain ⟨CT, hCT, hth⟩ := bd_Th K d
  have hinv : ∀ s ∈ Icc (1/2 : ℝ) 4, (0 : ℝ) < s := fun s hs => lt_of_lt_of_le (by norm_num) hs.1
  obtain ⟨Γ, hΓ, hb⟩ := JetData.compact_jets isOpen_Ioi (isCompact_Icc (a := (1/2 : ℝ)) (b := 4))
    hinv inv_contDiffOn 8
  set Ci := max 1 (JetData.compConst 8 Γ (1 + CT)) with hCi
  have hCi0 : 0 ≤ Ci := zero_le_one.trans (le_max_left _ _)
  refine ⟨C + 2^8 * (2^8 * (2^8 * CT * C) * Ci) * (1 + CT), by positivity,
    fun P O hO hV x F hF => ?_⟩
  set R := jets P O hO hV
  have h0 : (0 : ℤ) ≤ 0 + 0 := by norm_num
  have hT := hth P O hO hV x
  have hT0 : ‖P.T0 x‖ = 1 := P.norm_T0 x
  have hone : R.Bd (P.g.index x) 8 (fun _ => (1 : ℝ)) 0 1 0 :=
    JetData.Bd.const zero_le_one (by rw [zpow_zero, mul_one, norm_one])
  have hin : R.Bd (P.g.index x) 8 (fun p => inner ℝ (P.T0 x) (P.Th x p)) 0 CT 0 := by
    have h := hT.clm_comp (innerSL ℝ (P.T0 x))
    rw [innerSL_apply_norm, hT0, one_mul] at h
    exact h
  have hden := hone.add hin
  have hbase : 1 + inner ℝ (P.T0 x) (P.Th x P.p₀) = 2 := by
    rw [P.Th_base, real_inner_self_eq_norm_sq, hT0]
    norm_num
  have hi : R.Bd (P.g.index x) 8 (fun p => (1 + inner ℝ (P.T0 x) (P.Th x p))⁻¹) 0 Ci 0 := by
    refine bd_outer (R := R) (g := fun s : ℝ => s⁻¹) isOpen_Ioi inv_contDiffOn hden.smooth
      (fun p hp => lt_trans one_pos ((P.good_of hp.1).2.2.1 x).1) hΓ.le (fun k hk => ?_)
      hden.toDJ (by positivity) ?_ zero_le_one
    · change ‖iteratedFDeriv ℝ k _ (1 + inner ℝ (P.T0 x) (P.Th x P.p₀))‖ ≤ Γ
      rw [hbase]
      exact hb 2 ⟨by norm_num, by norm_num⟩ k hk
    · change ‖(1 + inner ℝ (P.T0 x) (P.Th x P.p₀))⁻¹‖ ≤ 1
      rw [hbase]
      norm_num
  have hnum : R.Bd (P.g.index x) 8 (fun p => inner ℝ (P.Th x p) (F p)) 0 (2^8 * CT * C) 0 :=
    (hT.inner hF).mono le_rfl h0 le_rfl
  have hcoef := (hnum.mul hi).mono le_rfl h0 le_rfl
  have hsum : R.Bd (P.g.index x) 8 (fun p => P.T0 x + P.Th x p) 0 (1 + CT) 0 :=
    (JetData.Bd.const zero_le_one (by rw [zpow_zero, mul_one, hT0])).add hT
  have hprod := (hcoef.smul_fun hsum).mono le_rfl h0 le_rfl
  exact hF.sub hprod

/-- The fine spins. -/
theorem bd_qx (K : Consts) (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d), P.τ = τ → ∀ (O : Set (P.g.Y → Amb (d+1))) (hO : IsOpen O) (hV : P.p₀.1 ∈ O)
      (x : P.g.X), (jets P O hO hV).Bd (P.g.index x) 8 (P.qx x) 0 C 0 := by
  obtain ⟨CT, hCT, hth⟩ := bd_Th K d
  obtain ⟨Cu, hCu, huu⟩ := bd_uu K d hτ
  obtain ⟨Ce, hCe, htr⟩ := bd_transport K d hCu
  have hsub : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (1 - s)) (Iio 1) := fun s hs =>
    ((contDiffAt_const.sub contDiffAt_id).sqrt
      (by change (1 : ℝ) - s ≠ 0; have : s < 1 := hs; linarith)).contDiffWithinAt
  have hcpt : ∀ s ∈ Icc (0 : ℝ) (1/2), s < 1 := fun s hs => lt_of_le_of_lt hs.2 (by norm_num)
  obtain ⟨Γ, hΓ, hb⟩ := JetData.compact_jets isOpen_Iio (isCompact_Icc (a := (0 : ℝ)) (b := 1/2))
    hcpt hsub 8
  set Ch := max 1 (JetData.compConst 8 Γ (2^8 * Cu * Cu)) with hCh
  have hCh0 : 0 ≤ Ch := zero_le_one.trans (le_max_left _ _)
  refine ⟨2^8 * Ch * CT + Ce, by positivity, fun P hP O hO hV x => ?_⟩
  set R := jets P O hO hV
  have h0 : (0 : ℤ) ≤ 0 + 0 := by norm_num
  have hu := huu P hP O hO hV x
  have hsq : R.Bd (P.g.index x) 8 (fun p => ‖P.uu x p‖ ^ 2) 0 (2^8 * Cu * Cu) 0 := by
    have h := (hu.inner hu).mono le_rfl h0 le_rfl
    simp only [real_inner_self_eq_norm_sq] at h
    exact h
  have hmem : ∀ p, ‖P.uu x p‖ ^ 2 ∈ Icc (0 : ℝ) (1/2) := fun p =>
    ⟨sq_nonneg _, P.uu_sq_half x p⟩
  have hh : R.Bd (P.g.index x) 8 (P.hh x) 0 Ch 0 := by
    refine bd_outer (R := R) (g := fun s : ℝ => Real.sqrt (1 - s)) isOpen_Iio hsub
      hsq.smooth (fun p _ => hcpt _ (hmem p)) hΓ.le (fun k hk => hb _ (hmem _) k hk)
      hsq.toDJ (by positivity) ?_ zero_le_one
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact sub_le_self _ (sq_nonneg _)
  have hfu : R.Bd (P.g.index x) 8 (fun p => P.frameMap x (P.uu x p)) 0 Cu 0 := by
    have h := hu.clm_comp (P.frameMap x)
    exact h.mono le_rfl le_rfl (mul_le_of_le_one_left hCu (P.norm_frameMap_le x))
  have hex : R.Bd (P.g.index x) 8 (P.ex x) 0 Ce 0 := htr P O hO hV x _ hfu
  exact ((hh.smul_fun (hth P O hO hV x)).mono le_rfl h0 le_rfl).add hex

end SigmaModel.ConditionalWallDerivatives
