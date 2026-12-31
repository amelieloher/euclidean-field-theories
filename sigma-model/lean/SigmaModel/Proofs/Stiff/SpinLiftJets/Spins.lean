module

public import SigmaModel.Proofs.Stiff.SpinLiftJets.General
public import SigmaModel.Proofs.Stiff.Taylor.Terms

/-!
# Jets through order eight of the spins q(V', z) (SpinLiftJets, P2:L2465, L2643)

The jets are bounded at a scale `σ`. It is `τ` if some differentiated fine coordinate lies
outside the region where the cutoff is the identity, and `1` otherwise, so that `σ^(-m)` is the
factor `cutLoss` of the statement. Each derivative in the coarse field attaches the fine site to
its label by the decay of the prediction; a derivative in `z` acts at its own site only.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.SpinLiftJets

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalTaylor
open SigmaModel.ConditionalTaylor (JetData)

variable {K : Consts} {d : ℕ}

/-- The scale `σ` is admissible: it is `τ`, or `1` with every differentiated fine coordinate
inside the identity region of the cutoff. -/
structure Adm (P : Pt K d) (σ : ℝ) : Prop where
  pos : 0 < σ
  le : σ ≤ 1
  site : ∀ (x : P.g.X) (i : Fin P.m), P.I i = .inl x →
    σ = P.τ ∨ (σ = 1 ∧ ‖euclidSite P.z x‖ < P.τ / 32)

/-- The jet data of the base point with the scale `σ`. -/
noncomputable abbrev Qs (P : Pt K d) {σ : ℝ} (h : Adm P σ) : JetData P.Par P.g.Y :=
  { P.Q with τ := σ, τ_pos := h.pos, τ_le := h.le }

/-- Bounds for the fixed smooth functions, uniform in the grid. -/
structure Fixed (d : ℕ) where
  Γ : ℝ
  nonneg : 0 ≤ Γ
  hatB : ∀ v : Amb (d+1), 1/2 ≤ ‖v‖ → ‖v‖ ≤ 2 → ∀ k ≤ 8,
    ‖iteratedFDeriv ℝ k (hat : Amb (d+1) → Amb (d+1)) v‖ ≤ Γ
  invB : ∀ s ∈ Icc (1/2 : ℝ) 4, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (fun s : ℝ => s⁻¹) s‖ ≤ Γ
  sqrtB : ∀ s ∈ Icc (0 : ℝ) (1/2), ∀ k ≤ 8,
    ‖iteratedFDeriv ℝ k (fun s : ℝ => Real.sqrt (1 - s)) s‖ ≤ Γ

theorem sqrt_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (1 - s)) (Iio 1) := fun s hs =>
  ((contDiffAt_const.sub contDiffAt_id).sqrt
    (by change (1 : ℝ) - s ≠ 0; have : s < 1 := hs; linarith)).contDiffWithinAt

theorem fixed_exists (d : ℕ) : Nonempty (Fixed d) := by
  have hA : IsCompact {v : Amb (d+1) | 1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2} := by
    refine (isCompact_closedBall (0 : Amb (d+1)) 2).of_isClosed_subset ?_ fun v hv => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa using hv.2
  obtain ⟨Γ₁, h₁, b₁⟩ := JetData.compact_jets (isOpen_ne (x := (0 : Amb (d+1)))) hA
    (fun v hv => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hv.1))
    (hat_contDiffOn (d+1)) 8
  obtain ⟨Γ₂, h₂, b₂⟩ := JetData.compact_jets isOpen_Ioi (isCompact_Icc (a := (1/2 : ℝ)) (b := 4))
    (fun s hs => lt_of_lt_of_le (show (0 : ℝ) < 1/2 by norm_num) hs.1) inv_contDiffOn 8
  obtain ⟨Γ₃, h₃, b₃⟩ := JetData.compact_jets isOpen_Iio
    (isCompact_Icc (a := (0 : ℝ)) (b := 1/2))
    (fun s hs => lt_of_le_of_lt hs.2 (show (1/2 : ℝ) < 1 by norm_num)) sqrt_contDiffOn 8
  refine ⟨⟨Γ₁ + Γ₂ + Γ₃, by positivity, fun v h1 h2 k hk => ?_, fun s hs k hk => ?_,
    fun s hs k hk => ?_⟩⟩
  · exact (b₁ v ⟨h1, h2⟩ k hk).trans (by linarith)
  · exact (b₂ s hs k hk).trans (by linarith)
  · exact (b₃ s hs k hk).trans (by linarith)

/-- One block of the coarse field, read at the base point. -/
theorem read_field_bd (P : Pt K d) {σ : ℝ} (h : Adm P σ) (Y : P.g.Y) :
    (Qs P h).Bd Y 8 (fun p => p.1 Y) 0 1 0 := by
  let L : P.Par →L[ℝ] Amb (d+1) := (ContinuousLinearMap.proj Y).comp
    (ContinuousLinearMap.fst ℝ (P.g.Y → Amb (d+1)) (EuclidCoords P.g.X d))
  refine bd_read (Q := Qs P h) (fun y => P.dist_self' y) L (fun i => ?_) le_rfl ?_
  · refine ⟨(P.field_dir Y i).1, fun hne => ?_⟩
    change blockLabel P.g (P.I i) = Y
    rw [(P.field_dir Y i).2 hne]
    rfl
  · change ‖(P.V Y : Amb (d+1))‖ ≤ 1
    rw [norm_spin]

/-! ## The variables -/

theorem Vh_bd (F : Fixed d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (σ : ℝ) (h : Adm P σ),
    ∀ Y, (Qs P h).Bd Y 8 (P.Vh Y) 0 C 0 := by
  refine ⟨max F.Γ (JetData.compConst 8 F.Γ 1), le_max_of_le_left F.nonneg, fun P σ h Y => ?_⟩
  refine bd_fixed (Q := Qs P h) (g := hat) (f := fun p => p.1 Y) isOpen_ne (hat_contDiffOn _)
    (fun p hp => P.V_ne hp Y) F.nonneg (fun k hk => ?_) (read_field_bd P h Y)
  change ‖iteratedFDeriv ℝ k hat (P.V Y : Amb (d+1))‖ ≤ F.Γ
  refine F.hatB _ ?_ ?_ k hk <;> rw [norm_spin] <;> norm_num

theorem PV_bd (F : Fixed d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (σ : ℝ) (h : Adm P σ),
    ∀ x, (Qs P h).Bd (P.g.index x) 8 (P.PV x) 0 C 0 := by
  obtain ⟨CV, hCV, hV⟩ := Vh_bd (K := K) F
  have hB : 0 ≤ K.B := K.B_pos.le
  have hS : 0 ≤ K.S := zero_le_one.trans K.S_pos
  refine ⟨CV * (K.B * K.S), by positivity, fun P σ h x => ?_⟩
  have hs := JetData.Bd.sum (Q := Qs P h) (z := P.g.index x) (N := 8) (κ := 0) (ρ := 0)
    (Finset.univ : Finset P.g.Y)
    (f := fun Y p => P.g.P P.D.φ P.D.incoming.K x Y • P.Vh Y p)
    (c := fun Y => |P.g.P P.D.φ P.D.incoming.K x Y| *
      (CV * Real.exp (K.r * P.dist (P.g.index x) Y)))
    fun Y _ => (((hV P σ h Y).anchor (P.g.index x)).const_smul _)
  refine hs.mono le_rfl le_rfl ?_
  have hsum := mul_le_mul_of_nonneg_left (P.sum_P_exp x 0 (by norm_num)) hCV
  rw [Finset.mul_sum] at hsum
  refine le_trans (Finset.sum_le_sum fun Y _ => ?_) hsum
  rw [pow_zero, one_mul]
  have hd := P.dist_nonneg' (P.g.index x) Y
  have he : Real.exp (K.r * P.dist (P.g.index x) Y) ≤
      Real.exp (2 * K.r * P.dist (P.g.index x) Y) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg K.r_nonneg hd])
  refine le_of_eq_of_le (mul_left_comm _ _ _) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hCV

theorem Th_bd (F : Fixed d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (σ : ℝ) (h : Adm P σ),
    ∀ x, (Qs P h).Bd (P.g.index x) 8 (P.Th x) 0 C 0 := by
  obtain ⟨CP, hCP, hP⟩ := PV_bd (K := K) F
  refine ⟨max F.Γ (JetData.compConst 8 F.Γ CP), le_max_of_le_left F.nonneg, fun P σ h x => ?_⟩
  refine bd_fixed (Q := Qs P h) (g := hat) (f := P.PV x) isOpen_ne (hat_contDiffOn _)
    (fun p hp => P.PV_ne hp x) F.nonneg (fun k hk => ?_) (hP P σ h x)
  change ‖iteratedFDeriv ℝ k hat (P.PV x P.p₀)‖ ≤ F.Γ
  have hn := P.PV0_norm x
  refine F.hatB _ ?_ ?_ k hk <;> rw [P.PV_base] <;> linarith [hn.1, hn.2]

theorem uu_bd (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Consts), K.χ = χ → ∀ (P : Pt K d) (σ : ℝ) (h : Adm P σ),
      ∀ x, (Qs P h).Bd (P.g.index x) 8 (P.uu x) 0 C 0 := by
  obtain ⟨Γ, hΓ, hcut⟩ := cutCoord_jets d χ 8
  refine ⟨Γ + 1, by positivity, fun K hK P σ h x => ?_⟩
  have hτ : 0 < P.τ := P.τ_pos
  have hτ1 : P.τ ≤ 1 := P.τ_le.trans (by norm_num)
  have htr : P.D.trunc = χ := P.trunc.trans hK
  have hf : ContDiff ℝ (⊤ : ℕ∞) (cutCoord (d := d) χ P.τ) := cutCoord_smooth χ hτ
  have he : P.uu x = cutCoord χ P.τ ∘ P.read x := by
    funext p
    change cutCoord P.D.trunc P.D.tests.τ (euclidSite p.2 x) = cutCoord χ P.τ (P.read x p)
    rw [htr]
    rfl
  refine ⟨(P.uu_smooth x).contDiffOn, by positivity, fun a ha J => ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · have hr : (Qs P h).reach (P.g.index x) J = 0 := by simp [JetData.reach]
    unfold JetData.jet JetData.env JetData.wt
    rw [iteratedFDeriv_zero_apply, hr]
    simp only [CharP.cast_eq_zero, sub_self, zpow_zero, mul_one, max_self, mul_zero,
      Real.exp_zero]
    change ‖cutCoord P.D.trunc P.D.tests.τ (euclidSite P.p₀.2 x)‖ ≤ Γ + 1
    have h1 : ‖cutCoord P.D.trunc P.D.tests.τ (euclidSite P.p₀.2 x)‖ ≤ P.τ / 16 :=
      norm_cutCoord_le _ hτ _
    linarith
  have hsm : ContDiff ℝ (a : ℕ∞) (cutCoord (d := d) χ P.τ) :=
    hf.of_le (by exact_mod_cast le_top (a := (a : ℕ∞)))
  have hjet : (Qs P h).jet (P.uu x) J =
      iteratedFDeriv ℝ a (cutCoord χ P.τ) (P.read x P.p₀)
        (fun i => P.read x (P.dir (J i))) := by
    unfold JetData.jet
    rw [he, (P.read x).iteratedFDeriv_comp_right hsm _ le_rfl]
    rfl
  rw [hjet]
  have henv : 0 ≤ (Qs P h).env (P.g.index x) 0 (Γ + 1) 0 J :=
    JetData.env_nonneg (by positivity) J
  by_cases h0 : ∃ i, P.read x (P.dir (J i)) = 0
  · obtain ⟨i, hi⟩ := h0
    rw [ContinuousMultilinearMap.map_coord_zero _ i hi, norm_zero]
    exact henv
  simp only [not_exists] at h0
  have hI (i : Fin a) : P.I (J i) = .inl x := (P.read_dir x (J i)).2 (h0 i)
  have hreach : (Qs P h).reach (P.g.index x) J = 0 := by
    refine le_antisymm (JetData.reach_le _ le_rfl fun i => ?_) (JetData.reach_nonneg J)
    change P.dist (P.g.index x) (blockLabel P.g (P.I (J i))) ≤ 0
    rw [hI i]
    exact (P.dist_self' _).le
  have hD : ‖iteratedFDeriv ℝ a (cutCoord χ P.τ) (P.read x P.p₀)‖ ≤ (Γ + 1) * (σ ^ a)⁻¹ := by
    have hσa : 0 ≤ (σ ^ a)⁻¹ := inv_nonneg.mpr (pow_nonneg h.pos.le _)
    rcases h.site x _ (hI ⟨0, hpos⟩) with hs | ⟨hs, hz⟩
    · rw [hs] at hσa ⊢
      exact (hcut P.τ hτ hτ1 _ a ha).trans (mul_le_mul_of_nonneg_right (by linarith) hσa)
    · rw [hs, one_pow, inv_one, mul_one]
      exact (cutCoord_jets_inner χ hτ _ hz a hpos).trans (by linarith)
  have hprod : ∏ i, ‖P.read x (P.dir (J i))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (P.read_dir x (J i)).1
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul hD hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg h.pos.le _)))).trans_eq ?_
  unfold JetData.env JetData.wt
  rw [hreach, max_self, mul_zero, Real.exp_zero, mul_one, mul_one, zero_sub, zpow_neg,
    zpow_natCast]

theorem hh_bd (F : Fixed d) (Cu : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d) (σ : ℝ) (h : Adm P σ) (x : P.g.X),
      (Qs P h).Bd (P.g.index x) 8 (P.uu x) 0 Cu 0 →
      (Qs P h).Bd (P.g.index x) 8 (P.hh x) 0 C 0 := by
  refine ⟨max F.Γ (JetData.compConst 8 F.Γ (2 ^ 8 * Cu * Cu)), le_max_of_le_left F.nonneg,
    fun P σ h x hu => ?_⟩
  have hs : (Qs P h).Bd (P.g.index x) 8 (fun p => ‖P.uu x p‖ ^ 2) 0 (2 ^ 8 * Cu * Cu) 0 :=
    (bd_inner0 hu hu).congr fun p _ => (real_inner_self_eq_norm_sq _).symm
  refine bd_fixed (Q := Qs P h) (g := fun s : ℝ => Real.sqrt (1 - s))
    (f := fun p => ‖P.uu x p‖ ^ 2) isOpen_Iio sqrt_contDiffOn (fun p _ => ?_) F.nonneg
    (fun k hk => ?_) hs
  · exact lt_of_le_of_lt (P.uu_sq_half x p) (by norm_num)
  · exact F.sqrtB _ ⟨sq_nonneg _, P.uu_sq_half x _⟩ k hk

theorem ex_bd (F : Fixed d) {CT Cu : ℝ} (hCT : 0 ≤ CT) (hCu : 0 ≤ Cu) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Pt K d) (σ : ℝ) (h : Adm P σ) (x : P.g.X),
      (Qs P h).Bd (P.g.index x) 8 (P.Th x) 0 CT 0 →
      (Qs P h).Bd (P.g.index x) 8 (P.uu x) 0 Cu 0 →
      (Qs P h).Bd (P.g.index x) 8 (P.ex x) 0 C 0 := by
  let Cn := 2 ^ 8 * CT * Cu
  let Cs := 1 + 2 ^ 8 * 1 * CT
  let Ci := max F.Γ (JetData.compConst 8 F.Γ Cs)
  let Cc := 2 ^ 8 * (2 ^ 8 * Cn * Ci) * (1 + CT)
  have hCi : 0 ≤ Ci := le_max_of_le_left F.nonneg
  refine ⟨Cu + Cc, by positivity, fun P σ h x hT hu => ?_⟩
  have hw : (Qs P h).Bd (P.g.index x) 8 (fun p => P.frameMap x (P.uu x p)) 0 Cu 0 := by
    refine (hu.clm_comp (P.frameMap x)).mono le_rfl le_rfl ?_
    exact mul_le_of_le_one_left hCu (P.norm_frameMap_le x)
  have hT0 : (Qs P h).Bd (P.g.index x) 8 (fun _ => P.T0 x) 0 1 0 :=
    JetData.Bd.const zero_le_one (by rw [P.norm_T0, zpow_zero, mul_one])
  have h1 : (Qs P h).Bd (P.g.index x) 8 (fun _ => (1 : ℝ)) 0 1 0 :=
    JetData.Bd.const zero_le_one (by rw [norm_one, zpow_zero, mul_one])
  have hs : (Qs P h).Bd (P.g.index x) 8 (fun p => 1 + inner ℝ (P.T0 x) (P.Th x p)) 0 Cs 0 :=
    h1.add (bd_inner0 hT0 hT)
  have hbase : 1 + inner ℝ (P.T0 x) (P.Th x P.p₀) = 2 := by
    rw [P.Th_base, real_inner_self_eq_norm_sq, P.norm_T0]
    norm_num
  have hi : (Qs P h).Bd (P.g.index x) 8
      (fun p => (1 + inner ℝ (P.T0 x) (P.Th x p))⁻¹) 0 Ci 0 := by
    refine bd_fixed (Q := Qs P h) (g := fun s : ℝ => s⁻¹)
      (f := fun p => 1 + inner ℝ (P.T0 x) (P.Th x p)) isOpen_Ioi inv_contDiffOn
      (fun p hp => ?_) F.nonneg (fun k hk => F.invB _ ?_ k hk) hs
    · exact lt_trans one_pos ((P.good_of hp).2.2.1 x).1
    · change 1 + inner ℝ (P.T0 x) (P.Th x P.p₀) ∈ Icc (1/2 : ℝ) 4
      rw [hbase]
      norm_num
  have hn := bd_inner0 hT hw
  have hc := bd_mul0 (bd_mul0 hn hi) (hT0.add hT)
  refine (hw.sub hc).congr fun p _ => ?_
  change transport (P.T0 x) (P.Th x p) (P.frameMap x (P.uu x p)) = _
  unfold transport
  rw [div_eq_mul_inv]
  rfl

/-- The spin at a fine site has bounded jets at the scale `σ`, decaying from its block. -/
theorem qx_bd (d : ℕ) (χ : PassProfile (1/32) (1/16)) (K : Consts) (hK : K.χ = χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (σ : ℝ) (h : Adm P σ),
      ∀ x, (Qs P h).Bd (P.g.index x) 8 (P.qx x) 0 C 0 := by
  obtain ⟨F⟩ := fixed_exists d
  obtain ⟨CT, hCT, hT⟩ := Th_bd (K := K) F
  obtain ⟨Cu, hCu, hu⟩ := uu_bd d χ
  obtain ⟨Ch, hCh, hh⟩ := hh_bd (K := K) F Cu
  obtain ⟨Ce, hCe, he⟩ := ex_bd (K := K) F hCT hCu
  refine ⟨2 ^ 8 * Ch * CT + Ce, by positivity, fun P σ h x => ?_⟩
  have hux := hu K hK P σ h x
  exact (bd_mul0 (hh P σ h x hux) (hT P σ h x)).add (he P σ h x (hT P σ h x) hux)

end SigmaModel.SpinLiftJets
