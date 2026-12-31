module

public import SigmaModel.Proofs.Stiff.Taylor.Terms
public import SigmaModel.Proofs.Stiff.FrameTransport.Transport

/-!
# Jets of the moving frames through order eight (RegularPotentialJets, P2:L2643–2646)

Bounds through order eight, with decay in the block distance, for the prediction, the
transported frame applied to a variable vector, the fine coordinate and its truncation. The
scale of the jet data is free: it is `τ` if the cutoff is differentiated outside the region where
it is the identity, and `1` otherwise.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.RegularPotentialJets

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor

variable {K : Consts} {d : ℕ}

/-- The jet data of a base point with the scale `t`. -/
@[expose] noncomputable def scaled (P : Pt K d) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    JetData P.Par P.g.Y :=
  { P.Q with τ := t, τ_pos := ht, τ_le := ht1 }

theorem one_le_zpow_neg_one {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : 1 ≤ t ^ ((0 : ℤ) - 1) := by
  rw [zero_sub, zpow_neg_one]
  exact (one_le_inv₀ ht).mpr ht1

/-- A fine coordinate has derivatives bounded by one, all at its own block. -/
theorem read_dj (P : Pt K d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x : P.g.X) {B : ℝ}
    (hB : 1 ≤ B) : (scaled P t ht ht1).DJ (P.g.index x) 8 (P.read x) 0 B 0 := by
  refine JetData.DJ_clm (Q := scaled P t ht ht1) (P.read x) (zero_le_one.trans hB) fun j => ?_
  change ‖P.read x (P.dir j)‖ ≤
    B * t ^ ((0 : ℤ) - 1) * Real.exp (-K.r * P.dist (P.g.index x) (P.lab j))
  have h1 : 1 ≤ B * t ^ ((0 : ℤ) - 1) :=
    one_le_mul_of_one_le_of_one_le hB (one_le_zpow_neg_one ht ht1)
  by_cases h0 : P.read x (P.dir j) = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (zero_le_one.trans h1) (Real.exp_nonneg _)
  · have hI := (P.read_dir x j).2 h0
    have hlab : P.lab j = P.g.index x := by
      change blockLabel P.g (P.I j) = _
      rw [hI]; rfl
    rw [hlab, P.dist_self', mul_zero, Real.exp_zero, mul_one]
    exact (P.read_dir x j).1.trans h1

theorem read_bd (P : Pt K d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x : P.g.X) :
    (scaled P t ht ht1).Bd (P.g.index x) 8 (P.read x) 0 (1 + ‖euclidSite P.z x‖) 0 := by
  have h1 : (1 : ℝ) ≤ 1 + ‖euclidSite P.z x‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine JetData.bd_of_DJ (Q := scaled P t ht ht1) (P.read x).contDiff.contDiffOn
    (zero_le_one.trans h1) (read_dj P ht ht1 x h1) ?_
  change ‖euclidSite P.z x‖ ≤ (1 + ‖euclidSite P.z x‖) * t ^ (0 : ℤ)
  rw [zpow_zero, mul_one]
  exact le_add_of_nonneg_left zero_le_one

/-- The normalised coarse spin of one block. -/
theorem Vh_bd (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (Y : P.g.Y), (scaled P t ht ht1).Bd Y 8 (P.Vh Y) 0 C 0 := by
  obtain ⟨Γ, hΓ, hb⟩ := JetData.compact_jets (isOpen_ne (x := (0 : Amb (d+1))))
    (isCompact_sphere (0 : Amb (d+1)) 1)
    (fun v hv => by
      have : ‖v‖ = 1 := by simpa using hv
      exact norm_pos_iff.mp (by rw [this]; exact one_pos))
    (hat_contDiffOn (d+1)) 8
  refine ⟨max 1 (JetData.compConst 8 Γ 1), zero_le_one.trans (le_max_left _ _),
    fun P t ht ht1 Y => ?_⟩
  let L : P.Par →L[ℝ] Amb (d+1) := (ContinuousLinearMap.proj Y).comp
    (ContinuousLinearMap.fst ℝ (P.g.Y → Amb (d+1)) (EuclidCoords P.g.X d))
  have hV : L P.p₀ = (P.V Y : Amb (d+1)) := rfl
  have hmem : L P.p₀ ∈ Metric.sphere (0 : Amb (d+1)) 1 := by
    rw [mem_sphere_zero_iff_norm, hV, norm_spin]
  have hL : (scaled P t ht ht1).DJ Y 8 L 0 1 0 := by
    refine JetData.DJ_clm (Q := scaled P t ht ht1) L zero_le_one fun j => ?_
    change ‖(P.dir j).1 Y‖ ≤ 1 * t ^ ((0 : ℤ) - 1) * Real.exp (-K.r * P.dist Y (P.lab j))
    have h1 := one_le_zpow_neg_one ht ht1
    by_cases h0 : (P.dir j).1 Y = 0
    · rw [h0, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (zero_le_one.trans h1)) (Real.exp_nonneg _)
    · have hI := (P.field_dir Y j).2 h0
      have hlab : P.lab j = Y := by
        change blockLabel P.g (P.I j) = _
        rw [hI]; rfl
      rw [hlab, P.dist_self', mul_zero, Real.exp_zero, mul_one, one_mul]
      exact (P.field_dir Y j).1.trans h1
  refine JetData.bd_comp (Q := scaled P t ht ht1) (g := hat) (f := L) (W := {v | v ≠ 0})
    (V := 1) isOpen_ne (hat_contDiffOn _) L.contDiff.contDiffOn (fun p hp => P.V_ne hp Y)
    hΓ.le (fun k hk => hb _ hmem k hk) hL zero_le_one le_rfl ?_ zero_le_one
  change ‖hat (L P.p₀)‖ ≤ 1 * t ^ (0 : ℤ)
  rw [zpow_zero, mul_one, norm_hat]
  rw [← norm_ne_zero_iff, hV, norm_spin]
  exact one_ne_zero

/-- The prediction before normalisation. -/
theorem PV_bd8 (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (x : P.g.X),
    (scaled P t ht ht1).Bd (P.g.index x) 8 (P.PV x) 0 C 0 := by
  obtain ⟨CV, hCV, hV⟩ := Vh_bd K d
  have hB : 0 ≤ K.B := K.B_pos.le
  have hS : 0 ≤ K.S := zero_le_one.trans K.S_pos
  refine ⟨CV * (K.B * K.S), by positivity, fun P t ht ht1 x => ?_⟩
  have h := JetData.Bd.sum (Q := scaled P t ht ht1) (z := P.g.index x) (N := 8) (κ := 0)
    (ρ := 0) (Finset.univ : Finset P.g.Y)
    (f := fun Y p => P.g.P P.D.φ P.D.incoming.K x Y • P.Vh Y p)
    (c := fun Y => |P.g.P P.D.φ P.D.incoming.K x Y| *
      (CV * Real.exp (K.r * P.dist (P.g.index x) Y)))
    fun Y _ => (((hV P t ht ht1 Y).anchor (P.g.index x)).const_smul _)
  refine h.mono le_rfl le_rfl ?_
  have hs := mul_le_mul_of_nonneg_left (P.sum_P_exp x 0 (by norm_num)) hCV
  rw [Finset.mul_sum] at hs
  refine le_trans (Finset.sum_le_sum fun Y _ => ?_) hs
  rw [pow_zero, one_mul]
  have hd := P.dist_nonneg' (P.g.index x) Y
  have he : Real.exp (K.r * P.dist (P.g.index x) Y) ≤
      Real.exp (2 * K.r * P.dist (P.g.index x) Y) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg K.r_nonneg hd])
  refine le_of_eq_of_le (mul_left_comm _ _ _) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hCV

/-- The transport to the normalisation of `w`, applied to `e`, as one function. -/
private noncomputable def psi (n : ℕ) (q : Amb n × Amb n × Amb n) : Amb n :=
  transport q.1 (hat q.2.1) q.2.2

private def psiDom (n : ℕ) : Set (Amb n × Amb n × Amb n) :=
  {q | q.2.1 ≠ 0 ∧ 1 + inner ℝ q.1 (hat q.2.1) ≠ 0}

private theorem contDiffAt_hat2 {n : ℕ} {q : Amb n × Amb n × Amb n} (h : q.2.1 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Amb n × Amb n × Amb n => hat q.2.1) q :=
  ContDiffAt.comp (g := hat) (f := fun q : Amb n × Amb n × Amb n => q.2.1) q
    ((hat_contDiffOn n).contDiffAt (isOpen_ne.mem_nhds h))
    (contDiffAt_fst.comp q contDiffAt_snd)

private theorem isOpen_psiDom (n : ℕ) : IsOpen (psiDom n) := by
  have h1 : IsOpen {q : Amb n × Amb n × Amb n | q.2.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have h2 : ContinuousOn (fun q : Amb n × Amb n × Amb n => 1 + inner ℝ q.1 (hat q.2.1))
      {q | q.2.1 ≠ 0} := fun q hq =>
    ((continuousAt_const.add
      (continuous_fst.continuousAt.inner (contDiffAt_hat2 hq).continuousAt))).continuousWithinAt
  exact h2.isOpen_inter_preimage h1 (isOpen_ne (x := (0 : ℝ)))

private theorem psi_smooth (n : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (psi n) (psiDom n) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hT : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Amb n × Amb n × Amb n => q.1) q := contDiffAt_fst
  have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Amb n × Amb n × Amb n => q.2.2) q :=
    contDiffAt_snd.comp q contDiffAt_snd
  have hh := contDiffAt_hat2 hq.1
  unfold psi transport
  exact hv.sub (((hh.inner ℝ hv).div (contDiffAt_const.add (hT.inner ℝ hh)) hq.2).smul
    (hT.add hh))

private theorem psi_bound (n : ℕ) : ∃ Γ : ℝ, 0 < Γ ∧
    ∀ q : Amb n × Amb n × Amb n, ‖q.1‖ = 1 → ‖q.2.1 - q.1‖ ≤ 1/4 → ‖q.2.2‖ ≤ 1 →
      q ∈ psiDom n ∧ ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (psi n) q‖ ≤ Γ := by
  let S : Set (Amb n × Amb n × Amb n) :=
    {q | ‖q.1‖ = 1 ∧ ‖q.2.1 - q.1‖ ≤ 1/4 ∧ ‖q.2.2‖ ≤ 1}
  have hSW : S ⊆ psiDom n := by
    intro q hq
    have hw : q.2.1 ≠ 0 := by
      intro h0
      have h := hq.2.1
      rw [h0, zero_sub, norm_neg, hq.1] at h
      norm_num at h
    refine ⟨hw, ?_⟩
    have h1 := norm_hat_sub_unit hw hq.1
    have h2 : ‖q.1 - hat q.2.1‖ ≤ 1/2 := by
      rw [norm_sub_rev]; linarith [hq.2.1]
    have h3 := norm_sub_sq_real q.1 (hat q.2.1)
    rw [hq.1, norm_hat hw] at h3
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    intro h5
    nlinarith
  have hS : IsCompact S := by
    have h0 : IsCompact (Metric.closedBall (0 : Amb n) 1 ×ˢ
        (Metric.closedBall (0 : Amb n) 2 ×ˢ Metric.closedBall (0 : Amb n) 1)) :=
      (isCompact_closedBall _ _).prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    refine h0.of_isClosed_subset ?_ fun q hq => ?_
    · have c1 : Continuous fun q : Amb n × Amb n × Amb n => ‖q.1‖ :=
        continuous_norm.comp continuous_fst
      have c2 : Continuous fun q : Amb n × Amb n × Amb n => ‖q.2.1 - q.1‖ :=
        ((continuous_fst.comp continuous_snd).sub continuous_fst).norm
      have c3 : Continuous fun q : Amb n × Amb n × Amb n => ‖q.2.2‖ :=
        (continuous_snd.comp continuous_snd).norm
      have h1 : IsClosed {q : Amb n × Amb n × Amb n | ‖q.1‖ = 1} :=
        isClosed_eq c1 continuous_const
      have h2 : IsClosed {q : Amb n × Amb n × Amb n | ‖q.2.1 - q.1‖ ≤ 1/4} :=
        isClosed_le c2 continuous_const
      have h3 : IsClosed {q : Amb n × Amb n × Amb n | ‖q.2.2‖ ≤ 1} :=
        isClosed_le c3 continuous_const
      exact h1.inter (h2.inter h3)
    · refine ⟨by simpa using hq.1.le, ?_, by simpa using hq.2.2⟩
      have h := norm_le_norm_add_norm_sub q.1 q.2.1
      rw [norm_sub_rev] at h
      rw [mem_closedBall_zero_iff]
      linarith [hq.1, hq.2.1]
  obtain ⟨Γ, hΓ, hb⟩ := JetData.compact_jets (isOpen_psiDom n) hS hSW (psi_smooth n) 8
  exact ⟨Γ, hΓ, fun q h1 h2 h3 => ⟨hSW ⟨h1, h2, h3⟩, hb q ⟨h1, h2, h3⟩⟩⟩

/-- A fixed vector carried by the transport to the moving prediction. -/
theorem carried_bd (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) (x : P.g.X) (e : Amb (d+1)), ‖e‖ ≤ 1 →
    (scaled P t ht ht1).Bd (P.g.index x) 8 (fun p => transport (P.T0 x) (P.Th x p) e) 0 C 0 := by
  obtain ⟨CP, hCP, hP⟩ := PV_bd8 K d
  obtain ⟨Γ, hΓ, hb⟩ := psi_bound (d+1)
  refine ⟨max Γ (JetData.compConst 8 Γ (CP + 1)), hΓ.le.trans (le_max_left _ _),
    fun P t ht ht1 x e he => ?_⟩
  let L : Amb (d+1) →L[ℝ] Amb (d+1) × Amb (d+1) × Amb (d+1) :=
    (ContinuousLinearMap.inr ℝ (Amb (d+1)) (Amb (d+1) × Amb (d+1))).comp
      (ContinuousLinearMap.inl ℝ (Amb (d+1)) (Amb (d+1)))
  have hLn : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]
      change ‖((0 : Amb (d+1)), w, (0 : Amb (d+1)))‖ ≤ ‖w‖
      simp [Prod.norm_def]
  have hc : (scaled P t ht ht1).Bd (P.g.index x) 8
      (fun _ => ((P.T0 x, 0, e) : Amb (d+1) × Amb (d+1) × Amb (d+1))) 0 1 0 := by
    refine JetData.Bd.const (Q := scaled P t ht ht1) zero_le_one ?_
    rw [zpow_zero, mul_one]
    simp [Prod.norm_def, P.norm_T0, he]
  have hf : (scaled P t ht ht1).Bd (P.g.index x) 8
      (fun p => ((P.T0 x, P.PV x p, e) : Amb (d+1) × Amb (d+1) × Amb (d+1))) 0 (CP + 1) 0 := by
    refine (((hP P t ht ht1 x).clm_comp L).add hc |>.mono le_rfl le_rfl ?_).congr fun p _ => ?_
    · exact add_le_add (mul_le_of_le_one_left hCP hLn) le_rfl
    · change (P.T0 x, P.PV x p, e) = (0, P.PV x p, 0) + (P.T0 x, 0, e)
      simp
  have h0 : ‖P.PV x P.p₀ - P.T0 x‖ ≤ 1/4 := by
    have hn := P.PV0_norm x
    have hne := P.PV0_ne x
    have hT : P.T0 x = hat (P.PV0 x) := rfl
    have hsm : ‖P.PV0 x‖ • hat (P.PV0 x) = P.PV0 x := by
      rw [hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
    have he' : P.PV0 x - hat (P.PV0 x) = (‖P.PV0 x‖ - 1) • hat (P.PV0 x) := by
      rw [sub_smul, one_smul, hsm]
    rw [P.PV_base, hT, he', norm_smul, norm_hat hne, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hn.1, hn.2]
  have hbase := hb (P.T0 x, P.PV x P.p₀, e) (P.norm_T0 x) h0 he
  refine JetData.bd_comp (Q := scaled P t ht ht1) (g := psi (d+1)) (W := psiDom (d+1))
    (V := Γ) (isOpen_psiDom _) (psi_smooth _) hf.smooth
    (fun p hp => ⟨P.PV_ne hp x, P.den_ne hp x⟩) hΓ.le (fun k hk => hbase.2 k hk) hf.toDJ
    hf.nonneg le_rfl ?_ hΓ.le
  have h := hbase.2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h
  change _ ≤ Γ * t ^ (0 : ℤ)
  rw [zpow_zero, mul_one]
  exact h

/-- The transported frame applied to a variable fine vector. -/
theorem field_bd (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) (x : P.g.X) (a : P.Par → Amb d) (Ca : ℝ),
    (scaled P t ht ht1).Bd (P.g.index x) 8 a 0 Ca 0 →
    (scaled P t ht ht1).Bd (P.g.index x) 8
      (fun p => transport (P.T0 x) (P.Th x p) (P.frameMap x (a p))) 0 (C * Ca) 0 := by
  obtain ⟨CF, hCF, hF⟩ := carried_bd K d
  refine ⟨d * (2 ^ 8 * CF), by positivity, fun P t ht ht1 x a Ca ha => ?_⟩
  let e : Fin d → Amb d := fun k => EuclideanSpace.single k 1
  have hcoord (k : Fin d) : (scaled P t ht ht1).Bd (P.g.index x) 8 (fun p => a p k) 0 Ca 0 := by
    have hn : ‖(EuclideanSpace.proj k : Amb d →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
        rw [one_mul]
        exact PiLp.norm_apply_le w k
    exact (ha.clm_comp (EuclideanSpace.proj k)).mono le_rfl le_rfl
      (mul_le_of_le_one_left ha.nonneg hn)
  have hterm (k : Fin d) : (scaled P t ht ht1).Bd (P.g.index x) 8
      (fun p => a p k • transport (P.T0 x) (P.Th x p) (P.frameMap x (e k))) 0
      (2 ^ 8 * Ca * CF) 0 := by
    have he : ‖P.frameMap x (e k)‖ ≤ 1 := by
      rw [P.norm_frameMap]; simp [e]
    exact (hcoord k).smul_fun (hF P t ht ht1 x _ he)
  have h := JetData.Bd.sum (Q := scaled P t ht ht1) Finset.univ (fun k _ => hterm k)
  refine (h.mono le_rfl le_rfl ?_).congr fun p _ => ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · have hsum : a p = ∑ k, a p k • e k := by
      have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (a p)
      simpa [e] using h.symm
    change transport (P.T0 x) (P.Th x p) (P.frameMap x (a p)) =
      ∑ k, a p k • transport (P.T0 x) (P.Th x p) (P.frameMap x (e k))
    conv_lhs => rw [hsum]
    simp only [← ConditionalFrameTransport.transportLinear_apply, map_sum, map_smul]

/-- The truncated coordinate. Outside the region where the cutoff is the identity the scale is
`τ`; otherwise it is `1`, and only the identity is differentiated. -/
theorem uu_bd8 (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1),
    (t = P.τ ∨ (t = 1 ∧ ∀ i y, P.I i = .inl y → ‖euclidSite P.z y‖ < P.τ / 32)) →
    ∀ x, (scaled P t ht ht1).Bd (P.g.index x) 8 (P.uu x) 0 C 0 := by
  have h6 : ∀ k : ℕ, ∃ C : ℝ, ∀ w : Amb d, ‖iteratedFDeriv ℝ k (cutMap K.χ) w‖ ≤ C := by
    intro k
    exact ((cutMap_support K.χ).iteratedFDeriv k).exists_bound_of_continuous
      ((cutMap_smooth K.χ).continuous_iteratedFDeriv
        (by exact_mod_cast le_top (a := (k : ℕ∞))))
  choose Ck hCk using h6
  let Γ := ∑ k ∈ Finset.range 9, |Ck k|
  have hΓ : 0 ≤ Γ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb (w : Amb d) (k : ℕ) (hk : k ≤ 8) : ‖iteratedFDeriv ℝ k (cutMap K.χ) w‖ ≤ Γ :=
    ((hCk k w).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k => |Ck k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega)))
  refine ⟨max 1 (max Γ (JetData.compConst 8 Γ 1)), zero_le_one.trans (le_max_left _ _),
    fun P t ht ht1 hcase x => ?_⟩
  have htr : P.D.trunc = K.χ := P.trunc
  have hτ : 0 < P.τ := P.τ_pos
  have hτ1 : P.τ ≤ 1 := P.τ_le.trans (by norm_num)
  have hval : ‖P.uu x P.p₀‖ ≤ 1 := (norm_cutCoord_le _ hτ _).trans (by linarith [P.τ_le])
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (P.uu x) (scaled P t ht ht1).U :=
    (P.uu_smooth x).contDiffOn
  refine JetData.bd_of_DJ (Q := scaled P t ht ht1) hsm (zero_le_one.trans (le_max_left _ _))
    ?_ ?_
  swap
  · change ‖P.uu x P.p₀‖ ≤ max 1 (max Γ (JetData.compConst 8 Γ 1)) * t ^ (0 : ℤ)
    rw [zpow_zero, mul_one]
    exact hval.trans (le_max_left _ _)
  rcases hcase with h | ⟨h1, hin⟩
  · subst h
    let L : P.Par →L[ℝ] Amb d := P.τ⁻¹ • P.read x
    have hL : (scaled P P.τ ht ht1).DJ (P.g.index x) 8 L 0 1 0 := by
      refine JetData.DJ_clm (Q := scaled P P.τ ht ht1) L zero_le_one fun j => ?_
      change ‖P.τ⁻¹ • P.read x (P.dir j)‖ ≤
        1 * P.τ ^ ((0 : ℤ) - 1) * Real.exp (-K.r * P.dist (P.g.index x) (P.lab j))
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, one_mul, zero_sub, zpow_neg_one]
      by_cases h0 : P.read x (P.dir j) = 0
      · rw [h0, norm_zero, mul_zero]
        positivity
      · have hI := (P.read_dir x j).2 h0
        have hlab : P.lab j = P.g.index x := by
          change blockLabel P.g (P.I j) = _
          rw [hI]; rfl
        rw [hlab, P.dist_self', mul_zero, Real.exp_zero]
        exact mul_le_mul_of_nonneg_left (P.read_dir x j).1 (by positivity)
    have hcomp : (scaled P P.τ ht ht1).DJ (P.g.index x) 8 (fun p => cutMap K.χ (L p)) 0
        (JetData.compConst 8 Γ 1) 0 :=
      JetData.DJ_comp (Q := scaled P P.τ ht ht1) (W := univ) isOpen_univ
        (cutMap_smooth K.χ).contDiffOn L.contDiff.contDiffOn (mem_univ _) hΓ
        (fun k hk => hb _ k hk) hL zero_le_one le_rfl
    have hbd : (scaled P P.τ ht ht1).Bd (P.g.index x) 8 (fun p => cutMap K.χ (L p)) 0
        (max Γ (JetData.compConst 8 Γ 1)) 0 := by
      refine JetData.bd_of_DJ (Q := scaled P P.τ ht ht1)
        ((cutMap_smooth K.χ).comp L.contDiff).contDiffOn (le_max_of_le_left hΓ)
        (hcomp.mono le_rfl le_rfl (JetData.compConst_nonneg hΓ _) (le_max_right _ _)) ?_
      change ‖cutMap K.χ (L P.p₀)‖ ≤ _ * P.τ ^ (0 : ℤ)
      rw [zpow_zero, mul_one]
      have h := hb (L P.p₀) 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hfinal : (scaled P P.τ ht ht1).Bd (P.g.index x) 8 (P.uu x) 0
        (|P.τ| * max Γ (JetData.compConst 8 Γ 1)) 0 := by
      refine (hbd.const_smul P.τ).congr fun p _ => ?_
      rw [P.uu_eq, htr]
      rfl
    intro a ha haN J
    refine (hfinal.bound a haN J).trans (JetData.env_mono le_rfl hfinal.nonneg ?_ J)
    refine (mul_le_of_le_one_left (le_max_of_le_left hΓ) ?_).trans (le_max_right _ _)
    rwa [abs_of_pos hτ]
  · subst h1
    intro a ha haN J
    have htop : ((a : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    let g : Amb d → Amb d := cutCoord P.D.trunc P.D.tests.τ
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
      have he : g = fun w => P.τ • cutMap P.D.trunc (P.τ⁻¹ • w) := by
        funext w
        unfold g cutCoord cutMap
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, ← div_eq_inv_mul, smul_comm,
          smul_smul P.τ, mul_inv_cancel₀ hτ.ne', one_smul]
      rw [he]
      exact ((cutMap_smooth _).comp (contDiff_id.const_smul _)).const_smul _
    have hcr : iteratedFDeriv ℝ a (P.uu x) P.p₀ =
        (iteratedFDeriv ℝ a g (P.read x P.p₀)).compContinuousLinearMap fun _ => P.read x :=
      (P.read x).iteratedFDeriv_comp_right (f := g) (hg.of_le htop) P.p₀ le_rfl
    have hjet : (scaled P 1 ht ht1).jet (P.uu x) J =
        iteratedFDeriv ℝ a g (euclidSite P.z x) fun i => P.read x (P.dir (J i)) := by
      change iteratedFDeriv ℝ a (P.uu x) P.p₀ (fun i => P.dir (J i)) = _
      rw [hcr]
      rfl
    by_cases hall : ∀ i, P.read x (P.dir (J i)) ≠ 0
    · have hI := (P.read_dir x (J ⟨0, ha⟩)).2 (hall ⟨0, ha⟩)
      have hz : ‖euclidSite P.z x‖ < P.τ / 32 := hin _ x hI
      have hev : g =ᶠ[𝓝 (euclidSite P.z x)] ⇑(ContinuousLinearMap.id ℝ (Amb d)) := by
        have h : ∀ᶠ w : Amb d in 𝓝 (euclidSite P.z x), ‖w‖ < P.τ / 32 :=
          (continuous_norm.tendsto _).eventually (Iio_mem_nhds hz)
        filter_upwards [h] with w hw
        change P.D.trunc.f (‖w‖ / P.τ) • w = w
        rw [P.D.trunc.one _ (by rw [div_le_iff₀ hτ]; linarith), one_smul]
      have hid : iteratedFDeriv ℝ a (P.read x) P.p₀ =
          (iteratedFDeriv ℝ a (⇑(ContinuousLinearMap.id ℝ (Amb d)))
            (P.read x P.p₀)).compContinuousLinearMap fun _ => P.read x :=
        (P.read x).iteratedFDeriv_comp_right (f := ⇑(ContinuousLinearMap.id ℝ (Amb d)))
          ((ContinuousLinearMap.id ℝ (Amb d)).contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
            |>.of_le htop) P.p₀ le_rfl
      have heq : (scaled P 1 ht ht1).jet (P.uu x) J = (scaled P 1 ht ht1).jet (P.read x) J := by
        change _ = iteratedFDeriv ℝ a (P.read x) P.p₀ (fun i => P.dir (J i))
        rw [hjet, hid, (hev.iteratedFDeriv ℝ a).self_of_nhds]
        rfl
      rw [heq]
      exact (read_dj P ht ht1 x (le_max_left _ _) a ha haN J)
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      rw [hjet, ContinuousMultilinearMap.map_coord_zero _ i (not_not.mp hi), norm_zero]
      exact JetData.env_nonneg (zero_le_one.trans (le_max_left _ _)) J

end SigmaModel.RegularPotentialJets
