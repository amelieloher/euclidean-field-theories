module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Engine
public import SigmaModel.Proofs.Cal.CancelLocalisation.Input
public import SigmaModel.Proofs.Cal.CancelLocalisation.Large
public import SigmaModel.Proofs.Stiff.RegularFieldControl.Noise
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-! # The pinned density of one step of a chain, and the scales

For `CalCancelFirstDerivative` (P2:L4904–4912): the conditional data of a chain step satisfy the
hypotheses of the derivative estimate, with constants fixed before the schedule, and the patch is
small enough for large stiffness. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Filter Compact Stiff Cal
open scoped RealInnerProductSpace Topology

/-- The residual width is at most one half and the chart radius is small against the block. -/
theorem smallRules : Cal.ForLargeRules fun r => r.t.σ ≤ 1 / 2 ∧ r.t.τ ≤ 1 / (8 * r.L) := by
  intro k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨2, le_rfl, fun L hL _ core _ hcL _ _ _ _ _ _ _ => ⟨1 / (8 * L), ?_, fun τ _ hτ => ?_⟩⟩
  · have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    positivity
  refine ⟨1 / 2, by norm_num, fun r hr _ _ _ _ hrτ hσ _ _ => ⟨hσ, ?_⟩⟩
  have h : r.L = L := by
    rw [← hcL, ← hr]
  rw [hrτ, h]
  exact hτ

variable {g : Grid} {d : ℕ}

private theorem le_diameter_pair {R : ℕ} [NeZero R] (o y : Site R R) :
    siteDist o y ≤ diameter (Fin.cons o ![y] : Fin 2 → Site R R) := by
  unfold diameter
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (0 : Fin 2))
  exact le_ciSup (f := fun k : Fin 2 => siteDist ((Fin.cons o ![y] : Fin 2 → Site R R) 0)
    ((Fin.cons o ![y] : Fin 2 → Site R R) k)) (Set.finite_range _).bddAbove 1

/-- The pinned density of the conditional data of a step. -/
@[expose] def frozenOf (W : ConditionalData g d) : Frozen g (d + 1) :=
  ⟨W.φ, W.tests, W.b, W.incoming.U, W.centres, W.Z⟩

section input

variable {W : ConditionalData g d} {c B aPred csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ}
  {j : ℕ}

private theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

theorem frozenOf_smooth (hW : W.Input c B aPred csp M' p Cc ac Ch ch vh M Ader j)
    (hσ : W.tests.σ ≤ 1 / 2) (hL : 10 ≤ g.L) (hτ : W.tests.τ ≤ 1 / (8 * g.L)) :
    (frozenOf W).Smooth := by
  obtain ⟨hleg, hφ, htv, -, -, hreg, -, ⟨Sstar, hce⟩, hHC⟩ := hW
  have hτ0 : 0 < W.tests.τ := htv.2.2.2.2.1
  refine ⟨hφ, htv, hσ, hreg.1.of_le one_le_infty, fun x => ?_, ?_, hHC.2.2.1, fun q hq Y => ?_⟩
  · exact (hce.2.1.2.2 x).of_le one_le_infty
  · exact ContDiffOn.of_le hHC.2.1 one_le_infty
  · have hsmall : (2 * g.L : ℝ) * W.tests.τ < 1 / 2 := by
      have hLr : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
      have h := mul_le_mul_of_nonneg_left hτ (show (0 : ℝ) ≤ 2 * g.L by positivity)
      have e : (2 * g.L : ℝ) * (1 / (8 * g.L)) = 1 / 4 := by
        field_simp
        ring
      change (2 * g.L : ℝ) * W.tests.τ ≤ _ at h
      rw [e] at h
      linarith
    have h := RegularFieldControl.mean_norm_gt_half hleg hL hφ hτ0.le hsmall q hq Y
    rw [← norm_pos_iff]
    exact lt_trans (by norm_num) h

/-- The block weights of a legal grid. -/
theorem exists_blocks (hW : W.Input c B aPred csp M' p Cc ac Ch ch vh M Ader j)
    (hL : 10 ≤ g.L) (hτ : W.tests.τ ≤ 1 / (8 * g.L)) :
    Nonempty (Blocks g d (frozenOf W) ((g.L + 1) ^ 2)) := by
  obtain ⟨hleg, hφ, htv, -⟩ := hW
  have hτ0 : 0 < W.tests.τ := htv.2.2.2.2.1
  refine ⟨⟨fun Y x => CompactGridFacts.Q_nonneg hφ g Y x,
    fun Y => CompactGridFacts.Q_sum hφ hleg hL Y, fun q hq Y => ?_, hleg, rfl⟩⟩
  have hsmall : (2 * g.L : ℝ) * W.tests.τ < 1 / 2 := by
    have hLr : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
    have h := mul_le_mul_of_nonneg_left hτ (show (0 : ℝ) ≤ 2 * g.L by positivity)
    have e : (2 * g.L : ℝ) * (1 / (8 * g.L)) = 1 / 4 := by
      field_simp
      ring
    rw [e] at h
    linarith
  exact RegularFieldControl.mean_norm_gt_half hleg hL hφ hτ0.le hsmall q hq Y

/-- The jet bounds of the conditional data, at constants of the rules. -/
theorem exists_jets (hW : W.Input c B aPred csp M' p Cc ac Ch ch vh M Ader j)
    {M₀ : ℝ} (hM : M = fun _ => M₀) (hM₀ : 0 ≤ M₀) (hM' : 0 ≤ M') (hB : 0 ≤ B)
    (hcsp : 0 < csp) (hac : 0 < ac) (hCh : 0 ≤ Ch) (hch : 0 < ch) (hvh : 0 < vh)
    (hb : 0 ≤ W.b) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ s ∈ Icc (0 : ℝ) 2,
      |deriv (penaltyAt W.tests (W.tests.kpen * W.tests.δ)) s| ≤ P) :
    ∃ J : Jets g d (frozenOf W), J.CK = B ∧ J.κ = csp ∧ J.M₀ = M₀ ∧ J.M' = M' ∧
      J.A = |Ader 1| ∧ J.α = ac ∧ J.CZ = Ch ∧ J.χ = vh ∧ J.cz = Ch ∧ J.P = P := by
  obtain ⟨hleg, hφ, htv, -, hquad, hreg, -, ⟨Sstar, hce⟩, hHC⟩ := hW
  have hd0 : ∀ (I : Fin 1 → g.X), (0 : ℝ) ≤ diameter I := fun _ => Nat.cast_nonneg _
  have hle : ∀ x y : g.X, |W.incoming.K x y| ≤ B * Real.exp (-csp * siteDist x y) := by
    intro x y
    refine (hquad.2.2.2 x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
    have : (0 : ℝ) ≤ csp * siteDist x y := mul_nonneg hcsp.le (Nat.cast_nonneg _)
    linarith
  have hv1 : ∀ (v : Amb (d + 1)), ‖v‖ ≤ 1 → ∀ j : Fin 1, ‖(![v] : Fin 1 → _) j‖ ≤ 1 := by
    intro v hv j
    rw [Subsingleton.elim j 0]
    exact hv
  refine ⟨
    { K := W.incoming.K
      CK := B
      κ := csp
      M₀ := M₀
      M' := M'
      A := |Ader 1|
      α := ac
      CZ := Ch
      χ := vh
      cz := Ch
      symm := hquad.1
      CK_nonneg := hB
      κ_pos := hcsp
      M₀_nonneg := hM₀
      M'_nonneg := hM'
      A_nonneg := abs_nonneg _
      α_pos := hac
      CZ_nonneg := hCh
      χ_pos := hvh
      cz_nonneg := hCh
      b_nonneg := hb
      ζ_nonneg := htv.2.2.1.le
      ζ_le := htv.2.2.2.1
      decay := hle
      rem := fun q hq x v hv => ?_
      remLocal := fun q hq q' hq' x v hv l hag => ?_
      centre := fun V hV x Y v hv => ?_
      zed := fun r hr z v hv => ?_
      zedLocal := fun r hr r' hr' z v hv l hag => ?_
      P := P
      P_nonneg := hP0
      pen := hP }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h := (hreg.2.2.2 1 le_rfl (by norm_num) ![x] ![v] (hv1 v hv) q hq).1
    rw [hM] at h
    refine h.trans (mul_le_of_le_one_right hM₀ (Real.exp_le_one_iff.2 ?_))
    have := mul_nonneg hcsp.le (hd0 ![x])
    linarith
  · have h := (hreg.2.2.2 1 le_rfl (by norm_num) ![x] ![v] (hv1 v hv) q hq).2 q' hq' 0 l hag
    rw [ite_eq_left (show (1 : ℕ) < 8 by norm_num), mul_comm] at h
    exact h
  · have h := hce.2.2.2.1 1 V hV x 1 le_rfl le_rfl ![Y] ![v] (hv1 v hv)
    refine h.trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
      (abs_nonneg _))
    have h1 : (siteDist (g.index x) Y : ℝ) ≤ diameter (Fin.cons (g.index x) ![Y]) := by
      exact_mod_cast le_diameter_pair (g.index x) Y
    have := mul_le_mul_of_nonneg_left h1 hac.le
    linarith
  · have h := (hHC.2.2.2.2 r hr 1 ![z] ![v] ⟨le_rfl, Or.inl (by norm_num)⟩ (hv1 v hv)).1
    refine h.trans (mul_le_of_le_one_right hCh (Real.exp_le_one_iff.2 ?_))
    have h1 := mul_nonneg hch.le hb
    have h2 : (0 : ℝ) ≤ vh * diameter (blockLabel g ∘ ![z]) :=
      mul_nonneg hvh.le (Nat.cast_nonneg _)
    linarith
  · have h := (hHC.2.2.2.2 r hr 1 ![z] ![v] ⟨le_rfl, Or.inl (by norm_num)⟩ (hv1 v hv)).2
      r' hr' 0 l hag
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCh)
    have h1 := mul_nonneg hch.le hb
    linarith

end input

/-- The bound of the pinned derivative, polynomial in the patch, is quadratic in the stiffness
once the patch is small. -/
theorem patchConst_le {F : Frozen g (d + 1)} (J : Jets g d F) {E : ℝ} (hE0 : 0 ≤ E)
    {N k M m : ℕ} {H : ℝ} (hH0 : 0 ≤ H) (hH : H ≤ 2 * ((m : ℝ) + 1)) (hk : k ≤ (m + 1) ^ 2)
    (hM : M ≤ N * k) (hb : 1 ≤ F.b) (hm : ((m : ℝ) + 1) ^ 5 ≤ F.b) (hσ : 0 < F.t.σ) :
    patchConst J E N k M H ≤ (2 * lineConst J E N
      + 4 * N * (J.A * E) * ((d : ℝ) + 2 * spinConst J E) / F.t.σ ^ 2) * F.b ^ 2 := by
  have hCK := J.CK_nonneg
  have hM0 := J.M₀_nonneg
  have hM'0 := J.M'_nonneg
  have hA0 := J.A_nonneg
  have hCZ := J.CZ_nonneg
  have hcz := J.cz_nonneg
  have hP := J.P_nonneg
  have hL : 0 ≤ lineConst J E N := by
    unfold lineConst
    positivity
  have hS : 0 ≤ spinConst J E := by
    unfold spinConst
    positivity
  unfold patchConst
  set L := lineConst J E N
  set C := spinConst J E
  set A := J.A * E with hAdef
  have hA : 0 ≤ A := mul_nonneg hA0 hE0
  set q : ℝ := (m : ℝ) + 1 with hq
  have hq1 : 1 ≤ q := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  have hk' : (k : ℝ) ≤ q ^ 2 := by
    rw [hq]
    exact_mod_cast hk
  have hM' : (M : ℝ) ≤ N * q ^ 2 :=
    le_trans (by exact_mod_cast hM) (mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg _))
  have hb0 : 0 ≤ F.b := zero_le_one.trans hb
  have hq2 : (1 : ℝ) ≤ q ^ 2 := one_le_pow₀ hq1
  have hbq : (1 : ℝ) ≤ F.b * q ^ 2 := one_le_mul_of_one_le_of_one_le hb hq2
  have h1 : L * F.b * k * H ≤ 2 * L * (F.b * q ^ 5) := by
    have h : L * F.b * k * H ≤ L * F.b * q ^ 2 * (2 * q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk' (mul_nonneg hL hb0)) hH hH0
        (by positivity)
    refine h.trans ?_
    have h3 : q ^ 3 ≤ q ^ 5 := pow_le_pow_right₀ hq1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * L * F.b by positivity)
    nlinarith
  have hinner : (d : ℝ) + C * F.b * (k + 1) ≤ ((d : ℝ) + 2 * C) * (F.b * q ^ 2) := by
    have h2 : (d : ℝ) ≤ d * (F.b * q ^ 2) := le_mul_of_one_le_right (Nat.cast_nonneg _) hbq
    have h3 : (k : ℝ) + 1 ≤ 2 * q ^ 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hS hb0)
    nlinarith
  have h2 : (M : ℝ) * (A * H * (2 / F.t.σ ^ 2 * ((d : ℝ) + C * F.b * (k + 1))))
      ≤ 4 * N * A * ((d : ℝ) + 2 * C) / F.t.σ ^ 2 * (F.b * q ^ 5) := by
    have h3 : (M : ℝ) * (A * H * (2 / F.t.σ ^ 2 * ((d : ℝ) + C * F.b * (k + 1))))
        ≤ (N * q ^ 2) * (A * (2 * q) * (2 / F.t.σ ^ 2 * (((d : ℝ) + 2 * C) * (F.b * q ^ 2)))) := by
      refine mul_le_mul hM' (mul_le_mul (mul_le_mul_of_nonneg_left hH hA)
        (mul_le_mul_of_nonneg_left hinner (by positivity)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    refine h3.trans (le_of_eq ?_)
    ring
  have h5 : q ^ 5 ≤ F.b := hm
  have h6 : F.b * q ^ 5 ≤ F.b ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left h5 hb0
  have hK : 0 ≤ 2 * L + 4 * N * A * ((d : ℝ) + 2 * C) / F.t.σ ^ 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h6 hK
  have e : J.A * E * H = A * H := by rw [hAdef]
  rw [e]
  nlinarith

/-- The patch radius is large, the cutoff scale small and the patch polynomially small. -/
theorem eventually_scales {κ D : ℝ} (hκ : 0 < κ) (hD : 0 < D) :
    ∀ᶠ b : ℝ in atTop, 40 ≤ ⌈D * logScale b⌉₊ ∧ 3 * b ^ (-(1 / 4 : ℝ)) ≤ κ ∧
      6 * (⌈D * logScale b⌉₊ : ℝ) * b ^ (-(1 / 4 : ℝ)) ≤ 1 ∧
      ((⌈D * logScale b⌉₊ : ℝ) + 1) ^ 5 ≤ b ∧ 1 ≤ b := by
  have hlog : ∀ᶠ b : ℝ in atTop, ‖Real.log b‖ ≤ 1 / (4 * D) * ‖b ^ (1 / 5 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).def (by positivity)
  have h4 : ∀ᶠ b : ℝ in atTop, (6 : ℝ) ≤ b ^ (1 / 5 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).eventually_ge_atTop 6
  have h6 : ∀ᶠ b : ℝ in atTop, b ^ (-(1 / 20) : ℝ) ≤ 1 / 6 :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually_le_const
      (by norm_num)
  filter_upwards [CalCancelLocalisation.eventually_small κ 1 0 0 D hκ one_pos hD, hlog, h4, h6,
    eventually_ge_atTop 2] with b hb hl h4 h6 h2
  obtain ⟨h40, hε, -, -, -, h1⟩ := hb
  have hb0 : 0 < b := by linarith
  set m := ⌈D * logScale b⌉₊ with hm
  have hlb : 0 ≤ Real.log b := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hlb, Real.norm_of_nonneg (Real.rpow_nonneg hb0.le _)] at hl
  have hls : logScale b ≤ 2 * Real.log b := by
    unfold logScale
    have h : 2 + b ≤ b ^ 2 := by nlinarith
    refine (Real.log_le_log (by linarith) h).trans_eq ?_
    rw [Real.log_pow]
    norm_num
  have hls0 : 0 ≤ logScale b := Real.log_nonneg (by linarith)
  have hm1 : (m : ℝ) + 1 ≤ b ^ (1 / 5 : ℝ) := by
    have h3 : (m : ℝ) < D * logScale b + 1 := Nat.ceil_lt_add_one (mul_nonneg hD.le hls0)
    have h5 : D * logScale b ≤ D * (2 * Real.log b) := mul_le_mul_of_nonneg_left hls hD.le
    have h7 : D * (2 * Real.log b) ≤ b ^ (1 / 5 : ℝ) / 2 := by
      have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * D by positivity)
      have e : 2 * D * (1 / (4 * D) * b ^ (1 / 5 : ℝ)) = b ^ (1 / 5 : ℝ) / 2 := by
        field_simp
        ring
      rw [e] at h
      linarith
    linarith
  refine ⟨h40, hε, ?_, ?_, h1⟩
  · have h3 : (m : ℝ) ≤ b ^ (1 / 5 : ℝ) := by linarith
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hb0.le (-(1 / 4 : ℝ)))
    rw [← Real.rpow_add hb0] at h5
    have e : (1 / 5 : ℝ) + -(1 / 4) = -(1 / 20) := by norm_num
    rw [e] at h5
    linarith
  · refine (pow_le_pow_left₀ (by positivity) hm1 5).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    norm_num

end SigmaModel.CalCancelFirstDerivative
