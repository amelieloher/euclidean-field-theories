module

public import SigmaModel.Proofs.Mob.Telescope.CellError
public import SigmaModel.Proofs.Mob.Telescope.Scales

/-! Recursive error estimate for the normalized derivative telescope, L5335–L5342. -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobTelescope

noncomputable section

variable {n L t w : ℕ} [NeZero L] {ρ : ℝ → ℝ} {c : ℝ} {B : ℕ → ℝ} {j : ℕ}

@[expose] def cellJ (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ)
    (i : ℕ) (a : Site t w) (x : MobOffset (L ^ i)) (q : Config (Site t w) n) :
    Matrix (Fin n) (Fin n) ℝ :=
  mobJacobianBlock (B i / β) (mobDirection (L := L) ρ c B i) (mobCellSpins a q) x

@[expose] def cellP (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (i : ℕ) (a : Site t w) (x : MobOffset (L ^ i)) (q : Config (Site t w) n) :
    Matrix (Fin n) (Fin n) ℝ :=
  mobProjectionProduct (L := L) ρ c B i (mobCellSpins a q) x

@[expose] def cellActual (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (i : ℕ) (a : Site t w)
    (q : Config (Site t w) n) : Matrix (Fin n) (Fin n) ℝ :=
  Real.sqrt (B i / B (costNextLevel B i)) •
    adjointMatrix (fderiv ℝ (mobNormalize ρ c (B i)) (cellZ (L := L) ρ c B i a q))

@[expose] def cellLeading (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (i : ℕ) (a : Site t w)
    (q : Config (Site t w) n) : Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt (B i / B (costNextLevel B i)) /
    mobDenom ρ c (B i) ‖cellV (L := L) B i a q‖) • mobProjection (cellE L i a q)

theorem cellActual_sub (i : ℕ) (a : Site t w) (q : Config (Site t w) n) :
    cellActual (L := L) ρ c B i a q - cellLeading (L := L) ρ c B i a q =
      Real.sqrt (B i / B (costNextLevel B i)) • cellDelta (L := L) ρ c B i a q := by
  unfold cellActual cellLeading cellDelta localError
  rw [smul_sub, smul_smul]
  simp only [div_eq_mul_inv]

theorem ratio_sqrt_le_one (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j)
    (hi0 : i ≠ 0) : Real.sqrt (B i / B (costNextLevel B i)) ≤ 1 := by
  have hk := (next_lt B hi0).le
  have hpos : 0 < B (costNextLevel B i) := by linarith [(D.scale _ (hk.trans hi)).1]
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt ((div_le_one hpos).2 (D.anti _ _ hk hi))

theorem cellActual_norm (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j)
    (hi0 : i ≠ 0) (a : Site t w) (q : Config (Site t w) n) :
    ‖cellActual (L := L) ρ c B i a q‖ ≤ (1 - 3 * c * mobEpsilon (B i))⁻¹ := by
  unfold cellActual
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_adjointMatrix]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ratio_sqrt_le_one D hi hi0)).trans ?_
  exact ((MobNormalizer.proof.2 n ρ D.mollifier c (B i) D.cutoff
    (D.scale i hi).1 (D.scale i hi).2).2 _).2.1

theorem cellActual_measurable (D : CellData n L t w ρ c B j) {i : ℕ}
    (hi : i ≤ j) (hi0 : i ≠ 0) (a : Site t w) :
    Measurable (cellActual (n := n) (L := L) ρ c B i a) := by
  have hd := (MobNormalizer.proof.2 n ρ D.mollifier c (B i) D.cutoff
    (D.scale i hi).1 (D.scale i hi).2).1.continuous_fderiv (by simp)
  have hcont : Continuous (adjointMatrix (n := n)) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← adjointMatrix_sub, norm_adjointMatrix]
    simp
  exact ((hcont.comp hd).measurable.comp (cellZ_measurable D hi hi0 a)).const_smul
    (Real.sqrt (B i / B (costNextLevel B i)))

theorem cellLeading_measurable (D : CellData n L t w ρ c B j) {i : ℕ}
    (hi : i ≤ j) (hi0 : i ≠ 0) (a : Site t w) :
    Measurable (cellLeading (n := n) (L := L) ρ c B i a) := by
  have heq : cellLeading (n := n) (L := L) ρ c B i a =
      cellActual (L := L) ρ c B i a -
        Real.sqrt (B i / B (costNextLevel B i)) • cellDelta (L := L) ρ c B i a := by
    funext q
    rw [Pi.sub_apply, Pi.smul_apply, ← cellActual_sub (ρ := ρ) (c := c) i a q]
    abel
  rw [heq]
  exact (cellActual_measurable D hi hi0 a).sub
    ((cellDelta_measurable D hi hi0 a).const_smul _)

theorem cellJ_step (D : CellData n L t w ρ c B j) {β : ℝ} (hβ : 0 < β)
    {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0) (a : Site t w)
    (u : MobOffset (L ^ (i - costNextLevel B i))) (x : MobOffset (L ^ costNextLevel B i))
    (q : Config (Site t w) n) :
    cellJ (L := L) ρ c β B i a (mobChild u x) q =
      cellJ (L := L) ρ c β B (costNextLevel B i)
        (childCorner a (L ^ costNextLevel B i) u) x q * cellActual (L := L) ρ c B i a q := by
  let k := costNextLevel B i
  have hk := (next_lt B hi0).le
  have hBk : 0 < B k := by linarith [(D.scale _ (hk.trans hi)).1]
  have hf := (MobDirectionSmooth.proof n L D.side ρ D.mollifier c D.cutoff B k
    (fun l hl => D.scale l (hl.trans (hk.trans hi)))).1.differentiable (by simp)
  have hg := (MobNormalizer.proof.2 n ρ D.mollifier c (B i) D.cutoff
    (D.scale i hi).1 (D.scale i hi).2).1.differentiable (by simp)
  unfold cellJ cellActual cellZ
  rw [jacobian_step ρ c B hi0 _ β hβ hBk hf hg]
  congr 2
  funext y
  exact child_cell (level_factor hk) _ _ _ _

theorem cellP_step {i : ℕ} (hi0 : i ≠ 0) (a : Site t w)
    (u : MobOffset (L ^ (i - costNextLevel B i))) (x : MobOffset (L ^ costNextLevel B i))
    (q : Config (Site t w) n) :
    cellP (L := L) ρ c B i a (mobChild u x) q =
      cellP (L := L) ρ c B (costNextLevel B i)
        (childCorner a (L ^ costNextLevel B i) u) x q * cellLeading (L := L) ρ c B i a q := by
  unfold cellP cellLeading cellV cellE
  rw [projection_step ρ c B hi0]
  congr 2
  funext y
  exact child_cell (level_factor (next_lt B hi0).le) _ _ _ _

theorem cellP_zero (a : Site t w) (x : MobOffset (L ^ 0)) (q : Config (Site t w) n) :
    cellP (L := L) ρ c B 0 a x q = mobProjection (q (mobSite a x) : Amb n) := by
  rw [cellP, mobProjectionProduct, dite_eq_left rfl]
  rfl

theorem cellJ_zero {β : ℝ} (hβ : 0 < β) (hB0 : B 0 = β)
    (a : Site t w) (x : MobOffset (L ^ 0)) (q : Config (Site t w) n) :
    cellJ (L := L) ρ c β B 0 a x q = cellP (L := L) ρ c B 0 a x q := by
  rw [cellJ, hB0, div_self hβ.ne', block_zero, cellP_zero]
  rfl

theorem cell_measurable (D : CellData n L t w ρ c B j) {β : ℝ} (hβ : 0 < β)
    (hB0 : B 0 = β) {i : ℕ} (hi : i ≤ j) (a : Site t w) (x : MobOffset (L ^ i)) :
    Measurable (cellJ (n := n) (L := L) ρ c β B i a x) ∧
      Measurable (cellP (n := n) (L := L) ρ c B i a x) := by
  induction i using Nat.strong_induction_on generalizing a with
  | h i ih =>
    by_cases hi0 : i = 0
    · subst i
      have hm : Measurable (fun q : Config (Site t w) n =>
          mobProjection (q (mobSite a x) : Amb n)) := by
        have hproj : Continuous (mobProjection (n := n)) := by unfold mobProjection; fun_prop
        exact hproj.measurable.comp
          (continuous_subtype_val.measurable.comp (measurable_pi_apply _))
      have hp : Measurable (cellP (n := n) (L := L) ρ c B 0 a x) := by
        change Measurable (fun q => cellP (L := L) ρ c B 0 a x q)
        simp_rw [cellP_zero]
        exact hm
      refine ⟨?_, hp⟩
      change Measurable (fun q => cellJ (L := L) ρ c β B 0 a x q)
      simp_rw [cellJ_zero hβ hB0]
      exact hp
    · let k := costNextLevel B i
      have hk : k < i := next_lt B hi0
      let e := childEquiv (level_factor (L := L) hk.le)
      obtain ⟨⟨u, y⟩, rfl⟩ := e.surjective x
      have hm := ih k hk (hk.le.trans hi) (childCorner a (L ^ k) u) y
      change Measurable (fun q => cellJ (L := L) ρ c β B i a (mobChild u y) q) ∧
        Measurable (fun q => cellP (L := L) ρ c B i a (mobChild u y) q)
      simp_rw [cellJ_step D hβ hi hi0, cellP_step hi0]
      exact ⟨hm.1.mul (cellActual_measurable D hi hi0 a),
        hm.2.mul (cellLeading_measurable D hi hi0 a)⟩

/-- The error block starts at zero and propagates by the true and projected factors. -/
@[expose] def cellErr (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ) (i : ℕ) (a : Site t w)
    (x : MobOffset (L ^ i)) (q : Config (Site t w) n) : Matrix (Fin n) (Fin n) ℝ :=
  cellJ (L := L) ρ c β B i a x q - cellP (L := L) ρ c B i a x q

theorem cellErr_measurable (D : CellData n L t w ρ c B j) {β : ℝ} (hβ : 0 < β)
    (hB0 : B 0 = β) {i : ℕ} (hi : i ≤ j) (a : Site t w) (x : MobOffset (L ^ i)) :
    Measurable (cellErr (n := n) (L := L) ρ c β B i a x) :=
  (cell_measurable D hβ hB0 hi a x).1.sub (cell_measurable D hβ hB0 hi a x).2

variable {μ : Measure (Config (Site t w) n)} [SFinite μ] {p : ℝ}

theorem cellErr_step (D : CellData n L t w ρ c B j) {β : ℝ} (hβ : 0 < β)
    (hB0 : B 0 = β) {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0) (a : Site t w)
    (hp : 1 ≤ p) (K T : ℝ≥0∞)
    (hE : ∀ a', spatialNorm μ p (cellErr (L := L) ρ c β B (costNextLevel B i) a') ≤ K)
    (hP : ∀ a', spatialNorm μ (2 * p) (cellP (L := L) ρ c B (costNextLevel B i) a') ≤ T) :
    spatialNorm μ p (cellErr (L := L) ρ c β B i a) ≤
      ENNReal.ofReal (1 - 3 * c * mobEpsilon (B i))⁻¹ * K +
        T * eLpNorm (cellDelta (L := L) ρ c B i a) (ENNReal.ofReal (2 * p)) μ := by
  let k := costNextLevel B i
  have hk : k < i := next_lt B hi0
  let e := childEquiv (level_factor (L := L) hk.le)
  rw [← spatialNorm_reindex μ p e]
  change spatialNorm μ p (fun z : MobOffset (L ^ (i - k)) × MobOffset (L ^ k) =>
    cellErr (L := L) ρ c β B i a (mobChild z.1 z.2)) ≤ _
  apply spatialNorm_child_le μ (zero_lt_one.trans_le hp)
    (fun u x => cellErr (L := L) ρ c β B i a (mobChild u x))
  intro u
  let a' := childCorner a (L ^ k) u
  let f := fun (x : MobOffset (L ^ k)) (q : Config (Site t w) n) =>
    cellErr (L := L) ρ c β B i a (mobChild u x) q
  let g := cellErr (n := n) (L := L) ρ c β B k a'
  let h := cellP (n := n) (L := L) ρ c B k a'
  let A := cellActual (n := n) (L := L) ρ c B i a
  let δ := A - cellLeading (L := L) ρ c B i a
  have hδ : Measurable δ :=
    (cellActual_measurable D hi hi0 a).sub (cellLeading_measurable D hi hi0 a)
  have hcoef : 0 ≤ (1 - 3 * c * mobEpsilon (B i))⁻¹ := by
    apply inv_nonneg.mpr
    linarith [(D.scale i hi).2]
  have hstep := spatialNorm_step μ hp f g h A δ _ hcoef
    (fun x => cellErr_measurable D hβ hB0 hi a (mobChild u x))
    (fun x => cellErr_measurable D hβ hB0 (hk.le.trans hi) a' x)
    (fun x => (cell_measurable D hβ hB0 (hk.le.trans hi) a' x).2)
    hδ (cellActual_norm D hi hi0 a) (fun x q => by
      dsimp [f, g, h, A, δ, a', k, cellErr]
      rw [cellJ_step D hβ hi hi0, cellP_step hi0, sub_mul, mul_sub]
      abel)
  have hd : eLpNorm δ (ENNReal.ofReal (2 * p)) μ ≤
      eLpNorm (cellDelta (L := L) ρ c B i a) (ENNReal.ofReal (2 * p)) μ := by
    apply eLpNorm_mono hδ.aestronglyMeasurable
    intro q
    dsimp [δ, A]
    rw [cellActual_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ratio_sqrt_le_one D hi hi0)
  exact hstep.trans (by gcongr; exact hE a'; exact hP a')

theorem CellData.restrict (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j) :
    CellData n L t w ρ c B i :=
  ⟨D.side, D.mollifier, D.cutoff, fun k hk => D.scale k (hk.trans hi),
    fun l k hl hk => D.anti l k hl (hk.trans hi), fun k hk => D.width k (hk.trans hi)⟩

omit [SFinite μ] in
theorem cellDelta_power (D : CellData n L t w ρ c B j) {i : ℕ} (hi : i ≤ j)
    (hi0 : i ≠ 0) (a : Site t w) (hp : 1 ≤ p) (C : ℝ) (hC : 0 ≤ C) (R : ℕ)
    (h : ∀ k ≤ j, ∀ a', eLpNorm (fun q => cellY (L := L) ρ c B k a' q -
      cellE L k a' q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * (B k)⁻¹ ^ (R + 2)))
    (h' : ∀ k ≤ j, ∀ a', eLpNorm (fun q => cellY (L := L) ρ (c / 4) B k a' q -
      cellE L k a' q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * (B k)⁻¹ ^ (R + 2))) :
    eLpNorm (cellDelta (L := L) ρ c B i a) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (4 * (40 + 32 / c) * C * (B i)⁻¹ ^ (R + 1)) := by
  have hb : 1 < B i := (D.scale i hi).1
  have hc := D.cutoff
  have hm (k : ℕ) (hk : k ≤ i) :
      ENNReal.ofReal (C * (B k)⁻¹ ^ (R + 2)) ≤
        ENNReal.ofReal (C * (B i)⁻¹ ^ (R + 2)) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (inv_nonneg.mpr (by linarith [D.anti k i hk hi]))
      (inv_anti₀ (by linarith) (D.anti k i hk hi)) _) hC
  have hh := cellDelta_moment (D.restrict hi) le_rfl hi0 a hp
    (ENNReal.ofReal (C * (B i)⁻¹ ^ (R + 2)))
    (fun k hk a' => (h k (hk.trans hi) a').trans (hm k hk))
    (fun k hk a' => (h' k (hk.trans hi) a').trans (hm k hk))
  have he := epsilon_pos (b := B i) (by linarith)
  have hpos : 0 ≤ C * (B i)⁻¹ ^ (R + 2) := by positivity
  have hcoef : 40 + 32 / (c * mobEpsilon (B i)) ≤ (40 + 32 / c) * B i := by
    have hinv := inv_le_epsilon hb.le
    have hinv' : (mobEpsilon (B i))⁻¹ ≤ B i := by
      rw [inv_le_comm₀ he (by linarith : 0 < B i)]
      exact hinv
    rw [div_mul_eq_div_div, div_eq_mul_inv (32 / c)]
    nlinarith only [mul_le_mul_of_nonneg_left hinv' (show 0 ≤ 32 / c by positivity), hb]
  refine hh.trans ?_
  simp_rw [← ENNReal.ofReal_add hpos hpos,
    ← ENNReal.ofReal_add (add_nonneg hpos hpos) hpos,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hpos hpos) hpos) hpos]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 40 + 32 / (c * mobEpsilon (B i)))]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq ?_
  rw [pow_succ (B i)⁻¹ (R + 1)]
  field_simp
  ring

/-- The power barrier controls all selected subpaths, including the shortened last step. -/
theorem cellErr_power (D : CellData n L t w ρ c B j) {β : ℝ} (hβ : 0 < β)
    (hB0 : B 0 = β) (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) (R : ℕ)
    (hR : 6 * c + 2 ≤ R * γ)
    (hgap : ∀ i k, i ≤ k → k ≤ j → γ * (k - i : ℕ) ≤ B i - B k)
    (T F : ℝ) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hP : ∀ k ≤ j, ∀ a', spatialNorm μ (2 * p) (cellP (L := L) ρ c B k a') ≤
      ENNReal.ofReal T)
    (hD : ∀ k ≤ j, k ≠ 0 → ∀ a',
      eLpNorm (cellDelta (L := L) ρ c B k a') (ENNReal.ofReal (2 * p)) μ ≤
        ENNReal.ofReal (F * (B k)⁻¹ ^ (R + 1))) :
    ∀ i ≤ j, ∀ a, spatialNorm μ p (cellErr (L := L) ρ c β B i a) ≤
      ENNReal.ofReal (2 * T * F * (B i)⁻¹ ^ R) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi a
    by_cases hi0 : i = 0
    · subst i
      have hz : cellErr (n := n) (L := L) ρ c β B 0 a = fun _ _ => 0 := by
        funext x q
        simp [cellErr, cellJ_zero hβ hB0]
      rw [hz, spatialNorm_const_label μ (zero_lt_one.trans_le hp)]
      simp
    · let k := costNextLevel B i
      have hk : k < i := next_lt B hi0
      have hb : 1 < B i := (D.scale i hi).1
      have hbk : 1 < B k := (D.scale k (hk.le.trans hi)).1
      let K := (1 - 3 * c * mobEpsilon (B i))⁻¹
      have hK : 0 ≤ K := by
        dsimp [K]
        apply inv_nonneg.mpr
        linarith [(D.scale i hi).2]
      have hC : 0 ≤ 2 * T * F := by positivity
      have he := epsilon_pos (b := B i) (by linarith)
      have hi_inv := inv_le_epsilon hb.le
      have hlocal : T * (F * (B i)⁻¹ ^ (R + 1)) ≤
          (2 * T * F) * (mobEpsilon (B i) / 2) * (B i)⁻¹ ^ R := by
        rw [pow_succ]
        have hmul := mul_le_mul_of_nonneg_right hi_inv
          (show 0 ≤ T * F * (B i)⁻¹ ^ R by positivity)
        nlinarith only [hmul]
      by_cases hk0 : k = 0
      · have hz (a' : Site t w) : spatialNorm μ p
            (cellErr (L := L) ρ c β B k a') ≤ 0 := by
          rw [hk0]
          have hz : cellErr (n := n) (L := L) ρ c β B 0 a' = fun _ _ => 0 := by
            funext x q
            simp [cellErr, cellJ_zero hβ hB0]
          rw [hz, spatialNorm_const_label μ (zero_lt_one.trans_le hp)]
          simp
        have hh := cellErr_step D hβ hB0 hi hi0 a hp 0 (ENNReal.ofReal T)
          hz (hP k (hk.le.trans hi))
        simp only [mul_zero, zero_add] at hh
        refine hh.trans ?_
        refine (mul_le_mul_of_nonneg_left (hD i hi hi0 a) bot_le).trans ?_
        rw [← ENNReal.ofReal_mul hT]
        apply ENNReal.ofReal_le_ofReal
        refine hlocal.trans ?_
        have hle : mobEpsilon (B i) / 2 ≤ 1 := by linarith [epsilon_le_one hb.le]
        nlinarith only [mul_le_mul_of_nonneg_left hle
          (show 0 ≤ 2 * T * F * (B i)⁻¹ ^ R by positivity)]
      · have hh := cellErr_step D hβ hB0 hi hi0 a hp
          (ENNReal.ofReal (2 * T * F * (B k)⁻¹ ^ R)) (ENNReal.ofReal T)
          (ih k hk (hk.le.trans hi)) (hP k (hk.le.trans hi))
        refine hh.trans ?_
        refine (add_le_add_right (mul_le_mul_of_nonneg_left (hD i hi hi0 a) bot_le) _).trans ?_
        rw [← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add
          (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hspace := hgap k i hk.le hi
        have hfull := gap_full (B := B) hk0
        have hbg : B i + γ * B i ^ (2 / 3 : ℝ) ≤ B k := by
          linarith only [hspace, mul_le_mul_of_nonneg_left hfull hγ.le]
        have hbar := barrier hb.le D.cutoff hγ (D.scale i hi).2 hbg hR
        have hbar' := mul_le_mul_of_nonneg_left hbar hC
        dsimp [K] at *
        nlinarith only [hlocal, hbar']

end

end SigmaModel.MobTelescope

