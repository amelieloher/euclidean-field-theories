module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Lift.Chart.Block
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Lift.Chart.Kernel
import SigmaModel.Proofs.Lift.Chart.Projection
import SigmaModel.Proofs.Lift.Chart.Scales
import SigmaModel.Proofs.Spin.Smoothing.Kernel
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Obs.Fold.TorusLaplacian

/-! `LiftChart`: coercivity, exponential sums and auxiliary chart scales (L3868–L3881). -/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel

open ObsEnergy ObsFold LiftChartBounds

private theorem uncut_quadratic_lower {φ : ℝ → ℝ} {L w : ℕ} [NeZero L] [NeZero w]
    {A : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular A) {N : ℝ}
    (hN : 1 ≤ N) (hcard : (Fintype.card (ordinaryGrid φ L).block : ℝ) ≤ N)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (v : Site (L * w) (L * w) → ℝ) :
    let T := Periods.square (L * w) (L * w)
    let U := Periods.square w w
    let Q : Matrix (Site w w) (Site (L * w) (L * w)) ℝ :=
      foldKernel U.lift T.proj (ordinaryGrid φ L).avg
    let K : Matrix (Site (L * w) (L * w)) (Site (L * w) (L * w)) ℝ :=
      foldKernel T.lift T.proj (convKer κ)
    min F.lower 1 / (2 * N ^ 2) * (∑ x, v x ^ 2) ≤
      v ⬝ᵥ ((K + Qᵀ * Q) *ᵥ v) := by
  intro T U Q K
  let J : Matrix (Site (L * w) (L * w)) (Site (L * w) (L * w)) ℝ :=
    foldKernel T.lift T.proj (convKer laplaceForm)
  have hp : (∑ x, v x ^ 2) ≤ 2 * N ^ 2 * (v ⬝ᵥ (J *ᵥ v) + v ⬝ᵥ ((Qᵀ * Q) *ᵥ v)) :=
    square_poincare hg hN hcard v
  have hk : F.lower * (v ⬝ᵥ (J *ᵥ v)) ≤ v ⬝ᵥ (K *ᵥ v) :=
    fold_conv_ge_laplace T hκ v
  have hj : 0 ≤ v ⬝ᵥ (J *ᵥ v) := by
    rw [show J = (diffMatrix (L * w))ᵀ * diffMatrix (L * w) from fold_laplace (L * w),
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hq : 0 ≤ v ⬝ᵥ ((Qᵀ * Q) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hm : 0 ≤ min F.lower 1 := le_min F.lower_pos.le zero_le_one
  have hden : 0 < 2 * N ^ 2 := by have : 0 < N := zero_lt_one.trans_le hN; positivity
  calc
    _ ≤ min F.lower 1 * (v ⬝ᵥ (J *ᵥ v) + v ⬝ᵥ ((Qᵀ * Q) *ᵥ v)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      convert mul_le_mul_of_nonneg_left hp hm using 1
      ring
    _ ≤ _ := by
      rw [mul_add, Matrix.add_mulVec, dotProduct_add]
      exact add_le_add
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) hj).trans hk)
        (mul_le_of_le_one_left hq (min_le_right _ _))

private theorem weighted_scalar_precision {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Fintype G'] {g : StepGrid} {A : ℕ → ℝ}
    {T : Periods G} {U : Periods G'} (hg : g.IsRegular A) (hT : T.IsCoarse g U)
    {N : ℝ} (hN : 1 ≤ N) (hcard : (Fintype.card g.block : ℝ) ≤ N)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) (σ : ℝ) :
    let K : Matrix G G ℝ := foldKernel T.lift T.proj (convKer (spinActionKernel σ κ))
    let Q : Matrix G' G ℝ := foldKernel U.lift T.proj g.avg
    let B := 2 * max F.upper 0 + (N * Real.exp (F.rate * (2 * g.side))) ^ 2
    KernelLe T.dist F.rate (K + Qᵀ * Q) B B := by
  intro K Q B
  let bQ := N * Real.exp (F.rate * (2 * g.side))
  have hbQ : 0 ≤ bQ := mul_nonneg (zero_le_one.trans hN) (Real.exp_pos _).le
  have hQ : KernelLe (fun Y x => T.dist (T.blockBase g U Y) x) F.rate Q bQ bQ :=
    avg_bound hg hT F.rate_pos.le hN hcard
  have hGram := (weighted_gram T (T.blockBase g U) F.rate_pos.le hbQ hbQ hQ).2
  have he : kerMul (kerT Q) Q = Qᵀ * Q := by
    funext x y
    exact tsum_fintype _
  rw [he, ← pow_two] at hGram
  exact kernel_add (cut_fold_bound T hκ σ) hGram

private theorem cut_scalar_spectral {G G' : Type} [AddCommGroup G] [Fintype G] [Fintype G']
    {T : Periods G} {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) {σ ε B : ℝ}
    {Q : Matrix G' G ℝ}
    (he : ∀ z, spinActionKernel σ κ (-z) = spinActionKernel σ κ z)
    (hs : Summable fun z => |spinActionKernel σ κ z - κ z|)
    (hε : (∑' z, |spinActionKernel σ κ z - κ z|) ≤ ε)
    (hl : ∀ v : G → ℝ, (2 * ε) * (∑ x, v x ^ 2) ≤ v ⬝ᵥ
      ((Matrix.of (foldKernel T.lift T.proj (convKer κ)) + Qᵀ * Q) *ᵥ v))
    (hB : KernelLe T.dist F.rate
      (Matrix.of (foldKernel T.lift T.proj (convKer (spinActionKernel σ κ))) + Qᵀ * Q) B B) :
    Bg.MatrixInSpectralInterval ε B
      (Matrix.of (foldKernel T.lift T.proj (convKer (spinActionKernel σ κ))) + Qᵀ * Q) := by
  let K : Matrix G G ℝ := foldKernel T.lift T.proj (convKer (spinActionKernel σ κ))
  let J : Matrix G G ℝ := foldKernel T.lift T.proj (convKer κ)
  have hK : Kᵀ = K := Matrix.ext fun x y => fold_conv_symmetric T he y x
  have hE : KernelLe T.dist 0 (K - J) ε ε := cut_fold_error T hκ σ hs hε
  constructor
  · change (K + Qᵀ * Q).IsHermitian
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hK]
  · intro v
    have hqE := (abs_le.mp (kernel_quad_le hE (dist_symm T) (dist_nonneg T) le_rfl v)).1
    have hu := (abs_le.mp
      (kernel_quad_le hB (dist_symm T) (dist_nonneg T) F.rate_pos.le v)).2
    have hq := hl v
    change _ ≤ v ⬝ᵥ ((J + Qᵀ * Q) *ᵥ v) at hq
    change _ ≤ v ⬝ᵥ ((K + Qᵀ * Q) *ᵥ v) ∧ v ⬝ᵥ ((K + Qᵀ * Q) *ᵥ v) ≤ _
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub] at hqE hq hu ⊢
    exact ⟨by linarith, hu⟩

private theorem eventual_kinetic_tail {r B ε : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, B * Real.exp (-(r * (1 + Real.log b) ^ 5)) ≤ ε := by
  have ht : Tendsto (fun b : ℝ => r * Real.log b) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hr
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul B
  have hs : ∀ᶠ b : ℝ in atTop, B * Real.exp (-(r * Real.log b)) < ε := by
    have hpos : B * 0 < ε := by simpa only [mul_zero] using hε
    exact hlim.eventually (gt_mem_nhds hpos)
  filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with b hb hl
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB) hb.le
  have hp : Real.log b ≤ (1 + Real.log b) ^ 5 := by
    calc
      Real.log b ≤ 1 + Real.log b := le_add_of_nonneg_left zero_le_one
      _ = (1 + Real.log b) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact neg_le_neg (mul_le_mul_of_nonneg_left hp hr.le)

private theorem auxiliary_uncut_lower {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} (hgrid : D.grid = ordinaryGrid φ L)
    (hg : D.grid.IsRegular A) {N : ℝ} (hN : 1 ≤ N)
    (hc : (Fintype.card (ordinaryGrid φ L).block : ℝ) ≤ N)
    {F : FormClass} (hκ : IsForm F D.form) :
    let X := liftAux L D.strength
    ∀ v : X.Grp 0 → ℝ, min F.lower 1 / (2 * N ^ 2) * (∑ x, v x ^ 2) ≤ v ⬝ᵥ
      ((Matrix.of (foldKernel (X.per 0).lift (X.per 0).proj (convKer D.form)) +
        D.chart.avgᵀ * D.chart.avg) *ᵥ v) := by
  let w := liftAuxSide D.strength
  have hg' : (ordinaryGrid φ L).IsRegular A := hgrid ▸ hg
  have h (t u : ℕ) [NeZero t] [NeZero u] (ht : t = L * w) (hu : u = w)
      (v : Site t t → ℝ) :
      let T := Periods.square t t
      let U := Periods.square u u
      let Q : Matrix (Site u u) (Site t t) ℝ := foldKernel U.lift T.proj (ordinaryGrid φ L).avg
      min F.lower 1 / (2 * N ^ 2) * (∑ x, v x ^ 2) ≤ v ⬝ᵥ
        ((Matrix.of (foldKernel T.lift T.proj (convKer D.form)) + Qᵀ * Q) *ᵥ v) := by
    subst t u
    exact uncut_quadratic_lower hg' hN hc hκ v
  intro X v
  let T := X.per 0
  let U := X.per 1
  have hQ : D.chart.avg = Matrix.of (foldKernel U.lift T.proj (ordinaryGrid φ L).avg) := by
    change Matrix.of (foldKernel U.lift T.proj D.grid.avg) = _
    rw [hgrid]
  rw [hQ]
  exact h (towerSide L w 1 0) (towerSide L w 1 1) (by simp [towerSide]) (by simp [towerSide]) v

/-- The lifted precision has a common spectral interval and uniform exponential row sums. -/
theorem LiftChart.proof : LiftChart.Stmt := by
  intro n _ φ A F L _ _
  let N : ℝ := (blockBox L).card + 1
  let ε := min F.lower 1 / (4 * N ^ 2)
  let B := 2 * max F.upper 0 + (N * Real.exp (F.rate * (2 * L))) ^ 2
  let c := min ε 1
  let C := max B 1
  let K := max (4 * (L : ℝ) ^ 2 * n) ((n : ℝ) * B * n + (1 + n))
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hε : 0 < ε := div_pos (lt_min F.lower_pos zero_lt_one) (by positivity)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 < K := by
    exact (show 0 < (n : ℝ) * B * n + (1 + n) by positivity).trans_le (le_max_right _ _)
  obtain ⟨r, R, hr, hR, htail⟩ := SpinActionKernelSpec.proof F
  have hlarge := (eventual_kinetic_tail hr hR.le hε).and
    (eventually_clip_small.and (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨b, hb⟩ := eventually_atTop.mp hlarge
  let b₀ := max b (Real.exp 1 + 1)
  have hb₀ : Real.exp 1 < b₀ := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨c, C, F.rate, K, b₀, lt_min hε zero_lt_one,
    (min_le_right _ _).trans (le_max_right _ _), F.rate_pos, hK, hb₀, ?_⟩
  intro D hD hgrid hg hκ _
  let X := liftAux L D.strength
  let T := X.per 0
  let U := X.per 1
  let σ := 1 + Real.log D.strength
  have hD' : b ≤ D.strength := (le_max_left _ _).trans hD
  obtain ⟨hsmall, hclip, hlog⟩ := hb D.strength hD'
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith
  have hside : D.grid.side = L := by rw [hgrid]; rfl
  have hcard : (Fintype.card D.grid.block : ℝ) ≤ N := by
    have hc := block_card_le hg.lawful
    rw [hside] at hc
    exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right zero_le_one)
  have hcard' : (Fintype.card (ordinaryGrid φ L).block : ℝ) ≤ N := by
    simpa only [hgrid] using hcard
  have hT : T.IsCoarse D.grid U := by
    rw [hgrid]
    let w := liftAuxSide D.strength
    let t := towerSide L w 1
    have ht (i : ℕ) (hi : i < 1) : t i = L * t (i + 1) :=
      towerSide_eq_mul L w (j := 1) hi
    exact rectChain_isCompatible φ L t t 1 ht ht 0 (by omega)
  have hW : KernelLe T.dist F.rate (D.chart.kinetic + D.chart.avgᵀ * D.chart.avg) B B := by
    have hK' : D.chart.kinetic = foldKernel T.lift T.proj (convKer (spinActionKernel σ D.form)) :=
      Matrix.ext fun _ _ => rfl
    have hQ : D.chart.avg = foldKernel U.lift T.proj D.grid.avg := Matrix.ext fun _ _ => rfl
    rw [hK', hQ]
    simpa only [hside, B] using weighted_scalar_precision hg hT hN hcard hκ σ
  obtain ⟨he, _, hs, htail'⟩ := htail D.form hκ σ hσ
  have hl (v : X.Grp 0 → ℝ) : (2 * ε) * (∑ x, v x ^ 2) ≤ v ⬝ᵥ
      ((Matrix.of (foldKernel T.lift T.proj (convKer D.form)) +
        D.chart.avgᵀ * D.chart.avg) *ᵥ v) := by
    have hε' : 2 * ε = min F.lower 1 / (2 * N ^ 2) := by dsimp only [ε]; ring
    rw [hε']
    exact auxiliary_uncut_lower D hgrid hg hN hcard' hκ v
  have htailε : (∑' z, |spinActionKernel σ D.form z - D.form z|) ≤ ε :=
    htail'.trans (by simpa only [σ, neg_mul] using hsmall)
  have hS : Bg.MatrixInSpectralInterval ε B (D.chart.kinetic + D.chart.avgᵀ * D.chart.avg) :=
    cut_scalar_spectral hκ he hs htailε hl hW
  have hS' : Bg.MatrixInSpectralInterval c C (D.chart.kinetic + D.chart.avgᵀ * D.chart.avg) := by
    refine ⟨hS.1, fun v => ?_⟩
    have hv : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hv).trans (hS.2 v).1,
      (hS.2 v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv)⟩
  refine ⟨(aux_card_le n L hlog).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (pow_nonneg (zero_le_one.trans hlog) _)), hclip, fun V => ?_⟩
  exact ⟨precision_spectral D.chart V hS' (min_le_right _ _) (le_max_right _ _),
    kernel_mono (precision_weighted T D.chart V F.rate_pos.le hB hW)
      (le_max_right _ _) (le_max_right _ _)⟩

end SigmaModel
