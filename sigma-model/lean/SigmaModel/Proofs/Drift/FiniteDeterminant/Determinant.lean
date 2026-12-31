module

public import SigmaModel.Proofs.Drift.FiniteDeterminant.Calculus
public import SigmaModel.Proofs.Drift.FiniteDeterminant.Trace
public import SigmaModel.Proofs.Drift.FiniteDeterminant.Input
import SigmaModel.Proofs.Drift.FiniteSide.Grid
import SigmaModel.Proofs.Drift.FiniteSide.Scales
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Area coefficients of the finite log determinant

DriftFiniteDeterminant, L2225–2229 and L2238–2244.
-/

public section

open scoped Matrix ENNReal

namespace SigmaModel.DriftFiniteDet

open ObsFold ObsTorus

private theorem fold_eval_K {d : ℕ} {T : DriftSeries d Lattice}
    (hs : ∀ j, AbsBound (T.K j))
    {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ) :
    Matrix.of ((T.eval t).fold P).K =
      Matrix.of (foldKernel P.lift P.proj (T.K 0)) +
        t • Matrix.of (foldKernel P.lift P.proj (T.K 1)) +
        t ^ 2 • Matrix.of (foldKernel P.lift P.proj (T.K 2)) := by
  ext x y
  change (∑' z : {z : Lattice // P.proj z = y},
    ∑ j : Fin 3, t ^ j.val * T.K j (P.lift x) z.val) = _
  rw [Summable.tsum_finsetSum]
  · simp only [foldKernel, tsum_mul_left, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      pow_zero, one_mul, pow_one, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rfl
  · intro j _
    exact (((hs j).row (P.lift x)).of_norm.subtype _).mul_left _

private theorem conv_invariant (g : StepGrid) (κ : Lattice → ℝ) :
    BlockInvariant g (convKer κ) := by
  unfold BlockInvariant
  intro a x y
  simp [convKer]

private theorem square_trace {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) {a M : ℝ} (ha : 0 ≤ a)
    {K : Lattice → Lattice → ℝ} (hK : KernelLe distance a K M M)
    (hInv : BlockInvariant (ordinaryGrid φ L) K) (s : ℕ) [NeZero s] :
    let P := Periods.square (L*s) (L*s)
    |(Matrix.of (foldKernel P.lift P.proj K)).trace -
      (s : ℝ)^2 * ∑ k : (ordinaryGrid φ L).block, K k.val k.val| ≤
      (L : ℝ)^2 * (s : ℝ)^2 * (M * Real.exp (-a*s)) := by
  intro P
  have hLong : P.Long s := by
    intro z hz hp
    refine le_trans ?_ (DriftMapFold.square_long (L*s) z hz hp)
    exact_mod_cast Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (NeZero.ne L))
  have h := trace_area hg.lawful P (Periods.square s s) (square_coarse φ L s)
    hLong ha hK hInv
  simpa only [Site, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two, mul_mul_mul_comm]
    using h

/-- Area limits for the two time coefficients, before taking the one-spin factor. -/
theorem determinant_area (hCov : Covariance.Stmt) (d : ℕ) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (F : FormClass) (h : ℝ) (hh : 0 < h) (L : ℕ) [NeZero L] (hL : 8 ≤ L)
    (B : ℝ) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : Lattice → ℝ) (T : DriftSeries d Lattice),
        IsForm F κ → T.K 0 = convKer κ → IsDriftJetLocal h T →
        driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B →
        ∃ b₁ b₂ : ℝ, ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let P := Periods.square (L * s) (L * s)
          let Q := driftAverageMatrix (ordinaryGrid φ L) P (Periods.square s s)
          let f := fun t => (d : ℝ) / 2 * Real.log
            (Matrix.of ((T.eval t).fold P).K + Qᵀ * Q).det
          |driftFiniteCoeff 1 f - (s : ℝ) ^ 2 * b₁| +
            |driftFiniteCoeff 2 f - (s : ℝ) ^ 2 * b₂| ≤ C * Real.exp (-c * s) := by
  classical
  let g := ordinaryGrid φ L
  obtain ⟨A, hg⟩ := DriftFiniteSide.ordinary_grid_regular hφ hL
  obtain ⟨c₀, M₀, hc₀, hM₀, hcov⟩ := hCov A F L
  obtain ⟨M₁, hM₁, hkin⟩ := uniform_kinetic hh hB
  let a := min c₀ (h / 4)
  let q := (d : ℝ) / 2
  let M := M₀ * M₁
  let H := 1 + q * (L : ℝ)^2 * (2*M + M*M/2) * (2 / (a/2)^2)
  have ha : 0 < a := lt_min hc₀ (by positivity)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hM : 0 < M := mul_pos hM₀ hM₁
  refine ⟨H, a/2, by dsimp [H]; positivity, half_pos ha, ?_⟩
  intro κ T hκ hK hT hN
  obtain ⟨_, K, hKcov, _, hKb, _, hKi, _⟩ := hcov g hg rfl κ hκ
  have hKb' : KernelLe distance a K M₀ M₀ := weaken_rate (min_le_left _ _) hKb
  have hTb (j : Fin 3) : KernelLe distance a (T.K j) M₁ M₁ :=
    weaken_rate (min_le_right _ _) (hkin T hT hN j)
  have hTa (j : Fin 3) : AbsBound (T.K j) :=
    AbsBound.of_weighted ha.le (fun _ _ => euclNorm_nonneg _) (hTb j)
  have hTi (j : Fin 3) : BlockInvariant g (T.K j) := by
    obtain ⟨k, hk, _⟩ := hT.1 j
    rw [hk]
    exact conv_invariant g k
  have hKi' : BlockInvariant g K := by
    unfold BlockInvariant
    intro z x y
    simpa only [add_comm (g.mat *ᵥ z)] using hKi x y z
  have hKa := cov_abs hKcov
  let J₁ := kerMul K (T.K 1)
  let J₂ := kerMul K (T.K 2)
  let J₃ := kerMul J₁ J₁
  have hJ₁ := weighted_mul ha.le hM₀.le hM₁.le hKb' (hTb 1)
  have hJ₂ := weighted_mul ha.le hM₀.le hM₁.le hKb' (hTb 2)
  have hJ₃ := weighted_mul ha.le hM.le hM.le hJ₁ hJ₁
  have hi₁ := invariant_mul hKi' (hTi 1)
  have hi₂ := invariant_mul hKi' (hTi 2)
  have hi₃ := invariant_mul hi₁ hi₁
  let b (J : Lattice → Lattice → ℝ) := ∑ k : g.block, J k.val k.val
  refine ⟨q * b J₁, q * (b J₂ - b J₃/2), ?_⟩
  intro s _ _
  let P := Periods.square (L * s) (L * s)
  let U := Periods.square s s
  let Q := driftAverageMatrix g P U
  let f := fun t => q * Real.log (Matrix.of ((T.eval t).fold P).K + Qᵀ * Q).det
  let FM (J : Lattice → Lattice → ℝ) := Matrix.of (foldKernel P.lift P.proj J)
  have hκs : Summable (fun z => ‖κ z‖) := by
    simpa only [hK, convKer, sub_zero] using (hTa 0).row 0
  obtain ⟨hunit, hInv, _⟩ := DriftMapRegularity.covariance_fold hg hκs hKcov
    P U (square_coarse φ L s)
  have hpath : f = fun t => q * Real.log
      ((FM (T.K 0) + Qᵀ * Q) + t • FM (T.K 1) + t^2 • FM (T.K 2)).det := by
    funext t
    dsimp only [f, FM]
    rw [fold_eval_K hTa]
    congr 2
    abel
  change |driftFiniteCoeff 1 f - (s : ℝ)^2 * (q * b J₁)| +
    |driftFiniteCoeff 2 f - (s : ℝ)^2 * (q * (b J₂ - b J₃/2))| ≤ _
  have hFM (J : Lattice → Lattice → ℝ) :
      FM J = (foldKernel P.lift P.proj J : Matrix _ _ ℝ) := by
    ext x y
    rfl
  have hu : IsUnit (FM (T.K 0) + Qᵀ * Q) := by
    rw [hFM, hK]
    exact hunit
  obtain ⟨h₁, h₂⟩ := log_det_coefficients (FM (T.K 0) + Qᵀ * Q)
    (FM (T.K 1)) (FM (T.K 2)) hu q
  have hc : (FM (T.K 0) + Qᵀ * Q)⁻¹ = FM K := by
    rw [hFM, hFM, hK]
    exact hInv
  have hf₁ : FM J₁ = FM K * FM (T.K 1) :=
    fold_product P U (square_coarse φ L s) hKa (hTa 1) (hTi 1)
  have hf₂ : FM J₂ = FM K * FM (T.K 2) :=
    fold_product P U (square_coarse φ L s) hKa (hTa 2) (hTi 2)
  have hf₃ : FM J₃ = FM J₁ * FM J₁ :=
    fold_product P U (square_coarse φ L s) (hKa.mul (hTa 1)).2
      (hKa.mul (hTa 1)).2 hi₁
  have he₁ := square_trace hg ha.le hJ₁ hi₁ s
  have he₂ := square_trace hg ha.le hJ₂ hi₂ s
  have he₃ := square_trace hg ha.le hJ₃ hi₃ s
  change |(FM J₁).trace - (s : ℝ)^2 * b J₁| ≤ _ at he₁
  change |(FM J₂).trace - (s : ℝ)^2 * b J₂| ≤ _ at he₂
  change |(FM J₃).trace - (s : ℝ)^2 * b J₃| ≤ _ at he₃
  rw [hpath, h₁, h₂, hc, ← hf₁, ← hf₂, mul_assoc (FM J₁), ← hf₁, ← hf₃]
  let r := (s : ℝ)^2
  let e := Real.exp (-a * s)
  rw [show q * (FM J₁).trace - r * (q * b J₁) =
      q * ((FM J₁).trace - r * b J₁) by ring,
    show q * ((FM J₂).trace - (FM J₃).trace / 2) - r * (q * (b J₂ - b J₃ / 2)) =
      q * (((FM J₂).trace - r * b J₂) - ((FM J₃).trace - r * b J₃) / 2) by ring,
    abs_mul, abs_mul, abs_of_nonneg hq]
  have hb := abs_sub ((FM J₂).trace - r * b J₂) (((FM J₃).trace - r * b J₃) / 2)
  rw [abs_div, abs_two] at hb
  have hsum : q * |(FM J₁).trace - r * b J₁| +
      q * |((FM J₂).trace - r * b J₂) - ((FM J₃).trace - r * b J₃)/2| ≤
      q * (L : ℝ)^2 * (2*M + M*M/2) * (r * e) := by
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left he₁ hq)
      (mul_le_mul_of_nonneg_left (hb.trans (add_le_add he₂
        (div_le_div_of_nonneg_right he₃ (by norm_num)))) hq))
    dsimp only [r, e, M]
    ring_nf
    exact le_rfl
  refine hsum.trans ?_
  have hp := DriftFiniteSide.absorb_side_power ha (Nat.cast_nonneg s : 0 ≤ (s : ℝ)) 2
  norm_num at hp
  have Hpos : 0 ≤ q * (L : ℝ)^2 * (2*M + M*M/2) := by positivity
  dsimp only [r, e, H]
  calc
    _ ≤ q * (L : ℝ)^2 * (2*M + M*M/2) *
      (2 / (a/2)^2 * Real.exp (-(a/2)*s)) := by
        simpa only [neg_mul] using mul_le_mul_of_nonneg_left hp Hpos
    _ ≤ _ := by nlinarith [Real.exp_pos (-(a/2)*s)]

end SigmaModel.DriftFiniteDet
