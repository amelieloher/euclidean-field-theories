module

public import SigmaModel.Proofs.Drift.MapRegularity.ScalarLine
public import SigmaModel.Proofs.Drift.MapRegularity.CovarianceFold
public import SigmaModel.Proofs.Drift.MapRegularity.ScalarKernels
public import SigmaModel.Proofs.Drift.MapRegularity.ScalarPositivity
public import SigmaModel.Proofs.Drift.Schur.Proof
import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# Scalar neighbourhood for `DriftMapRegularity`

L2310–2327 and L2341–2348. The Schur bound on the plane gives a
uniformly invertible and positive precision on all compatible quotients.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftMapRegularity

noncomputable section

theorem scalar_abs_summable {F : FormClass} {h ε : ℝ} {κ : Lattice → ℝ}
    (hh : 0 ≤ h) (hκ : IsDriftScalar F h ε κ) : Summable (fun z => |κ z|) := by
  refine hκ.1.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => ?_
  apply le_mul_of_one_le_right (abs_nonneg _)
  exact Real.one_le_exp (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem scalar_radius_mono {F : FormClass} {h a b : ℝ} {κ : Lattice → ℝ}
    (hab : a ≤ b) (hκ : IsDriftScalar F h a κ) : IsDriftScalar F h b κ := by
  obtain ⟨h₁, h₂, h₃, κ₀, h₄, h₅, h₆⟩ := hκ
  exact ⟨h₁, h₂, h₃, κ₀, h₄, h₅, h₆.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem fold_conv_mix {X : Type} [AddCommGroup X] (P : Periods X)
    (κ κ' : Lattice → ℝ) (hκ : Summable fun x => |κ x|) (hκ' : Summable fun x => |κ' x|)
    (u : ℝ) (x y : X) :
    foldKernel P.lift P.proj (convKer (scalarMix κ κ' u)) x y =
      (1 - u) * foldKernel P.lift P.proj (convKer κ) x y +
        u * foldKernel P.lift P.proj (convKer κ') x y := by
  let Z := {z : Lattice // P.proj z = y}
  let f (z : Z) := κ (z.val - P.lift x)
  let g (z : Z) := κ' (z.val - P.lift x)
  have hi : Function.Injective (fun z : Z => z.val - P.lift x) :=
    fun a b h => Subtype.ext (sub_left_inj.mp h)
  have hf : Summable f := (Summable.of_abs hκ).comp_injective hi
  have hg : Summable g := (Summable.of_abs hκ').comp_injective hi
  change (∑' z : Z, ((1 - u) * f z + u * g z)) =
    (1 - u) * (∑' z : Z, f z) + u * (∑' z : Z, g z)
  rw [Summable.tsum_add (hf.mul_left _) (hg.mul_left _), tsum_mul_left, tsum_mul_left]

theorem finite_scalar_setup {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {F : FormClass} {h ε a M : ℝ} (hh : 0 < h) (ha : 0 < a) (hM : 0 ≤ M)
    {κ : Lattice → ℝ} (hκ : IsDriftScalar F h ε κ)
    (hn : ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p)
    (C : Lattice → Lattice → ℝ) (hC : g.IsCovariance κ C)
    (hCb : ∀ x y, |C x y| ≤ M * Real.exp (-a * euclNorm (y - x)))
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] [DecidableEq X]
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q) :
    let K : Matrix X X ℝ := Matrix.of (foldKernel P.lift P.proj (convKer κ))
    let Qm := driftAverageMatrix g P Q
    let H := K + Qmᵀ * Qm
    let C' := H⁻¹
    IsUnit H ∧ C'.PosSemidef ∧
      (∀ x y, |C' x y| ≤ (M * latticeExpSum (a / 2)) * Real.exp (-(a / 2) * P.dist x y)) := by
  intro K Qm H C'
  have habs := scalar_abs_summable hh.le hκ
  obtain ⟨hu, he, _⟩ := covariance_fold hg (by simpa only [Real.norm_eq_abs] using habs)
    hC P Q hPQ
  have hEven := FreeStep.even_of_turn (fun z => (hκ.2.2.1 z).1)
  refine ⟨hu, positive_covariance_fold P Qm habs hEven hn, fun x y => ?_⟩
  change (K + Qmᵀ * Qm)⁻¹ = _ at he
  change |(K + Qmᵀ * Qm)⁻¹ x y| ≤ _
  rw [he]
  exact folded_exp_entry P ha hM C hCb x y

theorem scalar_parameters (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ a h₀ : ℝ, 0 < a ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
        ∃ A : ℕ → ℝ, (ordinaryGrid φ L).IsRegular A ∧
        ∀ κ, IsDriftScalar F h ε κ →
        (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) ∧
        ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
          ∀ x y, |C x y| ≤ M * (L : ℝ) ^ 2 * Real.exp (-(a / L) * euclNorm (y - x)) := by
  obtain ⟨a, b, ha, hb, hSchur⟩ := DriftSchurBounds.proof φ hφ F
  obtain ⟨A, Lg, hGrid⟩ := GridInstances.proof φ hφ
  let h₀ := min b (F.rate / 8)
  have hF := F.rate_pos
  refine ⟨a, h₀, ha, lt_min hb (by positivity), (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro h hh hh₀
  obtain ⟨εs, M, hεs, hM, Ls, hL⟩ := hSchur h hh (hh₀.trans (min_le_left _ _))
  obtain ⟨εp, hεp, hP⟩ := DriftSchur.inputElliptic F hh
  refine ⟨min εs εp, M, lt_min hεs hεp, hM, max Lg Ls, ?_⟩
  intro L hL₀
  refine ⟨A, (hGrid L ((le_max_left _ _).trans hL₀)).1, fun κ hκ => ?_⟩
  have hκs := scalar_radius_mono (min_le_left εs εp) hκ
  have hκp := scalar_radius_mono (min_le_right εs εp) hκ
  obtain ⟨C, hC, _, _, _, _, hCb, _⟩ := (hL L ((le_max_right _ _).trans hL₀)).1 κ hκs
  refine ⟨fun p hp => ?_, C, hC, fun x y => ?_⟩
  · have hn : 0 ≤ latticeSymbol p := Finset.sum_nonneg fun i _ =>
      by linarith [Real.cos_le_one (p i)]
    exact (mul_nonneg (by have := F.lower_pos; positivity) hn).trans (hP κ hκp p hp).1
  · have he : euclNorm (x - y) = euclNorm (y - x) := by
      rw [← ObsTorus.euclNorm_neg, neg_sub]
    rw [show -(a / (L : ℝ)) * euclNorm (y - x) =
      -a * euclNorm (y - x) / L by ring, ← he]
    exact hCb x y

end

end SigmaModel.DriftMapRegularity
