module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.RowKernel
public import SigmaModel.Proofs.Bg.Oper.Jentzsch.Top
public import SigmaModel.Proofs.Bg.Oper.Kernels.NormPairing

/-! `CountHS`, L7282–L7286. The ground-state projection removes the top basis vector
from the Hilbert–Schmidt norm of each normalized power. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open ExcessHilbertSchmidt Bg

noncomputable section

private theorem represents_rankOne {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ψ : X → ℝ} {v : OperatorL2 μ} (hv : v =ᵐ[μ] fun x => (ψ x : ℂ)) :
    RepresentsKernel μ μ (fun p => (ψ p.1 * ψ p.2 : ℝ))
      (InnerProductSpace.rankOne ℂ v v) := by
  intro f
  have hi : Integrable (fun y => (ψ y : ℂ) * f y) μ := by
    exact ((Lp.memLp v).integrable_mul (Lp.memLp f)).congr (by
      filter_upwards [hv] with y hy
      change v y * f y = _
      rw [hy])
  have hinner : ⟪v, f⟫_ℂ = ∫ y, (ψ y : ℂ) * f y ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with y hy
    change inner ℂ (v y) (f y) = _
    simp [RCLike.inner_apply, hy, mul_comm]
  rw [InnerProductSpace.rankOne_apply]
  filter_upwards [hv, Lp.coeFn_smul ⟪v, f⟫_ℂ v] with x hx hs
  refine ⟨by simpa only [Complex.ofReal_mul, mul_assoc] using hi.const_mul (ψ x : ℂ), ?_⟩
  change (⟪v, f⟫_ℂ • v) x = _
  rw [show (⟪v, f⟫_ℂ • v) x = ⟪v, f⟫_ℂ * v x from hs, hx, hinner]
  simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul]
  exact mul_comm _ _

private theorem represents_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k l : X × X → ℂ} {A B : OperatorL2 μ →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ μ k A) (hB : RepresentsKernel μ μ l B) :
    RepresentsKernel μ μ (fun p => k p - l p) (A - B) := by
  intro f
  filter_upwards [hA f, hB f, Lp.coeFn_sub (A f) (B f)] with x hx hy hs
  constructor
  · refine (hx.1.sub hy.1).congr (ae_of_all _ fun y => ?_)
    change k (x, y) * f y - l (x, y) * f y = (k (x, y) - l (x, y)) * f y
    rw [sub_mul]
  · change (A f - B f) x = _
    rw [show (A f - B f) x = A f x - B f x from hs, hx.2, hy.2]
    simp only [sub_mul, integral_sub hx.1 hy.1]

private theorem represents_normalizedPower {n w : ℕ} {β : ℝ}
    [IsProbabilityMeasure (productUnif (Fin w) n)]
    (D : CountSpectrum n β w) {j : ℕ} (hj : 1 ≤ j) :
    let ν := productUnif (Fin w) n
    RepresentsKernel ν ν (fun p => (D.kernel j p.1 p.2 : ℂ))
      (((((‖D.operator‖ ^ j)⁻¹ : ℝ) : ℂ)) • D.operator ^ j) := by
  let ν := productUnif (Fin w) n
  let r : ℝ := (‖D.operator‖ ^ j)⁻¹
  let k := kernelPow ν (rowTransferKernel β) j
  have hpow : RepresentsKernel ν ν k (D.operator ^ j) :=
    (TraceIteratedKernel.proof (Row n w) ν _ (continuous_rowKernel β)
      D.operator D.represents j hj).2.2
  have hk (p : Row n w × Row n w) : (D.kernel j p.1 p.2 : ℂ) = (r : ℂ) * k p := by
    simp only [CountSpectrum.kernel, div_eq_inv_mul, Complex.ofReal_mul, ofReal_iteratedRowKernel,
      r, k, Prod.mk.eta]
    rfl
  change RepresentsKernel ν ν _ ((r : ℂ) • D.operator ^ j)
  intro f
  filter_upwards [hpow f, Lp.coeFn_smul (r : ℂ) ((D.operator ^ j) f)] with x hx hsmul
  change ((r : ℂ) • (D.operator ^ j) f) x = _ at hsmul
  have he (y : Row n w) : (D.kernel j x y : ℂ) * f y = (r : ℂ) * (k (x, y) * f y) := by
    rw [hk (x, y), mul_assoc]
  refine ⟨(hx.1.const_mul (r : ℂ)).congr (ae_of_all _ fun y => (he y).symm), ?_⟩
  change ((r : ℂ) • (D.operator ^ j) f) x = _
  rw [hsmul]
  change (r : ℂ) * (D.operator ^ j) f x = _
  simp only [he, integral_const_mul, hx.2]

private theorem rankOne_of_unit_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : E} {c : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : u = c • v) :
    InnerProductSpace.rankOne ℂ u u = InnerProductSpace.rankOne ℂ v v := by
  have hn : ‖c‖ = 1 := by simpa only [hc, norm_smul, hv, mul_one] using hu
  ext1 f
  rw [hc, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, smul_smul, mul_right_comm, Complex.conj_mul', hn]
  simp

private theorem squared_integral_of_representation {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k : X × X → ℝ} (hk : Continuous k) {A : OperatorL2 μ →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ μ (fun p => (k p : ℂ)) A)
    {ι : Type*} (e : HilbertBasis ι ℂ (OperatorL2 μ)) :
    Integrable (fun p => k p ^ 2) (μ.prod μ) ∧
      Summable (fun i => ‖A (e i)‖ ^ 2) ∧
      (∫ p, k p ^ 2 ∂μ.prod μ) = hsNormSq e A := by
  have hk₂ := OperatorPowers.memLp_of_continuous (μ := μ.prod μ)
    (Complex.continuous_ofReal.comp hk)
  obtain ⟨hs, he⟩ := HSKernelNorm.proof X X μ μ _ hk₂ A hA ι e
  have hi := (hk.pow 2).integrable_of_hasCompactSupport (μ := μ.prod μ)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, hs, ?_⟩
  simpa only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs, sq_abs] using he.symm

private theorem normalizedPower_apply_basis {n w : ℕ} {β : ℝ}
    (D : CountSpectrum n β w) (j : ℕ) (i : D.Index) :
    ((((‖D.operator‖ ^ j)⁻¹ : ℝ) : ℂ) • D.operator ^ j) (D.basis i) =
      ((D.weight i ^ j : ℝ) : ℂ) • D.basis i := by
  rw [smul_apply, pow_apply_eigenvector, smul_smul, ← Complex.ofReal_mul]
  rw [CountSpectrum.weight, div_pow, div_eq_inv_mul]

private theorem normalizedPower_norm_sq {n w : ℕ} {β : ℝ}
    (D : CountSpectrum n β w) (j : ℕ) (i : D.Index) :
    ‖((((‖D.operator‖ ^ j)⁻¹ : ℝ) : ℂ) • D.operator ^ j) (D.basis i)‖ ^ 2 =
      D.weight i ^ (2 * j) := by
  have hnonneg : 0 ≤ D.weight i := div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le
  rw [normalizedPower_apply_basis, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hnonneg _), D.basis.orthonormal.norm_eq_one i, mul_one,
    ← pow_mul, Nat.mul_comm]

private theorem subtract_projection_hs {n w : ℕ} {β : ℝ}
    (D : CountSpectrum n β w) (j : ℕ)
    (A : OperatorL2 (productUnif (Fin w) n) →L[ℂ] OperatorL2 (productUnif (Fin w) n))
    (hA : ∀ i, A (D.basis i) = ((D.weight i ^ j : ℝ) : ℂ) • D.basis i)
    (hnorm : ∀ i, ‖A (D.basis i)‖ ^ 2 = D.weight i ^ (2 * j)) :
    let P := InnerProductSpace.rankOne ℂ (D.basis D.top) (D.basis D.top)
    Summable (fun i => ‖(A - P) (D.basis i)‖ ^ 2) →
      hsNormSq D.basis (A - P) = D.excited ((2 * j : ℕ) : ℝ) := by
  classical
  dsimp only
  let P := InnerProductSpace.rankOne ℂ (D.basis D.top) (D.basis D.top)
  intro hs
  have htop : (A - P) (D.basis D.top) = 0 := by
    simp [P, hA, CountSpectrum.weight, D.top_eq, D.norm_pos.ne',
      inner_self_eq_norm_sq_to_K, D.basis.orthonormal.norm_eq_one D.top]
  have hoff (i : D.Index) (hi : i ≠ D.top) : (A - P) (D.basis i) = A (D.basis i) := by
    simp [P, D.basis.orthonormal.inner_eq_zero hi.symm]
  have h := hs.sum_add_tsum_compl (s := {D.top})
  change (∑ i ∈ {D.top}, ‖(A - P) (D.basis i)‖ ^ 2) +
    (∑' i : ↑((↑({D.top} : Finset D.Index) : Set D.Index)ᶜ), ‖(A - P) (D.basis i)‖ ^ 2) =
      hsNormSq D.basis (A - P) at h
  rw [Finset.sum_singleton, htop, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
    show ((↑({D.top} : Finset D.Index) : Set D.Index)ᶜ) = {i | i ≠ D.top} by
      ext i
      simp] at h
  rw [← h, CountSpectrum.excited]
  simp only [Real.rpow_natCast]
  exact tsum_congr fun i : {i : D.Index // i ≠ D.top} => by rw [hoff i i.property, hnorm]

theorem CountHS.proof : CountHS.Stmt := by
  intro n hn β hβ w hw D
  let : NeZero w := ⟨by omega⟩
  let := isProbabilityMeasure_rows (by omega : 0 < n) w
  let ν := productUnif (Fin w) n
  obtain ⟨hp, hc, _⟩ := (RowTrace.proof n hn β hβ w hw).2 D.operator D.represents
  have hrep : RepresentsKernel ν ν (fun p => (↑(rowTransferKernel β p).re : ℂ)) D.operator := by
    simpa only [ofReal_rowKernel] using D.represents
  obtain ⟨_, ψ, v, hψ, hv, hvn, hAv, hspan⟩ :=
    Jentzsch.proof (Row n w) ν (IsProbabilityMeasure.ne_zero ν) _
      (continuous_rowKernelReal β) (rowKernelReal_pos β) D.operator hc hp hrep
  obtain ⟨c, hc⟩ := hspan (D.basis D.top) (by rw [(D.isEigenbasis D.top).2, D.top_eq])
  have hproj := rankOne_of_unit_smul (D.basis.orthonormal.norm_eq_one D.top) hvn hc
  refine ⟨ψ, ⟨hψ, v, hv, hvn, hAv⟩, fun j hj => ?_⟩
  let A := (((‖D.operator‖ ^ j)⁻¹ : ℝ) : ℂ) • D.operator ^ j
  let P := InnerProductSpace.rankOne ℂ (D.basis D.top) (D.basis D.top)
  let k (p : Row n w × Row n w) := D.kernel j p.1 p.2
  let proj (p : Row n w × Row n w) := ψ p.1 * ψ p.2
  have hP : RepresentsKernel ν ν (fun p => (proj p : ℂ)) P := by
    change RepresentsKernel ν ν _ (InnerProductSpace.rankOne ℂ (D.basis D.top) (D.basis D.top))
    rw [hproj]
    exact represents_rankOne hv
  have hA : RepresentsKernel ν ν (fun p => (k p : ℂ)) A := represents_normalizedPower D hj
  have hsub : RepresentsKernel ν ν (fun p => ((k p - proj p : ℝ) : ℂ)) (A - P) := by
    simpa only [Complex.ofReal_sub] using represents_sub hA hP
  have hk : Continuous k := continuous_kernel D hj
  have hp : Continuous proj := (ψ.continuous.comp continuous_fst).mul
    (ψ.continuous.comp continuous_snd)
  obtain ⟨hsi, hss, hse⟩ := squared_integral_of_representation (hk.sub hp) hsub D.basis
  obtain ⟨hki, _, hke⟩ := squared_integral_of_representation hk hA D.basis
  have hcast : ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) := by push_cast; rfl
  refine ⟨hsi, ?_, hki, ?_⟩
  · have he := subtract_projection_hs D j A (normalizedPower_apply_basis D j)
      (normalizedPower_norm_sq D j) hss
    rw [hcast] at he
    exact hse.trans he
  · calc
      _ = hsNormSq D.basis A := hke
      _ = ∑' i, D.weight i ^ (2 * j) := tsum_congr (normalizedPower_norm_sq D j)
      _ = _ := hcast ▸ tsum_weight_pow D (by omega : 2 ≤ 2 * j)

end

end SigmaModel
