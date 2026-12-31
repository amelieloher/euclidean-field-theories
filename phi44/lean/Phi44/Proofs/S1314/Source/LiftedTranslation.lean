module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Proofs.S12.Testing.Pairing
import Phi44.Proofs.S12.Testing.Transfer
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S1314.Source.LiftedMoment
import Phi44.Proofs.S1314.Source.SpinShift
import Phi44.Proofs.S1314.Source.BlockShift
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S12.OneForm.L2Calculus

/-! A weak gradient of the difference of the lift and its translate,
with the boundary and Gaussian mean estimates of lines 4605–4617. -/

open MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.Source

open TwoGrad S12Testing

private theorem field_integral_bound {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {μ : Measure (I → ℝ)} {u : (I → ℝ) → J → ℂ} {v : (I → ℝ) → K → ℂ}
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ)
    (c : ℝ) (h : ∀ φ, ∑ i, ‖u φ i‖ ^ 2 ≤ c * ∑ i, ‖v φ i‖ ^ 2) :
    (sqNormField μ u).toReal ≤ c * (sqNormField μ v).toReal := by
  have huI := integrable_finsetSum Finset.univ fun i _ => OneForm.integrableNormSq (hu i)
  have hvI := integrable_finsetSum Finset.univ fun i _ => OneForm.integrableNormSq (hv i)
  rw [← integral_normsq_field hu, ← integral_normsq_field hv, ← integral_const_mul]
  exact integral_mono huI (hvI.const_mul _) h

private theorem field_norm_comp_preserving {I J : Type*} [Fintype I] [Fintype J]
    {μ : Measure (I → ℝ)} {T : (I → ℝ) → (I → ℝ)} (hT : MeasurePreserving T μ μ)
    {γ : (I → ℝ) → J → ℂ} (hγ : ∀ y, MemLp (fun φ => γ φ y) 2 μ) :
    (sqNormField μ (fun φ => γ (T φ))).toReal = (sqNormField μ γ).toReal := by
  have hh (y : J) : MemLp (fun φ => γ (T φ) y) 2 μ := (hγ y).comp_measurePreserving hT
  rw [← integral_normsq_field hh, ← integral_normsq_field hγ]
  have hi := integrable_finsetSum Finset.univ fun y _ => OneForm.integrableNormSq (hγ y)
  have hmapped : AEStronglyMeasurable (fun φ => ∑ y, ‖γ φ y‖ ^ 2) (μ.map T) := by
    rw [hT.map_eq]
    exact hi.aestronglyMeasurable
  exact (integral_map hT.measurable.aemeasurable hmapped).symm.trans (by rw [hT.map_eq])

private theorem lift_block_difference (Ch : ObservationChain) (ho : Odd Ch.b)
    (j : ℕ) (hj : j ≤ Ch.M) (hN : 1 < Ch.side j) (m : ℕ) (hm' : m ≤ Ch.b ^ j) (l : Fin 4)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    let a : TorusSite (Ch.side 0) := m • unitSite l
    let T := torusShiftField a
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ℓ := (Ch.b : ℝ) ^ j
    let σ := (m : ℝ) / ℓ
    let B := Ch.spinBlockSum j hj
    MeasurePreserving T μ μ →
    ∀ (A : ℝ) (F : TorusField (Ch.side 0) → ℂ)
      (γ : TorusField (Ch.side 0) → TorusSite (Ch.side j) → ℂ),
      (∀ y, MemLp (fun φ => γ (T φ) y) 2 μ) →
      (sqNormField μ (fun φ => γ (T φ))).toReal ≤ A ^ 2 →
      let diff φ y := γ (T φ) y - γ φ y
      (∀ y, MemLp (fun φ => diff φ y) 2 μ) →
      (sqNormField μ diff).toReal ≤ (A * σ) ^ 2 * K₀ →
      IsWeakGrad μ F (fun φ x => ((ℓ⁻¹ : ℝ) : ℂ) * ∑ y, (B y x : ℂ) * γ φ y) →
      ∃ V, IsWeakGrad μ (F - F ∘ T) V ∧
        (sqNormField μ V).toReal ≤ (2 * (32 + K₀)) * σ * (A / ℓ) ^ 2 := by
  intro a T μ ℓ σ B hShift A F γ hγTL hγT diff hdiffL hdiff hF
  have hℓ : 0 < ℓ := pow_pos (Nat.cast_pos.mpr Ch.b_pos) _
  have hσ : 0 ≤ σ := div_nonneg (Nat.cast_nonneg _) hℓ.le
  have hσ₁ : σ ≤ 1 := (div_le_one hℓ).mpr (by dsimp only [ℓ]; exact_mod_cast hm')
  let applyB (u : TorusSite (Ch.side j) → ℂ) (x : TorusSite (Ch.side 0)) :=
    ∑ y, (B y x : ℂ) * u y
  let W₁ φ x := applyB (γ (T φ)) (x + a) - applyB (γ (T φ)) x
  let W₂ φ x := applyB (diff φ) x
  have hW₁ (x : TorusSite (Ch.side 0)) : MemLp (fun φ => W₁ φ x) 2 μ := by
    exact (memLp_finsetSum _ fun y _ => (hγTL y).const_mul _).sub
      (memLp_finsetSum _ fun y _ => (hγTL y).const_mul _)
  have hW₁b : (sqNormField μ W₁).toReal ≤ 32 * σ * A ^ 2 := by
    refine (field_integral_bound hW₁ hγTL (32 * σ) ?_).trans ?_
    · intro φ
      have hh := spinBlockSum_shift_sq Ch ho j hj hN m hm' l (γ (T φ))
      convert hh using 1
      change 32 * (m / ℓ) * _ = 32 * (m : ℝ) / ℓ * _
      ring
    · exact mul_le_mul_of_nonneg_left (hγT) (by positivity)
  have hB : ‖B‖ ≤ 1 := real_matrix_norm_le_one B (spinBlockSum_gram_le Ch ho j hj hN)
  have hBT : ‖Bᵀ‖ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hB
  have hW₂ : (∀ x, MemLp (fun φ => W₂ φ x) 2 μ) ∧
      (sqNormField μ W₂).toReal ≤ 1 ^ 2 * (sqNormField μ diff).toReal :=
    field_matrix_norm_le Bᵀ diff hdiffL hBT
  have hW₂b : (sqNormField μ W₂).toReal ≤ σ * A ^ 2 * K₀ := by
    have hh : (sqNormField μ W₂).toReal ≤ (A * σ) ^ 2 * K₀ := by
      exact (by simpa only [one_pow, one_mul] using hW₂.2 :
        (sqNormField μ W₂).toReal ≤ (sqNormField μ diff).toReal).trans hdiff
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ hK₀)
    rw [mul_pow, mul_comm σ]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hσ₁ hσ]) (sq_nonneg _)
  let W (φ : TorusField (Ch.side 0)) (x : TorusSite (Ch.side 0)) :=
    ((ℓ⁻¹ : ℝ) : ℂ) * applyB (γ φ) x
  let e := Equiv.addRight a
  have htEq (φ : TorusField (Ch.side 0)) : (fun x => φ (e.symm x)) = T φ := by
    funext x
    change φ (x + -a) = φ (x - a)
    rw [sub_eq_add_neg]
  have hPerm : MeasurePreserving (fun (φ : TorusField (Ch.side 0)) x => φ (e.symm x)) μ μ := by
    have he : (fun (φ : TorusField (Ch.side 0)) x => φ (e.symm x)) = T := funext htEq
    exact he ▸ hShift
  have hFW : IsWeakGrad μ F W := hF
  have hFT : IsWeakGrad μ (F ∘ T) (fun φ x => W (T φ) (x + a)) := by
    have hh := isWeakGrad_comp_fieldPerm e hPerm hFW
    simp only [htEq] at hh
    exact hh
  let D φ x := W φ x - W (T φ) (x + a)
  have hD' : IsWeakGrad μ (F - F ∘ T) D := by
    have hh := weakGrad_sub_smul hFW hFT 1
    rw [one_smul, one_smul] at hh
    exact hh
  let W' φ x := W₁ φ x + W₂ φ x
  have hW' (x : TorusSite (Ch.side 0)) : MemLp (fun φ => W' φ x) 2 μ := (hW₁ x).add (hW₂.1 x)
  have hD_eq : D = fun φ x => (-((ℓ⁻¹ : ℝ) : ℂ)) * W' φ x := by
    funext φ x
    have h₂ : W₂ φ x = applyB (γ (T φ)) x - applyB (γ φ) x := by
      simp only [W₂, applyB, diff, mul_sub, Finset.sum_sub_distrib]
    dsimp only [D, W, W', W₁]
    rw [h₂]
    ring
  refine ⟨D, hD', ?_⟩
  have hSum : (sqNormField μ W').toReal ≤ 2 * (sqNormField μ W₁).toReal + 2 * (sqNormField μ W₂).toReal := by
    have hh := sqNormField_add_le W₁ W₂ hW₁ hW₂.1
    have hTwo : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    have h₁ := ENNReal.mul_ne_top hTwo (sqNormField_ne_top hW₁)
    have h₂ := ENNReal.mul_ne_top hTwo (sqNormField_ne_top hW₂.1)
    have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) hh
    simpa only [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hh'
  rw [hD_eq, sqNormField_const_mul _ W' hW', ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
    norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
  calc
    _ ≤ ℓ⁻¹ ^ 2 * (2 * (32 * σ * A ^ 2) + 2 * (σ * A ^ 2 * K₀)) :=
      mul_le_mul_of_nonneg_left (hSum.trans (add_le_add
        (mul_le_mul_of_nonneg_left hW₁b (by norm_num)) (mul_le_mul_of_nonneg_left hW₂b (by norm_num))))
        (sq_nonneg _)
    _ = _ := by dsimp only [σ]; ring


private theorem translated_field_norms {I : Type*} [Fintype I] {N : ℕ} [NeZero N]
    {μ : Measure (I → ℝ)} {ν : Measure (TorusField N)}
    {T : (I → ℝ) → (I → ℝ)} (hT : MeasurePreserving T μ μ)
    (γ : (I → ℝ) → TorusSite N → ℂ) (v : TorusField N → TorusSite N → ℂ)
    {A σ K : ℝ} (hvL : ∀ y, MemLp (fun φ => v φ y) 2 ν)
    (hv : (sqNormField ν v).toReal ≤ A ^ 2) :
    let diff φ y := γ (T φ) y - γ φ y
    (∀ y, MemLp (fun φ => γ φ y) 2 μ ∧
        (sqNorm μ (fun φ => γ φ y)).toReal ≤ (sqNorm ν (fun φ => v φ y)).toReal ∧
        MemLp (fun φ => diff φ y) 2 μ ∧
        (sqNorm μ (fun φ => diff φ y)).toReal ≤ (A / (N : ℝ) ^ 2 * σ) ^ 2 * K) →
    (∀ y, MemLp (fun φ => γ (T φ) y) 2 μ) ∧
      (sqNormField μ (fun φ => γ (T φ))).toReal ≤ A ^ 2 ∧
      (∀ y, MemLp (fun φ => diff φ y) 2 μ) ∧
      (sqNormField μ diff).toReal ≤ (A * σ) ^ 2 * K := by
  intro diff hM
  have hγL (y : TorusSite N) : MemLp (fun φ => γ φ y) 2 μ := (hM y).1
  have hγ : (sqNormField μ γ).toReal ≤ A ^ 2 := by
    rw [field_norm_sum hγL]
    refine (Finset.sum_le_sum fun y _ => (hM y).2.1).trans ?_
    exact (field_norm_sum hvL).symm.trans_le hv
  have hγTL (y : TorusSite N) : MemLp (fun φ => γ (T φ) y) 2 μ :=
    (hγL y).comp_measurePreserving hT
  have hdiffL (y : TorusSite N) : MemLp (fun φ => diff φ y) 2 μ := (hM y).2.2.1
  refine ⟨hγTL, (field_norm_comp_preserving hT hγL).trans_le hγ, hdiffL, ?_⟩
  rw [field_norm_sum hdiffL]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  calc
    _ ≤ ∑ _y : TorusSite N, (A / (N : ℝ) ^ 2 * σ) ^ 2 * K :=
      Finset.sum_le_sum fun y _ => (hM y).2.2.2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, TorusSite, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      field_simp [hN0.ne']

/-- Weak form of the translation gain for a lift whose third partials
have the normalization from (S5). -/
public theorem lifted_translation_bound (hL : LiftLaw.Stmt) (hD : FlowDomain.Stmt)
    (hCons : ChainConsistency.Stmt) (hDom : TorusGaussianDomination.Stmt) (hLift : LiftGradient.Weak.Stmt)
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∃ K > (0 : ℝ), ∀ {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (_hg : 0 < g) (_ho : Odd b)
      (_hEven : Even (levelSide Q b M 0)) (_hSide : 4 ≤ levelSide Q b M 0)
      (_hS : SubGaussianMoments b Q M C mass g M)
      (j : ℕ) (hj : j ≤ M) (_hN : 1 < levelSide Q b M j)
      (m : ℕ) (_hm : 0 < m) (_hm' : m ≤ b ^ j) (l : Fin 4)
      (A : ℝ) (_hA : 0 ≤ A) (H : TorusField (levelSide Q b M j) → ℂ),
      ContDiff ℝ 3 H → (∀ ψ, H (-ψ) = -H ψ) →
      (∀ ψ xs, ‖derivEntryC 3 H ψ xs‖ ≤ (A / (levelSide Q b M j : ℝ) ^ 2) * envGrowth r 1 xs ψ) →
      IsWeakGrad (levelLaw b Q M mass g j) H (classicalGrad H) →
      (sqNormField (levelLaw b Q M mass g j) (classicalGrad H)).toReal ≤ A ^ 2 →
      let Ch := depthChain b Q M mass g
      let F := forwardFromLevel Ch j hj H
      let a : TorusSite (Ch.side 0) := m • unitSite l
      let ℓ := (b : ℝ) ^ j
      ∃ V, IsWeakGrad (Ch.extLaw 0) (F - F ∘ torusShiftField a) V ∧
        (sqNormField (Ch.extLaw 0) V).toReal ≤ K * (m / ℓ) * (A / ℓ) ^ 2 := by
  let K₀ := (80640 * Real.exp (1 / 2) +
      256 * ((C * Real.sqrt 8) ^ 8 + 80640 * Real.exp (1 / 2)) +
      2 * Real.exp (8 ^ 2 * C ^ 2 * Real.exp 1) + 2 * Real.exp 32) *
        ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 8
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨2 * (32 + K₀), by linarith only [hK₀], ?_⟩
  intro b Q M _ _ mass g hg ho hEven hSide hS j hj hN m hm hm' l A hA H hs hOdd ht hH hGrad Ch F a ℓ
  let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
  let B := Ch.spinBlockSum j hj
  let T := torusShiftField a
  let σ := (m : ℝ) / ℓ
  let v : TorusField (Ch.side j) → TorusSite (Ch.side j) → ℂ := classicalGrad H
  let γ (φ : TorusField (Ch.side 0)) (y : TorusSite (Ch.side j)) :=
    forwardFromLevel Ch j hj (fun ψ => v ψ y) φ
  have hShift : MeasurePreserving T μ μ := spin_shift_preserving mass g a
  have hData := translated_field_norms (A := A) (σ := σ) (K := K₀) hShift γ v hH.2.1 hGrad
    (lifted_gradient_change hL hD hCons hDom hg ho hEven hSide hC hS j hj hN m hm hm' l hr
      (div_nonneg hA (sq_nonneg _)) H hs hOdd ht hH.2.1)
  have hF : IsWeakGrad μ F (fun φ x => ((ℓ⁻¹ : ℝ) : ℂ) * ∑ y, (B y x : ℂ) * γ φ y) :=
    forward_weakGrad hLift (b := b) (Q := Q) (M := M) (mass := mass) hg j hj
      (f := H) (v := classicalGrad H) hH
  exact lift_block_difference Ch ho j hj hN m hm' l hK₀ hShift A F γ hData.1 hData.2.1
    hData.2.2.1 hData.2.2.2 hF

end Phi44.Proofs.Source
