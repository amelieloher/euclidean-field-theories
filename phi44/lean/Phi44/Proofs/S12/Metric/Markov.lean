module

public import Phi44.Defs.S12.Setup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Phi44.Defs.S7b.TransportedForm
public import Phi44.Statements.Foundations.S12.Existence

/-!
# Quadratic forms for one step of the transfer

The conditional square in paper lines 3866–3870 is a lower integral.
The quadratic form of the integrated matrix represents it when its entries are integrable.
-/

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

private theorem transferQuadratic_congr {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X X ℝ) (J : Matrix X Y ℝ) (v : Y → ℝ) :
    (J *ᵥ v) ⬝ᵥ (A *ᵥ (J *ᵥ v)) = v ⬝ᵥ ((Jᵀ * A * J) *ᵥ v) := by
  rw [dotProduct_comm (J *ᵥ v) (A *ᵥ (J *ᵥ v)),
    ← Matrix.dotProduct_transpose_mulVec J v (A *ᵥ (J *ᵥ v)),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem transferQuadratic_lintegral {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    (μ : Measure Ω) (A : Ω → Matrix X X ℝ)
    (hi : ∀ x y, Integrable (fun φ => A φ x y) μ) (v : X → ℝ)
    (hn : ∀ φ, 0 ≤ v ⬝ᵥ (A φ *ᵥ v)) :
    ∫⁻ φ, ENNReal.ofReal (v ⬝ᵥ (A φ *ᵥ v)) ∂μ =
      ENNReal.ofReal (v ⬝ᵥ (Matrix.of (fun x y => ∫ φ, A φ x y ∂μ) *ᵥ v)) := by
  have hentry (x y : X) : Integrable (fun φ => A φ x y * v y) μ :=
    (hi x y).mul_const (v y)
  have hrow (x : X) : Integrable (fun φ => v x * ∑ y, A φ x y * v y) μ :=
    (integrable_finsetSum _ (fun y _ => hentry x y)).const_mul (v x)
  have hform : Integrable (fun φ => v ⬝ᵥ (A φ *ᵥ v)) μ :=
    integrable_finsetSum _ (fun x _ => hrow x)
  rw [← ofReal_integral_eq_lintegral_ofReal hform (ae_of_all _ hn)]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  rw [integral_finsetSum _ (fun x _ => hrow x)]
  congr 1
  funext x
  rw [integral_const_mul, integral_finsetSum _ (fun y _ => hentry x y)]
  simp only [integral_mul_const]

/-- The nonnegative quadratic form of the one-step integral, including the factor
`b⁻²` in (e.transport), paper line 1547. -/
private theorem transferQuadratic_step {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    (μ : Measure Ω) (A : Ω → Matrix X X ℝ) (J : Ω → Matrix X Y ℝ) (s : ℝ)
    (hs : 0 ≤ s)
    (hi : ∀ x y, Integrable (fun φ => ((J φ)ᵀ * A φ * J φ) x y) μ)
    (hn : ∀ φ v, 0 ≤ v ⬝ᵥ (A φ *ᵥ v)) (v : Y → ℝ) :
    ENNReal.ofReal s * (∫⁻ φ, ENNReal.ofReal ((J φ *ᵥ v) ⬝ᵥ (A φ *ᵥ (J φ *ᵥ v))) ∂μ) =
      ENNReal.ofReal (v ⬝ᵥ ((s • Matrix.of (fun x y => ∫ φ, ((J φ)ᵀ * A φ * J φ) x y ∂μ)) *ᵥ v)) := by
  simp only [transferQuadratic_congr]
  rw [transferQuadratic_lintegral μ _ hi v
    (fun φ => (transferQuadratic_congr (A φ) (J φ) v) ▸ hn φ (J φ *ᵥ v))]
  rw [← ENNReal.ofReal_mul hs, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Iteration of (e.transport) in the forward level numbering of
`ObservationChain`, when the one-step matrix entries are integrable. -/
private theorem transferSq_eq_quadratic (C : ObservationChain) (J : C.LinkFamily)
    (e n : ℕ) (hn : e + n ≤ C.M + 1) (s : ℝ) (hs : 0 ≤ s)
    (A : (d : ℕ) → TorusField (C.extSide (e + d)) →
      Matrix (TorusSite (C.extSide (e + d))) (TorusSite (C.extSide (e + d))) ℝ)
    (hbase : ∀ φ, A 0 φ = 1)
    (hInt : ∀ (d : ℕ) (hd : d < n) φ x y,
      Integrable (fun ψ => ((J (e + d) φ ψ)ᵀ * A d ψ * J (e + d) φ ψ) x y)
        (C.stepLaw (e + d) (by omega) φ))
    (hStep : ∀ (d : ℕ) (hd : d < n) φ x y,
      A (d + 1) φ x y = s *
        ∫ ψ, ((J (e + d) φ ψ)ᵀ * A d ψ * J (e + d) φ ψ) x y
          ∂C.stepLaw (e + d) (by omega) φ) :
    ∀ (d : ℕ) (_hd : d ≤ n) (v : TorusField (C.extSide (e + d))) φ,
      0 ≤ v ⬝ᵥ (A d φ *ᵥ v) ∧
      ENNReal.ofReal (s ^ d) * C.transferSq J e d (by omega) v φ =
        ENNReal.ofReal (v ⬝ᵥ (A d φ *ᵥ v)) := by
  intro d
  induction d with
  | zero =>
    intro _ v φ
    rw [hbase, Matrix.one_mulVec]
    have hn' : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg (v x)
    have hsq : ∀ x, ‖v x‖ₑ ^ 2 = ENNReal.ofReal (v x ^ 2) := by
      intro x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    simpa only [dotProduct, ← sq, ObservationChain.transferSq, hsq, pow_zero,
      ENNReal.ofReal_one, one_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      using And.intro hn' (rfl : ENNReal.ofReal (∑ x, v x ^ 2) = _)
  | succ d ih =>
    intro hd v φ
    have hdn : d < n := hd
    let B : TorusField (C.extSide (e + d)) → Matrix
        (TorusSite (C.extSide (e + (d + 1)))) (TorusSite (C.extSide (e + (d + 1)))) ℝ :=
      fun ψ => (J (e + d) φ ψ)ᵀ * A d ψ * J (e + d) φ ψ
    let μ := C.stepLaw (e + d) (by omega) φ
    have hA : A (d + 1) φ = s • Matrix.of (fun x y => ∫ ψ, B ψ x y ∂μ) :=
      Matrix.ext (hStep d hdn φ)
    have hnonneg (ψ : TorusField (C.extSide (e + d))) :
        0 ≤ v ⬝ᵥ (B ψ *ᵥ v) := by
      dsimp only [B]
      rw [← transferQuadratic_congr]
      exact (ih (Nat.le_of_lt hdn) _ ψ).1
    have hi (x y) : Integrable (fun ψ => B ψ x y) μ := hInt d hdn φ x y
    have hint : 0 ≤ v ⬝ᵥ (Matrix.of (fun x y => ∫ ψ, B ψ x y ∂μ) *ᵥ v) := by
      simp only [Matrix.dot_mulVec_eq_sum_sum, Matrix.of_apply]
      have hentry (x y) : Integrable (fun ψ => v x * B ψ x y * v y) μ :=
        ((hi x y).const_mul (v x)).mul_const (v y)
      have hrow (y) : Integrable (fun ψ => ∑ x, v x * B ψ x y * v y) μ :=
        integrable_finsetSum _ (fun x _ => hentry x y)
      have heq : ∫ ψ, (∑ y, ∑ x, v x * B ψ x y * v y) ∂μ =
          ∑ y, ∑ x, v x * (∫ ψ, B ψ x y ∂μ) * v y := by
        rw [integral_finsetSum _ (fun y _ => hrow y)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_finsetSum _ (fun x _ => hentry x y)]
        simp only [integral_mul_const, integral_const_mul]
      rw [← heq]
      exact integral_nonneg_of_ae (ae_of_all _ fun ψ => by
        change 0 ≤ ∑ y, ∑ x, v x * B ψ x y * v y
        simpa only [Matrix.dot_mulVec_eq_sum_sum] using hnonneg ψ)
    rw [hA]
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_nonneg hs hint
    · rw [ObservationChain.transferSq, pow_succ, ENNReal.ofReal_mul (pow_nonneg hs _),
        mul_comm (ENNReal.ofReal (s ^ d)), mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [(ih (Nat.le_of_lt hdn) _ _).2]
      exact transferQuadratic_step μ (A d) (J (e + d) φ) s hs hi
        (fun ψ w => (ih (Nat.le_of_lt hdn) w ψ).1) v

private def transferCastLink {a a' N N' : ℕ} (hf : a = N) (hc : a' = N')
    (J : TorusField a' → TorusField a → Matrix (TorusSite a) (TorusSite a') ℝ)
    (φ : TorusField N') (ψ : TorusField N) : Matrix (TorusSite N) (TorusSite N') ℝ :=
  Matrix.of fun u z => J (castField hc.symm φ) (castField hf.symm ψ)
    (castSite hf.symm u) (castSite hc.symm z)

private def transferCastForm {N a : ℕ} (h : a = N)
    (A : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ) (ψ : TorusField a) :
    Matrix (TorusSite a) (TorusSite a) ℝ :=
  Matrix.of fun u z => A (castField h ψ) (castSite h u) (castSite h z)

private theorem transferStep_cast {b a a' N : ℕ} [NeZero b] [NeZero a] [NeZero a'] [NeZero N]
    (ha : a = b * a') (hc : a' = N) (hf : a = b * N)
    (H : TorusField (b * a') → ℝ)
    (J : TorusField a' → TorusField a → Matrix (TorusSite a) (TorusSite a') ℝ)
    (A : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (B : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (φ : TorusField a') (x y : TorusSite a') (s : ℝ)
    (hInt : Integrable (fun ψ =>
      ((transferCastLink hf hc J (castField hc φ) ψ)ᵀ * A ψ *
        transferCastLink hf hc J (castField hc φ) ψ) (castSite hc x) (castSite hc y))
        (conditionalLaw b (transportEnergy (congrArg (b * ·) hc) H) (castField hc φ)))
    (hStep : transferCastForm hc B φ x y = s *
      ∫ ψ, ((transferCastLink hf hc J (castField hc φ) ψ)ᵀ * A ψ *
        transferCastLink hf hc J (castField hc φ) ψ) (castSite hc x) (castSite hc y)
        ∂conditionalLaw b (transportEnergy (congrArg (b * ·) hc) H) (castField hc φ)) :
    let F : TorusField a → ℝ := fun ψ => ((J φ ψ)ᵀ * transferCastForm hf A ψ * J φ ψ) x y
    let μ := (conditionalLaw b H φ).map (castField ha.symm)
    Integrable F μ ∧ transferCastForm hc B φ x y = s * ∫ ψ, F ψ ∂μ := by
  subst N
  subst a
  dsimp only
  rw [show (castField (rfl : b * a' = b * a')) = id from rfl, Measure.map_id]
  exact ⟨hInt, hStep⟩

/-- At extended levels after the spins, the reverse depth side in (e.transport)
equals the forward level side. -/
private theorem transferChainSide (C : ObservationChain) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) (d : ℕ) (hd : d ≤ n) :
    C.extSide (e + (n - d)) = chainSide C.b (C.extSide (e + n)) d := by
  induction d with
  | zero => rw [Nat.sub_zero]
  | succ d ih =>
    rw [show chainSide C.b (C.extSide (e + n)) (d + 1) =
      C.b * chainSide C.b (C.extSide (e + n)) d from rfl, ← ih (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, e + (n - (d + 1)) = j + 1 := ⟨e + (n - (d + 1)) - 1, by omega⟩
    rw [hj, show e + (n - d) = j + 2 by omega]
    exact C.side_step j (by omega)

private theorem transferStepSide (C : ObservationChain) (r : ℕ) (hr : 0 < r) (h : r ≤ C.M) :
    C.extSide r = C.b * C.extSide (r + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact C.side_step j h

private def transferNativeStepEnergy (C : ObservationChain) (r : ℕ) (hr : 0 < r) (h : r ≤ C.M) :
    TorusField (C.b * C.extSide (r + 1)) → ℝ :=
  match r with
  | 0 => False.elim (Nat.lt_irrefl _ hr)
  | j + 1 => C.stepEnergy j h

private theorem transferNativeStepLaw (C : ObservationChain) (r : ℕ) (hr : 0 < r) (h : r ≤ C.M)
    (φ : TorusField (C.extSide (r + 1))) :
    C.stepLaw r h φ =
      (conditionalLaw C.b (transferNativeStepEnergy C r hr h) φ).map
        (castField (transferStepSide C r hr h).symm) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rfl

private theorem transferChainSide_next (C : ObservationChain) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) (d : ℕ) (hd : d < n) :
    C.extSide ((e + (n - (d + 1))) + 1) = chainSide C.b (C.extSide (e + n)) d := by
  rw [show (e + (n - (d + 1))) + 1 = e + (n - d) by omega]
  exact transferChainSide C e n he hn d hd.le

/-- The energies in the reverse depth indexing of (e.transport), paper lines 1540–1549.
The terminal energy is read at the top and the other energies are read on the sides of
their outgoing steps. -/
public def transferReverseEnergy (C : ObservationChain) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) : ChainEnergy C.b (C.extSide (e + n))
  | 0 => transportEnergy (congrArg C.extSide (show (e + n - 1) + 1 = e + n by omega))
      (C.H (e + n - 1))
  | d + 1 => if hd : d < n then
      transportEnergy (congrArg (C.b * ·) (transferChainSide_next C e n he hn d hd))
        (transferNativeStepEnergy C (e + (n - (d + 1))) (by omega) (by omega))
    else fun _ => 0

/-- The given links of the observation chain read in the reverse depth indexing. -/
public def transferReverseLink (C : ObservationChain) (J : C.LinkFamily) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) : ChainTransfer C.b (C.extSide (e + n)) :=
  fun d => if hd : d < n then
    transferCastLink (transferChainSide C e n he hn (d + 1) hd)
      (transferChainSide_next C e n he hn d hd) (J (e + (n - (d + 1))))
  else fun _ _ => 0

private theorem transferLink_cast {b a a' N : ℕ} [NeZero b] [NeZero a'] [NeZero N]
    (ha : a = b * a') (hc : a' = N) (hf : a = b * N)
    (H : TorusField (b * a') → ℝ)
    (J : TorusField a' → TorusField a → Matrix (TorusSite a) (TorusSite a') ℝ)
    (hJ : IsLink b H (transferCastLink ha rfl J)) :
    IsLink b (transportEnergy (congrArg (b * ·) hc) H) (transferCastLink hf hc J) := by
  subst N
  exact hJ

/-- A link family satisfying the one-step transfer equations still satisfies
them when read in the reverse depth indexing of (e.transport). -/
public theorem transferReverseLink_isChainTransfer (C : ObservationChain) (J : C.LinkFamily)
    (hJ : C.IsLinkFamily J) (e n : ℕ) (he : 0 < e) (hn : e + n ≤ C.M + 1) :
    IsChainTransfer n (transferReverseEnergy C e n he hn) (transferReverseLink C J e n he hn) := by
  intro d hd
  let r := e + (n - (d + 1))
  have hr : 0 < r := by dsimp [r]; omega
  have hrM : r ≤ C.M := by dsimp [r]; omega
  have hlink : IsLink C.b (transferNativeStepEnergy C r hr hrM)
      (transferCastLink (transferStepSide C r hr hrM) rfl (J r)) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    revert hr hrM
    rw [hj]
    intro hr hrM
    exact hJ.2 j hrM
  simp only [transferReverseEnergy, transferReverseLink, dite_eq_left hd]
  exact transferLink_cast (transferStepSide C r hr hrM) (transferChainSide_next C e n he hn d hd)
    (transferChainSide C e n he hn (d + 1) hd) _ _ hlink

private theorem transferGrowthStep (C : ObservationChain) (J : C.LinkFamily) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1)
    (Q : ChainForm C.b (C.extSide (e + n)))
    (hQ : IsTransportedForm n (transferReverseEnergy C e n he hn)
      (transferReverseLink C J e n he hn) Q)
    (hInt : ∀ d < n, ∀ φ x y, Integrable (fun ψ =>
      (((transferReverseLink C J e n he hn d) φ ψ)ᵀ * Q (d + 1) ψ *
        (transferReverseLink C J e n he hn d) φ ψ) x y)
      (conditionalLaw C.b (transferReverseEnergy C e n he hn (d + 1)) φ))
    (d : ℕ) (hd : d < n) :
    let r := e + (n - (d + 1))
    let ha := transferChainSide C e n he hn (d + 1) hd
    let hb := transferChainSide_next C e n he hn d hd
    ∀ φ x y,
      let F : TorusField (C.extSide r) → ℝ := fun ψ =>
        ((J r φ ψ)ᵀ * transferCastForm ha (Q (d + 1)) ψ * J r φ ψ) x y
      Integrable F (C.stepLaw r (by omega) φ) ∧
        transferCastForm hb (Q d) φ x y =
          ((C.b : ℝ) ^ 2)⁻¹ * ∫ ψ, F ψ ∂C.stepLaw r (by omega) φ := by
  dsimp only
  intro φ x y
  let hc := transferChainSide_next C e n he hn d hd
  specialize hInt d hd (castField hc φ) (castSite hc x) (castSite hc y)
  have heq := hQ.step d hd (castField hc φ) (castSite hc x) (castSite hc y)
  simp only [transferReverseEnergy, transferReverseLink, dite_eq_left hd] at hInt heq
  rw [transferNativeStepLaw C _ (by omega)]
  exact transferStep_cast (transferStepSide C _ (by omega) (by omega)) hc _
    _ _ _ _ φ x y _ hInt heq

private def transferForwardForm (C : ObservationChain) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) (Q : ChainForm C.b (C.extSide (e + n))) (k : ℕ) :
    TorusField (C.extSide (e + k)) → Matrix (TorusSite (C.extSide (e + k)))
      (TorusSite (C.extSide (e + k))) ℝ :=
  if hk : k ≤ n then
    transferCastForm ((congrArg (fun l => C.extSide (e + l)) (by omega :
      k = n - (n - k))).trans (transferChainSide C e n he hn (n - k) (by omega))) (Q (n - k))
  else fun _ => 0

private theorem transferForwardForm_eq (C : ObservationChain) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) (Q : ChainForm C.b (C.extSide (e + n)))
    (k d : ℕ) (hk : k ≤ n) (hkd : n - k = d)
    (hside : C.extSide (e + k) = chainSide C.b (C.extSide (e + n)) d) :
    transferForwardForm C e n he hn Q k = transferCastForm hside (Q d) := by
  subst d
  simp only [transferForwardForm, dite_eq_left hk]

private theorem transferGrowthStep_reindex (C : ObservationChain) (J : C.LinkFamily) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1)
    (Q : ChainForm C.b (C.extSide (e + n)))
    (hQ : IsTransportedForm n (transferReverseEnergy C e n he hn)
      (transferReverseLink C J e n he hn) Q)
    (hInt : ∀ d < n, ∀ φ x y, Integrable (fun ψ =>
      (((transferReverseLink C J e n he hn d) φ ψ)ᵀ * Q (d + 1) ψ *
        (transferReverseLink C J e n he hn d) φ ψ) x y)
      (conditionalLaw C.b (transferReverseEnergy C e n he hn (d + 1)) φ))
    (d k : ℕ) (hd : d < n) (hk : k = n - (d + 1))
    (ha : C.extSide (e + k) = chainSide C.b (C.extSide (e + n)) (d + 1))
    (hb : C.extSide (e + (k + 1)) = chainSide C.b (C.extSide (e + n)) d) :
    ∀ φ x y,
      let F : TorusField (C.extSide (e + k)) → ℝ := fun ψ =>
        ((J (e + k) φ ψ)ᵀ * transferCastForm ha (Q (d + 1)) ψ * J (e + k) φ ψ) x y
      Integrable F (C.stepLaw (e + k) (by omega) φ) ∧
        transferCastForm hb (Q d) φ x y =
          ((C.b : ℝ) ^ 2)⁻¹ * ∫ ψ, F ψ ∂C.stepLaw (e + k) (by omega) φ := by
  subst k
  exact transferGrowthStep C J e n he hn Q hQ hInt d hd

private theorem transferCastForm_one {a N : ℕ} [NeZero a] [NeZero N] (h : a = N) :
    transferCastForm h (fun _ => 1) = fun _ => 1 := by
  subst N
  rfl

/-- Paper lines 3866–3870. The lower integral defining the normalized conditional
square is the quadratic form of (e.transport), with the fields and links of the
observation chain read in the reverse depth indexing. -/
public theorem transferSq_eq_transportedForm (C : ObservationChain) (J : C.LinkFamily) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1)
    (Q : ChainForm C.b (C.extSide (e + n)))
    (hQ : IsTransportedForm n (transferReverseEnergy C e n he hn)
      (transferReverseLink C J e n he hn) Q)
    (hInt : ∀ d < n, ∀ φ x y, Integrable (fun ψ =>
      (((transferReverseLink C J e n he hn d) φ ψ)ᵀ * Q (d + 1) ψ *
        (transferReverseLink C J e n he hn d) φ ψ) x y)
      (conditionalLaw C.b (transferReverseEnergy C e n he hn (d + 1)) φ))
    (v : TorusField (C.extSide (e + n))) (φ : TorusField (C.extSide (e + n))) :
    0 ≤ v ⬝ᵥ (Q 0 φ *ᵥ v) ∧
      ENNReal.ofReal ((C.extEll e / C.extEll (e + n)) ^ 2) * C.transferSq J e n hn v φ =
        ENNReal.ofReal (v ⬝ᵥ (Q 0 φ *ᵥ v)) := by
  let A := transferForwardForm C e n he hn Q
  have hbase : ∀ ψ, A 0 ψ = 1 := by
    have hside : C.extSide (e + 0) = chainSide C.b (C.extSide (e + n)) n :=
      (congrArg (fun k => C.extSide (e + k)) (Nat.sub_self n).symm).trans
        (transferChainSide C e n he hn n le_rfl)
    rw [show A 0 = transferCastForm hside (Q n) from
      transferForwardForm_eq C e n he hn Q 0 n (Nat.zero_le _) (Nat.sub_zero _) hside]
    rw [funext hQ.base, transferCastForm_one]
    exact fun _ => rfl
  have hstep (k : ℕ) (hk : k < n) (ψ : TorusField (C.extSide (e + (k + 1)))) (x y) :
      let F := fun ψ' => ((J (e + k) ψ ψ')ᵀ * A k ψ' * J (e + k) ψ ψ') x y
      Integrable F (C.stepLaw (e + k) (by omega) ψ) ∧ A (k + 1) ψ x y =
        ((C.b : ℝ) ^ 2)⁻¹ * ∫ ψ', F ψ' ∂C.stepLaw (e + k) (by omega) ψ := by
    let d := n - (k + 1)
    have hkd : k = n - (d + 1) := by dsimp [d]; omega
    have hd : d < n := by dsimp [d]; omega
    let ha : C.extSide (e + k) = chainSide C.b (C.extSide (e + n)) (d + 1) :=
      (congrArg (fun k => C.extSide (e + k)) hkd).trans
        (transferChainSide C e n he hn (d + 1) (by omega))
    let hb : C.extSide (e + (k + 1)) = chainSide C.b (C.extSide (e + n)) d :=
      (congrArg (fun k => C.extSide (e + k)) (show (k + 1) = n - d by omega)).trans
        (transferChainSide C e n he hn d hd.le)
    dsimp only
    rw [show A k = _ from transferForwardForm_eq C e n he hn Q k (d + 1) hk.le (by omega) ha,
      show A (k + 1) = _ from transferForwardForm_eq C e n he hn Q (k + 1) d hk (by omega) hb]
    exact transferGrowthStep_reindex C J e n he hn Q hQ hInt d k hd hkd ha hb ψ x y
  have htop : A n = Q 0 := by
    rw [show A n = transferCastForm rfl (Q 0) from
      transferForwardForm_eq C e n he hn Q n 0 le_rfl (Nat.sub_self _) rfl]
    rfl
  have hell : (C.extEll e / C.extEll (e + n)) ^ 2 = (((C.b : ℝ) ^ 2)⁻¹) ^ n := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hb : (C.b : ℝ) ≠ 0 := by exact_mod_cast C.b_pos.ne'
    have hindex : i + 1 + n = (i + n) + 1 := by omega
    rw [hindex, ObservationChain.extEll, ObservationChain.extEll, pow_add, ← inv_pow, ← pow_mul,
      div_mul_cancel_left₀ (pow_ne_zero i hb), ← inv_pow, ← pow_mul, Nat.mul_comm n]
  rw [hell, ← htop]
  exact transferSq_eq_quadratic C J e n hn _ (inv_nonneg.mpr (sq_nonneg _)) A hbase
    (fun k hk ψ x y => (hstep k hk ψ x y).1) (fun k hk ψ x y => (hstep k hk ψ x y).2) n le_rfl v φ

private theorem transferSq_on_top_succ (C : ObservationChain) (J : C.LinkFamily)
    (e d k : ℕ) (hidx : e + d = k) (hk : k + 1 ≤ C.M + 1)
    (v : TorusField (C.extSide (k + 1))) (φ : TorusField (C.extSide (k + 1))) :
    C.transferSq J e (d + 1) (by omega)
      (castField (congrArg (fun l => C.extSide (l + 1)) hidx.symm) v)
      (castField (congrArg (fun l => C.extSide (l + 1)) hidx.symm) φ) =
      ∫⁻ ψ, C.transferSq J e d (by omega)
        (castField (congrArg C.extSide hidx.symm) (J k φ ψ *ᵥ v))
        (castField (congrArg C.extSide hidx.symm) ψ) ∂C.stepLaw k (by omega) φ := by
  subst k
  rfl

private theorem transferSq_bound_prefix (C : ObservationChain) (J : C.LinkFamily)
    (e : ℕ) (he : e ≤ C.M) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hbase : ∀ (v φ : TorusField (C.extSide (e + 1))),
      C.transferSq J e 1 (by omega) v φ ≤ K * C.transferSq J (e + 1) 0 (by omega) v φ) :
    ∀ (d k : ℕ) (hk : k ≤ C.M + 1) (hidx : e + (d + 1) = k) (hidx' : (e + 1) + d = k)
      (v φ : TorusField (C.extSide k)),
      C.transferSq J e (d + 1) (by omega)
          (castField (congrArg C.extSide hidx.symm) v) (castField (congrArg C.extSide hidx.symm) φ) ≤
        K * C.transferSq J (e + 1) d (by omega)
          (castField (congrArg C.extSide hidx'.symm) v) (castField (congrArg C.extSide hidx'.symm) φ) := by
  intro d
  induction d with
  | zero =>
    intro k _ hidx _ v φ
    subst k
    exact hbase v φ
  | succ d ih =>
    intro k hk hidx hidx' v φ
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [transferSq_on_top_succ C J e (d + 1) l (by omega) hk,
      transferSq_on_top_succ C J (e + 1) d l (by omega) hk,
      ← lintegral_const_mul' K _ hK]
    exact lintegral_mono fun ψ => ih l (by omega) (by omega) (by omega) (J l φ ψ *ᵥ v) ψ

/-- The extra spin link costs at most the square of its one-site bound.
This is the unnormalized comparison in Step 1, paper line 3928. -/
public theorem transferSq_spin_bound (C : ObservationChain) (J : C.LinkFamily)
    (hJ : C.IsLinkFamily J) (hg : 0 < C.g) (hm : 0 < 64 + C.mass)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hReg : SpinPotential.Regular.Stmt)
    (d k : ℕ) (hk : k ≤ C.M + 1) (hidx : d + 1 = k) (hidx' : 1 + d = k)
    (v φ : TorusField (C.extSide k)) :
    C.transferSq J 0 (d + 1) (by omega)
        (castField (congrArg C.extSide (show 0 + (d + 1) = k by omega).symm) v)
        (castField (congrArg C.extSide (show 0 + (d + 1) = k by omega).symm) φ) ≤
      ENNReal.ofReal ((64 / (64 + C.mass)) ^ 2) * C.transferSq J 1 d (by omega)
        (castField (congrArg C.extSide hidx'.symm) v) (castField (congrArg C.extSide hidx'.symm) φ) := by
  let a := 64 / (64 + C.mass)
  have ha : 0 ≤ a := div_nonneg (by norm_num) hm.le
  let K := ENNReal.ofReal (a ^ 2)
  have hbase (v φ : TorusField (C.extSide 1)) :
      C.transferSq J 0 1 (by omega) v φ ≤ K * C.transferSq J 1 0 (by omega) v φ := by
    obtain ⟨hReg', hConv⟩ := hReg (C.side 0) C.mass C.g hg φ
    let V := fun x z => (32 + C.mass / 2) * z ^ 2 + C.g / 4 * z ^ 4 - 64 * z * φ x
    have h := hSite (TorusSite (C.side 0)) V (64 + C.mass) 64 hm (by norm_num) hReg' hConv
    let : IsProbabilityMeasure (C.stepLaw 0 (by omega) φ) := h.1.isProbabilityMeasure
    obtain ⟨hdiag, hoff⟩ := h.2 (J 0 φ) (hJ.1 φ)
    rw [ObservationChain.transferSq, ObservationChain.transferSq]
    calc
      _ ≤ ∫⁻ _ : TorusField (C.extSide 0), K * (∑ x, ‖v x‖ₑ ^ 2) ∂C.stepLaw 0 (by omega) φ := by
        refine lintegral_mono fun ψ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hprod : (J 0 φ ψ *ᵥ v) x = J 0 φ ψ x x * v x := by
          change (∑ y : TorusSite (C.side 0), J 0 φ ψ x y * v y) = J 0 φ ψ x x * v x
          exact Finset.sum_eq_single x (fun y _ hne => by rw [hoff ψ x y hne.symm, zero_mul])
            (fun h => False.elim (h (Finset.mem_univ _)))
        have hsq (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
        rw [hprod, hsq, hsq, ← ENNReal.ofReal_mul (sq_nonneg a), mul_pow]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hdiag ψ x).1 (hdiag ψ x).2 2) (sq_nonneg _))
      _ = _ := by simp
  exact transferSq_bound_prefix C J 0 (Nat.zero_le _) K ENNReal.ofReal_ne_top hbase d k hk
    (by omega) hidx' v φ

end Phi44.Proofs
