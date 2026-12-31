module

public import SigmaModel.Proofs.FieldLimit.KineticScore.Rotation
public import SigmaModel.Statements.FieldLimit.Drift
import all SigmaModel.Proofs.Spin.Divergence.FoldedScore

/-! Folded smooth action and the score error, L8036–L8042. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.FieldKinetic

open Bg SpinDivergence
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}

open Classical in
theorem folded_action_decomposition (T : Periods G) (K : StepRules) (i : ℕ)
    {σ : ℝ} (hσ : 3 ≤ σ) (b : ℝ) (κ : Lattice → ℝ)
    (hT : T.Long (4 * (⌈σ^6⌉₊ : ℝ) + 1))
    (R : (spinActionPatch σ 0 → Amb n) → ℝ) (q : Config G n) :
    let P := localPolynomial (n := n) (K.poly i) b σ K.sym (patchRead σ ∘ toLattice)
    kineticAmbient T b σ κ (ambientConfig q) +
      foldedPatchAction T ⌈σ^6⌉₊ hT P (ambientConfig q) +
      foldedPatchAction T ⌈σ^6⌉₊ hT R (ambientConfig q) =
      spinActionFold T (fun a q => spinActionMain K i σ b κ a q +
        spinActionTranslate R a q) q := by
  intro P
  unfold kineticAmbient spinActionFold
  rw [foldedPatchAction.eq_def T ⌈σ^6⌉₊ hT P (ambientConfig q),
    foldedPatchAction.eq_def T ⌈σ^6⌉₊ hT R (ambientConfig q)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have he : SpinSmoothing.patchRestriction (SpinSmoothing.windowEmbedding T
      ⌈σ^6⌉₊ hT a) (ambientConfig q) =
      fun j : spinActionPatch σ 0 => (q (T.proj (T.lift a + j.val)) : Amb n) := by
    funext j
    change (q (a + T.proj j.val) : Amb n) = q (T.proj (T.lift a + j.val))
    rw [map_add, T.proj_lift]
  rw [he]
  dsimp only [P]
  rw [patchPolynomial_trace T K i hσ b (T.lift a) q]
  unfold spinActionMain spinActionTranslate
  simp only [spinActionKernel, Finset.sum_const_zero, neg_zero, ite_self, zero_mul, mul_zero,
    zero_add, ambientConfig, Function.comp_apply, map_add, T.proj_lift]

open Classical in
theorem remainder_score_bound (T : Periods G) {σ : ℝ}
    (hT : T.Long (4 * (⌈σ^6⌉₊ : ℝ) + 1))
    (R : (spinActionPatch σ 0 → Amb n) → ℝ) (hR : ContDiff ℝ (⊤ : ENat) R)
    (C : ℝ) (hC : ∀ (w : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
      w.IsUnit → w.length = 1 → |rotWord w R (ambientConfig q)| ≤ C)
    (q : Config G n) (x : G) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (hA₁ : ‖A‖ ≤ 1) :
    |rotDeriv x A (foldedPatchAction T ⌈σ^6⌉₊ hT R) (ambientConfig q)| ≤
      (2 * (⌈σ^6⌉₊ : ℝ) + 1)^2 * C := by
  apply folded_score_bound T _ hT R (hR.differentiable (by simp)) C _ q x A hA hA₁
  intro q' j A' hA' hn'
  have hw := hC [(j,A')] q' (by simpa [LocWord.IsUnit] using And.intro hA' hn') rfl
  simp only [rotWord] at hw
  convert hw using 1
  congr

open Classical in
theorem approx_error_lp {X : TorusChain} {K : StepRules} {b : ℕ → ℝ} {β : ℝ} {i : ℕ}
    {p : ℝ≥0} (_hp : 1 ≤ p) (μ : Measure (Config (X.Grp i) n))
    (hμ : μ = X.locMarginal K.grid b β i)
    {U V : (X.Grp i → Amb n) → ℝ} (hU : ContDiff ℝ (⊤ : ENat) U)
    (hV : ContDiff ℝ (⊤ : ENat) V)
    (hUtrace : ∀ q, U (ambientConfig q) = X.locAction K.grid b β i q)
    (F : Lattice → Config Lattice n → ℝ)
    (hVtrace : ∀ q, V (ambientConfig q) = spinActionFold (X.per i) F q)
    {E : ℝ} (hE : SpinScoreLe K X β b i F p E)
    (x : X.Grp i) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (hA₁ : ‖A‖ ≤ 1) :
    eLpNorm (fun q => rotDeriv x A (fun v => U v - V v) (ambientConfig q))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E := by
  have h := hE [(x,A)] rfl (by simpa [LocWord.IsUnit] using And.intro hA hA₁)
  have eqF : (fun q => X.locAction K.grid b β i q - spinActionFold (X.per i) F q) =
      fun q => U (ambientConfig q) - V (ambientConfig q) := by
    funext q
    rw [hUtrace, hVtrace]
  rw [hμ]
  change eLpNorm (fun q => rotDeriv x A (fun v => U v - V v) (ambientConfig q)) _ _ ≤ _
  simp_rw [← Tools.locWordDeriv_singleton_eq_rotDeriv x A hA
    ((hU.sub hV).differentiable (by simp)), ← eqF]
  exact h.2

open Classical in
/-- The radial defect of the tangent projection is the only quadratic term
besides the difference of the two kinetic kernels. -/
theorem vector_score_identity (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (i : ℕ) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) (U : (X.Grp i → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ENat) U)
    (htrace : ∀ q, U (ambientConfig q) = X.locAction g b β i q)
    (x : X.Grp i) (q : Config (X.Grp i) n) :
    let v := ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z •
      (q (x + (X.per i).proj z) : Amb n)
    let E := fun w => U w - kineticAmbient (X.per i) (b i) σ κ w
    X.fieldScore g b β i x q =
      ((n : ℝ) - 1) • (q x : Amb n) +
      (WithLp.toLp 2 fun j => rotDeriv x (spinGenerator (q x) (EuclideanSpace.single j 1))
        E (ambientConfig q)) -
      (b i * inner ℝ (q x : Amb n) v) • (q x : Amb n) + b i • v := by
  intro v E
  have he : X.locAction g b β i = fun q => U (ambientConfig q) := funext fun q => (htrace q).symm
  ext j
  let R := spinGenerator (q x) (EuclideanSpace.single j 1)
  have hR : SpinSkew R := LocFreeMoment.spinGenerator_skew _ _
  have hd := Tools.locWordDeriv_singleton_eq_rotDeriv x R hR
    (hU.differentiable (by simp)) q
  have hK := kineticAmbient_derivative (X.per i) hκ hσ (b i) q x R hR
  have hE := rotDeriv_sub x R U (kineticAmbient (X.per i) (b i) σ κ)
    (hU.differentiable (by simp)) ((kineticAmbient_smooth _ _ _ _).differentiable (by simp))
    (ambientConfig q)
  change _ = ((n : ℝ) - 1) * (q x : Amb n) j +
    rotDeriv x R E (ambientConfig q) - (b i * inner ℝ (q x : Amb n) v) * (q x : Amb n) j +
      b i * v j
  simp only [TorusChain.fieldScore, he]
  change ((n : ℝ) - 1) * (q x : Amb n) j +
    locWordDeriv [(x,R)] (fun q => U (ambientConfig q)) q = _
  rw [hd, hE]
  have hv : inner ℝ (R (q x)) v =
      v j - (q x : Amb n) j * inner ℝ (q x : Amb n) v := by
    dsimp [R]
    rw [LocFreeMoment.spinGenerator_apply, real_inner_self_eq_norm_sq]
    simp [inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  rw [hK]
  change _ = _
  rw [hv]
  ring

open Classical in
theorem vector_score_lp (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (i : ℕ) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) (U : (X.Grp i → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ENat) U)
    (htrace : ∀ q, U (ambientConfig q) = X.locAction g b β i q)
    (x : X.Grp i) (μ : Measure (Config (X.Grp i) n)) [IsProbabilityMeasure μ]
    (p : ℝ≥0) (hp : 1 ≤ p) {E₀ E₁ E₂ B : ℝ}
    (hn : 1 ≤ n) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hfixed : ∀ R : Amb n →L[ℝ] Amb n, SpinSkew R → ‖R‖ ≤ 1 →
      eLpNorm (fun q => rotDeriv x R
        (fun w => U w - kineticAmbient (X.per i) (b i) σ κ w) (ambientConfig q))
        (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E₀)
    (hrad : eLpNorm (fun q : Config (X.Grp i) n => b i * inner ℝ (q x : Amb n)
      (∑ z ∈ spinActionSites σ, spinActionKernel σ κ z • (q (x + (X.per i).proj z) : Amb n)))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E₁)
    (hforce : ∀ q : Config (X.Grp i) n,
      ‖b i • (∑ z ∈ spinActionSites σ, spinActionKernel σ κ z •
        (q (x + (X.per i).proj z) : Amb n)) -
          B • ∑' z, κ z • (q (x + (X.per i).proj z) : Amb n)‖ ≤ E₂) :
    eLpNorm (fun q => X.fieldScore g b β i x q -
      B • ∑' z, κ z • (q (x + (X.per i).proj z) : Amb n))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal ((n : ℝ) - 1 + 2 * n^2 * E₀ + E₁ + E₂) := by
  let v (q : Config (X.Grp i) n) : Amb n := ∑ z ∈ spinActionSites σ,
    spinActionKernel σ κ z • (q (x + (X.per i).proj z) : Amb n)
  let E := fun w => U w - kineticAmbient (X.per i) (b i) σ κ w
  let e (q : Config (X.Grp i) n) : Amb n := WithLp.toLp 2 fun j =>
    rotDeriv x (spinGenerator (q x) (EuclideanSpace.single j 1)) E (ambientConfig q)
  let c (q : Config (X.Grp i) n) : Amb n := ((n : ℝ) - 1) • (q x : Amb n)
  let d (q : Config (X.Grp i) n) := b i * inner ℝ (q x : Amb n) (v q)
  let r (q : Config (X.Grp i) n) : Amb n := d q • (q x : Amb n)
  let f (q : Config (X.Grp i) n) := b i • v q -
    B • ∑' z, κ z • (q (x + (X.per i).proj z) : Amb n)
  have hq : Continuous (fun q : Config (X.Grp i) n => (q x : Amb n)) := by fun_prop
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hd : Continuous d := continuous_const.mul (hq.inner hv)
  have hr : Continuous r := hd.smul hq
  have hcm : Continuous c := by dsimp only [c]; fun_prop
  have hfm : Measurable f := by
    dsimp only [f]
    refine (hv.measurable.const_smul (b i)).sub ((Measurable.tsum fun z => ?_).const_smul B)
    exact (show Continuous (fun q : Config (X.Grp i) n =>
      κ z • (q (x + (X.per i).proj z) : Amb n)) by fun_prop).measurable
  have hE : ContDiff ℝ 1 E := (hU.sub (kineticAmbient_smooth _ _ _ _)).of_le (by simp)
  obtain ⟨hem, he⟩ := variable_rotation_vector_lp hE x μ p hp hE₀ hfixed
  have hident : (fun q => X.fieldScore g b β i x q -
      B • ∑' z, κ z • (q (x + (X.per i).proj z) : Amb n)) = c + e - r + f := by
    funext q
    rw [vector_score_identity X g b β i hκ hσ U hU htrace x q]
    change _ = c q + e q - r q + f q
    dsimp only [c, e, r, d, f, v, E]
    abel
  rw [hident]
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hc₀ : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hc : eLpNorm c (p : ℝ≥0∞) μ ≤ ENNReal.ofReal ((n : ℝ)-1) := by
    refine (eLpNorm_mono_real hcm.stronglyMeasurable.aestronglyMeasurable
      (g := fun _ => (n : ℝ)-1)
      (fun q => by simp [c, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₀])).trans ?_
    rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp')) (NeZero.ne μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hc₀]
  have hrLp : eLpNorm r (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E₁ := by
    have h := eLpNorm_congr_norm_ae (p := (p : ℝ≥0∞)) hr.stronglyMeasurable.aestronglyMeasurable
      hd.stronglyMeasurable.aestronglyMeasurable (ae_of_all μ fun q => by simp [r, norm_smul])
    exact h.le.trans hrad
  have hfLp : eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E₂ := by
    refine (eLpNorm_mono_real hfm.stronglyMeasurable.aestronglyMeasurable
      (g := fun _ => E₂) hforce).trans ?_
    rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp')) (NeZero.ne μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hE₂]
  have h₁ := (eLpNorm_add_le (f := c) (g := e) hp').trans (add_le_add hc he)
  have h₂ := (eLpNorm_sub_le (f := c+e) (g := r) hp').trans (add_le_add h₁ hrLp)
  refine ((eLpNorm_add_le hp').trans (add_le_add h₂ hfLp)).trans_eq ?_
  rw [← ENNReal.ofReal_add hc₀ (by positivity), ← ENNReal.ofReal_add (by positivity) hE₁,
    ← ENNReal.ofReal_add (by positivity) hE₂]

end
end SigmaModel.FieldKinetic
