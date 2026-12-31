module

public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Arrays
public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Extension
public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Kernel
public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit
public import SigmaModel.Proofs.Bg.Sphere.Group.Compact
public import SigmaModel.Proofs.Bg.Sphere.Group.Section
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
`FormAverageSmooth` (L228–L231, L3280, L5735).
For a section sending the base spin to the argument, right-translate by its inverse
to put the varying parameter entirely in the kernel.
-/

public section

open MeasureTheory Set Filter SigmaModel.FormCalc
open scoped InnerProductSpace Matrix.Norms.Elementwise

namespace SigmaModel.Bg.HaarAverage

noncomputable section

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}

private def weight (ρ : Mat n → ℝ) (A B : ι → Mat n)
    (I : Idx ι n p) (J : Fin p → Fin n) : ℝ :=
  (∏ x, ρ (B x * A x)) * ∏ k, (B (I k).1 * A (I k).1) (J k) (I k).2

private theorem smooth_weight (ρ : Mat n → ℝ) (hρ : ContDiff ℝ smoothOrder ρ)
    (I : Idx ι n p) (J : Fin p → Fin n) :
    ContDiff ℝ smoothOrder (fun AB : (ι → Mat n) × (ι → Mat n) =>
      weight ρ AB.1 AB.2 I J) := by
  have hprod (x : ι) : ContDiff ℝ smoothOrder
      (fun AB : (ι → Mat n) × (ι → Mat n) => AB.2 x * AB.1 x) := by
    have h₁ := (contDiff_pi.1 (contDiff_fst : ContDiff ℝ smoothOrder
      (Prod.fst : ((ι → Mat n) × (ι → Mat n)) → ι → Mat n)) x)
    have h₂ := (contDiff_pi.1 (contDiff_snd : ContDiff ℝ smoothOrder
      (Prod.snd : ((ι → Mat n) × (ι → Mat n)) → ι → Mat n)) x)
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ =>
      ((contDiff_pi.1 (contDiff_pi.1 h₂ i) l).mul (contDiff_pi.1 (contDiff_pi.1 h₁ l) j))
  exact (contDiff_prod fun x _ => hρ.comp (hprod x)).mul
    (contDiff_prod fun k _ => contDiff_pi.1 (contDiff_pi.1 (hprod (I k).1) (J k)) (I k).2)

private def weightedPull (ρ : Mat n → ℝ) (A B : ι → Mat n) (v : Arr 𝕜 ι n p) :
    Arr 𝕜 ι n p :=
  ((∏ x, ρ (B x * A x) : ℝ) : 𝕜) • pullArr (fun x => B x * A x) v

private theorem weightedPull_apply (ρ : Mat n → ℝ) (A B : ι → Mat n)
    (v : Arr 𝕜 ι n p) (I : Idx ι n p) :
    weightedPull ρ A B v I =
      ∑ J : Fin p → Fin n, weight ρ A B I J • v (fun k => ((I k).1, J k)) := by
  change ((∏ x, ρ (B x * A x) : ℝ) : 𝕜) * (∑ J : Fin p → Fin n,
    ((∏ k, (B (I k).1 * A (I k).1) (J k) (I k).2 : ℝ) : 𝕜) *
      v (fun k => ((I k).1, J k))) = _
  simp only [weight, Finset.mul_sum, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul, mul_assoc]

omit [Fintype ι] in
private theorem continuous_matrices :
    Continuous (fun g : ι → Rotation n => fun x => (g x).1) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

private theorem rotation_secondCountable (n : ℕ) : SecondCountableTopology (Rotation n) := by
  let : SecondCountableTopology (Mat n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact TopologicalSpace.secondCountableTopology_induced _ (Mat n) Subtype.val

section Integration

variable [MeasurableSpace (Rotation n)] [BorelSpace (Rotation n)] [CompactSpace (Rotation n)]

private theorem integrable_term (μ : Measure (ι → Rotation n))
    (ρ : Mat n → ℝ) (hρ : ContDiff ℝ smoothOrder ρ)
    (W : (ι → Rotation n) → Arr 𝕜 ι n p) (hW : Integrable W μ)
    (A : ι → Mat n) (I : Idx ι n p) (J : Fin p → Fin n) :
    Integrable (fun g : ι → Rotation n => weight ρ A (fun x => (g x).1) I J •
      W g (fun k => ((I k).1, J k))) μ := by
  let : SecondCountableTopology (Rotation n) := rotation_secondCountable n
  have hc : Continuous (fun g : ι → Rotation n => weight ρ A (fun x => (g x).1) I J) :=
    (smooth_weight ρ hρ I J).continuous.comp (continuous_const.prodMk continuous_matrices)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (hW.eval_piLp _).bdd_smul C hc.aestronglyMeasurable
    (ae_of_all _ fun g => hC g (mem_univ _))

private theorem integrable_weightedPull (μ : Measure (ι → Rotation n))
    (ρ : Mat n → ℝ) (hρ : ContDiff ℝ smoothOrder ρ)
    (W : (ι → Rotation n) → Arr 𝕜 ι n p) (hW : Integrable W μ) (A : ι → Mat n) :
    Integrable (fun g : ι → Rotation n => weightedPull ρ A (fun x => (g x).1) (W g)) μ := by
  apply integrable_piLp_iff.2
  intro I
  simp only [weightedPull_apply]
  exact integrable_finsetSum _ fun J _ => integrable_term μ ρ hρ W hW A I J

private theorem smooth_integral_weightedPull (μ : Measure (ι → Rotation n))
    (ρ : Mat n → ℝ) (hρ : ContDiff ℝ smoothOrder ρ)
    (W : (ι → Rotation n) → Arr 𝕜 ι n p) (hW : Integrable W μ) :
    ContDiff ℝ smoothOrder (fun A : ι → Mat n =>
      ∫ g : ι → Rotation n, weightedPull ρ A (fun x => (g x).1) (W g) ∂μ) := by
  let : SecondCountableTopology (Rotation n) := rotation_secondCountable n
  apply (contDiff_piLp 2).2
  intro I
  have he (A : ι → Mat n) : (∫ g : ι → Rotation n,
      weightedPull ρ A (fun x => (g x).1) (W g) ∂μ) I =
      ∑ J : Fin p → Fin n, ∫ g : ι → Rotation n, weight ρ A (fun x => (g x).1) I J •
        W g (fun k => ((I k).1, J k)) ∂μ := by
    rw [eval_integral_piLp (fun J => (integrable_weightedPull μ ρ hρ W hW A).eval_piLp J)]
    simp_rw [weightedPull_apply]
    rw [integral_finsetSum _ fun J _ => integrable_term μ ρ hρ W hW A I J]
  simp_rw [he]
  exact ContDiff.sum fun J _ => smooth_weighted_integral (smooth_weight ρ hρ I J)
    continuous_matrices (hW.eval_piLp _)

end Integration

private theorem local_extension [MeasurableSpace (Rotation n)] [BorelSpace (Rotation n)]
    [CompactSpace (Rotation n)] (μ : Measure (Rotation n)) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (act : (ι → Rotation n) → Config ι n → Config ι n)
    (hact : ∀ g q x, (act g q x : Amb n) = Matrix.toEuclideanLin (g x).1 (q x : Amb n))
    (ρ : Mat n → ℝ) (hρ : ContDiff ℝ smoothOrder ρ) (V : Config ι n → Arr 𝕜 ι n p)
    (e : Config ι n) (hV : Integrable (fun g => V (act g e)) (Measure.pi fun _ : ι => μ)) :
    ∃ (U : Set (ι → Amb n)) (f : (ι → Amb n) → Arr 𝕜 ι n p), IsOpen U ∧ ambient e ∈ U ∧
      ContDiffOn ℝ smoothOrder f U ∧ ∀ q : Config ι n, ambient q ∈ U →
        f (ambient q) = ∫ g, weightedPull ρ 1 (fun x => (g x).1)
          (V (act g q)) ∂Measure.pi (fun _ : ι => μ) := by
  choose S hS _ hSe using fun x => RotationGroupSection.proof n (e x)
  let U := ⋂ x : ι, (fun u : ι → Amb n => u x) ⁻¹' {v | -1 < inner ℝ (e x : Amb n) v}
  have hU : IsOpen U := isOpen_iInter_of_finite fun x =>
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).preimage
      (continuous_apply x)
  have hUe : ambient e ∈ U := mem_iInter.2 fun x => by
    change -1 < inner ℝ (e x : Amb n) (e x : Amb n)
    simp
  let A (u : ι → Amb n) (x : ι) := (S x (u x)).transpose
  have hA : ContDiffOn ℝ smoothOrder A U := by
    apply contDiffOn_pi.2
    intro x
    let tr : Mat n →L[ℝ] Mat n :=
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    exact tr.contDiff.comp_contDiffOn ((hS x).comp
      ((contDiff_pi.1 contDiff_id x).contDiffOn) (fun u hu => mem_iInter.1 hu x))
  let m := Measure.pi fun _ : ι => μ
  let f (B : ι → Mat n) :=
    ∫ g : ι → Rotation n, weightedPull ρ B (fun x => (g x).1) (V (act g e)) ∂m
  have hf : ContDiff ℝ smoothOrder f := smooth_integral_weightedPull m ρ hρ _ hV
  refine ⟨U, f ∘ A, hU, hUe, hf.comp_contDiffOn hA, ?_⟩
  intro q hq
  let s (x : ι) : Rotation n := ⟨S x (q x), (hSe x (q x) (mem_iInter.1 hq x)).1⟩
  have hs (x : ι) : Matrix.toEuclideanLin (s x).1 (e x : Amb n) = (q x : Amb n) :=
    (hSe x (q x) (mem_iInter.1 hq x)).2
  have harg (g : ι → Rotation n) : act (g * s⁻¹) q = act g e := by
    funext x
    apply Subtype.ext
    rw [hact, hact, ← hs x]
    change Matrix.toEuclideanLin (g x * (s x)⁻¹).1
      (Matrix.toEuclideanLin (s x).1 (e x : Amb n)) = _
    rw [← rotation_mul_apply, mul_assoc, inv_mul_cancel, mul_one]
  have hmat (g : ι → Rotation n) (x : ι) :
      ((g * s⁻¹) x).1 * (1 : ι → Mat n) x = (g x).1 * A (ambient q) x := by
    change ((g x) * (s x)⁻¹).1 * 1 = _
    rw [mul_one]
    change (g x).1 * (s x)⁻¹.1 = _
    rw [rotation_inv_val]
    rfl
  let : MeasurableMul (Rotation n) := rotation_measurableMul
  let v (g : ι → Rotation n) := weightedPull ρ 1 (fun x => (g x).1) (V (act g q))
  change f (A (ambient q)) = ∫ g, v g ∂m
  rw [← integral_mul_right_eq_self (μ := m) v s⁻¹]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by simp only [v, weightedPull, harg, hmat]

end

end SigmaModel.Bg.HaarAverage

namespace SigmaModel.Bg

open HaarAverage

theorem FormAverageSmooth.proof : FormAverageSmooth.Stmt := by
  classical
  intro 𝕜 _ ι _ n p hn G μ _ _ _ act hact ρ hρ ν V v
  let : MeasurableSpace (Rotation n) := borel (Rotation n)
  let : BorelSpace (Rotation n) := ⟨rfl⟩
  let : CompactSpace (Rotation n) := RotationGroupCompact.proof n
  let : CompactSpace (Sph n) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Amb n) 1)
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let m := Measure.pi fun _ : ι => μ
  have hν : ν = productUnif ι n := by
    change (productUnif ι n).withDensity (fun _ => ENNReal.ofReal (Real.exp (-0))) = _
    simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact withDensity_one
  let : IsProbabilityMeasure ν := by
    rw [hν]
    unfold productUnif
    infer_instance
  let W : Config ι n → Arr 𝕜 ι n p := V
  have hW : Integrable W ν := (Lp.memLp V.1).integrable (by norm_num)
  have horbit (q : Config ι n) :
      MeasurePreserving (fun g => act g q) m (productUnif ι n) := by
    have he : (fun g => act g q) = fun g x => rotate (g x) (q x) := by
      funext g x
      exact Subtype.ext ((hact g q x).trans (rotate_val (g x) (q x)).symm)
    rw [he]
    exact measurePreserving_pi _ _ fun x => orbit_measurePreserving hn μ (q x)
  have hw (q : Config ι n) : Integrable (fun g => W (act g q)) m := by
    rw [hν] at hW
    exact ((horbit q).integrable_comp hW.aestronglyMeasurable).2 hW
  have hk (q : Config ι n) (g : ι → Rotation n) :
      weightedPull ρ 1 (fun x => (g x).1) (W (act g q)) = v q g := by
    simp [weightedPull, v, W]
  have hi (q : Config ι n) : Integrable (v q) m := by
    simpa only [hk] using integrable_weightedPull m ρ hρ _ (hw q) 1
  refine ⟨hi, ?_⟩
  let B (q : Config ι n) := ∫ g, v q g ∂m
  have ht (q : Config ι n) : B q ∈ fibre 𝕜 q p := by
    have hWae : ∀ᵐ g ∂m, W (act g q) ∈ fibre 𝕜 (act g q) p := by
      have h : ∀ᵐ r ∂productUnif ι n, W r ∈ fibre 𝕜 r p := by
        rw [← hν]
        exact V.2
      exact (horbit q).quasiMeasurePreserving.tendsto_ae.eventually h
    apply ((fibre 𝕜 q p).restrictScalars ℝ).convex.integral_mem (isClosed_fibre 𝕜 q p)
      _ (hi q)
    filter_upwards [hWae] with g hg
    exact (fibre 𝕜 q p).smul_mem _ (pullArr_mem_fibre _ q (act g q)
      (fun x => (hact g q x).symm) _ hg)
  let K := Set.range (ambient : Config ι n → ι → Amb n)
  have hK : IsCompact K :=
    isCompact_range (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
  have hamb : Function.Injective (ambient : Config ι n → ι → Amb n) :=
    fun _ _ h => funext fun x => Subtype.ext (congrFun h x)
  let F := Function.extend ambient B (fun _ => 0)
  have hF (q : Config ι n) : F (ambient q) = B q := hamb.extend_apply B _ q
  obtain ⟨C, hC, hCF⟩ := extend_from_compact hK F (fun u hu => by
    obtain ⟨e, rfl⟩ := hu
    obtain ⟨U, f, ho, he, hs, hf⟩ := local_extension μ act hact ρ hρ W e (hw e)
    refine ⟨U, f, ho, he, hs, ?_⟩
    intro y hy
    obtain ⟨q, rfl⟩ := hy.1
    rw [hF q, hf q hy.2]
    simp only [hk, B, m]
    rfl)
  have hCB (q : Config ι n) : C (ambient q) = B q :=
    (hCF (mem_range_self q)).trans (hF q)
  obtain ⟨a, ha⟩ := smooth_of_arrays C hC (fun q => by
    rw [hCB q]
    exact ht q)
  exact ⟨a, fun q => (ha q).trans (hCB q)⟩

end SigmaModel.Bg
