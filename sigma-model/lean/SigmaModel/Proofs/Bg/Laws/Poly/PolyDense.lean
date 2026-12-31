module

public import SigmaModel.Statements.Bg.Laws.PolyDense
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Density of local spin polynomials

The uniform approximation on the compact spin product gives the square-integrable
approximations used in Paper 1, L6570–L6578 and L6612–L6623.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

private noncomputable def spinCoordinate {ι 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (i : ι × Fin n) : C(Config ι n, 𝕜) :=
  ⟨fun q => RCLike.ofReal ((q i.1 : Amb n) i.2),
    RCLike.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i.2).comp
        (continuous_subtype_val.comp (continuous_apply i.1)))⟩

private noncomputable def coordinateEval {ι 𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    MvPolynomial (ι × Fin n) 𝕜 →ₐ[𝕜] C(Config ι n, 𝕜) :=
  MvPolynomial.aeval spinCoordinate

private theorem coordinateEval_apply {ι 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (p : MvPolynomial (ι × Fin n) 𝕜) (q : Config ι n) :
    coordinateEval p q = p.eval (fun i => spinCoordinate i q) := by
  have h : (ContinuousMap.evalAlgHom 𝕜 𝕜 q).comp coordinateEval =
      MvPolynomial.aeval (fun i : ι × Fin n => spinCoordinate i q) := by
    ext i
    simp [coordinateEval]
  exact DFunLike.congr_fun h p

/-- Evaluating a spin polynomial is continuous on the full spin product. -/
theorem PolyDense.continuous_spinPolynomial {ι 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (I : Finset ι) (p : MvPolynomial (I × Fin n) 𝕜) :
    Continuous (spinPolynomial I p : Config ι n → 𝕜) := by
  have h : (spinPolynomial I p : Config ι n → 𝕜) = coordinateEval p ∘ I.restrict := by
    funext q
    exact (coordinateEval_apply p (I.restrict q)).symm
  rw [h]
  exact (coordinateEval p).continuous.comp (I.continuous_restrict (A := fun _ => Sph n))

private theorem denseRange_coordinateEval (ι 𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    DenseRange (coordinateEval (ι := ι) (𝕜 := 𝕜) (n := n)) := by
  let A : StarSubalgebra 𝕜 C(Config ι n, 𝕜) :=
    { (coordinateEval (ι := ι) (𝕜 := 𝕜) (n := n)).range with
      star_mem' := by
        rintro _ ⟨p, rfl⟩
        refine ⟨MvPolynomial.map (starRingEnd 𝕜) p, ?_⟩
        ext q
        change coordinateEval (MvPolynomial.map (starRingEnd 𝕜) p) q =
          star (coordinateEval p q)
        rw [coordinateEval_apply, coordinateEval_apply,
          MvPolynomial.eval_map]
        change p.eval₂ (starRingEnd 𝕜) (fun i => spinCoordinate i q) =
          starRingEnd 𝕜 (p.eval₂ (RingHom.id 𝕜) (fun i => spinCoordinate i q))
        rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
        congr 1
        funext i
        exact (RCLike.conj_ofReal _).symm }
  have hsep : A.SeparatesPoints := by
    intro q q' hne
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    have hv : (q x : Amb n) ≠ (q' x : Amb n) := fun h => hx (Subtype.ext h)
    have he : (fun j : Fin n => (q x : Amb n) j) ≠ fun j => (q' x : Amb n) j :=
      fun h => hv (WithLp.ofLp_injective 2 h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    have hmem : spinCoordinate (x, j) ∈ A := by
      change ∃ p, coordinateEval p = spinCoordinate (x, j)
      exact ⟨MvPolynomial.X (x, j), MvPolynomial.aeval_X _ _⟩
    refine ⟨spinCoordinate (x, j), ⟨spinCoordinate (x, j), hmem, rfl⟩, ?_⟩
    exact fun h => hj (RCLike.ofReal_injective h)
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro f
  change f ∈ (A.topologicalClosure : Set C(Config ι n, 𝕜))
  rw [htop]
  trivial

private theorem coordinateEval_local {ι 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (p : MvPolynomial (ι × Fin n) 𝕜) :
    ∃ (I : Finset ι) (r : MvPolynomial (I × Fin n) 𝕜),
      ∀ q : Config ι n, coordinateEval p q = spinPolynomial I r q := by
  classical
  obtain ⟨k, a, _, r, rfl⟩ := MvPolynomial.exists_fin_rename p
  let I := Finset.univ.image (fun i : Fin k => (a i).1)
  let b (i : Fin k) : I × Fin n :=
    (⟨(a i).1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, (a i).2)
  refine ⟨I, MvPolynomial.rename b r, fun q => ?_⟩
  rw [coordinateEval_apply, spinPolynomial, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  rfl

theorem PolyDense.proof : PolyDense.Stmt := by
  intro ι 𝕜 _ _ n μ _ F hF ε hε
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let T : C(Config ι n, 𝕜) →L[𝕜] Lp 𝕜 2 μ := ContinuousMap.toLp 2 μ 𝕜
  have hT : DenseRange T := ContinuousMap.toLp_denseRange 𝕜 μ 𝕜 (by simp)
  have hd := hT.comp (denseRange_coordinateEval ι 𝕜 n) T.continuous
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
    EMetric.mem_closure_iff.mp (hd (hF.toLp F)) _ (ENNReal.ofReal_pos.mpr hε)
  change edist (hF.toLp F) (T (coordinateEval p)) < ENNReal.ofReal ε at hp
  rw [edist_comm, Lp.edist_def] at hp
  obtain ⟨I, r, hr⟩ := coordinateEval_local p
  refine ⟨I, r, lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hp⟩
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := 2) μ (coordinateEval p), hF.coeFn_toLp]
    with q hq hFq
  change spinPolynomial I r q - F q = T (coordinateEval p) q - hF.toLp F q
  rw [hq, hFq, hr]

end SigmaModel.Bg
