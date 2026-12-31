module

public import Phi44.Statements.S7.Coercivity
public import Phi44.Statements.S7b.MixtureCoercivity
import Phi44.Proofs.S7b.Mix.Calculus
import Phi44.Proofs.S7b.Mix.Reference
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coercivity of mixtures

Apply Lemma 7.6 to the three components at paper line 1230 and average the forms
as in lines 1259–1265.
-/

open Filter
open scoped ContDiff Matrix Topology

namespace Phi44.Proofs

private theorem mix_env_nonneg {N : ℕ} [NeZero N] (r : ℝ) (xs : Fin 2 → TorusSite N) :
    0 ≤ env r 1 xs := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg zero_le_one (Real.exp_pos _).le

private theorem mix_step_base {K : AdmConstants} {b m N : ℕ} [NeZero b] [NeZero N]
    {ε ε₀ : ℝ} {H : TorusField N → ℝ} (h : IsStepAdmissible K b m N ε H)
    (hε : ε ≤ ε₀) (hθ : K.θ / (b : ℝ) ^ 2 ≤ 1) :
    ∃ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x y, |hessian H 0 x y - (refCov b m N ν t)⁻¹ x y| ≤ ε₀ * env K.ϱ' 1 ![x, y] := by
  obtain ⟨ν, t, ht, hbase⟩ := h.2
  exact ⟨ν, hbase.1, t, ⟨hbase.2.1.1, ht.trans hθ⟩,
    fun x y => (hbase.2.2.1 x y).trans
      (mul_le_mul_of_nonneg_right hε (mix_env_nonneg _ _))⟩

private theorem mix_zero_curvature {N : ℕ} [NeZero N] (K : AdmConstants) :
    IsWeight (0 : TorusField N) ∧ CurvatureBounds K.γ K.δ K.Λ K.ϱ 0 (0 : TorusField N) := by
  classical
  have hw : weightedLaplacian K.ϱ (0 : TorusField N) = 0 := by
    ext x y
    simp [weightedLaplacian]
  refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · intro f
    simp [hw]
  · intro x y
    simp [env]

private theorem mix_component {K : AdmConstants} {b m N : ℕ} [NeZero b] [NeZero N]
    {ε₀ : ℝ} {G : TorusField N → ℝ} (h : IsMixtureComponent K b m N ε₀ G)
    (hε : 0 ≤ ε₀) (hθ : K.θ / (b : ℝ) ^ 2 ≤ 1) :
    HasBoundedHigherDerivs G ∧ ∀ φ,
      ∃ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      ∃ (S D : Matrix (TorusSite N) (TorusSite N) ℝ) (w : TorusField N),
        S.IsSymm ∧ IsConvolution S ∧
        (∀ x y, |S x y - (refCov b m N ν t)⁻¹ x y| ≤ ε₀ * env K.ϱ' 1 ![x, y]) ∧
        D.IsSymm ∧ IsWeight w ∧ CurvatureBounds K.γ K.δ K.Λ K.ϱ D w ∧ hessian G φ = S + D := by
  cases h with
  | shifted H ε z f hε' hH =>
    have hr := hH.1.2.1
    obtain ⟨ν, hν, t, ht, hbase⟩ := mix_step_base hH hε' hθ
    obtain ⟨hG, hhess⟩ := mix_shifted_derivatives hr z f
    refine ⟨hG, fun φ => ?_⟩
    obtain ⟨w, hw, hcurv⟩ := hH.1.2.2.2 (φ + z)
    refine ⟨ν, hν, t, ht, hessian H 0, hessian H (φ + z) - hessian H 0, w,
      mix_hessian_isSymm hr.1 0, mix_hessian_isConvolution hr, hbase,
      (mix_hessian_isSymm hr.1 (φ + z)).sub (mix_hessian_isSymm hr.1 0), hw, hcurv.1, ?_⟩
    rw [hhess, add_sub_cancel]
  | quadratic H ε z hε' hH =>
    have hr := hH.1.2.1
    obtain ⟨ν, hν, t, ht, hbase⟩ := mix_step_base hH hε' hθ
    obtain ⟨w, hw, hcurv⟩ := hH.1.2.2.2 z
    obtain ⟨hG, hhess⟩ := mix_quadratic_derivatives (mix_hessian_isSymm hr.1 z)
    refine ⟨hG, fun φ => ⟨ν, hν, t, ht, hessian H 0, hessian H z - hessian H 0, w,
      mix_hessian_isSymm hr.1 0, mix_hessian_isConvolution hr, hbase,
      (mix_hessian_isSymm hr.1 z).sub (mix_hessian_isSymm hr.1 0), hw, hcurv.1, ?_⟩⟩
    rw [hhess, add_sub_cancel]
  | reference ν t hν ht =>
    have hS := mix_refPrecision_isSymm (N := N) b m (lt_of_lt_of_le (by norm_num) hν.1) ht.1
    obtain ⟨hG, hhess⟩ := mix_quadratic_derivatives hS
    obtain ⟨hw, hcurv⟩ := mix_zero_curvature (N := N) K
    refine ⟨hG, fun φ => ⟨ν, hν, t, ⟨ht.1, ht.2.trans hθ⟩, (refCov b m N ν t)⁻¹, 0, 0,
      hS, mix_refPrecision_isConvolution b m ν t, ?_, Matrix.isSymm_zero,
      hw, hcurv, by rw [hhess, add_zero]⟩⟩
    intro x y
    rw [sub_self, abs_zero]
    exact mul_nonneg hε (mix_env_nonneg _ _)

private theorem mix_curvature_excess_nonneg {N : ℕ} [NeZero N] {K : AdmConstants}
    {D : Matrix (TorusSite N) (TorusSite N) ℝ} {w : TorusField N}
    (hγ : 0 ≤ K.γ) (hw : IsWeight w) (hD : CurvatureBounds K.γ K.δ K.Λ K.ϱ D w)
    (f : TorusField N) : 0 ≤ f ⬝ᵥ ((D - K.δ • weightedLaplacian K.ϱ w) *ᵥ f) := by
  classical
  have hdiag : 0 ≤ f ⬝ᵥ (Matrix.diagonal w *ᵥ f) := by
    apply Finset.sum_nonneg
    intro x _
    rw [Matrix.mulVec_diagonal, ← mul_left_comm (w x), ← sq]
    exact mul_nonneg (hw x).1 (sq_nonneg _)
  have hc := hD.1 f
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hc
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact sub_nonneg.mpr ((le_add_of_nonneg_left (mul_nonneg hγ hdiag)).trans hc)

private theorem mix_convex_bounds {N : ℕ} [NeZero N] {ι : Type*}
    (P : Matrix (TorusSite N) (TorusSite N) ℝ) (L : ι → ℝ) (u v : ι → TorusField N) :
    Convex ℝ {G : TorusField N → ℝ | HasBoundedHigherDerivs G ∧
      ∀ i φ, L i ≤ u i ⬝ᵥ ((hessian G φ + P) *ᵥ v i)} := by
  intro G hG H hH a d ha hd had
  obtain ⟨hG, hGb⟩ := hG
  obtain ⟨hH, hHb⟩ := hH
  have hderiv (k : ℕ) (φ : TorusField N) :
      iteratedFDeriv ℝ k (a • G + d • H) φ =
        a • iteratedFDeriv ℝ k G φ + d • iteratedFDeriv ℝ k H φ := by
    have hg : ContDiff ℝ k G := hG.contDiff.of_le (by exact_mod_cast le_top)
    have hh : ContDiff ℝ k H := hH.contDiff.of_le (by exact_mod_cast le_top)
    change iteratedFDeriv ℝ k (fun x => a • G x + d • H x) φ = _
    rw [fun_iteratedFDeriv_add_apply (hg.const_smul a).contDiffAt (hh.const_smul d).contDiffAt,
      iteratedFDeriv_const_smul_apply' hg.contDiffAt, iteratedFDeriv_const_smul_apply' hh.contDiffAt]
  refine ⟨⟨(hG.contDiff.const_smul a).add (hH.contDiff.const_smul d), ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨CG, hCG⟩ := hG.bounded k hk
    obtain ⟨CH, hCH⟩ := hH.bounded k hk
    refine ⟨a * CG + d * CH, fun φ => ?_⟩
    rw [hderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hd]
    exact add_le_add (mul_le_mul_of_nonneg_left (hCG φ) ha)
      (mul_le_mul_of_nonneg_left (hCH φ) hd)
  · intro i φ
    have hhess : hessian (a • G + d • H) φ = a • hessian G φ + d • hessian H φ := by
      ext x y
      simp only [hessian, Matrix.of_apply, derivEntry, hderiv, add_apply,
        smul_apply, Matrix.add_apply, Matrix.smul_apply]
    have hP : P = a • P + d • P := by rw [← add_smul, had, one_smul]
    have havg : hessian (a • G + d • H) φ + P =
        a • (hessian G φ + P) + d • (hessian H φ + P) := by
      rw [hhess, smul_add, smul_add, add_add_add_comm, ← hP]
    rw [havg, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      L i = a * L i + d * L i := by rw [← add_mul, had, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hGb i φ) ha)
        (mul_le_mul_of_nonneg_left (hHb i φ) hd)

private theorem mix_remove_const {N : ℕ} [NeZero N] {G : TorusField N → ℝ} (a : ℝ)
    (h : HasBoundedHigherDerivs (fun φ => G φ + a)) :
    HasBoundedHigherDerivs G ∧ ∀ φ, hessian G φ = hessian (fun ψ => G ψ + a) φ := by
  have hg : ContDiff ℝ ∞ G := by
    simpa only [add_sub_cancel_right] using h.contDiff.sub (contDiff_const (c := a))
  have hd (k : ℕ) (hk : k ≠ 0) (φ : TorusField N) :
      iteratedFDeriv ℝ k G φ = iteratedFDeriv ℝ k (fun ψ => G ψ + a) φ := by
    have hs : ContDiff ℝ k G := hg.of_le (by exact_mod_cast le_top)
    rw [fun_iteratedFDeriv_add_apply hs.contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne hk, Pi.zero_apply, add_zero]
  refine ⟨⟨hg, fun k hk => ?_⟩, fun φ => ?_⟩
  · obtain ⟨C, hC⟩ := h.bounded k hk
    exact ⟨C, fun φ => hd k (by omega) φ ▸ hC φ⟩
  · ext x y
    exact congrArg (fun A => A fun i => Pi.single (![x, y] i) 1) (hd 2 (by decide) φ)

/-- Lemma 7.6 gives the uniform bound for the mixtures in lines 1228–1236 and 1258–1265. -/
public theorem mixtureCoercivity_of (h : Phi44.CoercivityWithMultiplier.Stmt) :
    Phi44.MixtureCoercivity.Stmt := by
  classical
  obtain ⟨c, hc, C, hC, h⟩ := h
  refine ⟨c, hc, ?_⟩
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [h] with c₀ h
  filter_upwards [h, hpos] with ϱ h hϱ
  filter_upwards [h, hpos] with κ h hκ
  filter_upwards [h, hpos] with δ h hδ
  filter_upwards [h] with Λ h
  filter_upwards [h] with ζ h
  have hr' : ∀ᶠ r' in 𝓝[>] (0 : ℝ), r' ∈ Set.Ioo 0 ϱ := Ioo_mem_nhdsGT hϱ
  filter_upwards [hr'] with ϱ' hϱ'
  filter_upwards [h ϱ' hϱ'] with b h
  filter_upwards [h, hpos] with ε₀ h hε
  intro θ hθ Λ' ς hb hbodd N' hN' hNeven m V hV
  let K : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from NeZero.pos b)
  have hθb : K.θ / (b : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    change θ ≤ (b : ℝ) ^ 2
    have ht := hθ.2
    nlinarith only [ht, hb₁, sq_nonneg ((b : ℝ) - 1)]
  let P := (blockAvg b N')ᵀ * blockAvg b N'
  let A := -laplacian (b * N') + ((b : ℝ) ^ 2)⁻¹ •
    (1 : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
  let ι := {ρ : TorusField (b * N') // IsMultiplier b c₀ ζ ρ} × TorusField (b * N')
  let L : ι → ℝ := fun i => c * (i.2 ⬝ᵥ (A *ᵥ i.2))
  let u : ι → TorusField (b * N') := fun i x => i.1.val x * i.2 x
  let v : ι → TorusField (b * N') := fun i x => i.2 x / i.1.val x
  obtain ⟨a, ha⟩ := hV
  have hcomponents : {G | IsMixtureComponent K b m (b * N') ε₀ G} ⊆
      {G | HasBoundedHigherDerivs G ∧ ∀ i φ, L i ≤ u i ⬝ᵥ ((hessian G φ + P) *ᵥ v i)} := by
    intro G hG
    obtain ⟨hG, hmat⟩ := mix_component hG hε.le hθb
    refine ⟨hG, fun i φ => ?_⟩
    obtain ⟨ν, hν, t, ht, S, D, w, hS, hconv, hbase, hsym, hw, hD, hhess⟩ := hmat φ
    have hcoer := (h hbodd N' hNeven m ν hν t ht S hS hconv hbase D w hsym hw hD).1
      i.1.val i.1.property i.2
    have hnon := mix_curvature_excess_nonneg (K := K) (mul_nonneg hκ.le hδ.le) hw hD i.2
    rw [hhess, add_right_comm S D P]
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hnon)).trans hcoer
  obtain ⟨hVa, hbound⟩ := convexHull_min hcomponents (mix_convex_bounds P L u v) ha
  obtain ⟨hV, hhess⟩ := mix_remove_const a hVa
  refine ⟨hV, fun ρ hρ φ f => ?_⟩
  rw [hhess]
  exact hbound (⟨ρ, hρ⟩, f) φ

end Phi44.Proofs
