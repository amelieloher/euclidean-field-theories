module

public import Phi44.Proofs.S1011.Block.QuadratureKernel
import Phi44.Proofs.S1011.Block.GreenEquation
import Mathlib.Topology.Ultrafilter
import Mathlib.Data.ZMod.ValMinAbs

/-! # Identifying the infinite-volume covariance

The limiting Green function at line 3787 follows from the lattice equation
and the covariance decay bound. Compactness gives a coordinatewise limit
along an ultrafilter. The maximum principle determines that limit.
-/

noncomputable section

open Set Filter Phi44.Proofs.BlockGreen
open scoped Topology

namespace Phi44.Proofs.BlockCells

private theorem harmonic_nonpos {f : Field} (h : ∀ x, latticeLaplacian f x = 0)
    (hdecay : Tendsto f cofinite (𝓝 0)) (x : Site) : f x ≤ 0 := by
  by_contra! hpos
  let S := {y : Site | f x ≤ f y}
  have hf : S.Finite := by
    have he := hdecay.eventually (gt_mem_nhds hpos)
    exact (eventually_cofinite.mp he).subset fun _ hy => not_lt_of_ge hy
  have hxS : x ∈ S := by change f x ≤ f x; exact le_rfl
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image hf.toFinset f
    ⟨x, hf.mem_toFinset.mpr hxS⟩
  have hz' : f x ≤ f z := hf.mem_toFinset.mp hz
  have hbound (y : Site) : f y ≤ f z := by
    by_cases hy : y ∈ S
    · exact hmax y (hf.mem_toFinset.mpr hy)
    · exact (lt_of_not_ge hy).le.trans hz'
  have hstep {z' : Site} (he : f z' = f z) : f (z' + unitVec 0) = f z := by
    have hsum := h z'
    rw [latticeLaplacian] at hsum
    have hnonpos (i : Fin 4) (_ : i ∈ Finset.univ) :
        f (z' + unitVec i) + f (z' - unitVec i) - 2 * f z' ≤ 0 := by
      linarith only [hbound (z' + unitVec i), hbound (z' - unitVec i), he]
    have hi := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum 0 (Finset.mem_univ _)
    linarith only [hi, he, hbound (z' + unitVec 0), hbound (z' - unitVec 0)]
  let path (n : ℕ) : Site := z + n • unitVec 0
  have hpath (n : ℕ) : f (path n) = f z := by
    induction n with
    | zero => simp [path]
    | succ n ih =>
      have he : path (n + 1) = path n + unitVec 0 := by
        simp only [path, add_nsmul, one_nsmul, add_assoc]
      rw [he]
      exact hstep ih
  have hinj : Function.Injective path := by
    intro m n e
    have he := congrFun e (0 : Fin 4)
    have hm (j : ℕ) : path j 0 = z 0 + (j : ℤ) := by
      simp only [path, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, unitVec, Pi.single_eq_same, mul_one]
    rw [hm, hm, add_right_inj] at he
    exact_mod_cast he
  exact (infinite_range_of_injective hinj) (hf.subset (by
    rintro _ ⟨n, rfl⟩
    change f x ≤ f (path n)
    rw [hpath]
    exact hz'))

private theorem laplacian_sub (f g : Field) (x : Site) :
    latticeLaplacian (f - g) x = latticeLaplacian f x - latticeLaplacian g x := by
  simp only [latticeLaplacian, ← Finset.sum_sub_distrib, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem laplacian_smul (c : ℝ) (f : Field) (x : Site) :
    latticeLaplacian (c • f) x = c * latticeLaplacian f x := by
  simp only [latticeLaplacian, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Unit point mass at the origin of the lattice. -/
@[expose] public def blockPointMass (x : Site) : ℝ := if x = 0 then 1 else 0

private theorem green_equation (x : Site) :
    -latticeLaplacian smoothedGreen x = blockPointMass x + (64 : ℝ)⁻¹ * latticeLaplacian blockPointMass x := by
  have he : smoothedGreen = latticeGreen - (64 : ℝ)⁻¹ • blockPointMass := by
    ext y
    simp only [smoothedGreen, blockPointMass, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have hg : -latticeLaplacian latticeGreen x = blockPointMass x := block_latticeGreenFunction.2.1 x
  rw [he, laplacian_sub, laplacian_smul]
  linarith only [hg]

private theorem delta_tendsto_zero : Tendsto blockPointMass cofinite (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_cofinite_ne (0 : Site)] with x hx
    simp only [blockPointMass, ite_eq_right hx])

private theorem smoothedGreen_tendsto_zero : Tendsto smoothedGreen cofinite (𝓝 0) := by
  have ht := block_latticeGreenFunction.2.2.sub (delta_tendsto_zero.const_mul (64 : ℝ)⁻¹)
  simp only [mul_zero, sub_zero] at ht
  exact ht.congr (by intro x; simp [smoothedGreen, blockPointMass])

private theorem tendsto_laplacian {α : Type*} {l : Filter α} {F : α → Field} {f : Field}
    (h : Tendsto F l (𝓝 f)) (x : Site) :
    Tendsto (fun n => latticeLaplacian (F n) x) l (𝓝 (latticeLaplacian f x)) := by
  have hpoint (y : Site) := (continuous_apply y).continuousAt.tendsto.comp h
  exact tendsto_finsetSum _ (fun i _ =>
    ((hpoint (x + unitVec i)).add (hpoint (x - unitVec i))).sub ((hpoint x).const_mul 2))

/-- Uniformly bounded finite-volume columns with the limiting lattice equation and
the decay of line 3787 converge to the smoothed Green function. -/
public theorem blockColumn_tendsto_of_equation {F : ℕ → Field} {ν : ℕ → ℝ} {a C : ℝ}
    (ha : 0 < a) (hν : Tendsto ν atTop (𝓝 a)) (_hC : 0 < C)
    (hglobal : ∀ᶠ n in atTop, ∀ x, |F n x| ≤ C)
    (hdecay : ∀ x, ∀ᶠ n in atTop, |F n x| ≤ C / (1 + siteNorm x) ^ 2)
    (heq : ∀ x, Tendsto (fun n => ν n * (-latticeLaplacian (F n) x)) atTop
      (𝓝 (blockPointMass x + (64 : ℝ)⁻¹ * latticeLaplacian blockPointMass x))) :
    Tendsto F atTop (𝓝 (a⁻¹ • smoothedGreen)) := by
  let S := univ.pi (fun _ : Site => Icc (-C) C)
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ᶠ n in atTop, F n ∈ S :=
    hglobal.mono fun _ hn => mem_univ_pi.mpr fun x => abs_le.mp (hn x)
  refine hc.tendsto_nhds_of_unique_mapClusterPt hmem fun f _ hf => ?_
  obtain ⟨U, hU, hUf⟩ := mapClusterPt_iff_ultrafilter.mp hf
  have hb (x : Site) : |f x| ≤ C / (1 + siteNorm x) ^ 2 := by
    have ht := ((continuous_apply x).continuousAt.tendsto.comp hUf).abs
    exact le_of_tendsto ht ((hdecay x).filter_mono hU)
  have hzero : Tendsto f cofinite (𝓝 0) := by
    have hnorm : Tendsto (fun x => 1 + siteNorm x) cofinite atTop := by
      refine tendsto_atTop.2 fun r => ?_
      filter_upwards [tendsto_atTop.1 block_siteNorm_tendsto_cofinite (r - 1)] with x hx
      linarith only [hx]
    have ht := ((tendsto_inv_atTop_zero.comp hnorm).pow 2).const_mul C
    rw [zero_pow two_ne_zero, mul_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x => ?_)
    simpa only [Function.comp_apply, div_eq_mul_inv, inv_pow] using hb x
  have hs : Tendsto (a⁻¹ • smoothedGreen) cofinite (𝓝 0) := by
    change Tendsto (fun x => a⁻¹ * smoothedGreen x) cofinite (𝓝 0)
    simpa only [mul_zero] using smoothedGreen_tendsto_zero.const_mul a⁻¹
  let w := f - a⁻¹ • smoothedGreen
  have hw : Tendsto w cofinite (𝓝 0) := by
    change Tendsto (fun x => f x - (a⁻¹ • smoothedGreen) x) cofinite (𝓝 0)
    simpa only [sub_zero] using hzero.sub hs
  have hL (x : Site) : latticeLaplacian w x = 0 := by
    have he' := tendsto_nhds_unique ((hν.mono_left hU).mul (tendsto_laplacian hUf x).neg)
      ((heq x).mono_left hU)
    rw [← green_equation] at he'
    change latticeLaplacian (f - a⁻¹ • smoothedGreen) x = 0
    rw [laplacian_sub, laplacian_smul]
    apply (mul_left_cancel₀ ha.ne')
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_zero]
    linarith only [he']
  ext x
  have hu := harmonic_nonpos hL hw x
  have hv : Tendsto ((-1 : ℝ) • w) cofinite (𝓝 0) := by
    change Tendsto (fun x => (-1 : ℝ) * w x) cofinite (𝓝 0)
    simpa only [mul_zero] using hw.const_mul (-1)
  have hd := harmonic_nonpos (f := (-1 : ℝ) • w) (fun y => by rw [laplacian_smul, hL, mul_zero]) hv x
  change w x ≤ 0 at hu
  change (-1 : ℝ) * w x ≤ 0 at hd
  change f x - a⁻¹ * smoothedGreen x ≤ 0 at hu
  change (-1 : ℝ) * (f x - a⁻¹ * smoothedGreen x) ≤ 0 at hd
  change f x = a⁻¹ * smoothedGreen x
  linarith only [hu, hd]

end Phi44.Proofs.BlockCells
