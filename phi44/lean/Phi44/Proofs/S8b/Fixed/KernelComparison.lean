module

public import Phi44.Proofs.S8b.Fixed.PrecisionSymbol
public import Phi44.Proofs.S8b.Fixed.FourierFactors
import Phi44.Proofs.S7.RefZ4Kernels.Torus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform comparison of the precision kernel and its parameter
derivatives from the smooth cleared symbol at a fixed level. -/

open Finset Filter Set Matrix
open scoped ContDiff Topology Matrix

namespace Phi44.Proofs.Fixed

private abbrev Params := ℝ × ℝ
private abbrev Momentum := Fin 4 → ℝ
private abbrev Box : Set Params := Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc 0 1
private abbrev OpenBox : Set Params := Set.Ioo (1 / 2 : ℝ) 2 ×ˢ Set.Ioo 0 1

/-- Successive derivatives along fixed directions in the reference parameters. -/
@[expose] public noncomputable def parameterJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) : List E → E → ℝ
  | [] => F
  | v :: ds => fun p => fderiv ℝ (parameterJet F ds) p v

private theorem parameterJet_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p : E} (h : ContDiffAt ℝ ∞ F p) (ds : List E) :
    ContDiffAt ℝ ∞ (parameterJet F ds) p := by
  induction ds with
  | nil => exact h
  | cons v ds ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem parameterJet_symbol_bound {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) (ds : List (Params × Momentum)) :
    ∃ C > (0 : ℝ), ∀ p ∈ Box, ∀ p' ∈ Box, ∀ q ∈ momentumBox,
      |parameterJet (precisionSymbol b m) ds (p', q) - parameterJet (precisionSymbol b m) ds (p, q)| ≤
        C * ‖p' - p‖ := by
  let G := parameterJet (precisionSymbol b m) ds
  have hs (p : Params × Momentum) (hp : p ∈ Box ×ˢ momentumBox) : ContDiffAt ℝ ∞ G p :=
    parameterJet_smooth (precisionSymbol_smooth hb ho m hp.1.1 hp.1.2 hp.2) ds
  have hcomp : IsCompact (Box ×ˢ momentumBox) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (f := fderiv ℝ G)
    (fun p hp => ((hs p hp).continuousAt_fderiv (by simp)).continuousWithinAt)
  have hc : Convex ℝ (Box ×ˢ momentumBox) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_pi (fun _ _ => convex_Icc _ _))
  refine ⟨|C| + 1, by positivity, fun p hp p' hp' q hq => ?_⟩
  have hh := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => ((hs x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    hC (show (p, q) ∈ Box ×ˢ momentumBox from ⟨hp, hq⟩)
    (show (p', q) ∈ Box ×ˢ momentumBox from ⟨hp', hq⟩)
  have he : ‖(p', q) - (p, q)‖ = ‖p' - p‖ := by simp [Prod.norm_def]
  rw [Real.norm_eq_abs, he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))

private noncomputable def phaseWeight {N : ℕ} [NeZero N] (x y j : TorusSite N) : ℝ :=
  Real.cos (momentumDot (torusMomentum j) (torusLift x - torusLift y))

private theorem invEntry_real {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    (x y : TorusSite N) (p : Params) (hp : p ∈ OpenBox) :
    (refCov b m N p.1 p.2)⁻¹ x y = (N : ℝ)⁻¹ ^ 4 *
      ∑ j : TorusSite N, precisionSymbol b m (p, centeredMomentum j) * phaseWeight x y j := by
  have he := congrArg Complex.re (RefZ4Fourier.invEntry ha hb ho hN m (Ioo_subset_Icc_self hp.1) hp.2.1 x y)
  have hcast : ((N : ℂ) ^ 4)⁻¹ = (((N : ℝ)⁻¹ ^ 4 : ℝ) : ℂ) := by push_cast; rw [inv_pow]
  rw [hcast] at he
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum, RefZ4Fourier.phase,
    Complex.exp_ofReal_mul_I_re] at he
  simp_rw [refSymbol_centered ho, precisionSymbol_inv m (by linarith only [hp.1.1]) hp.2.1] at he
  exact he

private theorem invEntry_jet {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    (x y : TorusSite N) (ds : List Params) (p : Params) (hp : p ∈ OpenBox) :
    parameterJet (fun z : Params => (refCov b m N z.1 z.2)⁻¹ x y) ds p = (N : ℝ)⁻¹ ^ 4 *
      ∑ j : TorusSite N, parameterJet (precisionSymbol b m) (ds.map fun v => (v, 0))
        (p, centeredMomentum j) * phaseWeight x y j := by
  induction ds generalizing p with
  | nil => exact invEntry_real ha hb ho hN m x y p hp
  | cons v ds ih =>
    let G := parameterJet (precisionSymbol b m) (ds.map fun v => (v, (0 : Momentum)))
    let R (z : Params) := (N : ℝ)⁻¹ ^ 4 *
      ∑ j : TorusSite N, G (z, centeredMomentum j) * phaseWeight x y j
    have hneigh : OpenBox ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp
    have he : parameterJet (fun z : Params => (refCov b m N z.1 z.2)⁻¹ x y) ds =ᶠ[𝓝 p] R :=
      Filter.mem_of_superset hneigh fun z hz => ih z hz
    change fderiv ℝ (parameterJet (fun z : Params => (refCov b m N z.1 z.2)⁻¹ x y) ds) p v = _
    rw [he.fderiv_eq]
    let L : Params →L[ℝ] (Params × Momentum) := ContinuousLinearMap.inl ℝ _ _
    have hL (j : TorusSite N) : HasFDerivAt (fun z : Params => (z, centeredMomentum j)) L p := by
      simpa only [L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
        (L.hasFDerivAt (x := p)).add_const (0, centeredMomentum j)
    have hD (j : TorusSite N) :
        HasFDerivAt (fun z : Params => G (z, centeredMomentum j) * phaseWeight x y j)
          ((phaseWeight x y j) • (fderiv ℝ G (p, centeredMomentum j)).comp L) p := by
      have hh := parameterJet_smooth (precisionSymbol_smooth hb ho m (Ioo_subset_Icc_self hp.1)
        (Ioo_subset_Icc_self hp.2) (centeredMomentum_mem j))
        (ds.map fun v => (v, (0 : Momentum)))
      exact (((hh.differentiableAt (by simp)).hasFDerivAt.comp p (hL j)).mul_const _)
    have hR := (HasFDerivAt.fun_sum (u := univ) (fun j _ => hD j)).const_mul ((N : ℝ)⁻¹ ^ 4)
    change fderiv ℝ R p v = _
    rw [hR.fderiv]
    simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      L, ContinuousLinearMap.inl_apply, List.map_cons, parameterJet, G]
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _

/-- Entrywise Lipschitz control of every fixed precision jet. The constant
uses the level but is uniform in the torus side. -/
public theorem precision_jet_move {b : ℕ} [NeZero b] (ha : GaussianReference.alias.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) (ds : List (ℝ × ℝ)) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N →
    ∀ x y : TorusSite N, ∀ p p' : ℝ × ℝ, p ∈ Set.Ioo (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) 1 →
    p' ∈ Set.Ioo (1 / 2 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) 1 →
      |parameterJet (fun z : ℝ × ℝ => (refCov b m N z.1 z.2)⁻¹ x y) ds p' -
        parameterJet (fun z : ℝ × ℝ => (refCov b m N z.1 z.2)⁻¹ x y) ds p| ≤ C * ‖p' - p‖ := by
  obtain ⟨C, hC, hbound⟩ := parameterJet_symbol_bound hb ho m (ds.map fun v => (v, (0 : Momentum)))
  refine ⟨C, hC, ?_⟩
  intro N _ hN x y p p' hp hp'
  let G := parameterJet (precisionSymbol b m) (ds.map fun v => (v, (0 : Momentum)))
  let P (j : TorusSite N) := G (p', centeredMomentum j) - G (p, centeredMomentum j)
  rw [invEntry_jet ha hb ho hN m x y ds p' hp', invEntry_jet ha hb ho hN m x y ds p hp,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← sum_sub_distrib]
  simp_rw [← sub_mul]
  change (N : ℝ)⁻¹ ^ 4 * |∑ j, P j * phaseWeight x y j| ≤ _
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 4 * ∑ _ : TorusSite N, C * ‖p' - p‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (hbound p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
          p' ⟨Ioo_subset_Icc_self hp'.1, Ioo_subset_Icc_self hp'.2⟩ _ (centeredMomentum_mem j))
    _ = _ := by
      have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      simp only [TorusSite, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, nsmul_eq_mul, Nat.cast_pow]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]

end Phi44.Proofs.Fixed
