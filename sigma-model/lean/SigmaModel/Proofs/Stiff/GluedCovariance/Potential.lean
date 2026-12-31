module

public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Proofs.Stiff.GluedCovariance.Calculus
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# GluedCovariance: convex potentials with a block bound of the Hessian (P2:L2784–2798)

A bundle of the facts on a potential which `DiskCovariance` needs: temperate growth, uniform
convexity and a bound of each site block of the Hessian. It is closed under nonnegative
combinations (the mixtures of the four endpoints), under extension to further sites by a
quadratic term (one grid inside the common graph) and it contains the sums of site terms.
-/

public section

namespace SigmaModel.GluedCovariance

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Insertion of a vector at one site. -/
@[expose] noncomputable def siteIns (x : ι) : Amb d →L[ℝ] EuclidCoords ι d :=
  ContinuousLinearMap.pi fun c => if c.1 = x then EuclideanSpace.proj c.2 else 0

omit [Fintype ι] in
theorem siteIns_apply (x : ι) (v : Amb d) (c : ι × Fin d) :
    siteIns x v c = if c.1 = x then v c.2 else 0 := by
  rw [siteIns, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- The coordinates of one site. -/
@[expose] noncomputable def siteProj (x : ι) : EuclidCoords ι d →L[ℝ] Amb d :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))

omit [Fintype ι] in
private theorem siteProj_siteIns (x y : ι) (v : Amb d) :
    siteProj x (siteIns y v) = if x = y then v else 0 := by
  ext a
  change siteIns y v (x, a) = _
  rw [siteIns_apply]
  split_ifs <;> rfl

/-- Temperate growth, convexity of modulus `γ` and the bound `B` of the Hessian blocks. -/
structure BlockPotential (W : EuclidCoords ι d → ℝ) (γ : ℝ) (B : ι → ι → ℝ) : Prop where
  temperate : Function.HasTemperateGrowth W
  nonneg : ∀ x y, 0 ≤ B x y
  symm : ∀ x y, B x y = B y x
  convex : ∀ z v : EuclidCoords ι d, γ * (∑ a, v a ^ 2) ≤ fderiv ℝ (fderiv ℝ W) z v v
  block : ∀ (z : EuclidCoords ι d) (x y : ι) (v w : Amb d),
    |fderiv ℝ (fderiv ℝ W) z (siteIns y w) (siteIns x v)| ≤ B x y * ‖v‖ * ‖w‖

omit [DecidableEq ι] in
private theorem contDiff_two {W : EuclidCoords ι d → ℝ} (h : Function.HasTemperateGrowth W) :
    ContDiff ℝ 2 W :=
  h.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)

/-! ## The Hessian entries -/

theorem euclidHess_eq {W : EuclidCoords ι d → ℝ} (hW : ContDiff ℝ 2 W) (z : EuclidCoords ι d)
    (a c : EuclidCoord ι d) :
    euclidHess W z a c = fderiv ℝ (fderiv ℝ W) z (Pi.single c 1) (Pi.single a 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ W) z :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  change fderiv ℝ (fun y => fderiv ℝ W y (Pi.single a 1)) z (Pi.single c 1) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

private theorem form_sum (β : EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ)
    (v w : EuclidCoords ι d) :
    ∑ a, ∑ c, v a * β (Pi.single c 1) (Pi.single a 1) * w c = β w v := by
  have hsum : ∀ u : EuclidCoords ι d, u = ∑ a, u a • Pi.single a (1 : ℝ) := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    refine sum_congr rfl fun a _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [hsum v, hsum w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  ring

omit [Fintype ι] in
private theorem siteIns_eq_sum (y : ι) (w : Fin d → ℝ) :
    siteIns y (WithLp.toLp 2 w) = ∑ l, w l • (Pi.single (y, l) 1 : EuclidCoords ι d) := by
  funext c
  rcases c with ⟨x, k⟩
  rw [siteIns_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
  split_ifs with h
  · simp [h]
  · simp [h]

omit [Fintype ι] in
private theorem block_sum (β : EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ) (x y : ι)
    (v w : Fin d → ℝ) :
    ∑ k, ∑ l, v k * β (Pi.single (y, l) 1) (Pi.single (x, k) 1) * w l =
      β (siteIns y (WithLp.toLp 2 w)) (siteIns x (WithLp.toLp 2 v)) := by
  rw [siteIns_eq_sum, siteIns_eq_sum]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

/-! ## Passage to the Euclidean notions -/

theorem BlockPotential.of_euclid {W : EuclidCoords ι d → ℝ} {γ : ℝ} (hW : EuclidPotential W γ)
    {H : ι → ι → ℝ} (hH : ∀ x y, 0 ≤ H x y ∧ H x y = H y x)
    (hb : ∀ z x y (v w : Amb d),
      |∑ i, ∑ j, v i * euclidHess W z (x, i) (y, j) * w j| ≤ H x y * ‖v‖ * ‖w‖) :
    BlockPotential W γ H := by
  have ht : Function.HasTemperateGrowth W := by
    refine ⟨hW.2.1.1, fun r => ?_⟩
    obtain ⟨C, k, _, h⟩ := hW.2.1.2 r
    exact ⟨k, C, h⟩
  have h2 := contDiff_two ht
  refine ⟨ht, fun x y => (hH x y).1, fun x y => (hH x y).2, fun z v => ?_, fun z x y v w => ?_⟩
  · have h := hW.2.2.1 z v
    simp only [euclidHess_eq h2] at h
    rwa [form_sum] at h
  · have h := hb z x y v w
    simp only [euclidHess_eq h2] at h
    rwa [block_sum] at h

theorem BlockPotential.euclidPotential {W : EuclidCoords ι d → ℝ} {γ : ℝ} {B : ι → ι → ℝ}
    (h : BlockPotential W γ B) (hγ : 0 < γ) : EuclidPotential W γ := by
  have h2 := contDiff_two h.temperate
  have hjets : Bg.HasPolynomialJets W := by
    refine ⟨h.temperate.1, fun r => ?_⟩
    obtain ⟨k, C, hC⟩ := h.temperate.2 r
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    exact ⟨C, k, hC0, hC⟩
  refine ⟨hγ, hjets, fun z v => ?_, ∑ x, ∑ y, B x y, fun z a c => ?_⟩
  · simp only [euclidHess_eq h2]
    rw [form_sum]
    exact h.convex z v
  · have h1 : ∀ e : EuclidCoord ι d,
        (Pi.single e 1 : EuclidCoords ι d) = siteIns e.1 (EuclideanSpace.single e.2 1) := by
      intro e
      funext f
      rcases e with ⟨x, k⟩
      rcases f with ⟨y, l⟩
      rw [siteIns_apply]
      simp only [Pi.single_apply, Prod.mk.injEq, PiLp.single_apply]
      split_ifs <;> simp_all
    rw [euclidHess_eq h2, h1 a, h1 c]
    refine (h.block z a.1 c.1 _ _).trans ?_
    simp only [PiLp.norm_single, norm_one, mul_one]
    exact (single_le_sum (fun y _ => h.nonneg a.1 y) (mem_univ c.1)).trans
      (single_le_sum (f := fun x => ∑ y, B x y)
        (fun x _ => sum_nonneg fun y _ => h.nonneg x y) (mem_univ a.1))

theorem BlockPotential.euclidRange [PseudoMetricSpace ι] {W : EuclidCoords ι d → ℝ} {γ : ℝ}
    {B : ι → ι → ℝ} (h : BlockPotential W γ B) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hs : ∀ x, ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * B x y ≤ M) :
    EuclidRange W B a M := by
  have h2 := contDiff_two h.temperate
  refine ⟨ha, hM, fun x y => ⟨h.nonneg x y, h.symm x y⟩, fun z x y v w => ?_, hs⟩
  simp only [euclidHess_eq h2]
  rw [block_sum]
  exact h.block z x y _ _

/-! ## Nonnegative combinations -/

theorem BlockPotential.add {W V : EuclidCoords ι d → ℝ} {γ δ : ℝ} {B C : ι → ι → ℝ}
    (hW : BlockPotential W γ B) (hV : BlockPotential V δ C) :
    BlockPotential (fun z => W z + V z) (γ + δ) (fun x y => B x y + C x y) := by
  have hdW := (contDiff_two hW.temperate).differentiable (by simp)
  have hdV := (contDiff_two hV.temperate).differentiable (by simp)
  have hd2W := ((contDiff_two hW.temperate).fderiv_right (m := 1)
    (by norm_num)).differentiable (by simp)
  have hd2V := ((contDiff_two hV.temperate).fderiv_right (m := 1)
    (by norm_num)).differentiable (by simp)
  have e : ∀ z, fderiv ℝ (fderiv ℝ fun z => W z + V z) z =
      fderiv ℝ (fderiv ℝ W) z + fderiv ℝ (fderiv ℝ V) z := by
    intro z
    have e1 : (fderiv ℝ fun z => W z + V z) = fun z => fderiv ℝ W z + fderiv ℝ V z :=
      funext fun z => fderiv_fun_add (hdW z) (hdV z)
    rw [e1, fderiv_fun_add (hd2W z) (hd2V z)]
  refine ⟨hW.temperate.add hV.temperate, fun x y => add_nonneg (hW.nonneg x y) (hV.nonneg x y),
    fun x y => by rw [hW.symm, hV.symm], fun z v => ?_, fun z x y v w => ?_⟩
  · rw [e, _root_.add_apply, _root_.add_apply, add_mul]
    exact add_le_add (hW.convex z v) (hV.convex z v)
  · rw [e, _root_.add_apply, _root_.add_apply, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hW.block z x y v w) (hV.block z x y v w))

theorem BlockPotential.const_mul {W : EuclidCoords ι d → ℝ} {γ : ℝ} {B : ι → ι → ℝ}
    (hW : BlockPotential W γ B) {c : ℝ} (hc : 0 ≤ c) :
    BlockPotential (fun z => c * W z) (c * γ) (fun x y => c * B x y) := by
  have hdW := (contDiff_two hW.temperate).differentiable (by simp)
  have hd2W := ((contDiff_two hW.temperate).fderiv_right (m := 1)
    (by norm_num)).differentiable (by simp)
  have e : ∀ z, fderiv ℝ (fderiv ℝ fun z => c * W z) z = c • fderiv ℝ (fderiv ℝ W) z := by
    intro z
    have e1 : (fderiv ℝ fun z => c * W z) = fun z => c • fderiv ℝ W z :=
      funext fun z => fderiv_const_mul (hdW z) c
    rw [e1]
    exact fderiv_fun_const_smul (hd2W z) c
  refine ⟨(Function.HasTemperateGrowth.const c).mul hW.temperate,
    fun x y => mul_nonneg hc (hW.nonneg x y), fun x y => by rw [hW.symm],
    fun z v => ?_, fun z x y v w => ?_⟩
  · rw [e, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW.convex z v) hc
  · rw [e, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
      mul_assoc c, mul_assoc c]
    exact mul_le_mul_of_nonneg_left (hW.block z x y v w) hc

theorem BlockPotential.mono {W : EuclidCoords ι d → ℝ} {γ δ : ℝ} {B : ι → ι → ℝ}
    (hW : BlockPotential W γ B) (h : δ ≤ γ) : BlockPotential W δ B :=
  { hW with
    convex := fun z v => (mul_le_mul_of_nonneg_right h
      (sum_nonneg fun _ _ => sq_nonneg _)).trans (hW.convex z v) }

/-! ## Sums of site terms -/

/-- A sum of a convex site term with a bounded second derivative has only diagonal blocks. -/
theorem blockPotential_siteSum {φ : Amb d → ℝ} (ht : Function.HasTemperateGrowth φ)
    (hc : ConvexOn ℝ Set.univ φ) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ v, ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ K) :
    BlockPotential (fun z : EuclidCoords ι d => ∑ x, φ (siteProj x z)) 0
      (fun x y => if x = y then K else 0) := by
  have h2 : ContDiff ℝ 2 φ := ht.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hterm : ∀ x : ι, ContDiff ℝ 2 (fun z : EuclidCoords ι d => φ (siteProj x z)) :=
    fun x => h2.comp (siteProj x).contDiff
  have htemp : Function.HasTemperateGrowth
      (fun z : EuclidCoords ι d => ∑ x, φ (siteProj x z)) :=
    Function.HasTemperateGrowth.sum fun x _ => ht.comp (siteProj x).hasTemperateGrowth
  have e : ∀ z u w : EuclidCoords ι d,
      fderiv ℝ (fderiv ℝ fun z => ∑ x, φ (siteProj x z)) z u w =
        ∑ x, fderiv ℝ (fderiv ℝ φ) (siteProj x z) (siteProj x u) (siteProj x w) := by
    intro z u w
    have e1 : (fderiv ℝ fun z : EuclidCoords ι d => ∑ x, φ (siteProj x z)) =
        fun z => ∑ x, fderiv ℝ (fun z : EuclidCoords ι d => φ (siteProj x z)) z :=
      funext fun z => fderiv_fun_sum fun x _ => (hterm x).differentiable (by simp) z
    have hd : ∀ x : ι, DifferentiableAt ℝ
        (fderiv ℝ fun z : EuclidCoords ι d => φ (siteProj x z)) z := fun x =>
      ((hterm x).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
    rw [e1, fderiv_fun_sum fun x _ => hd x, _root_.sum_apply, _root_.sum_apply]
    exact sum_congr rfl fun x _ => fderiv2_comp_clm h2 (siteProj x) z u w
  refine ⟨htemp, fun x y => ?_, fun x y => ?_, fun z v => ?_, fun z x y v w => ?_⟩
  · split_ifs
    exacts [hK0, le_rfl]
  · simp only [eq_comm]
  · rw [zero_mul, e]
    exact sum_nonneg fun x _ => fderiv2_self_nonneg hc h2 _ _
  · rw [e, sum_eq_single x]
    · rw [siteProj_siteIns, siteProj_siteIns, ite_eq_left rfl]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, ite_eq_left hxy, ← Real.norm_eq_abs]
        refine ((fderiv ℝ (fderiv ℝ φ) (siteProj x z)).le_opNorm₂ w v).trans ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)) (norm_nonneg _)
      · rw [ite_eq_right hxy, ite_eq_right hxy, map_zero, _root_.zero_apply]
        simp
    · intro c _ hc'
      rw [siteProj_siteIns c x, ite_eq_right hc', map_zero]
    · simp

/-! ## Extension to further sites -/

section Extend

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The coordinates of the sites in the image of `j`. -/
@[expose] noncomputable def pullL (j : κ → ι) : EuclidCoords ι d →L[ℝ] EuclidCoords κ d :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (j c.1, c.2)

/-- The quadratic form of the sites outside the image of `j`. -/
private noncomputable def restForm (j : κ → ι) :
    EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ := by
  classical
  exact ∑ x : ι, if x ∈ Set.range j then 0 else
    ∑ a : Fin d, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin d => ℝ) (x, a)).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin d => ℝ) (x, a))

omit [DecidableEq κ] in
open scoped Classical in
private theorem restForm_apply (j : κ → ι) (u v : EuclidCoords ι d) :
    restForm j u v = ∑ x : ι, if x ∈ Set.range j then 0 else ∑ a : Fin d, u (x, a) * v (x, a) := by
  unfold restForm
  rw [_root_.sum_apply, _root_.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rfl
  · rw [_root_.sum_apply, _root_.sum_apply]
    rfl

/-- The potential on the sites of `ι` with the further sites in a unit quadratic well. -/
@[expose] noncomputable def extendPot (j : κ → ι) (W : EuclidCoords κ d → ℝ)
    (z : EuclidCoords ι d) : ℝ := by
  classical
  exact W (pullL j z) + ∑ x : ι, if x ∈ Set.range j then 0 else ‖euclidSite z x‖ ^ 2 / 2

/-- The blocks of the extended potential. -/
@[expose] noncomputable def extendKernel (j : κ → ι) (H : κ → κ → ℝ) (x y : ι) : ℝ := by
  classical
  exact (∑ k, ∑ l, if j k = x ∧ j l = y then H k l else 0) +
    (if x = y ∧ x ∉ Set.range j then 1 else 0)

omit [DecidableEq κ] in
private theorem extendPot_eq (j : κ → ι) (W : EuclidCoords κ d → ℝ) :
    extendPot j W = fun z => W (pullL j z) + restForm j z z / 2 := by
  classical
  funext z
  unfold extendPot
  congr 1
  rw [restForm_apply, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · simp
  · rw [EuclideanSpace.real_norm_sq_eq]
    simp only [euclidSite, sq]

omit [Fintype ι] in
private theorem pull_siteIns (j : κ → ι) (y : ι) (w : Amb d) :
    pullL j (siteIns y w) = ∑ l, if j l = y then siteIns l w else (0 : EuclidCoords κ d) := by
  funext c
  change siteIns y w (j c.1, c.2) = _
  rw [siteIns_apply, Finset.sum_apply]
  rw [sum_eq_single c.1]
  · split_ifs with h
    · rw [siteIns_apply, ite_eq_left rfl]
    · rfl
  · intro l _ hl
    split_ifs
    · rw [siteIns_apply, ite_eq_right (Ne.symm hl)]
    · rfl
  · simp

omit [DecidableEq κ] in
private theorem sum_split (j : κ → ι) (hj : Function.Injective j) (v : EuclidCoords ι d) :
    ∑ a, v a ^ 2 = ∑ c, pullL j v c ^ 2 + restForm j v v := by
  classical
  rw [restForm_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∑ k : κ, ∑ a : Fin d, pullL j v (k, a) ^ 2 =
      ∑ x : ι, if x ∈ Set.range j then ∑ a : Fin d, v (x, a) ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    have himg : univ.filter (fun x => x ∈ Set.range j) = univ.image j := by
      ext x
      simp
    rw [himg, sum_image hj.injOn]
    rfl
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Set.range j
  · simp [hx]
  · simp [hx, sq]

theorem BlockPotential.extend {W : EuclidCoords κ d → ℝ} {γ : ℝ} {H : κ → κ → ℝ}
    (hW : BlockPotential W γ H) (j : κ → ι) (hj : Function.Injective j) :
    BlockPotential (extendPot j W) (min γ 1) (extendKernel j H) := by
  classical
  rw [extendPot_eq]
  set β := restForm (d := d) j with hβ
  have hsym : ∀ u v, β u v = β v u := by
    intro u v
    rw [hβ, restForm_apply, restForm_apply]
    simp only [mul_comm]
  have hW2 := contDiff_two hW.temperate
  have hC : ContDiff ℝ 2 (fun z => W (pullL j z)) := hW2.comp (pullL j).contDiff
  have hq : ∀ z, HasFDerivAt (fun z => β z z / 2) (β z) z := by
    intro z
    have h := (β.hasFDerivAt (x := z)).clm_apply (hasFDerivAt_id z)
    have h' := h.const_mul (2 : ℝ)⁻¹
    have e : (fun z => β z z / 2) = fun y => (2 : ℝ)⁻¹ * (β y) (id y) := by
      funext y
      rw [id_eq, div_eq_inv_mul]
    rw [e]
    refine h'.congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.flip_apply, smul_eq_mul, hsym v z]
    ring
  have e1 : (fderiv ℝ fun z => W (pullL j z) + β z z / 2) =
      fun z => fderiv ℝ (fun z => W (pullL j z)) z + β z := by
    funext z
    exact ((hC.differentiable (by simp) z).hasFDerivAt.add (hq z)).fderiv
  have e2 : ∀ z u v, fderiv ℝ (fderiv ℝ fun z => W (pullL j z) + β z z / 2) z u v =
      fderiv ℝ (fderiv ℝ W) (pullL j z) (pullL j u) (pullL j v) + β u v := by
    intro z u v
    have hd : DifferentiableAt ℝ (fderiv ℝ fun z => W (pullL j z)) z :=
      (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
    rw [e1, fderiv_fun_add hd β.differentiableAt, β.fderiv, _root_.add_apply,
      _root_.add_apply]
    rw [fderiv2_comp_clm hW2 (pullL j)]
  have htemp : Function.HasTemperateGrowth (fun z => W (pullL j z) + β z z / 2) := by
    have h1 : Function.HasTemperateGrowth (fun z => W (pullL j z)) :=
      hW.temperate.comp (pullL j).hasTemperateGrowth
    have h2 : Function.HasTemperateGrowth (fun z => β z z / 2) := by
      have e : (fun z => β z z / 2) = fun z => restForm j z z / 2 := rfl
      have h3 : (fun z => β z z / 2) = fun z : EuclidCoords ι d =>
          ∑ x : ι, if x ∈ Set.range j then 0 else
            ∑ a : Fin d, z (x, a) * z (x, a) * (2 : ℝ)⁻¹ := by
        funext z
        rw [hβ, restForm_apply, Finset.sum_div]
        refine sum_congr rfl fun x _ => ?_
        split_ifs
        · simp
        · rw [Finset.sum_div]
          rfl
      rw [h3]
      refine Function.HasTemperateGrowth.sum fun x _ => ?_
      split_ifs
      · exact Function.HasTemperateGrowth.const 0
      · refine Function.HasTemperateGrowth.sum fun a _ => ?_
        have hp : Function.HasTemperateGrowth (fun z : EuclidCoords ι d => z (x, a)) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin d => ℝ)
            (x, a)).hasTemperateGrowth
        exact (hp.mul hp).mul (Function.HasTemperateGrowth.const _)
    exact h1.add h2
  have hnn : ∀ x y, 0 ≤ extendKernel j H x y := by
    intro x y
    refine add_nonneg (sum_nonneg fun k _ => sum_nonneg fun l _ => ?_) ?_
    · split_ifs
      exacts [hW.nonneg _ _, le_rfl]
    · split_ifs <;> norm_num
  refine ⟨htemp, hnn, fun x y => ?_, fun z v => ?_, fun z x y v w => ?_⟩
  · unfold extendKernel
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      rw [hW.symm]
      simp only [and_comm]
    · refine if_congr ?_ rfl rfl
      constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  · rw [e2, sum_split j hj v, mul_add]
    have h1 : 0 ≤ ∑ c, pullL j v c ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ β v v := by
      rw [hβ, restForm_apply]
      refine sum_nonneg fun x _ => ?_
      split_ifs
      exacts [le_rfl, sum_nonneg fun _ _ => mul_self_nonneg _]
    refine add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) h1).trans
      (hW.convex _ _)) ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h2).trans_eq (one_mul _)
  · rw [e2]
    have h1 : |fderiv ℝ (fderiv ℝ W) (pullL j z) (pullL j (siteIns y w))
        (pullL j (siteIns x v))| ≤
        (∑ k, ∑ l, if j k = x ∧ j l = y then H k l else 0) * ‖v‖ * ‖w‖ := by
      rw [pull_siteIns, pull_siteIns]
      simp only [map_sum, _root_.sum_apply]
      simp only [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      by_cases hk : j k = x
      · by_cases hl : j l = y
        · rw [ite_eq_left hk, ite_eq_left hl, ite_eq_left ⟨hk, hl⟩]
          exact hW.block _ k l v w
        · simp [hl]
      · simp [hk]
    have h2 : |β (siteIns y w) (siteIns x v)| ≤
        (if x = y ∧ x ∉ Set.range j then 1 else 0) * ‖v‖ * ‖w‖ := by
      have h3 : β (siteIns y w) (siteIns x v) =
          if x = y ∧ x ∉ Set.range j then inner ℝ v w else 0 := by
        rw [hβ, restForm_apply, sum_eq_single x]
        · by_cases hx : x ∈ Set.range j
          · simp [hx]
          · by_cases hxy : x = y
            · subst hxy
              rw [ite_eq_right hx, ite_eq_left ⟨rfl, hx⟩, PiLp.inner_apply]
              refine sum_congr rfl fun a _ => ?_
              simp [siteIns_apply]
            · simp [siteIns_apply, hxy]
        · intro c _ hc
          split_ifs
          · rfl
          · exact sum_eq_zero fun a _ => by simp [siteIns_apply, hc]
        · simp
      rw [h3]
      split_ifs
      · rw [one_mul]
        exact abs_real_inner_le_norm _ _
      · simp
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    unfold extendKernel
    ring

omit [DecidableEq κ] in
/-- The weighted moment of the extended blocks, when `j` does not increase distances. -/
theorem extendKernel_moment (j : κ → ι) (hj : Function.Injective j) {H : κ → κ → ℝ}
    (hH : ∀ x y, 0 ≤ H x y) (w : ι → ι → ℝ) (w' : κ → κ → ℝ) (hw : ∀ x, w x x = 0)
    (hle : ∀ k l, w (j k) (j l) ≤ w' k l) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ k, ∑ l, w' k l * H k l ≤ M) (x : ι) :
    ∑ y, w x y * extendKernel j H x y ≤ M := by
  classical
  by_cases hx : x ∈ Set.range j
  · obtain ⟨k, rfl⟩ := hx
    have h1 : ∀ y, extendKernel j H (j k) y = ∑ l, if j l = y then H k l else 0 := by
      intro y
      unfold extendKernel
      rw [ite_eq_right (fun h => h.2 ⟨k, rfl⟩), add_zero, sum_eq_single k]
      · simp
      · intro c _ hc
        exact sum_eq_zero fun l _ => ite_eq_right fun h => hc (hj h.1)
      · simp
    simp only [h1, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hle k l) (hH k l)).trans (hs k)
  · refine le_trans (le_of_eq (sum_eq_zero fun y _ => ?_)) hM
    by_cases hxy : x = y
    · rw [← hxy, hw, zero_mul]
    · unfold extendKernel
      rw [ite_eq_right (fun h => hxy h.1), add_zero]
      rw [sum_eq_zero fun k _ => sum_eq_zero fun l _ => ite_eq_right fun h => hx ⟨k, h.1⟩,
        mul_zero]

end Extend

end SigmaModel.GluedCovariance
