module

public import SigmaModel.Proofs.Spin.Rough.Gram
public import SigmaModel.Proofs.Spin.Rough.Kernel
import SigmaModel.Proofs.Loc.Near.FrozenMasks
public import SigmaModel.Proofs.Loc.Score.Chart
import Mathlib.Analysis.Calculus.SmoothSeries
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import Mathlib.Tactic.Ring

/-!
# The restored kinetic term for `SpinRoughAction`

L3267–L3273. Folding the root gives the convolution form on the torus. The discarded kernel
is tested only on pairs incident to the rotating site.
-/

public section

namespace SigmaModel.SpinRough

open ObsTorus ObsFold LocSiteSums LocNear

private def planeEquiv : Site 0 0 ≃ Lattice where
  toFun := toLattice
  invFun := toPlane
  left_inv x := by cases x; rfl
  right_inv := toLattice_toPlane

private theorem fold_vector {X Y U V : Type} [Fintype V] {n : ℕ}
    (l : U → X) (p : Y → V) (A : X → Y → ℝ)
    (ha : AbsBound A) (f : V → Amb n) (x : U) :
    (∑ y, foldKernel l p A x y • f y) = ∑' y, A (l x) y • f (p y) := by
  let F := fun y => A (l x) y • f (p y)
  have hs : Summable F := by
    apply ((ha.row (l x)).mul_right (∑ y, ‖f y‖)).of_norm_bounded
    intro y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ _)) (norm_nonneg _)
  let e := Equiv.sigmaFiberEquiv p
  have hσ := e.summable_iff.mpr hs
  calc
    _ = ∑ y, ∑' z : {z // p z = y}, F z := by
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold foldKernel
      calc
        _ = ∑' z : {z // p z = y}, A (l x) (z : Y) • f y := by
          simpa only [Function.comp_apply] using
            (((ha.row (l x)).of_norm.subtype (fun z => p z = y)).tsum_smul_const (f y)).symm
        _ = _ := tsum_congr fun z => by simp only [F, z.property]
    _ = ∑' z, F z := (tsum_fintype _).symm.trans (hσ.tsum_sigma.symm.trans (e.tsum_eq F))

section Kinetic

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

private theorem edge_action {ε : EdgeCoef} {κ : Lattice → ℝ} {K : StepGeometry}
    {i : ℕ} {c B : ℝ}
    (hε : ε = fun z μ ν => K.edge i (toPlane z) μ ν)
    (hr : ε.IsRoot κ K.c₀ c B) (hc : 0 ≤ c) (e : EdgeOf G) (q : Config G n) :
    let P := coarseSites T
    (∑ f, P.edges.fold P.edges (edgeKer ε) e f • T.diff q f) =
      K.apply i (bondDiff (T.extend q)) (T.liftBond e) := by
  intro P
  have hAbs := root_abs hr hc
  let d := fun f : EdgeOf Lattice => edgeKer ε (T.lift e.1, e.2) f • T.diff q (T.projEdge f)
  have hs : Summable d := by
    apply ((hAbs.row (T.lift e.1, e.2)).mul_right 2).of_norm_bounded
    intro f
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by simp; norm_num)) (norm_nonneg _)
  change (∑ f, foldKernel (fun x : EdgeOf G => (T.lift x.1, x.2)) T.projEdge
    (edgeKer ε) e f • T.diff q f) = _
  rw [fold_vector _ _ _ hAbs]
  change (∑' f, d f) = _
  rw [hs.tsum_prod, ← ((Equiv.addLeft (T.lift e.1)).trans (Equiv.refl _)).tsum_eq,
    ← planeEquiv.tsum_eq]
  unfold StepGeometry.apply
  refine tsum_congr fun y => ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change ε ((T.lift e.1 + toLattice y) - T.lift e.1) e.2 ν • _ = _
  rw [add_sub_cancel_left, hε]
  change K.edge i (toPlane (toLattice y)) e.2 ν • _ = _
  rw [show toPlane (toLattice y) = y from planeEquiv.left_inv y]
  rw [plane_chord]
  simp [Periods.projEdge, Periods.liftBond, toLattice_add, toLattice_toPlane, map_add,
    T.proj_lift, planeEquiv]

private theorem grad_action (q : Config G n) (e : EdgeOf G) :
    (∑ y, gradKer T.step e y • (q y : Amb n)) = T.diff q e := by
  classical
  simp [gradKer, sub_smul, ite_smul, Finset.sum_sub_distrib, Periods.diff, Periods.tip]

private theorem row_action {ε : EdgeCoef} {κ : Lattice → ℝ} {K : StepGeometry}
    {i : ℕ} {c B : ℝ} (hε : ε = fun z μ ν => K.edge i (toPlane z) μ ν)
    (hr : ε.IsRoot κ K.c₀ c B) (hc : 0 ≤ c) (q : Config G n) (r : RowOf G) :
    let P := coarseSites T
    let A := rowKer T.step K.c₀ (P.edges.fold P.edges (edgeKer ε))
    (∑ y, A r y • (q y : Amb n)) =
      if r.1 = 0 then √K.c₀ • T.diff q r.2
      else K.apply i (bondDiff (T.extend q)) (T.liftBond r.2) := by
  intro P A
  by_cases h : r.1 = 0
  · simp only [A, rowKer, h, ite_true, mul_smul, ← Finset.smul_sum, grad_action]
  · simp only [A, rowKer, h, ite_false, kerMul, tsum_fintype, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, grad_action]
    exact edge_action T hε hr hc r.2 q

@[expose] noncomputable def restoredKinetic (K : StepGeometry) (i : ℕ) (q : Config G n) : ℝ :=
  ∑ e : EdgeOf G, (K.c₀ * ‖T.diff q e‖ ^ 2 +
    ‖K.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2) / 2

theorem restored_energy_eq {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {K : StepGeometry} {i : ℕ} {B : ℝ} (hc₀ : 0 ≤ K.c₀)
    (hr : EdgeCoef.IsRoot (fun z μ ν => K.edge i (toPlane z) μ ν) κ K.c₀ F.rate B)
    (q : Config G n) :
    restoredKinetic T K i q =
      (∑ x, ∑' z, κ z * inner ℝ (q x : Amb n) (q (x + T.proj z) : Amb n)) / 2 := by
  classical
  let ε : EdgeCoef := fun z μ ν => K.edge i (toPlane z) μ ν
  let P := coarseSites T
  let A := rowKer T.step K.c₀ (P.edges.fold P.edges (edgeKer ε))
  have hg : kerMul (kerT A) A = foldKernel T.lift T.proj (convKer κ) :=
    folded_root_gram T hr F.rate_pos.le hc₀
  let H := fun r => ∑ y, A r y • (q y : Amb n)
  have hquad : (∑ r, ‖H r‖ ^ 2) =
      ∑ x, inner ℝ (q x : Amb n)
        (∑ y, foldKernel T.lift T.proj (convKer κ) x y • (q y : Amb n)) := by
    simp only [← hg, kerMul, kerT, tsum_fintype, Finset.sum_smul,
      H, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, ← Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (RowOf G)))]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [real_inner_comm (q z : Amb n) (q x : Amb n)]; ring
  have hconv (x : G) :
      (∑ y, foldKernel T.lift T.proj (convKer κ) x y • (q y : Amb n)) =
        ∑' z, κ z • (q (x + T.proj z) : Amb n) := by
    rw [fold_vector _ _ _ (conv_abs hκ), ← (Equiv.addLeft (T.lift x)).tsum_eq]
    exact tsum_congr fun z => by simp [convKer, map_add, T.proj_lift]
  have hinner (x : G) :
      inner ℝ (q x : Amb n) (∑' z, κ z • (q (x + T.proj z) : Amb n)) =
        ∑' z, κ z * inner ℝ (q x : Amb n) (q (x + T.proj z) : Amb n) := by
    let L := (innerSL ℝ (q x : Amb n))
    have hs : Summable (fun z => κ z • (q (x + T.proj z) : Amb n)) := by
      have h := (conv_abs hκ).row 0
      refine h.of_norm_bounded fun z => ?_
      simp [convKer, norm_smul, Real.norm_eq_abs]
    change L _ = _
    rw [L.map_tsum hs]
    exact tsum_congr fun z => by simp [L]
  simp_rw [hconv, hinner] at hquad
  rw [← hquad, Fintype.sum_prod_type]
  have hH (r : RowOf G) : H r = if r.1 = 0 then √K.c₀ • T.diff q r.2
      else K.apply i (bondDiff (T.extend q)) (T.liftBond r.2) :=
    row_action (n := n) T (ε := ε) rfl hr F.rate_pos.le q r
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))), Finset.sum_div]
  unfold restoredKinetic
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, hH, ite_true, ite_eq_right hne, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc₀]

@[expose] noncomputable def convEnergy (b : ℝ) (κ : Lattice → ℝ) (q : Config G n) : ℝ :=
  b / 2 * ∑ x, ∑' z, κ z * inner ℝ (q x : Amb n) (q (x + T.proj z) : Amb n)

@[expose] noncomputable def cutEnergy (b σ : ℝ) (κ : Lattice → ℝ) (q : Config G n) : ℝ :=
  b / 2 * ∑ x, ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z *
    inner ℝ (q x : Amb n) (q (x + T.proj z) : Amb n)

omit [Fintype G] in
private theorem conv_summable {κ : Lattice → ℝ} (hκ : Summable (fun z => |κ z|))
    (q : Config G n) (x : G) :
    Summable (fun z => κ z * inner ℝ (q x : Amb n) (q (x + T.proj z) : Amb n)) := by
  apply hκ.of_norm_bounded
  intro z
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  simpa using abs_real_inner_le_norm (q x : Amb n) (q (x + T.proj z) : Amb n)

private theorem conv_deriv {κ : Lattice → ℝ} (hκ : Summable (fun z => |κ z|))
    {b : ℝ} (hb : 0 ≤ b) (q : Config G n) (j : G) (A : Amb n →L[ℝ] Amb n)
    (hA : Bg.SpinSkew A) (hA₁ : ‖A‖ ≤ 1) :
    ∃ d, HasDerivAt (fun t => convEnergy T b κ (LocScore.siteCurve j A q t)) d 0 ∧
      |d| ≤ 2 * b * ∑' z, |κ z| := by
  classical
  let p := fun t => LocScore.siteCurve j A q t
  let v (t : ℝ) (x : G) := if x = j then A (p t x) else 0
  have hv (t : ℝ) (x : G) : HasDerivAt (fun s => (p s x : Amb n)) (v t x) t := by
    simp only [p, LocScore.siteCurve_apply j hA, v]
    split_ifs with hx
    · subst x
      exact Bg.hasDerivAt_rotationExp_apply A t (q j)
    · exact hasDerivAt_const _ _
  have hv₁ (t : ℝ) (x : G) : ‖v t x‖ ≤ 1 := by
    dsimp [v]
    split_ifs
    · exact (A.le_opNorm _).trans (by simpa using hA₁)
    · simp
  let f (z : Lattice) (t : ℝ) :=
    ∑ x, κ z * inner ℝ (p t x : Amb n) (p t (x + T.proj z) : Amb n)
  let f' (z : Lattice) (t : ℝ) := ∑ x, κ z *
    (inner ℝ (v t x) (p t (x + T.proj z) : Amb n) + inner ℝ (p t x : Amb n) (v t (x + T.proj z)))
  have hd (z : Lattice) (t : ℝ) : HasDerivAt (f z) (f' z t) t := by
    apply HasDerivAt.fun_sum
    intro x _
    simpa only [add_comm (inner ℝ (p t x : Amb n) (v t (x + T.proj z)))] using
      (HasDerivAt.inner ℝ (hv t x) (hv t (x + T.proj z))).const_mul (κ z)
  have hf' (z : Lattice) (t : ℝ) : ‖f' z t‖ ≤ 4 * |κ z| := by
    let S : Finset G := {j, j - T.proj z}
    let F (x : G) := κ z * (inner ℝ (v t x) (p t (x + T.proj z) : Amb n) +
      inner ℝ (p t x : Amb n) (v t (x + T.proj z)))
    have h (x : G) (hx : x ∉ S) : F x = 0 := by
      have h₁ : x ≠ j := fun h => hx (by simp [S, h])
      have h₂ : x + T.proj z ≠ j := fun h => hx (by simp [S, eq_sub_of_add_eq h])
      simp [F, v, h₁, h₂]
    change ‖∑ x, F x‖ ≤ _
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => h x hx)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, |κ z| * 2 := by
        apply Finset.sum_le_sum
        intro x _
        dsimp only [F]
        rw [norm_mul, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h₁ : |inner ℝ (v t x) (p t (x + T.proj z) : Amb n)| ≤ 1 := by
          exact (abs_real_inner_le_norm _ _).trans (by simpa using hv₁ t x)
        have h₂ : |inner ℝ (p t x : Amb n) (v t (x + T.proj z))| ≤ 1 := by
          exact (abs_real_inner_le_norm _ _).trans (by simpa using hv₁ t (x + T.proj z))
        refine (abs_add_le _ _).trans ?_
        linarith only [h₁, h₂]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hs : (S.card : ℝ) ≤ 2 := by
          exact_mod_cast (show S.card ≤ 2 from Finset.card_le_two)
        nlinarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (κ z))]
  have hf (t : ℝ) : Summable (fun z => f z t) :=
    summable_sum (fun x _ => conv_summable T hκ (p t) x)
  have hstd := hasDerivAt_tsum (hκ.mul_left 4) hd (fun z t => hf' z t) (hf 0) 0
  have he (t : ℝ) : convEnergy T b κ (p t) = b / 2 * ∑' z, f z t := by
    unfold convEnergy
    rw [Summable.tsum_finsetSum fun x _ => conv_summable T hκ (p t) x]
  refine ⟨b / 2 * ∑' z, f' z 0, (hstd.const_mul (b / 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall he), ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b / 2), ← Real.norm_eq_abs]
  have hs' := (hκ.mul_left 4).of_nonneg_of_le (fun z => norm_nonneg (f' z 0)) (fun z => hf' z 0)
  calc
    _ ≤ b / 2 * ∑' z, ‖f' z 0‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs')
      (by positivity)
    _ ≤ b / 2 * (∑' z, 4 * |κ z|) := mul_le_mul_of_nonneg_left
      (hs'.tsum_le_tsum (fun z => hf' z 0) (hκ.mul_left 4)) (by positivity)
    _ = _ := by rw [tsum_mul_left]; ring

theorem cut_energy_compare {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {b σ : ℝ} (hb : 0 ≤ b) (hσ : 1 ≤ σ) (q : Config G n)
    (x : G) (A : Amb n →L[ℝ] Amb n) (hA : Bg.SpinSkew A) (hA₁ : ‖A‖ ≤ 1) :
    let p := fun t => LocScore.siteCurve x A q t
    ∃ d e, HasDerivAt (fun t => convEnergy T b κ (p t)) d 0 ∧
      HasDerivAt (fun t => cutEnergy T b σ κ (p t)) e 0 ∧
      |e| ≤ 4 * b * F.upper ∧
      |d - e| ≤ 4 * b * F.upper * Real.exp (-F.rate * σ ^ 5) := by
  classical
  intro p
  let k := spinActionKernel σ κ
  let a := fun z => κ z - k z
  have hκs : Summable (fun z => |κ z|) := by
    simpa [convKer, Real.norm_eq_abs] using (conv_abs hκ).row 0
  obtain ⟨has, hsum⟩ := truncated_kernel_tail hκ hσ
  have hk : Summable (fun z => |k z|) := by
    refine summable_of_ne_finset_zero (s := spinActionSites σ) fun z hz => ?_
    have hz₀ : z ≠ 0 := fun h => hz (h ▸ mem_actionSites.mpr
      (by simp [euclNorm]; exact pow_nonneg (zero_le_one.trans hσ) _))
    simp [k, spinActionKernel, hz, hz₀]
  have hke (q : Config G n) : convEnergy T b k q = cutEnergy T b σ κ q := by
    unfold convEnergy cutEnergy
    congr 1
    refine Finset.sum_congr rfl fun j _ => tsum_eq_sum fun z hz => ?_
    have hz₀ : z ≠ 0 := fun h => hz (h ▸ mem_actionSites.mpr
      (by simp [euclNorm]; exact pow_nonneg (zero_le_one.trans hσ) _))
    simp [k, spinActionKernel, hz, hz₀]
  have hdifference (q : Config G n) : convEnergy T b κ q =
      convEnergy T b k q + convEnergy T b a q := by
    unfold convEnergy
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← (conv_summable T hk q j).tsum_add (conv_summable T has q j)]
    exact tsum_congr fun z => by change κ z * _ = k z * _ + (κ z - k z) * _; ring
  obtain ⟨e, he, heb⟩ := conv_deriv T hk hb q x A hA hA₁
  obtain ⟨d₀, hd₀, hdb⟩ := conv_deriv T has hb q x A hA hA₁
  have hd := (he.add hd₀).congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun t => hdifference (p t)))
  have hbound : (∑' z, |k z|) ≤ 2 * F.upper := by
    have h := form_weight hκ
    have hsumκ : (∑' z, |κ z|) ≤ F.upper :=
      (hκs.tsum_le_tsum (fun z => le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))) h.1).trans h.2
    have hk₁ : (∑' z, |k z|) ≤ 2 * ∑' z, |κ z| := by
      -- The diagonal is the negative of the sum of the retained off-diagonal terms.
      have hzero : (0 : Lattice) ∈ spinActionSites σ :=
        mem_actionSites.mpr (by simp [euclNorm]; exact pow_nonneg (zero_le_one.trans hσ) _)
      rw [tsum_eq_sum (s := spinActionSites σ) (fun z hz => by
        have hn : z ≠ 0 := fun e => hz (e ▸ hzero)
        simp [k, spinActionKernel, hz, hn])]
      rw [← Finset.sum_erase_add _ _ hzero]
      have heq (z) (hz : z ∈ (spinActionSites σ).erase 0) : k z = κ z := by
        simp [k, spinActionKernel, (Finset.mem_erase.mp hz).1, (Finset.mem_erase.mp hz).2]
      have hdiag : |k 0| ≤ ∑ z ∈ (spinActionSites σ).erase 0, |κ z| := by
        simp only [k, spinActionKernel, ite_true, abs_neg]
        exact Finset.abs_sum_le_sum_abs _ _
      rw [Finset.sum_congr rfl (fun z hz => congrArg abs (heq z hz))]
      exact (add_le_add_right hdiag _).trans (by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_left (hκs.sum_le_tsum _ (fun z _ => abs_nonneg _)) (by norm_num))
    exact hk₁.trans (by gcongr)
  have he' : HasDerivAt (fun t => cutEnergy T b σ κ (p t)) e 0 := by
    simpa only [hke] using he
  refine ⟨e + d₀, e, hd, he', ?_, ?_⟩
  · exact heb.trans (by linarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2 * b by positivity)])
  · rw [add_sub_cancel_left]
    exact hdb.trans ((mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * b by positivity)).trans_eq
      (by ring))

end Kinetic
end SigmaModel.SpinRough




