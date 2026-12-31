module

public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Proofs.Stiff.Convexity.Derivatives
public import SigmaModel.Proofs.Stiff.Convexity.Blocks
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Algebra.Order.Chebyshev

/-!
# GradResponseFormula: strong convexity persists under a small change of the parameter
A potential made of a term with bounded joint jets and a quadratic form with continuous
entries stays strongly convex, with half the constant, for parameters near a strongly convex
one. Used to build the parameter family of P2:L2465 around one coarse field, for the
derivative formula of P2:L3141–3145. General lemmas, without hypotheses of the gradient part.
-/

public section

open Set Filter
open SigmaModel.ConditionalConvexity (fderiv2_comp_affine euclidHess_eq_fderiv2)
open scoped Topology

namespace SigmaModel.GradResponseFormula

/-- The jets of a slice are bounded by the joint jets. -/
theorem norm_slice_jet_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {F : A × B → ℝ} {U : Set A} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ)) {a : A} (ha : a ∈ U) (b : B) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => F (a, w)) b‖ ≤ ‖iteratedFDeriv ℝ n F (a, b)‖ := by
  let L : B →L[ℝ] A × B := ContinuousLinearMap.inr ℝ A B
  let h : A × B → ℝ := fun p => F ((a, 0) + p)
  let s : Set (A × B) := (fun p => (a, (0 : B)) + p) ⁻¹' (U ×ˢ univ)
  have hs : IsOpen s := (hU.prod isOpen_univ).preimage (continuous_const.add continuous_id)
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) h s :=
    hF.comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
  have hpre : L ⁻¹' s = univ := by
    refine eq_univ_of_forall fun w => ?_
    change (a, (0 : B)) + (0, w) ∈ U ×ˢ univ
    rw [Prod.mk_add_mk, add_zero, zero_add]
    exact ⟨ha, trivial⟩
  have hmem : L b ∈ s := by
    have : b ∈ L ⁻¹' s := by
      rw [hpre]
      trivial
    exact this
  have he := L.iteratedFDerivWithin_comp_right (i := n) (n := (⊤ : ℕ∞)) hh hs.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) hmem (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen n hs hmem] at he
  have hfun : (fun w => F (a, w)) = h ∘ L := by
    funext w
    change F (a, w) = F ((a, 0) + (0, w))
    rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [hfun, he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    simp [L, Prod.norm_def]
  have hj : iteratedFDeriv ℝ n h (L b) = iteratedFDeriv ℝ n F (a, b) := by
    change iteratedFDeriv ℝ n (fun p => F ((a, 0) + p)) (L b) = _
    rw [iteratedFDeriv_comp_add_left]
    congr 1
    change (a, (0 : B)) + (0, b) = _
    rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [hj]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL)

private theorem jets_of_temperate {κ : Type*} [Fintype κ] {f : (κ → ℝ) → ℝ}
    (hf : f.HasTemperateGrowth) : Bg.HasPolynomialJets f := by
  refine ⟨hf.1, fun n => ?_⟩
  obtain ⟨k, C, h⟩ := hf.2 n
  refine ⟨max C 0, k, le_max_right _ _, fun z => (h z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem hess_quad {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X →L[ℝ] ℝ) (z u v : X) :
    fderiv ℝ (fderiv ℝ (fun w => B w w)) z u v = B u v + B v u := by
  have hd : fderiv ℝ (fun w => B w w) = fun w => (B + B.flip) w := by
    funext w
    have h := (B.hasFDerivAt (x := w)).clm_apply (hasFDerivAt_id w)
    have hfd : fderiv ℝ (fun z => B z z) w =
        (B w).comp (ContinuousLinearMap.id ℝ X) + B.flip w := h.fderiv
    rw [hfd, ContinuousLinearMap.comp_id]
    rfl
  rw [hd]
  change fderiv ℝ (⇑(B + B.flip)) z u v = _
  rw [ContinuousLinearMap.fderiv]
  rfl

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] {d : ℕ}

local notation "P" => (κ → ℝ)
local notation "Z" => EuclidCoords ι d

/-- A potential with bounded joint jets plus a moving quadratic form has polynomial jets and,
near a strongly convex parameter, is strongly convex with half the constant. -/
theorem exists_ball_potential {U : Set P} (hU : IsOpen U) {θ₀ : P} (hθ : θ₀ ∈ U)
    {R : P → Z → ℝ} (hR : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry R) (U ×ˢ univ))
    (hbound : ∀ K : Set P, IsCompact K → K ⊆ U → ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ K, ∀ z, ‖iteratedFDeriv ℝ n (Function.uncurry R) (t, z)‖ ≤ C)
    (B : P → Z →L[ℝ] Z →L[ℝ] ℝ) (hB : ∀ v w, ContinuousOn (fun t => B t v w) U)
    (W : P → Z → ℝ) (hW : ∀ t ∈ U, W t = fun z => R t z + B t z z)
    {γ : ℝ} (hpot : EuclidPotential (W θ₀) γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball θ₀ ρ ⊆ U ∧
      ∀ t ∈ Metric.ball θ₀ ρ, EuclidPotential (W t) (γ/2) := by
  have hγ : 0 < γ := hpot.1
  have hRs (t : P) (ht : t ∈ U) : ContDiff ℝ (⊤ : ℕ∞) (R t) :=
    contDiffOn_univ.mp (hR.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun (_ : Z) _ => ⟨ht, trivial⟩))
  have hQt (t : P) : (fun z : Z => B t z z).HasTemperateGrowth :=
    (B t).bilinear_hasTemperateGrowth Function.HasTemperateGrowth.id'
      Function.HasTemperateGrowth.id'
  have hjets (t : P) (ht : t ∈ U) : Bg.HasPolynomialJets (W t) := by
    have h1 : Bg.HasPolynomialJets (R t) := by
      refine ⟨hRs t ht, fun n => ?_⟩
      obtain ⟨C, hC, hb⟩ := hbound {t} isCompact_singleton (singleton_subset_iff.mpr ht) n
      refine ⟨C, 0, hC, fun z => ?_⟩
      rw [pow_zero, mul_one]
      exact (norm_slice_jet_le hU hR ht z n).trans (hb t rfl z)
    rw [hW t ht]
    exact Bg.Homotopy.jets_add h1 (jets_of_temperate (hQt t))
  let e : EuclidCoord ι d → Z := fun a => Pi.single a 1
  have he (a : EuclidCoord ι d) : ‖e a‖ = 1 := by simp [e, Pi.norm_single]
  have hu (b : EuclidCoord ι d) : ‖((0 : P), e b)‖ = 1 := by
    rw [Prod.norm_mk, norm_zero, he, max_eq_right zero_le_one]
  let HQ : P → EuclidCoord ι d → EuclidCoord ι d → ℝ := fun t a c =>
    B t (e c) (e a) + B t (e a) (e c)
  let H := iteratedFDeriv ℝ 2 (Function.uncurry R)
  let m : EuclidCoord ι d → EuclidCoord ι d → Fin 2 → P × Z := fun a c =>
    ![(0, e c), (0, e a)]
  have hm (a c : EuclidCoord ι d) : ∏ i, ‖m a c i‖ = 1 := by
    rw [Fin.prod_univ_two]
    change ‖((0 : P), e c)‖ * ‖((0 : P), e a)‖ = 1
    rw [hu, hu, mul_one]
  have hHess (t : P) (ht : t ∈ U) (z : Z) (a c : EuclidCoord ι d) :
      euclidHess (W t) z a c = H (t, z) (m a c) + HQ t a c := by
    have hR2 : ContDiff ℝ 2 (R t) := (hRs t ht).of_le (WithTop.coe_le_coe.mpr le_top)
    have hQ2 : ContDiff ℝ 2 (fun z : Z => B t z z) :=
      (hQt t).1.of_le (WithTop.coe_le_coe.mpr le_top)
    have hsum : ContDiff ℝ 2 (fun z => R t z + B t z z) := hR2.add hQ2
    rw [hW t ht, euclidHess_eq_fderiv2 hsum]
    have h1 : fderiv ℝ (fderiv ℝ (fun z => R t z + B t z z)) z =
        fderiv ℝ (fderiv ℝ (R t)) z + fderiv ℝ (fderiv ℝ (fun z => B t z z)) z := by
      have hf : fderiv ℝ (fun z => R t z + B t z z) =
          fun z => fderiv ℝ (R t) z + fderiv ℝ (fun z => B t z z) z := by
        funext w
        exact fderiv_add (hR2.differentiable (by norm_num) w)
          (hQ2.differentiable (by norm_num) w)
      rw [hf]
      exact fderiv_add
        ((hR2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          one_ne_zero z)
        ((hQ2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
          one_ne_zero z)
    rw [h1, add_apply, add_apply, hess_quad]
    congr 1
    have hpt : (t, (0 : Z)) + (ContinuousLinearMap.inr ℝ P Z) z = (t, z) := by simp
    have hat : ContDiffAt ℝ 2 (Function.uncurry R) ((t, (0 : Z)) +
        (ContinuousLinearMap.inr ℝ P Z) z) := by
      rw [hpt]
      exact (hR.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have h2 := fderiv2_comp_affine (ContinuousLinearMap.inr ℝ P Z) (t, (0 : Z)) hat (e c) (e a)
    have hfun : (fun y => Function.uncurry R ((t, (0 : Z)) +
        (ContinuousLinearMap.inr ℝ P Z) y)) = R t := by
      funext y
      simp [Function.uncurry]
    rw [hfun, hpt] at h2
    rw [h2]
    change _ = iteratedFDeriv ℝ 2 (Function.uncurry R) (t, z) (m a c)
    rw [iteratedFDeriv_two_apply]
    rfl
  -- bounds of the joint second and third derivatives on a closed ball
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU θ₀ hθ
  have hr2 : 0 < r/2 := half_pos hr
  have hcl : Metric.closedBall θ₀ (r/2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  obtain ⟨C2, hC2, hb2⟩ := hbound _ (isCompact_closedBall _ _) hcl 2
  obtain ⟨C3, hC3, hb3⟩ := hbound _ (isCompact_closedBall _ _) hcl 3
  have hHn (p : P × Z) (hp : p.1 ∈ Metric.closedBall θ₀ (r/2)) : ‖H p‖ ≤ C2 :=
    hb2 p.1 hp p.2
  have hHlip (t : P) (ht : t ∈ Metric.closedBall θ₀ (r/2)) (z : Z) :
      ‖H (t, z) - H (θ₀, z)‖ ≤ C3 * ‖t - θ₀‖ := by
    have hs : Convex ℝ (Metric.closedBall θ₀ (r/2) ×ˢ (univ : Set Z)) :=
      (convex_closedBall _ _).prod convex_univ
    have h0 : θ₀ ∈ Metric.closedBall θ₀ (r/2) := Metric.mem_closedBall_self hr2.le
    have hsm (p : P × Z) (hp : p.1 ∈ Metric.closedBall θ₀ (r/2)) :
        ContDiffAt ℝ 3 (Function.uncurry R) p :=
      (hR.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hcl hp, trivial⟩)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hdiff : ∀ p ∈ Metric.closedBall θ₀ (r/2) ×ˢ (univ : Set Z),
        DifferentiableAt ℝ H p := fun p hp =>
      (hsm p hp.1).differentiableAt_iteratedFDeriv (by exact_mod_cast (by norm_num : 2 < 3))
    have hder : ∀ p ∈ Metric.closedBall θ₀ (r/2) ×ˢ (univ : Set Z),
        ‖fderiv ℝ H p‖ ≤ C3 := by
      intro p hp
      change ‖fderiv ℝ (iteratedFDeriv ℝ 2 (Function.uncurry R)) p‖ ≤ C3
      rw [norm_fderiv_iteratedFDeriv]
      exact hb3 p.1 hp.1 p.2
    have := hs.norm_image_sub_le_of_norm_fderiv_le hdiff hder
      (x := (θ₀, z)) ⟨h0, trivial⟩ (y := (t, z)) ⟨ht, trivial⟩
    have hn : ‖((t, z) : P × Z) - (θ₀, z)‖ = ‖t - θ₀‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    rwa [hn] at this
  -- persistence of strong convexity
  set N : ℝ := (Fintype.card (EuclidCoord ι d) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set ε : ℝ := γ / (4 * (N + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hev1 : ∀ᶠ t in 𝓝 θ₀, ∀ a c : EuclidCoord ι d, |HQ t a c - HQ θ₀ a c| < ε := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro c
    have hc : ContinuousAt (fun t => HQ t a c) θ₀ :=
      ((hB (e c) (e a)).add (hB (e a) (e c))).continuousAt (hU.mem_nhds hθ)
    have := hc.tendsto.eventually (Metric.ball_mem_nhds _ hε0)
    filter_upwards [this] with t ht
    rwa [Real.dist_eq] at ht
  have hev2 : ∀ᶠ t in 𝓝 θ₀, C3 * ‖t - θ₀‖ < ε := by
    have hc : ContinuousAt (fun t : P => C3 * ‖t - θ₀‖) θ₀ := by fun_prop
    exact hc.tendsto.eventually_lt_const (by simpa using hε0)
  have hev3 : ∀ᶠ t in 𝓝 θ₀, t ∈ Metric.ball θ₀ (r/2) := Metric.ball_mem_nhds _ hr2
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and (hev2.and hev3))
  have hsub : Metric.ball θ₀ ρ ⊆ U := fun t ht =>
    hcl (Metric.ball_subset_closedBall (hρb t ht).2.2)
  refine ⟨ρ, hρ, hsub, fun t ht => ?_⟩
  have htU : t ∈ U := hsub ht
  have htc : t ∈ Metric.closedBall θ₀ (r/2) := Metric.ball_subset_closedBall (hρb t ht).2.2
  have hentry (z : Z) (a c : EuclidCoord ι d) :
      |euclidHess (W t) z a c - euclidHess (W θ₀) z a c| ≤ 2 * ε := by
    rw [hHess t htU, hHess θ₀ hθ]
    have h1 : |H (t, z) (m a c) - H (θ₀, z) (m a c)| ≤ ε := by
      have h2 := (H (t, z) - H (θ₀, z)).le_opNorm (m a c)
      rw [hm, mul_one, Real.norm_eq_abs] at h2
      exact (h2.trans (hHlip t htc z)).trans (hρb t ht).2.1.le
    have h3 := ((hρb t ht).1 a c).le
    rw [show ∀ x y u v : ℝ, x + u - (y + v) = (x - y) + (u - v) from fun _ _ _ _ => by ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 h3).trans (two_mul ε).ge)
  refine ⟨half_pos hγ, hjets t htU, fun z v => ?_, ?_⟩
  · have h0 := hpot.2.2.1 z v
    have hcs : (∑ a, |v a|) ^ 2 ≤ N * ∑ a, v a ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |v a|)
      simpa only [sq_abs, Finset.card_univ] using this
    have herr : ∑ a, ∑ c, v a * euclidHess (W θ₀) z a c * v c - 2 * ε * (∑ a, |v a|) ^ 2 ≤
        ∑ a, ∑ c, v a * euclidHess (W t) z a c * v c := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have h2 : |v a * (euclidHess (W t) z a c - euclidHess (W θ₀) z a c) * v c| ≤
          2 * ε * (|v a| * |v c|) := by
        rw [abs_mul, abs_mul, mul_right_comm, mul_comm (2 * ε)]
        exact mul_le_mul_of_nonneg_left (hentry z a c) (by positivity)
      have h3 := (abs_le.1 h2).1
      nlinarith
    have hfin : 2 * ε * (∑ a, |v a|) ^ 2 ≤ γ/2 * ∑ a, v a ^ 2 := by
      have hs : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have hεN : 2 * ε * N ≤ γ/2 := by
        have h1 : ε * (4 * (N + 1)) = γ := by
          rw [hε]
          field_simp
        nlinarith [mul_nonneg hε0.le hN0]
      calc 2 * ε * (∑ a, |v a|) ^ 2 ≤ 2 * ε * (N * ∑ a, v a ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 2 * ε * N * ∑ a, v a ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hεN hs
    linarith
  · have hnn (a c : EuclidCoord ι d) : 0 ≤ C2 + (|HQ θ₀ a c| + ε) := by positivity
    refine ⟨∑ a : EuclidCoord ι d, ∑ c : EuclidCoord ι d, (C2 + (|HQ θ₀ a c| + ε)),
      fun z a c => ?_⟩
    have h1 : |euclidHess (W t) z a c| ≤ C2 + (|HQ θ₀ a c| + ε) := by
      rw [hHess t htU]
      have h2 := (H (t, z)).le_opNorm (m a c)
      rw [hm, mul_one, Real.norm_eq_abs] at h2
      refine (abs_add_le _ _).trans (add_le_add (h2.trans (hHn (t, z) htc)) ?_)
      have h3 := ((hρb t ht).1 a c).le
      have h4 := abs_sub_abs_le_abs_sub (HQ t a c) (HQ θ₀ a c)
      linarith
    refine h1.trans ?_
    exact (Finset.single_le_sum (f := fun c => C2 + (|HQ θ₀ a c| + ε))
      (fun c _ => hnn a c) (Finset.mem_univ c)).trans
        (Finset.single_le_sum (f := fun a => ∑ c, (C2 + (|HQ θ₀ a c| + ε)))
          (fun a _ => Finset.sum_nonneg fun c _ => hnn a c) (Finset.mem_univ a))

end SigmaModel.GradResponseFormula
