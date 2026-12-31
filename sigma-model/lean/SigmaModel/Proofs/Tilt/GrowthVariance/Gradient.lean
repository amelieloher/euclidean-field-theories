module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Test
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The site gradient of the test function of TiltGrowthVariance, P2:L5508–5509

The squared spin gradient at a site is bounded by the squared differences in the block of the
site and by the squared differences on the bonds at the site.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Grad

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ}

/-- The neighbours of a site. -/
@[expose] noncomputable def nbrs {R : ℕ} [NeZero R] (x : Site R R) : Finset (Site R R) :=
  Finset.univ.filter fun a => siteDist x a = 1

theorem card_nbrs_le {R : ℕ} [NeZero R] (x : Site R R) : (nbrs x).card ≤ 8 := by
  obtain ⟨_, h⟩ := Tools.graphShell_card_le (Periods.square R R) x 1
  have he (a : Site R R) : (Periods.square R R).graphDist x a = siteDist x a :=
    SquareTorus.graphDist_eq x a
  simp only [he] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h

theorem weight_nbr_le {R : ℕ} [NeZero R] (x y a : Site R R) (ha : a ∈ nbrs y) :
    weight x a ≤ 32 * weight x y := by
  have hd : siteDist y a = 1 := (Finset.mem_filter.mp ha).2
  have h1 := Bg.PathGeometry.dist_triangle x a y
  rw [Bg.PathGeometry.dist_comm a y, hd] at h1
  have h2 : (siteDist x y : ℝ) ≤ siteDist x a + 1 := by exact_mod_cast h1
  rw [weight_eq_inv, weight_eq_inv, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h3 : (1 + (siteDist x y : ℝ)) ≤ 2 * (1 + (siteDist x a : ℝ)) := by
    have := Nat.cast_nonneg (α := ℝ) (siteDist x a)
    linarith
  refine (pow_le_pow_left₀ (by positivity) h3 5).trans_eq ?_
  ring

/-- Rearrangement of the derivative of the edge cost at one site. -/
private theorem sum_edge_single {R : ℕ} [NeZero R] (w : Site R R → ℝ)
    (u : Site R R → Amb n) (x0 : Site R R) (h : Amb n) :
    ∑ z, w z * ∑ a, (if siteDist z a = 1 then
        2 * inner ℝ (u a - u z)
          ((Pi.single x0 h : Site R R → Amb n) a - (Pi.single x0 h : Site R R → Amb n) z)
        else 0) =
      2 * ∑ a ∈ nbrs x0, (w a + w x0) * inner ℝ (u x0 - u a) h := by
  have h1 : ∀ z a, (if siteDist z a = 1 then
        2 * inner ℝ (u a - u z)
          ((Pi.single x0 h : Site R R → Amb n) a - (Pi.single x0 h : Site R R → Amb n) z)
        else 0) =
      (if a = x0 then (if siteDist z x0 = 1 then 2 * inner ℝ (u x0 - u z) h else 0) else 0) -
      (if z = x0 then (if siteDist x0 a = 1 then 2 * inner ℝ (u a - u x0) h else 0) else 0) := by
    intro z a
    by_cases ha : a = x0 <;> by_cases hz : z = x0
    · subst ha hz
      simp
    · subst ha
      simp [hz]
    · subst hz
      simp only [Pi.single_eq_of_ne ha, Pi.single_eq_same, ha, ite_false, ite_true, zero_sub,
        inner_neg_right, mul_neg]
      split <;> simp
    · simp [ha, hz]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_sub]
  have h2 : ∑ z, w z * ∑ a : Site R R,
      (if z = x0 then (if siteDist x0 a = 1 then 2 * inner ℝ (u a - u x0) h else 0) else 0) =
      w x0 * ∑ a, if siteDist x0 a = 1 then 2 * inner ℝ (u a - u x0) h else 0 := by
    have e : ∀ z, (∑ a : Site R R,
        (if z = x0 then (if siteDist x0 a = 1 then 2 * inner ℝ (u a - u x0) h else 0) else 0)) =
        if z = x0 then
          ∑ a, (if siteDist x0 a = 1 then 2 * inner ℝ (u a - u x0) h else 0) else 0 := by
      intro z
      split <;> simp
    simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h2]
  simp only [nbrs, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Bg.PathGeometry.dist_comm a x0]
  split
  · have e : inner ℝ (u a - u x0) h = -inner ℝ (u x0 - u a) h := by
      rw [← inner_neg_left, neg_sub]
    rw [e]
    ring
  · ring

private theorem hasDerivAt_hat {e h : Amb n} (he : ‖e‖ = 1) (hh : inner ℝ e h = 0) :
    HasDerivAt (fun t : ℝ => hat (e + t • h)) h 0 := by
  have hv : HasDerivAt (fun t : ℝ => e + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add e
  have hs : HasDerivAt (fun t : ℝ => ‖e + t • h‖ ^ 2) 0 0 := by
    have := hv.norm_sq
    simpa [hh] using this
  have hn : HasDerivAt (fun t : ℝ => ‖e + t • h‖) 0 0 := by
    have := hs.sqrt (by simp [he])
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hi : HasDerivAt (fun t : ℝ => ‖e + t • h‖⁻¹) 0 0 := by
    have := hn.inv (by simp [he])
    simpa [Pi.inv_def] using this
  have := hi.smul hv
  simpa [he, hat, Pi.smul_def'] using this

/-- The derivative of the ambient test along a curve. -/
private theorem hasDerivAt_ambTest (lam : ℝ) (x : g.X) {c : ℝ → g.X → Amb n}
    {u η : g.X → Amb n} (hc : ∀ z, HasDerivAt (fun t => c t z) (η z) 0) (h0 : c 0 = u)
    (hm : ambMean g φ (g.index x) u ≠ 0) :
    HasDerivAt (fun t => ambTest g φ lam x (c t))
      (-(inner ℝ (ambMean g φ (g.index x) u) (∑ z, g.Q φ (g.index x) z • η z) /
          ‖ambMean g φ (g.index x) u‖ ^ 2) +
        lam * ∑ z, weight x z * ∑ a, (if siteDist z a = 1 then
          2 * inner ℝ (u a - u z) (η a - η z) else 0)) 0 := by
  have hu : ∀ z, c 0 z = u z := fun z => congrFun h0 z
  have hM : HasDerivAt (fun t => ambMean g φ (g.index x) (c t))
      (∑ z, g.Q φ (g.index x) z • η z) 0 := by
    unfold ambMean
    exact HasDerivAt.fun_sum fun z _ => (hc z).fun_const_smul _
  have hM0 : ambMean g φ (g.index x) (c 0) = ambMean g φ (g.index x) u := by rw [h0]
  have hL : HasDerivAt (fun t => -Real.log ‖ambMean g φ (g.index x) (c t)‖)
      (-(inner ℝ (ambMean g φ (g.index x) u) (∑ z, g.Q φ (g.index x) z • η z) /
          ‖ambMean g φ (g.index x) u‖ ^ 2)) 0 := by
    have h1 := (hM.norm_sq.log (by rw [hM0]; positivity)).div_const 2
    have e : (fun t => Real.log (‖ambMean g φ (g.index x) (c t)‖ ^ 2) / 2) =
        fun t => Real.log ‖ambMean g φ (g.index x) (c t)‖ := by
      funext t
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, hM0] at h1
    exact h1.neg.congr_deriv (by ring)
  have hC : HasDerivAt (fun t => ambCost g x (c t))
      (∑ z, weight x z * ∑ a, (if siteDist z a = 1 then
          2 * inner ℝ (u a - u z) (η a - η z) else 0)) 0 := by
    unfold ambCost
    refine HasDerivAt.fun_sum fun z _ => HasDerivAt.const_mul _
      (HasDerivAt.fun_sum fun a _ => ?_)
    split
    · have := ((hc a).fun_sub (hc z)).norm_sq
      simpa only [hu] using this
    · exact hasDerivAt_const _ _
  exact hL.add (hC.const_mul lam)

/-- The vector which represents the tangential derivative at one site. -/
private noncomputable def gradVec (φ : ℝ → ℝ) (lam : ℝ) (x : g.X) (u : g.X → Amb n) (x0 : g.X) :
    Amb n :=
  (-(g.Q φ (g.index x) x0 / ‖ambMean g φ (g.index x) u‖ ^ 2)) • ambMean g φ (g.index x) u +
    (2 * lam) • ∑ a ∈ nbrs x0, (weight x a + weight x x0) • (u x0 - u a)

private theorem derivative_test_single (h : Legal10 g φ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτL : τ * (4 * g.L) ≤ 1) (lam : ℝ) (x : g.X) (q : Config g.X n) (hq : q ∈ chart τ)
    (x0 : g.X) (v : Amb n) (hv : inner ℝ (q x0 : Amb n) v = 0) :
    derivative (test g φ lam x) q (Pi.single x0 v) =
      inner ℝ (gradVec φ lam x (fun z => (q z : Amb n)) x0) v := by
  set u : g.X → Amb n := fun z => (q z : Amb n) with hudef
  set η : g.X → Amb n := Pi.single x0 v with hη
  have hu1 : ∀ z, ‖u z‖ = 1 := fun z => by simp [u]
  have hη0 : ∀ z, inner ℝ (u z) (η z) = 0 := by
    intro z
    by_cases hz : z = x0
    · subst hz
      simpa [hη] using hv
    · simp [hη, hz]
  have hm : ambMean g φ (g.index x) u ≠ 0 := by
    refine norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ?_)
    exact half_le_ambMean h hτ hτL q hq (g.index x)
  have hmem : u ∈ ambientChart (chart τ) := CompactLocalCentres.ambientChart_coe _ q hq
  have hdiff : DifferentiableAt ℝ (normalizedExtension (test g φ lam x)) u :=
    ((contDiffOn_test h hτ hτL lam x).contDiffAt
      ((CompactLocalCentres.isOpen_ambientChart _
        (CompactLocalCentres.isOpen_chart τ)).mem_nhds hmem)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t : ℝ => normalizedExtension (test g φ lam x) (u + t • η))
      (fderiv ℝ (normalizedExtension (test g φ lam x)) u η) 0 :=
    hdiff.hasFDerivAt.hasLineDerivAt η
  set c : ℝ → g.X → Amb n := fun t z => hat (u z + t • η z) with hcdef
  have hc : ∀ z, HasDerivAt (fun t => c t z) (η z) 0 := fun z =>
    hasDerivAt_hat (hu1 z) (hη0 z)
  have hc0 : c 0 = u := by
    funext z
    simp [c, hat, hu1]
  have h2 := hasDerivAt_ambTest (φ := φ) lam x hc hc0 hm
  have hev : (fun t : ℝ => normalizedExtension (test g φ lam x) (u + t • η)) =ᶠ[nhds 0]
      fun t => ambTest g φ lam x (c t) := by
    have hcont : Continuous fun t : ℝ => u + t • η := by fun_prop
    have hU : IsOpen (ambientChart (Set.univ : Set (Config g.X n))) :=
      CompactLocalCentres.isOpen_ambientChart _ isOpen_univ
    have h0 : u + (0 : ℝ) • η ∈ ambientChart (Set.univ : Set (Config g.X n)) := by
      simp only [zero_smul, add_zero]
      exact ⟨hmem.1, trivial⟩
    filter_upwards [(hU.preimage hcont).mem_nhds h0] with t ht
    unfold normalizedExtension
    rw [dite_eq_left ht.1, test_eq]
    rfl
  have h3 := (h2.congr_of_eventuallyEq hev).unique h1
  change fderiv ℝ (normalizedExtension (test g φ lam x)) u η = _
  rw [← h3]
  have h4 := sum_edge_single (fun z => weight x z) u x0 v
  rw [← hη] at h4
  rw [h4]
  have h5 : ∑ z, g.Q φ (g.index x) z • η z = g.Q φ (g.index x) x0 • v := by
    rw [Finset.sum_eq_single x0]
    · simp [hη]
    · intro z _ hz
      simp [hη, hz]
    · simp
  rw [h5]
  simp only [gradVec, inner_add_left, real_inner_smul_left, sum_inner, real_inner_smul_right]
  ring

/-- The squared site gradient of the test function. -/
theorem siteDerivativeSq_test_le (h : Legal10 g φ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτL : τ * (4 * g.L) ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) (x : g.X) (q : Config g.X n)
    (hq : q ∈ chart τ) (x0 : g.X) :
    siteDerivativeSq (test g φ lam x) q x0 ≤
      32 * g.Q φ (g.index x) x0 *
          ∑ z, g.Q φ (g.index x) z * ‖(q z : Amb n) - q x0‖ ^ 2 +
        70000 * lam ^ 2 * weight x x0 * ∑ a ∈ nbrs x0, ‖(q x0 : Amb n) - q a‖ ^ 2 := by
  set u : g.X → Amb n := fun z => (q z : Amb n) with hudef
  set y := g.index x with hy
  set G := gradVec φ lam x u x0 with hG
  have he1 : ‖u x0‖ = 1 := by simp [u]
  have hee : inner ℝ (u x0) (u x0) = 1 := by
    rw [real_inner_self_eq_norm_sq, he1, one_pow]
  have hproj : ∀ v, inner ℝ (u x0) (Bg.spinProj (u x0) v) = 0 := fun v => by
    rw [Bg.spinProj, inner_sub_right, real_inner_smul_right, hee, mul_one, sub_self]
  have hself : ∀ v w, inner ℝ v (Bg.spinProj (u x0) w) =
      inner ℝ (Bg.spinProj (u x0) v) w := fun v w => by
    simp only [Bg.spinProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm v (u x0)]
    ring
  have hle : ∀ v, ‖Bg.spinProj (u x0) v‖ ≤ ‖v‖ := fun v => by
    have h1 : ‖Bg.spinProj (u x0) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [Bg.spinProj, norm_sub_sq_real, real_inner_smul_right, norm_smul, he1, mul_one,
        Real.norm_eq_abs, sq_abs, real_inner_comm]
      nlinarith [sq_nonneg (inner ℝ (u x0) v)]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp h1
  have heq : siteDerivativeSq (test g φ lam x) q x0 = ‖Bg.spinProj (u x0) G‖ ^ 2 := by
    rw [siteDerivativeSq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivative_test_single h hτ hτL lam x q hq x0 _ (hproj _), ← hG, hself,
      EuclideanSpace.inner_single_right]
    simp
  set m := ambMean g φ y u with hm
  have hm2 : 1 / 2 ≤ ‖m‖ := half_le_ambMean h hτ hτL q hq y
  have hm0 : 0 < ‖m‖ := lt_of_lt_of_le (by norm_num) hm2
  set S := ∑ z, g.Q φ y z * ‖u z - u x0‖ with hS
  set T := ∑ a ∈ nbrs x0, (weight x a + weight x x0) * ‖u x0 - u a‖ with hT
  have hQ0 := h.Q_nonneg y x0
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => mul_nonneg (h.Q_nonneg y z) (norm_nonneg _)
  have hw0 (a : g.X) : 0 ≤ weight x a + weight x x0 :=
    add_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (norm_nonneg _)
  have hpm : ‖Bg.spinProj (u x0) m‖ ≤ S := by
    have e : Bg.spinProj (u x0) m = Bg.spinProj (u x0) (m - u x0) := by
      simp only [Bg.spinProj, inner_sub_right, hee]
      module
    rw [e]
    exact (hle _).trans (norm_ambMean_sub_le h y u (u x0))
  have hnorm : ‖Bg.spinProj (u x0) G‖ ≤ 4 * g.Q φ y x0 * S + 2 * lam * T := by
    have e : Bg.spinProj (u x0) G = (-(g.Q φ y x0 / ‖m‖ ^ 2)) • Bg.spinProj (u x0) m +
        (2 * lam) • Bg.spinProj (u x0)
          (∑ a ∈ nbrs x0, (weight x a + weight x x0) • (u x0 - u a)) := by
      rw [hG]
      unfold gradVec
      rw [← hy, ← hm]
      simp only [Bg.spinProj, inner_add_right, real_inner_smul_right]
      module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hQ0 (sq_nonneg _))]
      have h4 : g.Q φ y x0 / ‖m‖ ^ 2 ≤ 4 * g.Q φ y x0 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ 4 * ‖m‖ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hQ0]
      exact mul_le_mul h4 hpm (norm_nonneg _) (mul_nonneg (by norm_num) hQ0)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((hle _).trans ((norm_sum_le _ _).trans_eq ?_))
        (by positivity)
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (hw0 a)]
  have hS2 : S ^ 2 ≤ ∑ z, g.Q φ y z * ‖u z - u x0‖ ^ 2 := by
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun z => g.Q φ y z * ‖u z - u x0‖) (f := fun z => g.Q φ y z)
      (g := fun z => g.Q φ y z * ‖u z - u x0‖ ^ 2) (fun z _ => h.Q_nonneg y z)
      (fun z _ => mul_nonneg (h.Q_nonneg y z) (sq_nonneg _)) (fun z _ => le_of_eq (by ring))
    rwa [h.Q_sum, one_mul] at h1
  have hsumw : ∑ a ∈ nbrs x0, (weight x a + weight x x0) ≤ 264 * weight x x0 := by
    have h1 : ∀ a ∈ nbrs x0, weight x a + weight x x0 ≤ 33 * weight x x0 := fun a ha => by
      have := weight_nbr_le x x0 a ha
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ((nbrs x0).card : ℝ) ≤ 8 := by exact_mod_cast card_nbrs_le x0
    nlinarith [mul_le_mul_of_nonneg_right h2 (weight_nonneg x x0)]
  have hT2 : T ^ 2 ≤ 8712 * weight x x0 * ∑ a ∈ nbrs x0, ‖u x0 - u a‖ ^ 2 := by
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (nbrs x0)
      (r := fun a => (weight x a + weight x x0) * ‖u x0 - u a‖)
      (f := fun a => weight x a + weight x x0)
      (g := fun a => (weight x a + weight x x0) * ‖u x0 - u a‖ ^ 2) (fun a _ => hw0 a)
      (fun a _ => mul_nonneg (hw0 a) (sq_nonneg _)) (fun a _ => le_of_eq (by ring))
    have h2 : ∑ a ∈ nbrs x0, (weight x a + weight x x0) * ‖u x0 - u a‖ ^ 2 ≤
        33 * ∑ a ∈ nbrs x0, ‖u x0 - u a‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := weight_nbr_le x x0 a ha
      have := weight_le_one x x0
      linarith
    refine h1.trans ((mul_le_mul hsumw h2 (Finset.sum_nonneg fun a _ =>
      mul_nonneg (hw0 a) (sq_nonneg _)) (mul_nonneg (by norm_num)
      (weight_nonneg _ _))).trans_eq (by ring))
  have hQ2 : (g.Q φ y x0) ^ 2 * S ^ 2 ≤
      g.Q φ y x0 * ∑ z, g.Q φ y z * ‖u z - u x0‖ ^ 2 := by
    refine mul_le_mul ?_ hS2 (sq_nonneg _) hQ0
    nlinarith [h.Q_le_one y x0]
  have hsq : ‖Bg.spinProj (u x0) G‖ ^ 2 ≤
      32 * ((g.Q φ y x0) ^ 2 * S ^ 2) + 8 * lam ^ 2 * T ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    nlinarith [sq_nonneg (4 * g.Q φ y x0 * S - 2 * lam * T)]
  have hlast : 8 * lam ^ 2 * T ^ 2 ≤
      70000 * lam ^ 2 * weight x x0 * ∑ a ∈ nbrs x0, ‖u x0 - u a‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hT2 (by positivity)).trans ?_
    have h1 : 0 ≤ lam ^ 2 * weight x x0 * ∑ a ∈ nbrs x0, ‖u x0 - u a‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (weight_nonneg _ _))
        (Finset.sum_nonneg fun a _ => sq_nonneg _)
    linarith
  rw [heq]
  linarith

end SigmaModel.TiltGrowthVariance
