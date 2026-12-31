module

public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Pair

/-! # The precision correction for RegularPotentialDifference (P2:L2683–2687). -/

public section

open Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.RegularPotentialDifference

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

@[expose] def quadTerm (T : Endpoint D) (b : Bool) (z : EuclidCoords g.X d) :
    Joint g d → ℝ :=
  fun p => ∑ x, ∑ y, (g.A D.φ D.incoming.K x y / 2) * pairDot T b z x y p

theorem quadTerm_smooth (T : Endpoint D) (hτ : 0 < D.tests.τ) (b : Bool)
    (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (quadTerm T b z) 0 :=
  ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ =>
    contDiffAt_const.mul (pairDot_smooth T hτ b z x y)

private theorem pairDot_diagonal (T₀ T₁ : Endpoint D) (b : Bool) (z : EuclidCoords g.X d)
    (x : g.X) :
    pairDot T₁ b z x x - pairDot T₀ b z x x =ᶠ[𝓝 0] 0 := by
  have h (T : Endpoint D) : Tendsto (fun p : Joint g d => base T + p.1) (𝓝 0) (𝓝 (base T)) := by
    have hh : Continuous (fun p : Joint g d => base T + p.1) :=
      continuous_const.add continuous_fst
    have he : base T + (0 : Joint g d).1 = base T := add_zero _
    let f := fun p : Joint g d => base T + p.1
    change Tendsto f (𝓝 0) (𝓝 (base T))
    have ht : Tendsto f (𝓝 0) (𝓝 (f 0)) := hh.continuousAt.tendsto
    rwa [show f 0 = base T from he] at ht
  filter_upwards [(h T₀).eventually (eventually_ambientFrame_inner T₀ x),
    (h T₁).eventually (eventually_ambientFrame_inner T₁ x)] with p hp₀ hp₁
  simp only [pairDot, shiftedFrame, Pi.sub_apply, hp₀, hp₁, sub_self, Pi.zero_apply]

private theorem quadTerm_derivative (T₀ T₁ : Endpoint D) (hτ : 0 < D.tests.τ)
    (b : Bool) (z : EuclidCoords g.X d) {m : ℕ} (v : Fin m → Joint g d) :
    iteratedFDeriv ℝ m (quadTerm T₁ b z - quadTerm T₀ b z) 0 v =
      ∑ x, ∑ y, (g.A D.φ D.incoming.K x y / 2) *
        iteratedFDeriv ℝ m (pairDot T₁ b z x y - pairDot T₀ b z x y) 0 v := by
  have he : quadTerm T₁ b z - quadTerm T₀ b z = fun p =>
      ∑ x, ∑ y, (g.A D.φ D.incoming.K x y / 2) * (pairDot T₁ b z x y - pairDot T₀ b z x y) p := by
    funext p
    simp only [quadTerm, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
  have hs (x y : g.X) : ContDiffAt ℝ m (pairDot T₁ b z x y - pairDot T₀ b z x y) 0 :=
    ((pairDot_smooth T₁ hτ b z x y).sub (pairDot_smooth T₀ hτ b z x y)).of_le (by simp)
  have hs' (x y : g.X) : ContDiffAt ℝ m
      (fun p => (g.A D.φ D.incoming.K x y / 2) * (pairDot T₁ b z x y - pairDot T₀ b z x y) p) 0 :=
    contDiffAt_const.mul (hs x y)
  have hx (x : g.X) : ContDiffAt ℝ m (fun p =>
      ∑ y, (g.A D.φ D.incoming.K x y / 2) * (pairDot T₁ b z x y - pairDot T₀ b z x y) p) 0 :=
    ContDiffAt.sum fun y _ => hs' x y
  rw [he, iteratedFDeriv_fun_sum_apply (fun x _ => hx x), sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun y _ => hs' x y), sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  change iteratedFDeriv ℝ m
    (fun p => (g.A D.φ D.incoming.K x y / 2) • (pairDot T₁ b z x y - pairDot T₀ b z x y) p) 0 v = _
  rw [iteratedFDeriv_const_smul_apply' (hs x y), smul_apply, smul_eq_mul]

private theorem coordProduct_le (z : EuclidCoords g.X d) (x y : g.X) :
    (1 + ‖euclidSite z x‖) * (1 + ‖euclidSite z y‖) ≤
      (1 + ‖euclidSite z x‖^2) + (1 + ‖euclidSite z y‖^2) := by
  nlinarith [sq_nonneg (‖euclidSite z x‖ - ‖euclidSite z y‖),
    sq_nonneg (‖euclidSite z x‖ - 1), sq_nonneg (‖euclidSite z y‖ - 1)]

private theorem sum_siteWeight {ρ : ℝ} (hρ : 0 < ρ) (hg : g.Legal)
    (z : EuclidCoords g.X d) (Y : g.Y) :
    ∑ x : g.X, Real.exp (-ρ * siteDist Y (g.index x)) * (1 + ‖euclidSite z x‖^2) ≤
      (1 + ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum ρ) * siteWeight ρ z Y := by
  let H := ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum ρ
  let W := ∑ x : g.X, Real.exp (-ρ * siteDist Y (g.index x)) * ‖euclidSite z x‖^2
  have hH : 0 ≤ H := mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos hρ).le
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  simp only [mul_add, mul_one, Finset.sum_add_distrib, siteWeight]
  change _ + W ≤ 1 + H + (1 + H) * W
  nlinarith [ConditionalInverse.block_exp_sum hg ρ hρ Y, mul_nonneg hH hW]

private theorem pairMass {ρ q : ℝ} (hρ : 0 < ρ) (hq : 0 < q) (hg : g.Legal)
    (z : EuclidCoords g.X d) (Y : g.Y) :
    let S := fun x : g.X =>
      Real.exp (-ρ * siteDist Y (g.index x)) * (1 + ‖euclidSite z x‖^2)
    let H := fun r => ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r
    ∑ x : g.X, ∑ y : g.X,
      Real.exp (-(q/2) * siteDist (g.index x) (g.index y)) * (S x + S y) ≤
        2 * H (q/2) * (1 + H ρ) * siteWeight ρ z Y := by
  intro S H
  let K := fun x y : g.X => Real.exp (-(q/2) * siteDist (g.index x) (g.index y))
  have hs (x : g.X) : 0 ≤ S x := by dsimp [S]; positivity
  have hm : 0 ≤ H (q/2) := mul_nonneg (sq_nonneg _)
    (DriftHighPrediction.latticeExpSum_pos (by positivity : 0 < q/2)).le
  have hrow (x : g.X) : ∑ y, K x y * S x ≤ H (q/2) * S x := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (ConditionalInverse.block_exp_sum hg (q/2) (by positivity) (g.index x)) (hs x)
  have hcol : ∑ x, ∑ y, K x y * S y = ∑ x, ∑ y, K x y * S x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [K, Bg.PathGeometry.dist_comm (g.index y) (g.index x)]
  change ∑ x, ∑ y, K x y * (S x + S y) ≤ _
  simp only [mul_add, Finset.sum_add_distrib, hcol]
  have h := (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hrow x)
  rw [← Finset.mul_sum] at h
  have hw := mul_le_mul_of_nonneg_left (sum_siteWeight hρ hg z Y) hm
  change H (q/2) * (∑ x, S x) ≤ H (q/2) * ((1 + H ρ) * siteWeight ρ z Y) at hw
  linarith

/-- Convert a localized estimate for every precision pair into the stated coordinate weight. -/
theorem quadTerm_bound (T₀ T₁ : Endpoint D) (hg : g.Legal)
    {a B c q r ρ K : ℝ} (hA : D.Precision c B a) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hqa : q ≤ a) (hqr : q ≤ r) (hρq : 8*ρ ≤ q) (hK : 0 ≤ K)
    (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ ≤ 1)
    (z : EuclidCoords g.X d) {m : ℕ} (I : Fin m → g.X ⊕ g.Y)
    (v : Fin m → Amb d × Amb (d+1)) (i : Fin m) (b : Bool)
    (hpair : ∀ x y : g.X,
      let J := blockLabel g ∘ I
      let s := ∑ j, min (siteDist (J j) (g.index x) : ℝ) (siteDist (J j) (g.index y) : ℝ)
      let t := min (changedDist T₀.V T₁.V (g.index x)) (changedDist T₀.V T₁.V (g.index y))
      |iteratedFDeriv ℝ m (pairDot T₁ b z x y - pairDot T₀ b z x y) 0
        (fun i => direction (I i) (v i))| ≤
        K * ((1 + ‖euclidSite z x‖) * (1 + ‖euclidSite z y‖)) *
          (∏ j, coordScale D.tests.τ z (I j)) * Real.exp (-q*s-r*t)) :
    let H := fun r => ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r
    |iteratedFDeriv ℝ m (quadTerm T₁ b z - quadTerm T₀ b z) 0
        (fun i => direction (I i) (v i))| ≤
      (K * B * Real.exp (8*a) * (2 * H (q/2) * (1 + H ρ))) *
        cutLoss D.tests.τ z I * siteWeight ρ z (blockLabel g (I i)) *
        Real.exp (-ρ * ((diameter (blockLabel g ∘ I) : ℝ) +
          changedDist T₀.V T₁.V (blockLabel g (I i)))) := by
  intro H
  let J := blockLabel g ∘ I
  let e := Real.exp (-ρ * ((diameter J : ℝ) + changedDist T₀.V T₁.V (J i)))
  let C := K * B * Real.exp (8*a) * cutLoss D.tests.τ z I
  let S := fun x : g.X =>
    Real.exp (-ρ * siteDist (J i) (g.index x)) * (1 + ‖euclidSite z x‖^2)
  have hq : 0 < q := by linarith
  have hcut : 0 ≤ cutLoss D.tests.τ z I :=
    zero_le_one.trans (one_le_cutLoss hτ hτ₁ z I)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f := fun x y => iteratedFDeriv ℝ m (pairDot T₁ b z x y - pairDot T₀ b z x y)
    0 (fun i => direction (I i) (v i))
  have hp (x y : g.X) :
      |g.A D.φ D.incoming.K x y / 2 * f x y| ≤
        (C * e) * (Real.exp (-(q/2) * siteDist (g.index x) (g.index y)) * (S x + S y)) := by
    by_cases hxy : x = y
    · subst y
      have hf : f x x = 0 := by
        dsimp only [f]
        rw [((pairDot_diagonal T₀ T₁ b z x).iteratedFDeriv ℝ m).eq_of_nhds]
        simp
      rw [hf, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg hC (Real.exp_nonneg _))
        (mul_nonneg (Real.exp_nonneg _) (add_nonneg (by dsimp [S]; positivity)
          (by dsimp [S]; positivity)))
    have hAxy := offDiagonal_bound D hg hA (hq.le.trans hqa) hB x y hxy
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    let s := ∑ j, min (siteDist (J j) (g.index x) : ℝ) (siteDist (J j) (g.index y) : ℝ)
    let t := min (changedDist T₀.V T₁.V (g.index x)) (changedDist T₀.V T₁.V (g.index y))
    let k := (siteDist (g.index x) (g.index y) : ℝ)
    let U := fun x : g.X => 1 + ‖euclidSite z x‖^2
    have hterm : |f x y| ≤ K * (U x + U y) * cutLoss D.tests.τ z I * Real.exp (-q*s-r*t) := by
      refine (hpair x y).trans ?_
      have hprod := prod_coordScale_le hτ hτ₁ z I
      have hprod0 : 0 ≤ ∏ j, coordScale D.tests.τ z (I j) :=
        Finset.prod_nonneg fun j _ => zero_le_one.trans (one_le_coordScale hτ hτ₁ z (I j))
      have hco := coordProduct_le z x y
      gcongr
    have hsx := pair_exponent_split T₀.V T₁.V J i (g.index x) (g.index y) hqa hqr hρ.le hρq
    have hsy := pair_exponent_split T₀.V T₁.V J i (g.index y) (g.index x) hqa hqr hρ.le hρq
    have hex (x' : g.X) (h : -a*k - q*s - r*t ≤
        -ρ * ((diameter J : ℝ) + changedDist T₀.V T₁.V (J i)) -
          ρ * siteDist (J i) (g.index x') - (q/2)*k) :
        Real.exp (-a*k - q*s - r*t) ≤
          e * (Real.exp (-(q/2)*k) * Real.exp (-ρ * siteDist (J i) (g.index x'))) := by
      dsimp [e]
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hEx := hex x hsx
    have hEy := hex y (by
      simpa only [s, t, k, min_comm, Bg.PathGeometry.dist_comm (g.index y) (g.index x)] using hsy)
    calc
      _ ≤ |g.A D.φ D.incoming.K x y| * |f x y| := by
        gcongr
        linarith [abs_nonneg (g.A D.φ D.incoming.K x y)]
      _ ≤ (B * Real.exp (8*a) * Real.exp (-a*k)) *
          (K * (U x + U y) * cutLoss D.tests.τ z I * Real.exp (-q*s-r*t)) :=
        mul_le_mul hAxy hterm (abs_nonneg _) (by positivity)
      _ = C * (U x * Real.exp (-a*k-q*s-r*t) + U y * Real.exp (-a*k-q*s-r*t)) := by
        rw [show -a*k-q*s-r*t = -a*k+(-q*s-r*t) by ring, Real.exp_add]
        dsimp only [C]
        ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hEx (by dsimp [U]; positivity))
            (mul_le_mul_of_nonneg_left hEy (by dsimp [U]; positivity))) hC).trans ?_
        dsimp only [S, U, k]
        ring_nf
        exact le_rfl
  rw [quadTerm_derivative T₀ T₁ hτ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs :
      ∑ x, |∑ y, g.A D.φ D.incoming.K x y / 2 * f x y| ≤
        ∑ x : g.X, ∑ y : g.X, (C * e) *
          (Real.exp (-(q/2) * siteDist (g.index x) (g.index y)) * (S x + S y)) :=
    Finset.sum_le_sum fun x _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hp x y)
  simp only [← Finset.mul_sum] at hs
  refine hs.trans ?_
  have hmass := pairMass hρ hq hg z (J i)
  change ∑ x, ∑ y, Real.exp (-(q/2) * siteDist (g.index x) (g.index y)) * (S x + S y) ≤
    _ at hmass
  have hCe : 0 ≤ C * e := mul_nonneg hC (Real.exp_nonneg _)
  refine (mul_le_mul_of_nonneg_left hmass hCe).trans ?_
  apply le_of_eq
  simp only [C, e, J, H, Function.comp_apply]
  ring

end
end SigmaModel.RegularPotentialDifference
