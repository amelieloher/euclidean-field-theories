module

public import SigmaModel.Statements.Grad.LiftParts
public import SigmaModel.Proofs.Grad.CoordinateMoments.Proof
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity

/-!
# GradTaylorMinimum: the range of the Hessian
P2:L3110, L3126. The Hessian of the conditional potential is the compressed precision plus
the fine two-jets of the remainder, which `GradQuarticJets` bounds by `τ²` with exponential
decay. Hence its blocks decay in the block distance of the sites, uniformly in the volume.
-/

public section

namespace SigmaModel.GradTaylorMinimum

open Set Filter Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.GradCoordinateMoments
open SigmaModel.CompactMinimumComparison (normalizedExtension_coe)
open scoped Topology RealInnerProductSpace

variable {g : Grid} {d : ℕ}

/-- The distance of the blocks of two fine sites, as a pseudometric. -/
@[expose, implicit_reducible] noncomputable def blockMetric (g : Grid) :
    PseudoMetricSpace g.X where
  dist x y := siteDist (g.index x) (g.index y)
  dist_self x := by
    rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero]
  dist_comm x y := by rw [Bg.PathGeometry.dist_comm]
  dist_triangle x y z := by exact_mod_cast Bg.PathGeometry.dist_triangle _ _ _

/-- The Hessian of the potential is a two-jet of the remainder plus the compression. -/
private theorem hess_eq {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Field D V E) (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (hW : ContDiff ℝ (↑(⊤ : ℕ∞)) (D.W V E)) (z : EuclidCoords g.X d)
    (a c : EuclidCoord g.X d) :
    euclidHess (D.W V E) z a c =
      conditionalJet (conditionalRemainder D V E) V z ![Sum.inl c.1, Sum.inl a.1]
        ![(EuclideanSpace.single c.2 1, 0), (EuclideanSpace.single a.2 1, 0)] +
      compressed D E a c := by
  set f := fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
    normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1 with hf
  set V₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hV₀
  set R := conditionalRemainder D V E V with hR
  have hsm (z' : EuclidCoords g.X d) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f (V₀, z') :=
    remainder_smoothAt h z'
  let I := ContinuousLinearMap.inr ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d)
  have hline (z' : EuclidCoords g.X d) :
      HasFDerivAt (fun w : EuclidCoords g.X d => (V₀, w)) I z' :=
    (hasFDerivAt_const _ z').prodMk (hasFDerivAt_id z')
  have hsite (e : EuclidCoord g.X d) : (fun c' : EuclidCoord g.X d =>
      if c'.1 = e.1 then (EuclideanSpace.single e.2 (1 : ℝ) : Amb d) c'.2 else 0) =
      Pi.single e 1 := by
    funext c'
    rcases c' with ⟨y, j⟩
    rcases e with ⟨x, k⟩
    by_cases hy : y = x <;> by_cases hj : j = k <;> simp [hy, hj]
  have hslice : R = fun w : EuclidCoords g.X d => f (V₀, w) := by
    funext w
    exact (normalizedExtension_coe (fun V' => conditionalRemainder D V E V' w) V).symm
  have hone (w : EuclidCoords g.X d) :
      Bg.coordDeriv a R w = fderiv ℝ f (V₀, w) (I (Pi.single a 1)) := by
    have hc := ((hsm w).differentiableAt (by simp)).hasFDerivAt.comp w (hline w)
    rw [Bg.coordDeriv, hslice]
    exact congrFun (congrArg DFunLike.coe hc.fderiv) (Pi.single a 1)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (V₀, z) :=
    (((hsm z).of_le (WithTop.coe_le_coe.mpr le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ _)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htwo : Bg.coordDeriv c (Bg.coordDeriv a R) z =
      conditionalJet (conditionalRemainder D V E) V z ![Sum.inl c.1, Sum.inl a.1]
        ![(EuclideanSpace.single c.2 1, 0), (EuclideanSpace.single a.2 1, 0)] := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ (I (Pi.single a 1))).hasFDerivAt.comp z
      (hd.hasFDerivAt.comp z (hline z))
    have he : Bg.coordDeriv a R = fun w => fderiv ℝ f (V₀, w) (I (Pi.single a 1)) :=
      funext hone
    have h2 : Bg.coordDeriv c (Bg.coordDeriv a R) z =
        fderiv ℝ (fderiv ℝ f) (V₀, z) (I (Pi.single c 1)) (I (Pi.single a 1)) := by
      rw [Bg.coordDeriv, he]
      exact congrFun (congrArg DFunLike.coe hc.fderiv) (Pi.single c 1)
    rw [h2]
    unfold conditionalJet
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact congrArg₂ (fun u v => fderiv ℝ (fderiv ℝ f) (V₀, z) u v)
      (Prod.ext rfl (hsite c).symm) (Prod.ext rfl (hsite a).symm)
  have hRW : R = fun w => D.W V E w - D.quad E (euclidSite w) := funext (remainder_self h)
  have hfirst : Bg.coordDeriv a (D.W V E) =
      fun w => Bg.coordDeriv a R w + ∑ c', compressed D E a c' * w c' := by
    funext w
    obtain ⟨hq, hqd⟩ := coordDeriv_quad h hA w a
    have hsub : Bg.coordDeriv a R w = Bg.coordDeriv a (D.W V E) w -
        Bg.coordDeriv a (fun z : EuclidCoords g.X d => D.quad E (euclidSite z)) w := by
      unfold Bg.coordDeriv
      rw [hRW, fderiv_fun_sub (hW.differentiable (by simp) w) hq]
      rfl
    rw [hsub, ← hqd, sub_add_cancel]
  let Q : EuclidCoords g.X d →L[ℝ] ℝ :=
    ∑ c', compressed D E a c' • ContinuousLinearMap.proj c'
  have hQ : (fun w : EuclidCoords g.X d => ∑ c', compressed D E a c' * w c') = Q := by
    funext w
    simp [Q]
  have hQc : Q (Pi.single c 1) = compressed D E a c := by
    rw [← hQ]
    simp [Pi.single_apply]
  have hd1 : DifferentiableAt ℝ (Bg.coordDeriv a R) z := by
    rw [funext hone]
    exact (ContinuousLinearMap.apply ℝ ℝ (I (Pi.single a 1))).differentiableAt.comp z
      (hd.comp z (hline z).differentiableAt)
  have hfirst' : Bg.coordDeriv a (D.W V E) = fun w => Bg.coordDeriv a R w + Q w := by
    rw [hfirst, ← hQ]
  rw [euclidHess, hfirst', ← htwo, ← hQc]
  change fderiv ℝ (fun w => Bg.coordDeriv a R w + Q w) z (Pi.single c 1) =
    fderiv ℝ (Bg.coordDeriv a R) z (Pi.single c 1) + Q (Pi.single c 1)
  rw [fderiv_fun_add hd1 Q.differentiableAt, Q.fderiv]
  rfl

/-- The second moment of the compressed precision in the block distance. -/
private theorem precision_moment (hg : g.Legal) (A : Matrix g.X g.X ℝ) {a a' B : ℝ}
    (ha' : 0 ≤ a') (haa : a' ≤ a)
    (hrow : ∀ x, ∑ y, |A x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) (x : g.X) :
    ∑ y, (siteDist (g.index x) (g.index y) : ℝ)^2 *
      Real.exp (a' * siteDist (g.index x) (g.index y)) * |A x y| ≤
      9 * Real.exp (2 * a) * B := by
  refine le_trans (sum_le_sum (g := fun y => 9 * Real.exp (2 * a) *
    (|A x y| * (siteDist x y : ℝ)^2 * Real.exp (a * siteDist x y / g.L))) fun y _ => ?_) ?_
  swap
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow x) (by positivity)
  set t : ℝ := (siteDist (g.index x) (g.index y) : ℝ) with ht
  set s : ℝ := (siteDist x y : ℝ) with hs
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hL : (1 : ℝ) ≤ g.L := by
    have := hg.2.1
    exact_mod_cast (by omega : 1 ≤ g.L)
  have hts : t ≤ s / g.L + 2 := index_dist_le g hg x y
  have ht3 : t ≤ 3 * s := by
    by_cases hxy : siteDist x y = 0
    · have e := (Bg.PathGeometry.dist_zero_iff x y).mp hxy
      have : t = 0 := by
        rw [ht, e, (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero]
      linarith
    · have h1 : (1 : ℝ) ≤ s := by
        rw [hs]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hxy
      have h2 : s / g.L ≤ s := div_le_self hs0 hL
      linarith
  have he : Real.exp (a' * t) ≤ Real.exp (2 * a) * Real.exp (a * s / g.L) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul haa hts ht0 (ha'.trans haa)
    refine h1.trans_eq (by ring)
  have hsq : t^2 ≤ 9 * s^2 := (pow_le_pow_left₀ ht0 ht3 2).trans_eq (by ring)
  calc t^2 * Real.exp (a' * t) * |A x y|
      ≤ 9 * s^2 * (Real.exp (2 * a) * Real.exp (a * s / g.L)) * |A x y| := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hsq he (Real.exp_nonneg _)
          (by positivity)) (abs_nonneg _)
    _ = 9 * Real.exp (2 * a) * (|A x y| * s^2 * Real.exp (a * s / g.L)) := by ring

/-- A square is absorbed by the exponential decay. -/
private theorem sq_exp_le {c a' t : ℝ} (hc : 0 < c) (ha : a' ≤ c/4) (ht : 0 ≤ t) :
    t^2 * Real.exp (a' * t) * Real.exp (-c * t) ≤ 32 / c^2 * Real.exp (-(c/2) * t) := by
  have h1 : t^2 ≤ 32 / c^2 * Real.exp (c/4 * t) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c/4 * t by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc.le ht]
  have h2 : Real.exp (a' * t) ≤ Real.exp (c/4 * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha ht)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity))
    (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- A block of entries bounded by `h` is bounded by `d² h` in the Euclidean norms. -/
private theorem block_bound (H : Fin d → Fin d → ℝ) {h : ℝ} (h0 : 0 ≤ h)
    (hH : ∀ k l, |H k l| ≤ h) (v w : Fin d → ℝ) :
    |∑ k, ∑ l, v k * H k l * w l| ≤ (d : ℝ)^2 * h *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := by
  set nv := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ with hnv
  set nw := ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ with hnw
  have hv (k : Fin d) : |v k| ≤ nv := by
    have := PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) k
    simpa [hnv] using this
  have hw (k : Fin d) : |w k| ≤ nw := by
    have := PiLp.norm_apply_le (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) k
    simpa [hnw] using this
  have hterm (k l : Fin d) : |v k * H k l * w l| ≤ nv * h * nw := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hv k) (hH k l) (abs_nonneg _) (norm_nonneg _)) (hw l)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) h0)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => hterm k l)).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The range of the Hessian, uniform in the grid, the field and the strength. -/
theorem range_of_jets (h₁ : GradQuarticJets.Stmt) (d L : ℕ) (hd : 2 ≤ d) (hL : 2 ≤ L)
    (trunc : PassProfile (1/32) (1/16)) (M : ℕ → ℝ) (M' p a B γ csp : ℝ)
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hcsp : 0 < csp) :
    ∃ a' Mr τ₀ : ℝ, 0 < a' ∧ 0 ≤ Mr ∧ 0 < τ₀ ∧
      ∀ (g : Grid) (D : ConditionalData g d), g.L = L → D.tests.τ ≤ τ₀ → D.trunc = trunc →
      ∀ V ∈ Compact.chart D.tests.τ, ∀ E : Frame d g.X,
        GradRegularInput D M M' p a B γ csp V E →
        ∃ H : g.X → g.X → ℝ,
          @EuclidRange g.X _ _ d (blockMetric g) (D.W V E) H a' Mr := by
  obtain ⟨c, C, τq, hc, hC, hτq, hjets⟩ := h₁ d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨S, hS, hsum⟩ := CompactMinimumComparison.fine_exp_mass (c := c/2) (by positivity) L
  set a' := min a (c/4) with ha'
  have ha'0 : 0 < a' := lt_min ha (by positivity)
  set τ₀ := min τq (min (1/2) (1/(4 * (L : ℝ)))) with hτ₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hτ₀0 : 0 < τ₀ := lt_min hτq (lt_min (by norm_num) (by positivity))
  set K := C * τ₀^2 with hK
  have hK0 : 0 ≤ K := by positivity
  set Mr := (d : ℝ)^2 * (9 * Real.exp (2 * a) * B + K * (32 / c^2 * S)) with hMr
  refine ⟨a', Mr, τ₀, ha'0, by positivity, hτ₀0, ?_⟩
  intro g D hgL hτ htr V hV E hin
  have hin' := hin
  obtain ⟨hleg, htests, -, -, hprec, -, -, -, -, -, -, -, hpot, -⟩ := hin'
  have hτpos : 0 < D.tests.τ := htests.2.2.2.2.1
  have hfield := field_of_input hin hτpos
    (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by rw [hgL]; exact hτ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨htrans, -, hrow, -⟩ := hprec
  have hA (x y : g.X) : g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x :=
    congrFun₂ htrans y x
  set A := g.A D.φ D.incoming.K with hAdef
  set t : g.X → g.X → ℝ := fun x y => (siteDist (g.index x) (g.index y) : ℝ) with ht
  have htc (x y : g.X) : t x y = t y x := by
    simp only [ht]
    rw [Bg.PathGeometry.dist_comm]
  set H : g.X → g.X → ℝ := fun x y =>
    (d : ℝ)^2 * (|A x y| + K * Real.exp (-c * t x y)) with hH
  refine ⟨H, ha'0, by positivity, fun x y => ⟨by positivity, ?_⟩, ?_, ?_⟩
  · simp only [hH]
    rw [hA, htc]
  · intro z x y v w
    have hentry (k l : Fin d) : |euclidHess (D.W V E) z (x, k) (y, l)| ≤
        |A x y| + K * Real.exp (-c * t x y) := by
      rw [hess_eq hfield hA hpot.2.1.1]
      refine (abs_add_le _ _).trans ?_
      rw [add_comm |A x y|]
      refine add_le_add ?_ ?_
      · have hj := hjets g D hgL (hτ.trans (min_le_left _ _)) htr V hV E hin z 2
          one_le_two (by norm_num) ![Sum.inl y, Sum.inl x] ⟨0, rfl⟩
          ![(EuclideanSpace.single l 1, 0), (EuclideanSpace.single k 1, 0)] (fun i => by
            fin_cases i <;> simp [PiLp.norm_single])
        refine hj.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hK0)
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hτpos.le hτ 2) hC.le
        · have hdiam : siteDist (g.index x) (g.index y) ≤
              diameter (Stiff.blockLabel g ∘ ![Sum.inl y, Sum.inl x]) := by
            unfold diameter
            exact le_ciSup_of_le (Set.finite_range _).bddAbove 1
              (le_ciSup_of_le (Set.finite_range _).bddAbove 0 le_rfl)
          exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hdiam) (neg_nonpos.mpr hc.le)
      · change |A x y * ⟪frameVec E (x, k), frameVec E (y, l)⟫| ≤ |A x y|
        rw [abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_)
        rw [norm_frameVec hfield, norm_frameVec hfield, mul_one]
    exact block_bound (fun k l => euclidHess (D.W V E) z (x, k) (y, l)) (by positivity)
      hentry v w
  · intro x
    change ∑ y, t x y ^ 2 * Real.exp (a' * t x y) * H x y ≤ Mr
    have h1 : ∑ y, t x y ^ 2 * Real.exp (a' * t x y) * |A x y| ≤
        9 * Real.exp (2 * a) * B :=
      precision_moment hleg A ha'0.le (min_le_left _ _) hrow x
    have h2 : ∑ y, t x y ^ 2 * Real.exp (a' * t x y) * Real.exp (-c * t x y) ≤
        32 / c^2 * S := by
      refine (sum_le_sum fun y _ =>
        sq_exp_le hc (min_le_right _ _) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum g hleg hgL (g.index x)) (by positivity)
    have e : ∑ y, t x y ^ 2 * Real.exp (a' * t x y) * H x y =
        (d : ℝ)^2 * (∑ y, t x y ^ 2 * Real.exp (a' * t x y) * |A x y| +
          K * ∑ y, t x y ^ 2 * Real.exp (a' * t x y) * Real.exp (-c * t x y)) := by
      rw [mul_sum (a := K), ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun y _ => by simp only [hH]; ring
    rw [e, hMr]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hK0))
      (by positivity)

end SigmaModel.GradTaylorMinimum
