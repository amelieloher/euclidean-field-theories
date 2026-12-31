module

public import SigmaModel.Proofs.Lift.Gradient.Prediction
public import SigmaModel.Proofs.Spin.Linear.Window

/-!
# LiftGradient (e.lift.gradient, L4151–L4157)

The predictor's edge weights telescope along translated shortest paths.
The chord estimate adds a small correction on each endpoint of a fine edge.
-/

public section

namespace SigmaModel

open Classical LiftGradientProof
open scoped Matrix

noncomputable section

private theorem gradient_combine {X Y : Type} [Fintype Y]
    {E : Type*} [NormedAddCommGroup E]
    (u v : X → E) (G : Y → ℝ) (R : X → Y → ℝ)
    (hR : ∀ x, ‖u x - v x‖ ≤ ∑ f, R x f * G f)
    (x y : X) (W : Y → ℝ) (hW : ‖v y - v x‖ ≤ ∑ f, W f * G f) :
    ‖u y - u x‖ ≤ ∑ f, (W f + R x f + R y f) * G f := by
  calc
    _ ≤ ‖u y - v y‖ + ‖v y - u x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖u y - v y‖ + (‖v y - v x‖ + ‖u x - v x‖) := by
      apply add_le_add le_rfl
      exact (norm_sub_le_norm_sub_add_norm_sub (v y) (v x) (u x)).trans_eq
        (by rw [norm_sub_rev (v x) (u x)])
    _ ≤ (∑ f, R y f * G f) + ((∑ f, W f * G f) + ∑ f, R x f * G f) :=
      add_le_add (hR y) (add_le_add hW (hR x))
    _ = _ := by simp only [add_mul, Finset.sum_add_distrib]; ring

private theorem copy_combine {X Y : Type} [Fintype Y]
    {E : Type*} [NormedAddCommGroup E]
    (u v : X → E) (B : E) (G : Y → ℝ) (R W : Y → ℝ) (x : X)
    (hR : ‖u x - v x‖ ≤ ∑ f, R f * G f)
    (hW : ‖v x - B‖ ≤ ∑ f, W f * G f) :
    ‖u x - B‖ ≤ ∑ f, (W f + R f) * G f := by
  refine (norm_sub_le_norm_sub_add_norm_sub (u x) (v x) B).trans ?_
  simpa only [add_mul, Finset.sum_add_distrib, add_comm] using add_le_add hR hW

theorem LiftGradient.proof_of (hEdge : LiftOneEdge.Stmt) : LiftGradient.Stmt := by
  intro n hn φ A F
  obtain ⟨C₀, N, hC₀, hfree⟩ :=
    free_prediction_majorant A F (E := EuclideanSpace ℝ (Bg.RotPlane n))
  obtain ⟨N', hN'⟩ := exists_nat_gt (4 * C₀)
  obtain ⟨S, hS, hmassS⟩ := LiftGradientPaths.exists_poly_edge_mass
  refine ⟨max N N', ?_⟩
  intro L _ hL hlarge σpoly Bpoly d c C hσ hBpoly hc hcC
  have hLpos : (0 : ℝ) < L := by positivity
  have hL' : 4 * C₀ ≤ (L : ℝ) :=
    hN'.le.trans (by exact_mod_cast (le_max_right N N').trans hlarge)
  have hfreeRow : C₀ / L ≤ 1 / 4 := by
    apply (div_le_iff₀ hLpos).2
    linarith
  obtain ⟨K, a, hK, ha, hedge⟩ :=
    hEdge n hn L hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  let ε : ℝ := 1 / (8 * S)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨b₁, _, hb₁⟩ := SpinLinearBounds.eventual_noise_log_pow_small 1
    (show 0 < ε / K by positivity)
  refine ⟨1 / 2, C₀ + 1, by norm_num, by norm_num, by positivity, ?_⟩
  intro Jorder Cjet
  obtain ⟨b₂, hb₂, hbEdge⟩ := hedge Jorder Cjet
  refine ⟨max b₁ b₂, hb₂.trans_le (le_max_right ..), ?_⟩
  intro D hb horder hupper hloc hspec hstrength₁ hstrength₂ X i hperiod
  have hside : D.grid.side = L := by rw [hloc.1]; rfl
  have hnoise := (hb₁ D.strength ((le_max_left ..).trans hb)).2
  rw [pow_one] at hnoise
  have hsmall : K * spinNoise D.strength * Real.log D.strength ≤ ε := by
    rw [mul_assoc, ← le_div_iff₀' hK]
    exact hnoise
  let T := X.per i
  let U := X.per (i + 1)
  let parent := T.blockOf D.grid U
  obtain ⟨W, hW, hWmass, hWshift, hWbound⟩ := hfree D.grid hloc.2.1
    (by rw [hside]; exact (le_max_left N N').trans hlarge)
    D.form D.covariance hloc.2.2.1 hloc.2.2.2.1 T U hperiod.1
  let R (x : X.Grp i) (f : EdgeOf (X.Grp (i + 1))) :=
    ε * (1 + U.dist (parent x) f.1)⁻¹ ^ 10
  have hR (x : X.Grp i) (f : EdgeOf (X.Grp (i + 1))) : 0 ≤ R x f := by
    dsimp only [R]
    positivity
  have hRm (x : X.Grp i) : ∑ f, R x f ≤ 1 / 8 := by
    dsimp only [R]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hmassS U (parent x)) hε.le).trans_eq ?_
    dsimp [ε]
    field_simp
  have hparent (x : X.Grp i) (z : Lattice) :
      parent (x + T.proj (D.grid.mat *ᵥ z)) = parent x + U.proj z :=
    block_shift hloc.2.1.lawful T U hperiod.1 x z
  have hRshift (x : X.Grp i) (f : EdgeOf (X.Grp (i + 1))) (z : Lattice) :
      R (x + T.proj (D.grid.mat *ᵥ z)) (f.1 + U.proj z, f.2) = R x f := by
    dsimp only [R]
    rw [hparent, Tools.dist_translate]
  let J (e : EdgeOf (X.Grp i)) f :=
    W (parent e.1) f / L + R e.1 f + R (e.1 + T.step e.2) f
  let H (x : X.Grp i) f := W (parent x) f + R x f
  refine ⟨J, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e f
    exact add_nonneg (add_nonneg (div_nonneg (hW _ _) hLpos.le) (hR _ _)) (hR _ _)
  · intro x f
    exact add_nonneg (hW _ _) (hR _ _)
  · intro e
    dsimp only [J]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    have hw := (div_le_div_of_nonneg_right (hWmass (parent e.1)) hLpos.le).trans hfreeRow
    linarith only [hw, hRm e.1, hRm (e.1 + T.step e.2)]
  · intro x
    dsimp only [H]
    rw [Finset.sum_add_distrib]
    linarith only [hWmass (parent x), hRm x]
  · intro e f z
    dsimp only [J]
    rw [hparent, hWshift, hRshift,
      show e.1 + T.proj (D.grid.mat *ᵥ z) + T.step e.2 =
        (e.1 + T.step e.2) + T.proj (D.grid.mat *ᵥ z) by abel, hRshift]
  · intro x f z
    dsimp only [H]
    rw [hparent, hWshift, hRshift]
  · intro q V B
    let P := liftPlaneKernel (n := n) (foldKernel T.lift U.proj (D.grid.pred D.covariance))
    let u x := liftAtSite (D.kernel X i q V *ᵥ B) x
    let v x := liftAtSite (P *ᵥ B) x
    let G f := ‖liftSpatialGrad U.step (fun y (_ : Unit) => liftAtSite B y) f ()‖
    have herror (x : X.Grp i) : ‖u x - v x‖ ≤ ∑ f, R x f * G f := by
      have h := hbEdge D ((le_max_right ..).trans hb) horder hupper hloc hspec
        hstrength₁ hstrength₂ X i hperiod q V B x
      change ‖liftAtSite ((D.kernel X i q V - P) *ᵥ B) x‖ ≤ _ at h
      rw [Matrix.sub_mulVec, site_sub] at h
      refine h.trans ?_
      change K * spinNoise D.strength * min (Real.log D.strength) _ * _ ≤ _
      have hz : K * spinNoise D.strength *
          min (Real.log D.strength)
            (X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) ≤ ε :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (mul_nonneg hK.le (by unfold spinNoise; positivity))).trans hsmall
      rw [show (∑ f, R x f * G f) =
        ε * ∑ f, (1 + U.dist (parent x) f.1)⁻¹ ^ 10 * G f by
          rw [Finset.mul_sum]; simp only [R, mul_assoc]]
      exact mul_le_mul_of_nonneg_right hz (Finset.sum_nonneg fun _ _ => by positivity)
    have hf := hWbound (liftAtSite B)
    have hgrad (x : X.Grp i) (j : Fin 2) :
        ‖v (x + T.step j) - v x‖ ≤ ∑ f, (W (parent x) f / L) * G f := by
      simpa only [v, P, plane_act, hside, G, liftSpatialGrad] using hf.1 x j
    have hcopy (x : X.Grp i) :
        ‖v x - liftAtSite B (parent x)‖ ≤ ∑ f, W (parent x) f * G f := by
      simpa only [v, P, plane_act, G, liftSpatialGrad] using hf.2 x
    refine ⟨?_, ?_⟩
    · intro e
      exact gradient_combine u v G R herror e.1 (e.1 + T.step e.2) _ (hgrad e.1 e.2)
    · intro x
      exact copy_combine u v (liftAtSite B (parent x)) G (R x) (W (parent x)) x
        (herror x) (hcopy x)

end

end SigmaModel
