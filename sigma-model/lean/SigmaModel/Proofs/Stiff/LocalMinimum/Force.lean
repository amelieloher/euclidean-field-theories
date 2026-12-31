module

public import SigmaModel.Proofs.Stiff.LocalMinimum.Coordinates
public import SigmaModel.Proofs.Stiff.LocalMinimum.GeometricForce
public import SigmaModel.Proofs.Stiff.LocalMinimum.Prediction
public import SigmaModel.Proofs.Stiff.LocalMinimum.Remainder
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity

/-!
# Cubic force at zero for ConditionalLocalMinimum, P2:L3110–3125
The area term has zero force. Prediction gives one chord from the tangent projection
and two from the radial defect.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact Stiff CompactForce CompactLocalCentres
open scoped Matrix Topology

noncomputable section

theorem majorant_uniform {s : ℝ} (hs : 0 < s) :
    ∃ H : ℝ, 0 < H ∧ ∀ (g : Grid) (n : ℕ) (V : Config g.Y n) (u : ℝ), 0 ≤ u →
      (∀ e, chord V e ≤ u) → ∀ x, g.majorant s V x ≤ H * u := by
  obtain ⟨M, hM, hsum⟩ := exp_siteDist_sum hs
  refine ⟨2 * Real.exp s * M, by positivity, ?_⟩
  intro g n V u hu hV x
  unfold Grid.majorant
  calc
    _ ≤ ∑ e : Bond g.coarse, Real.exp s * Real.exp (-s * siteDist (g.index x) e.1) * u := by
      refine Finset.sum_le_sum fun e _ => ?_
      have hd : (siteDist (g.index x) e.1 : ℝ) ≤ bondDistance (g.index x) e + 1 :=
        by exact_mod_cast CompactMargins.site_dist_tip (g.index x) e
      apply mul_le_mul _ (hV e) (norm_nonneg _) (by positivity)
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    _ = (2 * Real.exp s * u) * ∑ Y, Real.exp (-s * siteDist (g.index x) Y) := by
      change (∑ e : g.Y × Fin 2, _) = _
      rw [Fintype.sum_prod_type]
      simp [← Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hsum _ _) (by positivity)).trans_eq (by ring)

private theorem pole_chord {g : Grid} {n : ℕ} {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (T : Config g.X n) (V : Config g.Y n)
    (h : ∀ x y, ‖(T y : Amb n) - V (g.index x)‖ ≤
      C * (g.majorant s V x * Real.exp (2 * s * siteDist (g.index x) (g.index y))))
    (x y : g.X) :
    ‖(T y : Amb n) - T x‖ ≤
      2 * C * g.majorant s V x * Real.exp (2 * s * siteDist (g.index x) (g.index y)) := by
  have hx := h x x
  rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero, mul_zero, Real.exp_zero,
    mul_one] at hx
  have he : 1 ≤ Real.exp (2 * s * siteDist (g.index x) (g.index y)) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hx' := hx.trans (le_mul_of_one_le_right
    (mul_nonneg hC (majorant_nonneg g s V x)) he)
  rw [norm_sub_rev] at hx'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (g.index x) : Amb n) _).trans ?_
  exact (add_le_add (h x y) hx').trans_eq (by ring)

open CompactMinimumComparison (A_entry fine_exp_mass index_dist_le)

private theorem force_terms {g : Grid} {n : ℕ} {T : Config g.X n} {V : Config g.Y n}
    {φ : ℝ → ℝ} {U : Config g.X n → ℝ} {K : Matrix g.X g.X ℝ}
    {b τ B : ℝ} (H : NoiseData g φ T V τ B) (hsmall : (B+1)^2 * τ^2 ≤ 1/2)
    (hK : K.transpose = K) (hAP : g.A φ K * g.P φ K = (g.Q φ).transpose)
    (hm : ∀ Y, g.mean φ T Y ≠ 0) (hT : T ∈ chart τ)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    (x : g.X) (v : Bg.SpinTangent (T x)) :
    fderiv ℝ (g.W φ b U V (T := T)) 0 (Pi.single x v) =
      jet (remainder K U) T ![x] ![(v : Amb n)] +
        fderiv ℝ (ambientQuadratic (g.A φ K) ∘ shiftedGraph T (g.predict φ K V))
          0 (Pi.single x v) +
        fderiv ℝ (noiseRemainder T φ V) 0 (Pi.single x v) := by
  let R := normalizedExtension (remainder K U) ∘ movingChart (T := T)
  let Q := ambientQuadratic (g.A φ K) ∘ shiftedGraph T (g.predict φ K V)
  let N := noiseRemainder T φ V
  let A := areaTerm T b
  have hz (y : g.X) : ‖(0 : TangentCoords T) y‖ < 1 := by simp
  have h0 (y : g.X) : ‖(0 : TangentCoords T) y‖ ≤ τ / 32 := by
    simp only [Pi.zero_apply, norm_zero]
    positivity [H.τ_pos]
  have ht : movingChart (T := T) 0 = fun y => (T y : Amb n) := by
    funext y
    simp [movingChart, Bg.spinGraphChart]
  have hs : ContDiffAt ℝ 2 (normalizedExtension (remainder K U)) (movingChart (T := T) 0) := by
    rw [ht, CompactQuartic.remainder_extension]
    exact ((hU.contDiffAt (ambientChart_nhds τ hT)).sub
      ((CompactQuartic.quadratic_smooth K).contDiffAt (ambientChart_nhds τ hT))).of_le (by simp)
  have hR : DifferentiableAt ℝ R 0 := (hs.comp 0 (graph_smooth hz)).differentiableAt (by decide)
  have hQ : DifferentiableAt ℝ Q 0 := ((ambientQuadratic_smooth _).contDiffAt.comp 0
    (shiftedGraph_smooth 0 hz)).differentiableAt (by decide)
  have hN : DifferentiableAt ℝ N 0 :=
    (noiseRemainder_smooth H hsmall 0 h0).differentiableAt (by decide)
  have hA : DifferentiableAt ℝ A 0 :=
    (areaTerm_smooth b 0 (fun _ => by simp)).differentiableAt (by decide)
  have h := W_decomposition_germ (U := U) (V := V) (b := b) hK hAP 0 hz
    (fun Y => by rw [graphMean_eq_mean (congrFun ht |> fun h y => (h y).symm)]; exact hm Y)
  rw [h.fderiv_eq]
  change fderiv ℝ ((R + Q + N + A) + (fun _ => _)) 0 (Pi.single x v) = _
  rw [fderiv_add (((hR.add hQ).add hN).add hA) (differentiableAt_const _),
    fderiv_add ((hR.add hQ).add hN) hA, fderiv_add (hR.add hQ) hN,
    fderiv_add hR hQ, fderiv_fun_const]
  simp only [add_apply, Pi.zero_apply, add_zero]
  rw [areaTerm_force, add_zero]
  have he : fderiv ℝ R 0 (Pi.single x v) = jet (remainder K U) T ![x] ![(v : Amb n)] := by
    unfold R jet
    rw [fderiv_comp 0 (hs.differentiableAt (by decide))
      ((graph_smooth hz).differentiableAt (by decide)), ContinuousLinearMap.comp_apply,
      graph_single_velocity 0 hz, ht]
    simp [iteratedFDeriv_one_apply]
  rw [he]

/-- The cubic force estimate is uniform in the grid and strength. -/
theorem tangent_force {d L : ℕ} (hd : 2 ≤ d)
    {c B a r M M' s : ℝ} (hB : 0 < B) (hr : 0 < r) (hM : 0 < M)
    (hs : 0 < s) (ha : 4*s < a) (hsmall : 32*s ≤ r) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ (g : Grid) (D : ConditionalData g d),
      g.Legal → g.L = L → IsBump D.φ → D.Precision c B a →
      IsQuadratic c B r D.incoming.K →
      0 < D.tests.τ → D.tests.τ ≤ τ₀ →
      ∀ p, Pred.StepRegular D.tests.τ r D.b (fun _ => M) M' p D.incoming.U D.incoming.K →
      ∀ V ∈ chart (2*D.tests.τ), ∀ T : Config g.X (d+1),
        (∀ x, (T x : Amb (d+1)) = D.pred V x) →
        T ∈ chart D.tests.τ → (∀ Y, g.mean D.φ T Y ≠ 0) →
        ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
          |fderiv ℝ (g.W D.φ D.b D.incoming.U V (T := T)) 0 (Pi.single x v)| ≤
            C * (g.majorant s V x)^3 := by
  obtain ⟨P, hP, hp⟩ := weighted_prediction hB hs ha
  obtain ⟨D₁, hD₁, hrem⟩ := step_remainder_force (by omega : 3 ≤ d + 1)
    (M' := M') hr hM
  obtain ⟨H, hH, hmajor⟩ := majorant_uniform hs
  obtain ⟨U₁, hU₁, hsum₁⟩ := exp_siteDist_sum (a := r / 8 - 2*s) (by linarith)
  obtain ⟨U₂, hU₂, hsum₂⟩ := fine_exp_mass (c := r - 6*s) (by linarith) L
  obtain ⟨N, hN, hN'⟩ := noiseCorrection_uniform
  let B₁ := 1 + 2 * P * H
  have hB₁ : 1 ≤ B₁ := by dsimp [B₁]; nlinarith
  let C := D₁ * (2*P*U₁)^3 + (B+1)*2*P^2*U₂ + 4*N*P^3
  let τ₀ := (2*(B₁+1))⁻¹
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  refine ⟨C, τ₀, by dsimp [C]; positivity, hτ₀, ?_⟩
  intro g D hg hgL hφ hPr hK hτ ht p hstep V hV T htT hT hm x v hv
  have hprod : (B₁+1)*D.tests.τ ≤ 1/2 := by
    have hh := (le_inv_mul_iff₀ (show 0 < 2*(B₁+1) by positivity)).mp
      (show D.tests.τ ≤ (2*(B₁+1))⁻¹ * 1 by simpa only [mul_one] using ht)
    linarith
  have hτ1 : D.tests.τ ≤ 1 := by nlinarith
  have hsmall' : (B₁+1)^2*D.tests.τ^2 ≤ 1/2 := by
    have h := pow_le_pow_left₀ (by positivity) hprod 2
    rw [mul_pow] at h
    norm_num at h ⊢
    linarith
  have hpred (y z : g.X) := hp g D.φ D.incoming.K hPr.2.2.2.2.1
    hPr.2.2.2.2.2 (d+1) V y z
  have hpred₁ (y z : g.X) : ‖(T z : Amb (d+1)) - V (g.index y)‖ ≤
      P * (g.majorant s V y * Real.exp (2*s*siteDist (g.index y) (g.index z))) := by
    rw [htT]
    exact (hpred y z).1
  have hc := pole_chord hs.le hP.le T V hpred₁
  have hnear (y : g.X) : ‖(T y : Amb (d+1)) - V (g.index y)‖ ≤ B₁ * D.tests.τ := by
    have hh := hpred₁ y y
    rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (hmajor g (d+1) V (2*D.tests.τ) (by positivity) (fun e => (hV e).le) y)
      hP.le).trans ?_)
    dsimp [B₁]
    nlinarith
  let noise : NoiseData g D.φ T V D.tests.τ B₁ :=
    ⟨hτ, hτ1, hB₁, hφ, fun Y => Q_sum_of_mean_ne T Y (hm Y), hnear⟩
  rw [force_terms noise hsmall' hK.1 hPr.2.2.2.1 hm hT hstep.1]
  let m := g.majorant s V x
  have hmm : 0 ≤ m := majorant_nonneg g s V x
  have hR : |jet (remainder D.incoming.K D.incoming.U) T ![x] ![(v : Amb (d+1))]| ≤
      D₁ * (2*P*U₁)^3 * m^3 := by
    refine (hrem g.fine D.tests.τ D.b p _ _ hτ hstep T hT x _ hv).trans ?_
    have hsum : ∑ y, Real.exp (-(r/8)*siteDist x y) * ‖(T y : Amb (d+1)) - T x‖ ≤
        (2*P*U₁)*m := by
      calc
        _ ≤ ∑ y, (2*P*m) * Real.exp (-(r/8-2*s)*siteDist x y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hi : (siteDist (g.index x) (g.index y) : ℝ) ≤ siteDist x y :=
            by exact_mod_cast CompactForce.index_dist_le g hg x y
          refine (mul_le_mul_of_nonneg_left (hc x y) (Real.exp_nonneg _)).trans ?_
          change Real.exp _ * ((2*P*m)*Real.exp _) ≤ _
          rw [mul_left_comm, ← Real.exp_add]
          gcongr
          nlinarith
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left (hsum₁ _ x) (by positivity)).trans_eq (by ring)
    have hh := pow_le_pow_left₀ (show 0 ≤ ∑ y, Real.exp (-(r/8)*siteDist x y) *
      ‖(T y : Amb (d+1)) - T x‖ by positivity) hsum 3
    exact (mul_le_mul_of_nonneg_left hh hD₁.le).trans_eq (by ring)
  have hQ : |fderiv ℝ (ambientQuadratic (g.A D.φ D.incoming.K) ∘
      shiftedGraph T (g.predict D.φ D.incoming.K V)) 0 (Pi.single x v)| ≤
        (B+1)*2*P^2*U₂*m^3 := by
    have hrad (y : g.X) : g.predict D.φ D.incoming.K V y =
        ‖g.predict D.φ D.incoming.K V y‖ • (T y : Amb (d+1)) := by
      rw [htT, ConditionalData.pred, Grid.T, hat, smul_smul]
      have hn : ‖g.predict D.φ D.incoming.K V y‖ ≠ 0 := by
        intro hh
        simpa [htT, ConditionalData.pred, Grid.T, hat, hh] using (T y).property
      rw [mul_inv_cancel₀ hn, one_smul]
    refine (quadratic_origin hPr.1 hrad x v hv).trans ?_
    have hK' (i j : g.X) : |D.incoming.K i j| ≤ B * Real.exp (-r * siteDist i j) :=
      (hK.2.2.2 i j).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (siteDist i j)])) hB.le)
    have hA (y : g.X) := A_entry hφ hg D.incoming.K hB.le hr.le hK' x y
    calc
      _ ≤ ∑ y, ((B+1)*2*P^2*m^3) * Real.exp (-(r-6*s)*siteDist (g.index x) (g.index y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hh := (hpred x y).2
        have hy := hc x y
        change ‖(T y : Amb (d+1)) - T x‖ ≤ _ * m * _ at hy
        refine (mul_le_mul (mul_le_mul (hA y) hh (abs_nonneg _) (by positivity)) hy
          (norm_nonneg _) (by positivity)).trans_eq ?_
        change (B+1)*Real.exp _ * (P*(m*Real.exp _)^2) *
          (2*P*m*Real.exp _) = _
        rw [mul_pow, ← Real.exp_nat_mul]
        rw [show -(r-6*s)* (siteDist (g.index x) (g.index y) : ℝ) =
          -r*siteDist (g.index x) (g.index y) +
            (2 : ℝ)*(2*s*siteDist (g.index x) (g.index y)) +
            2*s*siteDist (g.index x) (g.index y) by ring, Real.exp_add, Real.exp_add]
        norm_num
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hsum₂ g hg hgL (g.index x))
          (by positivity)).trans_eq (by ring)
  have hNforce : |fderiv ℝ (noiseRemainder T D.φ V) 0 (Pi.single x v)| ≤ 4*N*P^3*m^3 := by
    refine (noise_origin noise hsmall' hN.le (fun u hu => (hN' u hu).1) x v hv
      (mul_nonneg hP.le hmm) ?_).trans_eq (by ring)
    intro y hy
    have hh := hpred₁ x y
    rw [hy, (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl, Nat.cast_zero,
      mul_zero, Real.exp_zero, mul_one] at hh
    exact hh
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hR hQ) hNforce).trans_eq (by dsimp [C]; ring)))

end

end SigmaModel.ConditionalLocalMinimum
