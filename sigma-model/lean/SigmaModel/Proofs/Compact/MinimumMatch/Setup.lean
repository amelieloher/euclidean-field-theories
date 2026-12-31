module

public import SigmaModel.Proofs.Compact.MinimumMatch.MinimumInterior
public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Statements.Compact.Centres

/-!
# Uniform constants for the minimum comparison, P2:L1049–1074.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- The consequences of the force estimate needed for each chart in the comparison. -/
structure ChartControl {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (I : Incoming g n) (b τ a ε G : ℝ) (V : Config g.Y n) (T : Config g.X n) : Prop where
  smooth : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ / 32) →
    ContDiffAt ℝ 2 (fun w : TangentCoords T => g.W φ b I.U V w) z
  weighted : ∀ (o : g.Y) (z : TangentCoords T), (∀ x, ‖z x‖ ≤ τ / 32) →
    ∀ d : TangentCoords T,
    a * ∑ x, (Real.exp (-ε * siteDist o (g.index x)) * ‖d x‖) ^ 2 ≤
      iteratedFDeriv ℝ 2 (fun w : TangentCoords T => g.W φ b I.U V w) z
        ![d, fun x => Real.exp (-ε * siteDist o (g.index x)) ^ 2 • d x]
  gradient : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ / 32) →
    ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
      |fderiv ℝ (fun w : TangentCoords T => g.W φ b I.U V w) z (Pi.single x v)| ≤ G
  diagonal : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ / 32) →
    ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 (fun w : TangentCoords T => g.W φ b I.U V w) z
        ![Pi.single x v, Pi.single x v]| ≤ G
  interior : ∀ u : TangentCoords T, (∀ x, ‖u x‖ ≤ τ / 32) →
    (∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ τ / 32) →
      g.W φ b I.U V u ≤ g.W φ b I.U V z) →
    ∀ x, ‖u x‖ ≤ τ / 1024

/-- Choose constants uniformly for the comparison on every legal grid. -/
theorem comparison_setup (hcov : CompactCovariance.Stmt) (hforce : CompactMinimumForce.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (cstar Cstar csp C rate : ℝ) (hcstar : 0 < cstar) (hCstar : 0 < Cstar)
    (hcsp : 0 < csp) (hC : 0 < C) (hrate : 0 < rate) (L : ℕ) (hL : 10 ≤ L) :
    ∃ a ε G τ₀ : ℝ, 0 < a ∧ 0 < ε ∧ 0 < G ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
      ∀ (g : Grid) (I : Incoming g n), g.Legal → g.L = L →
        IsRegularEnergy τ C rate I.U → IsScalarHessian I.U I.K →
        IsQuadratic cstar Cstar csp I.K → g.PredictionBound φ I.K cstar Cstar →
        g.CoordinateDomain (n := n) φ I.K τ →
      ∀ V ∈ chart (8 * τ), ∀ T : Config g.X n,
        (∀ x, (T x : Amb n) = g.T φ I.K V x) →
        ChartControl g φ I b τ a ε G V T := by
  obtain ⟨a, B, ρ, ha, hB, hρ, hc⟩ := hcov φ hφ cstar Cstar csp hcstar hCstar hcsp L hL
  obtain ⟨D, η, τF, hD, hη, hτF, hτF1, hf⟩ :=
    hforce n hn φ hφ cstar Cstar csp hcstar hCstar hcsp L hL C rate hC hrate
  let c := min η (2 * csp)
  have hc0 : 0 < c := lt_min hη (by positivity)
  let M := Cstar + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨e, ε, he, hε, hw⟩ := weighted_hessian (L := L) ha hc0 hM
  obtain ⟨B₀, hB₀, hm₀⟩ := fine_exp_mass (show 0 < 2 * ε by positivity) L
  obtain ⟨B₁, hB₁, hm₁⟩ := fine_exp_mass hc0 L
  let G := D + (M + e) * B₁ + M + e + 1
  have hG : 0 < G := by dsimp [G]; positivity
  let τ₀ := min τF (min (Real.sqrt (e / (2 * D)))
    (Real.sqrt ((a / 2) / (1024 * (Real.sqrt B₀ * D + 1)))))
  have hτ₀ : 0 < τ₀ := lt_min hτF (lt_min (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_pos.2 (by positivity)))
  have hτ₀F : τ₀ ≤ τF := min_le_left _ _
  refine ⟨a / 2, ε, G, τ₀, by positivity, hε, hG, hτ₀, hτ₀F.trans_lt hτF1, ?_⟩
  intro τ hτ hτle b hb g I hg hLg hU hess hK hP hdom V hV T hT
  have hτF' : τ ≤ τF := hτle.trans hτ₀F
  have hτ1 : τ < 1 := hτF'.trans_lt hτF1
  have hb0 : 0 < b := (inv_pos.mpr (sq_pos_of_pos hτ)).trans_le hb
  have hbinv : b⁻¹ ≤ τ ^ 2 := by
    have h := inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hτ)) hb
    simpa using h
  have hsmall : D * (τ ^ 2 + b⁻¹) ≤ e := by
    have ht : τ ≤ Real.sqrt (e / (2 * D)) :=
      hτle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht' := (sq_le_sq₀ hτ.le (Real.sqrt_nonneg _)).2 ht
    rw [Real.sq_sqrt (by positivity)] at ht'
    have h := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp ht'
    nlinarith
  obtain ⟨hcoer, _, _, _, hAP, hrow⟩ := hc g I.K hg hLg hK
  obtain ⟨hgrad, hH⟩ := hf τ hτ hτF' b hb g I hg hLg hU hess hK hP hrow hAP hdom V hV T hT
  let F := fun z : TangentCoords T => g.W φ b I.U V z
  have hsm (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) : ContDiffAt ℝ 2 F z :=
    (W_smooth g φ b τ I.U I.K V hU.1 hdom hτ hτ1 hV T hT hz).of_le (by norm_num)
  have hA (x y : g.X) :
      |g.A φ I.K x y| ≤ M * Real.exp (-c * siteDist (g.index x) (g.index y)) := by
    refine (A_entry hφ hg I.K hCstar.le (by positivity : 0 ≤ 2 * csp)
      (fun x y => by simpa [neg_mul, mul_assoc] using hK.2.2.2 x y) x y).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le
    have hc' : c ≤ 2 * csp := min_le_right _ _
    nlinarith [show 0 ≤ (siteDist (g.index x) (g.index y) : ℝ) by positivity]
  have hHu (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
      (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
      (hv : ‖v‖ ≤ 1) (hv' : ‖w‖ ≤ 1) :
      |iteratedFDeriv ℝ 2 F z ![Pi.single x v, Pi.single y w] -
        g.A φ I.K x y * inner ℝ (v : Amb n) (w : Amb n)| ≤
        e * Real.exp (-c * siteDist (g.index x) (g.index y)) := by
    refine (hH z hz x y v w hv hv').trans ?_
    apply mul_le_mul hsmall (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le he.le
    have hc' : c ≤ η := min_le_left _ _
    nlinarith [show 0 ≤ (siteDist (g.index x) (g.index y) : ℝ) by positivity]
  have hweighted (o : g.Y) (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
      (d : TangentCoords T) :
      a / 2 * ∑ x, (Real.exp (-ε * siteDist o (g.index x)) * ‖d x‖) ^ 2 ≤
        iteratedFDeriv ℝ 2 F z ![d, fun x => Real.exp (-ε * siteDist o (g.index x)) ^ 2 • d x] := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hw g hg hLg T (g.A φ I.K) (fderiv ℝ (fderiv ℝ F) z) hcoer hA
      (fun x y v w hv hw => by
        simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          using hHu z hz x y v w hv hw) o d
  have hHd (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
      (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)) :
      |iteratedFDeriv ℝ 2 F z ![Pi.single x v, Pi.single y w]| ≤
        (M + e) * Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖w‖ := by
    have h := entry_scale T (g.A φ I.K) (fderiv ℝ (fderiv ℝ F) z)
      (fun x y => e * Real.exp (-c * siteDist (g.index x) (g.index y)))
      (fun x y v w hv hw => by
        simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          using hHu z hz x y v w hv hw) x y v w
    have h' : |iteratedFDeriv ℝ 2 F z ![Pi.single x v, Pi.single y w] -
        g.A φ I.K x y * inner ℝ (v : Amb n) (w : Amb n)| ≤
        e * Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖w‖ := by
      simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h
    let t := iteratedFDeriv ℝ 2 F z ![Pi.single x v, Pi.single y w]
    let z₀ := g.A φ I.K x y * inner ℝ (v : Amb n) (w : Amb n)
    have hi : |z₀| ≤ M * Real.exp (-c * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖w‖ := by
      dsimp only [z₀]
      rw [abs_mul]
      exact (mul_le_mul (hA x y) (abs_real_inner_le_norm _ _) (abs_nonneg _)
        (by positivity)).trans_eq
        (by change M * _ * (‖v‖ * ‖w‖) = _; ring)
    change |t| ≤ _
    have ht : |t - z₀| ≤ _ := h'
    have heq : t - z₀ + z₀ = t := by ring
    calc
      _ ≤ |t - z₀| + |z₀| := by simpa only [heq] using abs_add_le (t - z₀) z₀
      _ ≤ _ := (add_le_add ht hi).trans_eq (by ring)
  refine ⟨hsm, hweighted, ?_, ?_, ?_⟩
  · intro z hz x v hv
    have h := gradient_box_bound T (by positivity : 0 ≤ τ / 32) hsm hgrad
      (fun x y => (M + e) * Real.exp (-c * siteDist (g.index x) (g.index y)))
      (fun _ _ => by positivity)
      (B := (M + e) * B₁) (fun y => by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Bg.PathGeometry.dist_comm] using hm₁ g hg hLg (g.index y))
      hHd z hz x v hv
    have ht : τ ^ 3 ≤ 1 := by
      exact pow_le_one₀ hτ.le hτ1.le
    have he := mul_le_mul_of_nonneg_left ht hD.le
    have he' := mul_le_mul_of_nonneg_left (show τ / 32 ≤ 1 by linarith)
      (show 0 ≤ (M + e) * B₁ by positivity)
    exact h.trans (by dsimp [G]; linarith)
  · intro z hz x v hv
    have h := hHd z hz x x v v
    simp only [siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, Nat.add_zero,
      Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hv
      (norm_nonneg _) (by positivity)).trans (by dsimp [G]; nlinarith))
  · intro u hu hmin x
    have h := coordinate_bound T (by positivity : 0 ≤ τ / 32)
      (show 0 < a / 2 by positivity) hε hB₀.le
      (show 0 ≤ D * τ ^ 3 by positivity) (hm₀ g hg hLg) hsm hweighted hgrad u hu hmin x
    have ht : τ ≤ Real.sqrt ((a / 2) / (1024 * (Real.sqrt B₀ * D + 1))) :=
      hτle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ht' := (sq_le_sq₀ hτ.le (Real.sqrt_nonneg _)).2 ht
    rw [Real.sq_sqrt (by positivity)] at ht'
    have hsmall := (le_div_iff₀ (show 0 < 1024 * (Real.sqrt B₀ * D + 1) by positivity)).mp ht'
    refine h.trans ?_
    apply (mul_le_mul_iff_of_pos_right (show 0 < a / 2 by positivity)).mp
    calc
      _ = (Real.sqrt B₀ * D) * τ ^ 3 := by field_simp
      _ ≤ (a / 2) * τ / 1024 := by
        have h' := mul_le_mul_of_nonneg_right hsmall hτ.le
        nlinarith [sq_nonneg τ]
      _ = _ := by ring

end SigmaModel.CompactMinimumComparison
