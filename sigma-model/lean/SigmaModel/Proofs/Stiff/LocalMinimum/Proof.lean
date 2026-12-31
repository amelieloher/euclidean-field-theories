module

public import SigmaModel.Proofs.Stiff.LocalMinimum.CriticalPoint
public import SigmaModel.Proofs.Stiff.LocalMinimum.Domain
public import SigmaModel.Proofs.Stiff.LocalMinimum.UncutData
public import SigmaModel.Proofs.Stiff.LocalMinimum.WeightedQuadratic
public import SigmaModel.Proofs.Stiff.LocalMinimum.WeightedStationarity

/-!
# ConditionalLocalMinimum, P2:L3122–3125
Apply weighted coercivity to the compressed precision at the supplied minimum.
The remainder force is cubic at zero and has a small weighted Lipschitz constant.
-/

public section

namespace SigmaModel

open Compact Stiff ConditionalLocalMinimum
open CompactMinimumComparison (A_entry fine_exp_mass)
open scoped Matrix

noncomputable section

private theorem weighted_cubes {g : Grid} {n : ℕ} (V : Config g.Y n)
    {s ε C S : ℝ} (hs : 0 ≤ s) (hsε : 3*s ≤ ε/2) (hC : 0 ≤ C)
    (x : g.X) (hmass : ∑ y : g.X,
      Real.exp (-(ε/2)*siteDist (g.index x) (g.index y)) ≤ S) :
    (∑ y : g.X, Real.exp (-ε*siteDist (g.index x) (g.index y)) *
      (C*(g.majorant s V y)^3)) ≤ C*(g.majorant s V x)^3*S := by
  let W (y : g.X) := Real.exp (-ε*siteDist (g.index x) (g.index y))
  let F (y : g.X) := C*(g.majorant s V y)^3
  change ∑ y, W y * F y ≤ _
  calc
    _ ≤ ∑ y, (C*(g.majorant s V x)^3) *
        Real.exp (-(ε/2)*siteDist (g.index x) (g.index y)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hh := pow_le_pow_left₀ (CompactLocalCentres.majorant_nonneg g s V y)
        (majorant_shift hs V x y) 3
      calc
        _ ≤ W y * (C*(Real.exp (s*siteDist (g.index x) (g.index y))*
            g.majorant s V x)^3) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hC) (by positivity)
        _ = (C*(g.majorant s V x)^3) *
            Real.exp ((3*s-ε)*siteDist (g.index x) (g.index y)) := by
          rw [show (3*s-ε)*(siteDist (g.index x) (g.index y) : ℝ) =
            -ε*siteDist (g.index x) (g.index y) +
              (3 : ℝ)*(s*siteDist (g.index x) (g.index y)) by ring, Real.exp_add,
            show Real.exp (3 * (s*siteDist (g.index x) (g.index y))) =
              (Real.exp (s*siteDist (g.index x) (g.index y)))^3 by
                exact Real.exp_nat_mul _ 3]
          dsimp [W]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (by positivity [CompactLocalCentres.majorant_nonneg g s V x])
          nlinarith [Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) (g.index y))]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hmass
        (by positivity [CompactLocalCentres.majorant_nonneg g s V x])

theorem ConditionalLocalMinimum.proof : ConditionalLocalMinimum.Stmt := by
  intro d hd c B a csp hc hB ha hcsp
  obtain ⟨L₀, hL₀, τd, hτd, _, hdom⟩ := uniform_domain (by omega : 3 ≤ d+1) ha hB
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL _ trunc M M' hM _
  let γ := c/(L : ℝ)^2
  have hγ : 0 < γ := by
    have : 0 < L := by omega
    dsimp [γ]
    positivity
  let r := csp/8
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨ε, hε, hεr, hquad⟩ := weighted_quadratic (L := L) hγ hr
    (show 0 < B+1 by positivity)
  let s := min (a/8) (min (csp/32) (ε/6))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsa : 4*s < a := by linarith [min_le_left (a/8) (min (csp/32) (ε/6))]
  have hsr : 32*s ≤ csp := by
    dsimp [s]
    linarith [(min_le_right (a/8) _).trans (min_le_left (csp/32) (ε/6))]
  have hsε : 3*s ≤ ε/2 := by
    dsimp [s]
    linarith [(min_le_right (a/8) _).trans (min_le_right (csp/32) (ε/6))]
  obtain ⟨C₀, τf, hC₀, hτf, hforce⟩ :=
    tangent_force (L := L) (c := c) (M' := M') hd hB hcsp hM hs hsa hsr
  obtain ⟨P, J, τu, hP, hJ, hτu, huncut⟩ :=
    uniform_uncut (c := c) (L := L) (M' := M') hd hB ha hcsp hM
  obtain ⟨N, hN, hnoise⟩ := CompactForce.noiseCorrection_uniform
  obtain ⟨A, hA, harea⟩ := CompactForce.areaScalar_bound (d+1)
  obtain ⟨K, hK, hcut⟩ := cut_derivative_bound (d := d) trunc
  obtain ⟨H, hH, hmass⟩ := fine_exp_mass (c := r/2) (by positivity) L
  obtain ⟨S, hS, hsum⟩ := fine_exp_mass (c := ε/2) (by positivity) L
  let C := 32*J + 20*P*(2*P+1) + 4*N*((4*P+4)^2+16*(P+1)^2) + A
  have hC : 0 < C := by dsimp [C]; positivity
  let τ₀ := min τd (min τf (min τu (Real.sqrt (γ/(4*K*C*H)))))
  refine ⟨2*K/(γ/2)*C₀*S, s, τ₀, by positivity, hs, by dsimp [τ₀]; positivity, ?_⟩
  intro g hgL hg D hφ htr hτ hτ₀ hb hPrec hQuadr p hstep V hV E hE zstar hzstar x
  let τ := D.tests.τ
  let T := poleConfig D V E hE
  have hT (x : g.X) : D.pred V x = (T x : Amb (d+1)) := rfl
  have hET : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E := hE
  have hdom' := hdom g D.φ D.incoming.K hg (hgL ▸ hL) hφ
    hPrec.2.2.2.2.2 hPrec.2.2.2.2.1 τ hτ (hτ₀.trans (min_le_left _ _))
    V hV T (fun y => (hT y).symm)
  have hh (y : g.X) : ‖(0 : TangentCoords T) y‖ ≤ τ/16 := by
    simp only [Pi.zero_apply, norm_zero]
    positivity
  obtain ⟨q, hq, hqc, hqm⟩ := hdom'.2 0 hh
  have heq : q = T := by
    funext y
    exact Subtype.ext (by simpa [movingChart, Bg.spinGraphChart] using hq y)
  subst q
  have hrow (Y : g.Y) := CompactForce.Q_sum_of_mean_ne T Y (hqm Y)
  have hτf' : τ ≤ τf := hτ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτu' : τ ≤ τu := hτ₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hData := huncut g D hg hgL hφ hPrec hQuadr hτ hτu' p hstep V hV T
    (fun y => (hT y).symm) hdom'.1 hrow hdom'.2
  have hb₀ : 0 < D.b := (show 0 < (τ^2)⁻¹ by positivity).trans_le hb
  have hb' : D.b⁻¹ ≤ τ^2 := by
    simpa only [inv_inv] using (inv_le_inv₀ hb₀ (show 0 < (τ^2)⁻¹ by positivity)).2 hb
  let z := chartEquiv E hET zstar
  let u := tangentCut D.trunc τ T z
  let Q := tangentQuad T (g.A D.φ D.incoming.K)
  let R := g.W D.φ D.b D.incoming.U V - Q
  let W (y : g.X) := Real.exp (-ε*siteDist (g.index x) (g.index y))
  let F (y : g.X) := C₀*(g.majorant s V y)^3
  let K₁ (i j : g.X) := C*τ^2*Real.exp (-r*siteDist (g.index i) (g.index j))
  have hu (y : g.X) := tangentCut_norm D.trunc hτ hET z y
  have hCu := tangentCut_derivative (χ := D.trunc) hτ (by rw [htr]; exact hcut τ hτ) hET z
  have hub (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : g.X) : ‖(t • u) y‖ ≤ τ/16 := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hu y).1
  have hR (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 R (t • u) :=
    (uncut_smooth hData D.b (t • u) (hub t ht)).sub (tangentQuad_smooth T _).contDiffAt
  have hR' : DifferentiableAt ℝ R u := by
    simpa only [one_smul] using (hR 1 (by norm_num)).differentiableAt (by decide)
  have hstat := clipped_stationary hET hT zstar hzstar hCu.1 hR'
  have hHess (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (i j : g.X) (v : Bg.SpinTangent (T i)) (w : Bg.SpinTangent (T j)) (hv : ‖v‖ ≤ 1)
      (hw : ‖w‖ ≤ 1) :
      |iteratedFDeriv ℝ 2 R (t • u) ![Pi.single i v, Pi.single j w]| ≤ K₁ i j :=
    uncut_hessian hData hg hr.le hJ.le hN hnoise hA harea hb₀ hb' (t • u) (hub t ht)
      i j v w hv hw
  have hF := residual_force hPrec.1 u hR hHess
    (hforce g D hg hgL hφ hPrec hQuadr hτ hτf' p hstep V hV T
      (fun y => (hT y).symm) hqc hqm)
  have hdec (i j : g.X) : |g.A D.φ D.incoming.K i j| ≤
      (B+1)*Real.exp (-r*siteDist (g.index i) (g.index j)) := by
    apply A_entry hφ hg _ hB.le hr.le _ i j
    intro i j
    refine (hQuadr.2.2.2 i j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    dsimp [r]
    nlinarith [Nat.cast_nonneg (α := ℝ) (siteDist i j)]
  have hcoer := hquad g hg hgL (d+1) T _ hPrec.1
    (fun f => by simpa [γ, hgL] using hPrec.2.1 f) hdec (g.index x) z
  have hk (i j : g.X) : K₁ i j * (W i / W j) ≤
      C*τ^2*Real.exp (-(r/2)*siteDist (g.index i) (g.index j)) := by
    dsimp only [K₁, W]
    rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hh : (siteDist (g.index x) (g.index j) : ℝ) ≤
        siteDist (g.index x) (g.index i) + siteDist (g.index i) (g.index j) :=
      by exact_mod_cast CompactLocalCentres.siteDist_triangle (g.index x) (g.index i) (g.index j)
    nlinarith [mul_le_mul_of_nonneg_right hεr
      (Nat.cast_nonneg (α := ℝ) (siteDist (g.index i) (g.index j)))]
  have hkr (i : g.X) : ∑ j, K₁ i j * (W i / W j) ≤ C*τ^2*H := by
    refine (Finset.sum_le_sum fun j _ => hk i j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hmass g hg hgL _) (by positivity)
  have hkc (j : g.X) : ∑ i, K₁ i j * (W i / W j) ≤ C*τ^2*H := by
    refine (Finset.sum_le_sum fun i _ => hk i j).trans ?_
    simp_rw [Bg.PathGeometry.dist_comm _ (g.index j), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hmass g hg hgL _) (by positivity)
  have hsmall : K*(C*τ^2*H) ≤ (γ/2)/2 := by
    have hle : τ ≤ Real.sqrt (γ/(4*K*C*H)) := hτ₀.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have hh := pow_le_pow_left₀ hτ.le hle 2
    rw [Real.sq_sqrt (by positivity)] at hh
    have hh' := (le_div_iff₀ (by positivity : 0 < 4*K*C*H)).mp hh
    nlinarith
  have hdisp := weighted_stationarity z u Q R (fderiv ℝ (tangentCut D.trunc τ T) z)
    W F K₁ (show 0 < γ/2 by positivity) hK.le hsmall
    (fun _ => Real.exp_pos _) (fun y => (hu y).2) hCu.2
    (fun y => by positivity [CompactLocalCentres.majorant_nonneg g s V y])
    (fun _ _ => by dsimp [K₁]; positivity) hkr hkc hF hcoer hstat x
  have hsum' := weighted_cubes V hs.le hsε hC₀.le x (hsum g hg hgL (g.index x))
  have hwx : W x = 1 := by simp [W, (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl]
  rw [hwx, one_mul] at hdisp
  rw [← chartEquiv_norm hET]
  exact hdisp.trans ((mul_le_mul_of_nonneg_left hsum' (by positivity)).trans_eq (by ring))

end

end SigmaModel

