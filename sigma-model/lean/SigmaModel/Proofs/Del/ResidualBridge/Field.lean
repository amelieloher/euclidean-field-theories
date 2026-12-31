module

public import SigmaModel.Statements.Del.Residual
public import SigmaModel.Proofs.Del.ResidualBridge.Potential
public import SigmaModel.Proofs.Del.ResidualBridge.Covariance
public import SigmaModel.Proofs.Stiff.Inverse.Centre

/-!
# DelResidualBridge: the residual law at one coarse field (P2:L3771–3848)

The three assertions about the compact residual law at one coarse field of the chart: it is a
probability law, its spins have Gaussian tails about the minimum, and covariances are controlled
by the site gradients. The inputs are the conclusions at this field of the conditional inverse
and of the disk extension.
-/

public section

namespace SigmaModel.DelResidualBridge

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Hist
open SigmaModel.DiskRepresentation SigmaModel.GradResidualPoincare
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

/-- A minimum spin is the chart of the unique minimiser of the conditional potential in any
frame at the prediction. -/
theorem minimum_eq_spin {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ) (zstar : EuclidCoords g.X d)
    (hz : ∀ x, ‖euclidSite zstar x‖ ≤ D.tests.τ / 32)
    (huniq : ∀ z, D.W V E z ≤ D.W V E zstar → z = zstar) (S : Config g.X (d+1))
    (hS : g.IsMinimum D.φ D.b D.tests.τ D.incoming.K D.incoming.U V S) (x : g.X) :
    (S x : Amb (d+1)) = spinAt (D.pred V x) (E x) (euclidSite zstar x) := by
  obtain ⟨T, hT0, t, ht, hspin, hmin⟩ := hS
  have hT : ∀ y, (T y : Amb (d+1)) = D.pred V y := hT0
  have hTp : (fun y => (T y : Amb (d+1))) = D.pred V := funext hT
  have hET : Stiff.IsFrame (fun y => (T y : Amb (d+1))) E := hTp ▸ hE
  have hnorm (y : g.X) (v : Amb d) : ‖E y v‖ = ‖v‖ := by
    obtain ⟨e, he⟩ := (hE y).2.1
    rw [he, e.norm_map]
  have hW (z : EuclidCoords g.X d) (s : TangentCoords T)
      (hs : ∀ y, E y (euclidSite z y) = (s y : Amb (d+1)))
      (hn : ∀ y, ‖euclidSite z y‖ = ‖s y‖) (hb : ∀ y, ‖s y‖ ≤ D.tests.τ / 32) :
      D.W V E z = g.W D.φ D.b D.incoming.U V s := by
    have hcut (y : g.X) :
        cutCoord D.trunc D.tests.τ (euclidSite z y) = euclidSite z y := by
      rw [cutCoord, D.trunc.one, one_smul]
      apply (div_le_iff₀ hτ).2
      rw [hn]
      linarith [hb y]
    have hq : D.q V E z = movingChart s := by
      funext y
      rw [ConditionalData.q, hcut, movingChart, Bg.spinGraphChart, spinAt, ← hT, hs, hn]
    unfold ConditionalData.W Grid.W
    simp only [hcut, hq, hn, add_sub_cancel_right]
  choose v hv using fun y => ConditionalInverse.frame_surjective_tangent hET y (t y)
  let z : EuclidCoords g.X d := fun c => v c.1 c.2
  have hsite (y : g.X) : euclidSite z y = v y := WithLp.toLp_ofLp 2 (v y)
  have hn (y : g.X) : ‖euclidSite z y‖ = ‖t y‖ := by
    rw [hsite, ← hnorm y (v y), hv]
    rfl
  let s : TangentCoords T := fun y => ⟨E y (euclidSite zstar y),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [hT]; exact (hE y).2.2 _)⟩
  have hsn (y : g.X) : ‖euclidSite zstar y‖ = ‖s y‖ := (hnorm y _).symm
  have hsb (y : g.X) : ‖s y‖ ≤ D.tests.τ / 32 := (hsn y).symm.le.trans (hz y)
  have hzz : z = zstar := by
    refine huniq z ?_
    rw [hW z t (fun y => by rw [hsite, hv]) hn ht, hW zstar s (fun y => rfl) hsn hsb]
    exact hmin s hsb
  rw [← hzz, hspin, movingChart, Bg.spinGraphChart, spinAt, hT, hsite, hv]
  rw [← hsite, hn]

/-- The covariance clause of `DelResidualControl` at one coarse field. -/
theorem covariance_at {g : Grid} {D : ConditionalData g 2} {V : Config g.Y 3}
    {e : g.X → Amb 2 →ₗᵢ[ℝ] Amb 3} (H : Setting D V e) (hg : g.Legal)
    (he : ∀ x a, ⟪(D.centres V x : Amb 3), e x a⟫ = 0)
    (hστ : D.tests.σ ≤ D.tests.τ / 128) (hτ1 : D.tests.τ < 1)
    (hbond : ∀ (x : g.X) m,
      ‖(D.centres V (x + step g.fine g.fine m) : Amb 3) - D.centres V x‖ ≤ D.tests.τ / 4)
    {K : ℝ} (hK : 0 ≤ K)
    (hspin : ∀ (T : Amb 3) (e : Amb 2 →ₗᵢ[ℝ] Amb 3), ‖T‖ = 1 → (∀ a, ⟪T, e a⟫ = 0) →
      ∀ z : Amb 2, ∃ A : Amb 2 →L[ℝ] Amb 3,
        HasFDerivAt (fun y => spinAt T e (cutCoord D.trunc D.tests.τ y)) A z ∧
        ∀ v, ⟪spinAt T e (cutCoord D.trunc D.tests.τ z), A v⟫ = 0 ∧ ‖A v‖ ≤ K * ‖v‖)
    {cs Cs : ℝ} (hcs : 0 < cs) (hCs : 0 < Cs)
    (hext : ∀ E : Frame 2 g.X, Stiff.IsFrame (fun x => (D.centres V x : Amb 3)) E →
      EuclidPotential (centreExtension D V E) (cs / (g.L : ℝ)^2) ∧
      ConditionalRange cs Cs (centreExtension D V E) ∧
      ∀ z ∈ diskDomain D.tests.σ,
        centreExtension D V E z = diskBase D V E (Function.Embedding.refl g.X) z)
    {C rate : ℝ}
    (hC : 4 * K^2 * (2 * (g.L : ℝ)^2 / cs * Real.exp (8 * covRate cs Cs)) ≤ C)
    (hrate : rate ≤ covRate cs Cs)
    (f h : Config g.X 3 → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)))
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension h) (ambientChart (chart D.tests.τ))) :
    D.b * ‖histCov (compactResidual D V) h f‖ ≤
      C * ∑ x, ∑ y, Real.exp (-rate * siteDist (g.index x) (g.index y)) *
        Real.sqrt (∫ q, complexSiteSq h q x ∂compactResidual D V) *
        Real.sqrt (∫ q, complexSiteSq f q y ∂compactResidual D V) := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have hσ1 := H.σ_le
  obtain ⟨hpot, hrange, hagree⟩ := hext (fun x => e x)
    fun x => ⟨by simp, ⟨e x, rfl⟩, he x⟩
  have hρ : diskRadius D.tests.σ < 1/4 :=
    (diskRadius_le_two_mul hσ.le).trans_lt (by linarith)
  have hdisk := disk_covariance H hg hρ (by linarith) hcs hCs hpot hrange hagree
  have hcov := complex_covariance H hστ hτ1 hbond hK
    (fun y z => hspin _ (e y) (by simp) (he y) z)
    (W := fun x y => 2 * (g.L : ℝ)^2 / cs * Real.exp (8 * covRate cs Cs) *
      Real.exp (-covRate cs Cs * siteDist (g.index x) (g.index y)))
    (fun x y => by positivity) hdisk f h hf hh
  refine hcov.trans ?_
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hexp : Real.exp (-covRate cs Cs * siteDist (g.index x) (g.index y)) ≤
      Real.exp (-rate * siteDist (g.index x) (g.index y)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Nat.cast_nonneg _))
  have hm := mul_le_mul hC hexp (Real.exp_nonneg _) hC0
  have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (Real.sqrt_nonneg (∫ q, complexSiteSq h q x ∂compactResidual D V)))
    (Real.sqrt_nonneg (∫ q, complexSiteSq f q y ∂compactResidual D V))
  refine le_of_eq_of_le ?_ (hm'.trans_eq ?_)
  · ring
  · ring

end SigmaModel.DelResidualBridge
