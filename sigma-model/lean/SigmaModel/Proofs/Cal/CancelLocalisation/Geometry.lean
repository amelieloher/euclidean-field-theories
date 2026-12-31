module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Del.ResidualBridge.Tail
public import SigmaModel.Proofs.Stiff.DiskExtension.Geometry
public import SigmaModel.Proofs.Compact.Covariance.Prediction
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Compact.Margins.Distance
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometry of one reverse step, P2:L4891 (for `CalCancelLocalisation`)

Elementary facts on the graph chart around the normalised prediction, the source of
the regular input of the Taylor minimum, and the residual tail measured from the
prediction instead of from the image of the minimiser.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff Matrix

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Grad

/-- Convexity with a smaller constant. -/
theorem euclidPotential_mono {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {W : EuclidCoords ι d → ℝ} {γ γ' : ℝ} (h : EuclidPotential W γ') (hγ : 0 < γ)
    (hle : γ ≤ γ') : EuclidPotential W γ :=
  ⟨hγ, h.2.1, fun z v => (mul_le_mul_of_nonneg_right hle
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h.2.2.1 z v), h.2.2.2⟩

/-- The inverse bound with a larger constant. -/
theorem inverseBound_mono {g : Grid} {d : ℕ} {b a C C' : ℝ} {W : EuclidCoords g.X d → ℝ}
    (h : ConditionalInverseBound b a C W) (hC : C ≤ C') :
    ConditionalInverseBound b a C' W := by
  intro j hj hj7 p hp f hf
  obtain ⟨u, du, hu, hx⟩ := h j hj hj7 p hp f hf
  refine ⟨u, du, hu, fun x => ⟨(hx x).1, (hx x).2.trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg

/-- The graph chart differs from its base point by at most twice the coordinate. -/
theorem norm_spinAt_sub_le {d : ℕ} {T : Amb (d+1)} (hT : ‖T‖ = 1)
    (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) {z : Amb d} (hz : ‖z‖ ≤ 1) :
    ‖spinAt T e z - T‖ ≤ 2*‖z‖ := by
  have h1 : Real.sqrt (1 - ‖z‖^2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith [sq_nonneg ‖z‖]
  have h2 : 1 - ‖z‖ ≤ Real.sqrt (1 - ‖z‖^2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [norm_nonneg z]
  have h3 : spinAt T e z - T = (Real.sqrt (1 - ‖z‖^2) - 1) • T + e z := by
    rw [spinAt, sub_smul, one_smul]
    abel
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hT, mul_one, e.norm_map, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- The edge average of a field with small unit differences. -/
theorem edgeAverage_le {R : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E]
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (v : Site R R → E)
    (h : ∀ x y, siteDist x y = 1 → ‖v y - v x‖ ≤ δ) (x : Site R R) :
    edgeAverage α v x ≤ CompactMargins.expMass α * (7*δ) := by
  have hcard (y : Site R R) :
      ((Finset.univ.filter fun w => siteDist y w = 1).card : ℝ) ≤ 49 := by
    have h1 := CompactMargins.site_exp_sum (R := R) one_pos y
    have h2 : ∑ _w ∈ Finset.univ.filter (fun w => siteDist y w = 1), Real.exp (-1 : ℝ) ≤
        ∑ w, Real.exp (-1 * (siteDist y w : ℝ)) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w hw => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Real.exp_nonneg _)
      rw [(Finset.mem_filter.mp hw).2]
      simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : CompactMargins.expMass 1 = 16 := by
      rw [CompactMargins.expMass_of_le_one le_rfl]
      norm_num
    have h4 := h2.trans (h1.trans_eq h3)
    have h5 : Real.exp 1 < 3 := Real.exp_one_lt_three
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h4
    linarith
  have hvar (y : Site R R) : edgeVariation v y ≤ 7*δ := by
    unfold edgeVariation
    rw [Real.sqrt_le_left (by positivity), ← Finset.sum_filter]
    refine le_trans (Finset.sum_le_card_nsmul _ _ (δ^2) fun w hw => ?_) ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (h y w (Finset.mem_filter.mp hw).2) 2
    · rw [nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right ((hcard y).trans_eq (by norm_num)) (sq_nonneg _)
  unfold edgeAverage
  refine (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hvar y) (Real.exp_nonneg _)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (CompactMargins.site_exp_sum hα x) (by positivity)

/-- A coercive symmetric matrix is positive definite. -/
theorem posDef_of_coercive {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (ht : A.transpose = A) {c : ℝ} (hc : 0 < c)
    (h : ∀ f, c * ∑ x, f x^2 ≤ quadratic A f) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun f hf => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ht]
  · have h1 : star f ⬝ᵥ A *ᵥ f = quadratic A f := by
      simp only [dotProduct, Matrix.mulVec, quadratic, star_trivial, Finset.mul_sum, mul_assoc]
    rw [h1]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    have h2 : 0 < ∑ x, f x^2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ x,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))⟩
    exact (mul_pos hc h2).trans_le (h f)

/-- The normalised prediction of a smooth coarse field moves little across a fine bond. -/
theorem transport_small (d : ℕ) (hd : 2 ≤ d) (a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    ∃ τp : ℝ, 0 < τp ∧ ∃ L₀ : ℕ, ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
      g.Legal → L₀ ≤ g.L → (∀ x, ∑ Y, g.P φ K x Y = 1) → g.PredictionBound φ K a B →
      ∀ u : ℝ, 0 < u → u ≤ τp → ∀ V : Config g.Y (d+1), (∀ e, chord V e ≤ u) →
      ∀ (x : g.X) μ, 3/4 < ‖g.predict φ K V x‖ ∧
        ‖g.T φ K V (x + step g.fine g.fine μ) - g.T φ K V x‖ ≤ u/100 := by
  obtain ⟨Dp, τp, hDp, hτp, htr⟩ :=
    CompactPredictionTransfer.proof (d+1) (by omega) a B ha hB
  refine ⟨τp, hτp, ⌈100*Dp⌉₊ + 1, fun g φ K hleg hL hP hPB u hu huτ V hV x μ => ?_⟩
  obtain ⟨-, h2, h3⟩ := htr g φ K hleg hP hPB u hu huτ V hV x μ
  refine ⟨h2, ?_⟩
  have hLD : 100*Dp ≤ (g.L:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.le_succ _).trans hL)
  have hLpos : (0:ℝ) < g.L := lt_of_lt_of_le (mul_pos (by norm_num) hDp) hLD
  refine le_of_mul_le_mul_left (h3.trans ?_) hLpos
  have := mul_le_mul_of_nonneg_right hLD hu.le
  linarith

/-- Centres close to the normalised prediction are close to the coarse spins and smooth. -/
theorem centres_near (d : ℕ) (hd : 2 ≤ d) (a B : ℝ) (ha : 0 < a) (hB : 0 < B) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ Cc ac : ℝ, 0 < Cc → 0 < ac → ∃ τc : ℝ, 0 < τc ∧
      ∀ (g : Grid), g.Legal → L₀ ≤ g.L → ∀ (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
        (∀ x, ∑ Y, g.P φ K x Y = 1) → g.PredictionBound φ K a B →
        ∀ τ : ℝ, 0 < τ → τ ≤ τc → ∀ S : Config g.Y (d+1) → Config g.X (d+1),
        (∀ U ∈ chart (4*τ), ∀ x, ‖(S U x : Amb (d+1)) - g.T φ K U x‖ ≤
          Cc * (τ^2 * g.majorant ac U x + g.majorant ac U x^2)) →
        ∀ U : Config g.Y (d+1), (∀ e, chord U e ≤ 2*τ) →
          (∀ x, ‖(S U x : Amb (d+1)) - U (g.index x)‖ ≤ 1/4) ∧
          ∀ (x : g.X) μ, ‖(S U (x + step g.fine g.fine μ) : Amb (d+1)) - S U x‖ ≤ τ/4 := by
  obtain ⟨L₀, hL₀, geo⟩ := CentreDiskExtension.centre_geometry (d+1) (by omega) a B ha hB
  refine ⟨L₀, hL₀, fun Cc ac hCc hac => ?_⟩
  obtain ⟨C, τc, hC, hτc, geo⟩ := geo Cc ac hCc hac
  refine ⟨min τc (1/(4*C)), lt_min hτc (by positivity), ?_⟩
  intro g hleg hL φ K hP hPB τ hτ hτle S hS U hU
  have hU4 : U ∈ chart (4*τ) := fun e => (hU e).trans_lt (by linarith)
  obtain ⟨g1, -, g3⟩ := geo g hleg hL φ K hP hPB τ hτ (hτle.trans (min_le_left _ _)) U hU
    (fun x => (S U x : Amb (d+1))) (hS U hU4)
  refine ⟨fun x => (g1 x).trans ?_, g3⟩
  have h := hτle.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- The fields of the graph chart are unit and lie in the chart of half the radius. -/
theorem unit_fields {g : Grid} {d : ℕ} (W : ConditionalData g d) (V : Config g.Y (d+1))
    (E : g.X → Amb d → Amb (d+1)) (hE : Stiff.IsFrame (W.pred V) E)
    (hτ : 0 < W.tests.τ) (hτ1 : W.tests.τ ≤ 1)
    (hb : ∀ (x : g.X) μ, ‖W.pred V (x + step g.fine g.fine μ) - W.pred V x‖ ≤
      W.tests.τ/100) (z : EuclidCoords g.X d) :
    (∀ x, ‖W.q V E z x‖ = 1) ∧ W.q V E z ∈ ambientChart (chart (W.tests.τ/2)) := by
  choose eE heE using fun y => (hE y).2.1
  have hT1 : ∀ y, ‖W.pred V y‖ = 1 := fun y => (hE y).1
  have hperp : ∀ y a, inner ℝ (W.pred V y) (eE y a) = 0 := fun y a => by
    rw [← heE]
    exact (hE y).2.2 a
  have hcut : ∀ x : g.X,
      ‖cutCoord W.trunc W.tests.τ (euclidSite z x)‖ ≤ W.tests.τ/16 := fun x =>
    ConditionalConvexity.norm_cut_le W.trunc hτ (euclidSite z x)
  have hunit : ∀ x, ‖W.q V E z x‖ = 1 := by
    intro x
    change ‖spinAt (W.pred V x) (E x) (cutCoord W.trunc W.tests.τ (euclidSite z x))‖ = 1
    rw [heE x]
    exact ConditionalWallLimit.norm_spinAt (eE x) (hT1 x) (hperp x)
      ((hcut x).trans (by linarith))
  have h0 : ∀ x, W.q V E z x ≠ 0 := fun x h => by
    have := hunit x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨hunit, h0, fun b => ?_⟩
  have hu : ∀ x, ((unitSpin (W.q V E z x) (h0 x) : Sph (d+1)) : Amb (d+1)) = W.q V E z x := by
    intro x
    change ‖W.q V E z x‖⁻¹ • W.q V E z x = _
    rw [hunit x, inv_one, one_smul]
  have hnear : ∀ x, ‖W.q V E z x - W.pred V x‖ ≤ W.tests.τ/8 := by
    intro x
    have h := norm_spinAt_sub_le (hT1 x) (eE x) (z := cutCoord W.trunc W.tests.τ
      (euclidSite z x)) ((hcut x).trans (by linarith))
    rw [← heE x] at h
    change ‖spinAt (W.pred V x) (E x) (cutCoord W.trunc W.tests.τ (euclidSite z x)) - _‖ ≤ _
    exact h.trans (by linarith [hcut x])
  change ‖((unitSpin (W.q V E z b.1) (h0 b.1) : Sph (d+1)) : Amb (d+1)) -
    (unitSpin (W.q V E z b.tip) (h0 b.tip) : Sph (d+1))‖ < W.tests.τ/2
  rw [hu, hu]
  have s1 := norm_sub_le_norm_sub_add_norm_sub (W.q V E z b.1) (W.pred V b.1)
    (W.q V E z b.tip)
  have s2 := norm_sub_le_norm_sub_add_norm_sub (W.pred V b.1) (W.pred V b.tip)
    (W.q V E z b.tip)
  have h1 := hnear b.1
  have h2 := hnear b.tip
  have h3 : ‖W.pred V b.tip - W.pred V b.1‖ ≤ W.tests.τ/100 := hb b.1 b.2
  rw [norm_sub_rev] at h3 h2
  linarith

/-- The regular input of the Taylor minimum, from the conditional data and the bounds of
the modified law without coordinate walls. -/
theorem regular_input {g : Grid} {d : ℕ} (W : ConditionalData g d)
    {c B a csp M' pw Cc ac Ch ch vh M₀ cs Cs : ℝ} {Ader : ℕ → ℝ} {j : ℕ}
    (hin : W.Input c B a csp M' pw Cc ac Ch ch vh (fun _ => M₀) Ader j)
    (hc : 0 < c) (hB : 0 < B) (hcs : 0 < cs) (hcsa : cs ≤ a) (hL : 0 < g.L)
    (V : Config g.Y (d+1)) (E : g.X → Amb d → Amb (d+1)) (hE : Stiff.IsFrame (W.pred V) E)
    (hfield : ∀ z, (∀ x, ‖W.q V E z x‖ = 1) ∧
      W.q V E z ∈ ambientChart (chart (W.tests.τ/2)))
    (hQ : ∀ Y, ∑ x, g.Q W.φ Y x = 1)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict W.φ W.incoming.K V x‖)
    (hconv : EuclidPotential (W.W V E) (cs/(g.L:ℝ)^2))
    (hinv : ConditionalInverseBound W.b cs Cs (W.W V E)) :
    GradRegularInput W (fun _ => M₀) M' pw cs (max B Cs) (min c cs) csp V E := by
  obtain ⟨hleg, hφ, htv, hPrec, hIsQ, hreg, hbτ, -, -⟩ := hin
  have hγ : 0 < min c cs := lt_min hc hcs
  have hB' : 0 < max B Cs := hB.trans_le (le_max_left _ _)
  have hL0 : (0:ℝ) ≤ (g.L:ℝ)^2 := sq_nonneg _
  have hgLpos : (0:ℝ) < g.L := by exact_mod_cast hL
  have hcoer : ∀ f : g.X → ℝ, min c cs / (g.L:ℝ)^2 * ∑ x, f x^2 ≤
      quadratic (g.A W.φ W.incoming.K) f := by
    intro f
    refine le_trans ?_ (hPrec.2.1 f)
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) hL0) ?_
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hleg, htv, hφ, hreg, ?_, ?_, hbτ, hQ, hfield,
    posDef_of_coercive hPrec.1 (div_pos hγ (pow_pos hgLpos 2)) hcoer, hE, hpred,
    euclidPotential_mono hconv (div_pos hγ (pow_pos hgLpos 2))
      (div_le_div_of_nonneg_right (min_le_right _ _) hL0),
    inverseBound_mono hinv (le_max_right _ _)⟩
  · refine ⟨hPrec.1, hcoer, fun x => ?_, hPrec.2.2.2.1, hPrec.2.2.2.2.1, ?_⟩
    · refine le_trans (Finset.sum_le_sum fun y _ => ?_)
        ((hPrec.2.2.1 x).trans (le_max_left _ _))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcsa (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · intro x Y μ
      refine (hPrec.2.2.2.2.2 x Y μ).trans (mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hB'.le)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hcsa) (Nat.cast_nonneg _)
  · refine ⟨hIsQ.1, hIsQ.2.1, fun f => ?_, fun x y => ?_⟩
    · refine le_trans ?_ (hIsQ.2.2.1 f)
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) ?_
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact (hIsQ.2.2.2 x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))

/-- The residual tail measured from the normalised prediction, for a small minimiser. -/
theorem tail_from_pred {g : Grid} {d : ℕ} (hd : 2 ≤ d) {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hin : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hchart : ∀ V ∈ chart (2*D.tests.τ), ∀ q : Config g.X (d+1),
      (∀ x, residualChord q (D.centres V) x ≤ 2*D.tests.σ) → q ∈ chart (D.tests.τ/2))
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : DiskRepresentation.Setting D V e)
    {E : g.X → Amb d → Amb (d+1)} (hE : Stiff.IsFrame (D.pred V) E)
    (hclose : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32)
    (hτ1 : D.tests.τ < 1) {γ : ℝ} (hγ : 0 < γ) {N₀ : ℕ}
    (hconv : ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ)
    {zstar : EuclidCoords g.X d} (hz : ∀ x, ‖euclidSite zstar x‖ ≤ D.tests.τ/32)
    {CL cL K : ℝ} (hCL : 0 ≤ CL) (hK : 0 < K)
    (hspin : ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ (T : Amb (d+1)) (f : Amb d →ₗᵢ[ℝ] Amb (d+1)),
      ‖T‖ = 1 → (∀ u, inner ℝ T (f u) = 0) → ∀ z : Amb d, ∃ A : Amb d →L[ℝ] Amb (d+1),
      HasFDerivAt (fun y => spinAt T f (cutCoord D.trunc τ y)) A z ∧
        ∀ v, inner ℝ (spinAt T f (cutCoord D.trunc τ z)) (A v) = 0 ∧ ‖A v‖ ≤ K*‖v‖)
    (htail : ∀ m ≥ N₀, IsProbabilityMeasure (euclidLaw D.b (D.WM V E m)) ∧
      ∀ x u, 0 ≤ u → euclidLaw D.b (D.WM V E m) {z | u < ‖euclidSite (z-zstar) x‖} ≤
        ENNReal.ofReal (CL * Real.exp (-cL * D.b * u^2)))
    {R A : ℝ} (hR : ∀ x, ‖euclidSite zstar x‖ ≤ R) (hR1 : R ≤ 1) (hRA : 2*R ≤ A)
    (x : g.X) (u : ℝ) (hu : 0 ≤ u) :
    compactResidual D V {q | u + A < ‖(q x : Amb (d+1)) - D.pred V x‖} ≤
      ENNReal.ofReal (CL * Real.exp (-(cL/K^2) * D.b * u^2)) := by
  choose eE heE using fun y => (hE y).2.1
  have hT1 : ∀ y, ‖D.pred V y‖ = 1 := fun y => (hE y).1
  have hperp : ∀ y a, inner ℝ (D.pred V y) (eE y a) = 0 := fun y a => by
    rw [← heE]
    exact (hE y).2.2 a
  have hτ0 : 0 < D.tests.τ := by
    have h1 := (norm_nonneg _).trans (hz x)
    have h2 := hclose x
    have h3 := norm_nonneg ((D.centres V x : Amb (d+1)) - D.pred V x)
    have h4 : 0 < D.tests.σ := hin.2.2.1.2.2.2.2.2.2.2.2.2.2.1
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Config g.X (d+1), ∀ y, (S y : Amb (d+1)) =
      spinAt (D.pred V y) (E y) (euclidSite zstar y) := by
    refine ⟨fun y => ⟨spinAt (D.pred V y) (E y) (euclidSite zstar y), ?_⟩, fun _ => rfl⟩
    rw [mem_sphere_zero_iff_norm, heE y]
    exact ConditionalWallLimit.norm_spinAt (eE y) (hT1 y) (hperp y) ((hR y).trans hR1)
  have ht := DelResidualBridge.residual_tail hd hin hchart hV H hE hclose hτ1 hγ hconv hz
    hCL hK (fun T f hT horth z => by
      obtain ⟨A', h1, h2⟩ := hspin D.tests.τ hτ0 hτ1 T f hT horth z
      exact ⟨A', h1, fun v => (h2 v).2⟩) htail S hS x u hu
  refine (measure_mono fun q hq => ?_).trans ht
  change u < dist (q x) (S x)
  change u + A < ‖(q x : Amb (d+1)) - D.pred V x‖ at hq
  rw [Subtype.dist_eq, dist_eq_norm]
  have h := norm_spinAt_sub_le (hT1 x) (eE x) ((hR x).trans hR1)
  rw [← heE x, ← hS x] at h
  have s := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1)) (S x) (D.pred V x)
  linarith [hR x]

end SigmaModel.CalCancelLocalisation
