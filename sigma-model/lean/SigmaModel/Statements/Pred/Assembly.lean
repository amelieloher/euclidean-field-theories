module

public import SigmaModel.Statements.Pred.Forms
public import SigmaModel.Statements.Pred.Lift
public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Statements.Pred.Prediction

/-!
# l.clk.pred
P2:L2363–2379. Assembly from the named intermediate matrix estimates.
The reference bound is converted to PlaneForm by CutReferenceForm.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

/-- All output constants precede the strip rates, amplitudes and L. The separate
rates for forms, inverses and predictions can be decreased to a common
rate, and their prefactors enlarged. Apply also to the scaled discrepancy
on the segment. P2:L2363–2379. -/
def CutGridPrediction.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ c B h : ℝ,
    0 < c → 0 < B → 0 < h →
    ∃ c₁ B₁ a C r D : ℝ, 0 < c₁ ∧ 0 < B₁ ∧ 0 < a ∧ 0 < C ∧ 0 < r ∧ 0 < D ∧
    ∀ rate csp α A E ε : ℝ, 0 < csp → 8 * csp < rate → rate < h / 4 →
    0 < α → α < rate / 8 → 0 < A → 0 ≤ E → 0 < ε →
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ g : Grid, g.Legal → L₀ ≤ g.L →
    ∀ (κ : Lattice → ℝ) (K : Matrix g.X g.X ℝ),
      PlaneForm c B (h / 2) (convKer κ) →
      K.transpose = K → (∀ x, ∑ y, K x y = 0) →
      StripBound g.L α A E rate K (planeFold g.fine (convKer κ)) →
      let Kp := liftedK g.fine κ K
      IsQuadratic c₁ B₁ csp K ∧ (∀ f, quadratic K f ≤ B₁ * dirichlet f) ∧
      SparseDefect ε csp K (planeFold g.fine (convKer κ)) ∧
      PlaneForm (2 * c₁) B₁ (2 * csp) Kp ∧
      PlanePrecision g.L c₁ B₁ (min (h / 2) 1) (g.liftA φ Kp) ∧
      PlanePeriodic g Kp ∧ planeFold g.fine Kp = K ∧
      (∀ f, c₁ * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤
        quadratic (g.A φ K) f) ∧
      (∀ f, quadratic (g.A φ K) f ≤ B₁ * ∑ x, f x^2) ∧
      (∀ x y, |g.C φ K x y| ≤ D * (g.L : ℝ)^2 *
        Real.exp (-r * siteDist x y / g.L)) ∧
      g.C φ K * g.A φ K = 1 ∧ g.A φ K * g.C φ K = 1 ∧
      g.A φ K * g.P φ K = (g.Q φ).transpose ∧
      g.PredictionBound φ K r D ∧ (∀ x, ∑ Y, g.P φ K x Y = 1) ∧
      (∀ (u f : Lattice → ℝ) (v : Edge → ℝ), Solves (g.liftA φ Kp) u f v →
        ∀ z H f₂ fSup v₂ vSup, 0 ≤ H →
          0 ≤ f₂ → 0 ≤ fSup → 0 ≤ v₂ → 0 ≤ vSup →
          let χ := weight g.L a z H
          WeightedData id χ f f₂ fSup → WeightedData Prod.fst χ v v₂ vSup →
          let M := g.L * f₂ + v₂ + (g.L : ℝ)^2 * fSup + g.L * vSup
          (∀ x, |χ x * u x| ≤ C * M) ∧
          (v = 0 → ∀ e, |χ e.1 * grad u e| ≤ C * M / g.L)) ∧
      ∃ G : Lattice → Lattice → ℝ,
        g.IsLiftInverse φ Kp G ∧ PlanePeriodic g G ∧
        (∀ x y, |G x y| ≤ C * (g.L : ℝ)^2 * Real.exp (-a * stepNorm (x-y) / g.L)) ∧
        PlanePredictionBound g φ G r D ∧ (∀ x, HasSum (g.liftP φ G x) 1) ∧
        planeFold g.fine G = g.C φ K ∧
        foldKernel (Periods.square g.fine g.fine).lift
          (Periods.square g.coarse g.coarse).proj (g.liftP φ G) = g.P φ K ∧
        planeFold g.coarse (LiftSchur g φ G) = GridSchur g φ K

private theorem exp_bound {u a r B C d : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hBC : B ≤ C) (hra : r ≤ a) (hu : u ≤ B * Real.exp (-a * d)) :
    u ≤ C * Real.exp (-r * d) := by
  calc
    u ≤ B * Real.exp (-a * d) := hu
    _ ≤ B * Real.exp (-r * d) := by
      gcongr
    _ ≤ C * Real.exp (-r * d) := by gcongr

/-- Conditional assembly of l.clk.pred. -/
theorem cutGridPrediction_of
    (hform : CutForms.Stmt) (hdiv : CutDivergence.Stmt)
    (hinv : CutWeightedInverse.Stmt) (hsup : CutSupremum.Stmt)
    (hcol : CutPredictionColumns.Stmt) (hfold : CutPredictionFold.Stmt) :
    CutGridPrediction.Stmt := by
  intro φ hφ c B h hc hB hh
  obtain ⟨c₁,B₁,hc₁,hB₁,hform⟩ := hform φ hφ c B h hc hB hh
  have hrate : 0 < min (h / 2) 1 := lt_min (by positivity) (by norm_num)
  obtain ⟨ai,Ci,hai,_,hCi,hinv⟩ := hinv c₁ B₁ (min (h / 2) 1) hc₁ hB₁ hrate
  obtain ⟨as,Cs,has,hCs,hsup⟩ := hsup φ hφ c₁ B₁ (min (h / 2) 1) hc₁ hB₁ hrate
  let a := min ai as
  let C := max Ci Cs
  have ha : 0 < a := lt_min hai has
  have hC : 0 < C := hCi.trans_le (le_max_left _ _)
  obtain ⟨rp,Dp,hrp,hDp,Lp,hLp,hcol⟩ := hcol φ hφ a C ha hC
  let af := min a rp
  let Bf := max C Dp
  have haf : 0 < af := lt_min ha hrp
  have hBf : 0 < Bf := hC.trans_le (le_max_left _ _)
  obtain ⟨rf,Df,hrf,hDf,hfold⟩ := hfold φ hφ af Bf haf hBf
  let r := min rp rf
  let D := max Dp Df
  refine ⟨c₁,B₁,a,C,r,D,hc₁,hB₁,ha,hC,lt_min hrp hrf,
    hDp.trans_le (le_max_left _ _),?_⟩
  intro rate csp α A E ε hsp hsr hrh hα hαr hA hE hε
  obtain ⟨Cd,hCd,hdiv⟩ := hdiv rate (by linarith)
  obtain ⟨Lf,hLf,hform⟩ := hform rate csp α A E ε hsp hsr hrh hα hαr hA hE hε
  obtain ⟨Ls,hLs,hsup⟩ := hsup (Cd * A * (1 + E)) (rate / 4) (by positivity) (by linarith)
  refine ⟨max Lp (max Lf Ls), by omega, ?_⟩
  intro g hg hLg κ K hκ hK hKsum hstrip
  have hlf : Lf ≤ g.L := by omega
  have hls : Ls ≤ g.L := by omega
  have hlp : Lp ≤ g.L := by omega
  have hL : 2 ≤ g.L := by omega
  let Kbar := planeFold g.fine (convKer κ)
  let Kp := liftedK g.fine κ K
  obtain ⟨hquad,hupper,hsparse,hplane,hprec,href,hfinite,hfiniteUp,hper,hKfold,
    haper,hrows,hbarsymm,hbarsum⟩ := hform g hg hlf κ K hκ hK hKsum hstrip
  have hsub : (K - Kbar).transpose = K - Kbar := by
    simp [Matrix.transpose_sub,hK,Kbar,hbarsymm]
  have hsubsum : ∀ x, ∑ y, (K - Kbar) x y = 0 := by
    intro x
    simp [Matrix.sub_apply, Finset.sum_sub_distrib,hKsum,Kbar,hbarsum]
  have hsubstrip : StripBound g.L α A E rate (K - Kbar) 0 := by
    simpa [StripBound,Matrix.sub_apply,Kbar] using hstrip
  obtain ⟨J,hJ,hJbound,_,_,_⟩ := hdiv α A E hα hαr hA.le hE g hg (K - Kbar) hsub hsubsum hsubstrip
  have hJ' : DivergenceForm (Kp - convKer κ) J := by
    simpa [Kp,liftedK,Kbar,add_sub_cancel_left] using hJ
  have hsup' := hsup g hg hls κ Kp J href hprec hJ' (by
    intro e f
    have he : -rate * (stepNorm (e.1-f.1) : ℝ) / 4 =
        -(rate / 4) * stepNorm (e.1-f.1) := by ring
    simpa only [he] using hJbound e f)
  obtain ⟨⟨G,hG,_,hGi,hGp,_⟩,_⟩ := hinv g.L hL (g.liftA φ Kp) hprec
  have hG' : g.IsLiftInverse φ Kp G := by
    intro x y
    have hh := hG x y
    by_cases he : x = y <;> simpa [kerOne,he] using hh
  have hGper : PlanePeriodic g G := hGp g.fine haper
  have hGb : ∀ x y, |G x y| ≤
      C * (g.L : ℝ)^2 * Real.exp (-a * stepNorm (x-y) / g.L) := by
    intro x y
    have hx : 0 ≤ (stepNorm (x-y) : ℝ) / g.L := by positivity
    have hh := hGi x y
    rw [mul_div_assoc] at hh ⊢
    exact exp_bound hx (by positivity) (by
      gcongr; exact le_max_left _ _) (min_le_left _ _) hh
  have hpoint := fun u f v hu z H f₂ fSup v₂ vSup hH hf₂ hfSup hv₂ hvSup =>
    hsup' u f v hu z H a f₂ fSup v₂ vSup hH ha.le (min_le_right _ _)
      hf₂ hfSup hv₂ hvSup
  have hzero : ∀ (u f : Lattice → ℝ), Solves (g.liftA φ Kp) u f 0 →
      ∀ z H f₂ fSup, 0 ≤ H → 0 ≤ f₂ → 0 ≤ fSup →
      let χ := weight g.L a z H
      WeightedData id χ f f₂ fSup →
      let M := g.L * f₂ + (g.L : ℝ)^2 * fSup
      (∀ x, |χ x * u x| ≤ C * M) ∧
      ∀ e, |χ e.1 * grad u e| ≤ C * M / g.L := by
    intro u f hu z H f₂ fSup hH hf₂ hfSup χ hf M
    have hz : WeightedData Prod.fst χ (0 : Edge → ℝ) 0 0 := by
      simp [WeightedData]
    obtain ⟨hpt,hgr⟩ := hpoint u f 0 hu z H f₂ fSup 0 0 hH hf₂ hfSup
      (by norm_num) (by norm_num) hf hz
    have hM : 0 ≤ M := by dsimp [M]; positivity
    constructor
    · intro x
      calc
        _ ≤ Cs * M := by simpa [M] using hpt x
        _ ≤ C * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
    · intro e
      calc
        _ ≤ Cs * M / g.L := by simpa [M] using hgr rfl e
        _ ≤ C * M / g.L := by gcongr; exact le_max_right _ _
  obtain ⟨hpred,hones⟩ := hcol g hg hlp Kp G hG' hplane.2.1 ⟨B₁,hrows⟩ hGb hzero
  have hKbf : ∃ aK BK : ℝ, 0 < aK ∧ 0 < BK ∧
      ∀ x y, |Kp x y| ≤ BK * Real.exp (-aK * stepNorm (x-y)) :=
    ⟨2 * csp,B₁,by positivity,hB₁,hplane.2.2.1⟩
  have hGbf : ∀ x y, |G x y| ≤
      Bf * (g.L : ℝ)^2 * Real.exp (-af * stepNorm (x-y) / g.L) := by
    intro x y
    have hh := hGb x y
    rw [mul_div_assoc] at hh ⊢
    exact exp_bound (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (min_le_left _ _) hh
  have hpredf : PlanePredictionBound g φ G af Bf := by
    intro x Y μ
    exact exp_bound (by positivity) hDp.le (le_max_right _ _)
      (min_le_right _ _) (hpred x Y μ)
  obtain ⟨hCf,hPf,hSf,hCA,hAC,hAP,hPF,hPone,hCfbound⟩ :=
    hfold g hg Kp G hper hGper hKbf hG' hGbf hpredf hones
  rw [hKfold] at hCf hPf hSf hCA hAC hAP hPF hPone hCfbound
  refine ⟨hquad,hupper,hsparse,hplane,hprec,hper,hKfold,hfinite,hfiniteUp,
    ?_,hCA,hAC,hAP,?_,hPone,?_,G,hG',hGper,hGb,?_,hones,hCf,hPf,hSf⟩
  · intro x y
    have hh := hCfbound x y
    rw [mul_div_assoc] at hh ⊢
    exact exp_bound (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (min_le_right _ _) hh
  · intro x Y μ
    exact exp_bound (by positivity) hDf.le (le_max_right _ _) (min_le_right _ _)
      (hPF x Y μ)
  · intro u f v hu z H f₂ fSup v₂ vSup hH hf₂ hfSup hv₂ hvSup χ hf hv M
    obtain ⟨hp,hgr⟩ := hpoint u f v hu z H f₂ fSup v₂ vSup hH hf₂ hfSup hv₂ hvSup hf hv
    have hM : 0 ≤ M := by dsimp [M]; positivity
    constructor
    · intro x
      exact (hp x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
    · intro hv e
      exact (hgr hv e).trans (by gcongr; exact le_max_right _ _)
  · intro x Y μ
    exact exp_bound (by positivity) hDp.le (le_max_left _ _) (min_le_left _ _)
      (hpred x Y μ)

/-- The same constants of CutGridPrediction apply at every point of the
segment, since its entry bound scales down. P2:L2370. -/
theorem cutSegment_strip {R L : ℕ} [NeZero R] {α A E rate : ℝ}
    (K Kbar : Matrix (Site R R) (Site R R) ℝ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hK : K.transpose = K) (hbar : Kbar.transpose = Kbar)
    (hKsum : ∀ x, ∑ y, K x y = 0) (hbarsum : ∀ x, ∑ y, Kbar x y = 0)
    (hstrip : StripBound L α A E rate K Kbar) :
    let Kt := Kbar + t • (K - Kbar)
    Kt.transpose = Kt ∧ (∀ x, ∑ y, Kt x y = 0) ∧ StripBound L α A E rate Kt Kbar := by
  dsimp
  refine ⟨by simp [Matrix.transpose_add,Matrix.transpose_sub,hK,hbar],?_,?_⟩
  · intro x
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,hKsum,hbarsum]
  · intro x y
    have h : (Kbar + t • (K - Kbar)) x y - Kbar x y = t * (K x y - Kbar x y) := by
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    rw [h, abs_mul, abs_of_nonneg ht₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht₁).trans (hstrip x y)

end SigmaModel
