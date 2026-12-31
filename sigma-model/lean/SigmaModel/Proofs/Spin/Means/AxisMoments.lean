module

public import SigmaModel.Proofs.Spin.Means.AxisEstimates
public import SigmaModel.Proofs.Cost.AngleTensor.PredictionData
public import SigmaModel.Proofs.Obs.Grid.GridInstances
public import SigmaModel.Statements.Obs.Edges

/-!
# Descendant mean axis moments
p.spin.means/i, L3608–L3612 and L3619–L3629. The estimates at twice the
requested moment imply those at the requested moment on the same history.
-/

public section

namespace SigmaModel

open MeasureTheory SpinMeanProof SpinPredictionBounds
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

private theorem setup_mono_strength {n : ℕ} {φ : ℝ → ℝ} {K : StepRules}
    {s : StepScales n} {A : ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {β M₀ M₁ : ℝ}
    {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ}
    (h : SpinMeanSetup φ K s A F σpoly β M₀ b B Y κ C) (hM : M₀ ≤ M₁) :
    SpinMeanSetup φ K s A F σpoly β M₁ b B Y κ C := by
  obtain ⟨hg, hi, hf, ht, hs, hv, hc, hb, hP, hH, hsc⟩ := h
  obtain ⟨hs', hβ, hb₀, hclose⟩ := hsc
  exact ⟨hg, hi, hf, ht, hs, hv, hc, hb, hP, hH, hs', hβ, hb₀,
    fun i hi => ⟨(hclose i hi).1, (hclose i hi).2.1, (hclose i hi).2.2.trans hM⟩⟩

private theorem regular_steps {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {Ag : ℕ → ℝ} {F : FormClass} {c₀ c B : ℝ}
    {L₀ : ℕ} (root : (Lattice → ℝ) → EdgeCoef)
    (step : Bool → StepGrid → (Lattice → ℝ) → (Lattice → Lattice → ℝ) → StepOps Lattice Lattice)
    (hroot : ∀ κ, IsForm F κ → (root κ).IsRoot κ c₀ c B)
    (hroot₀ : (edgeScalar √(1-c₀)).IsRoot laplaceForm c₀ c B)
    (hstep : ∀ g first κ C, g.IsRegular Ag → L₀ ≤ g.side → IsForm F κ →
      IsForm F (g.nextForm C) → g.IsCovariance κ C → (first = true → κ = laplaceForm) →
      (step first g κ C).IsStep g C (if first then edgeScalar √(1-c₀) else root κ)
        (root (g.nextForm C)) ∧
      (step first g κ C).IsExact unitStep unitStep c₀ ∧
      (step first g κ C).IsBounded g c B ∧ (step first g κ C).IsCovariant g)
    (hg : ∀ i, (g i).IsRegular Ag ∧ L₀ ≤ (g i).side) (hbase : κ 0 = laplaceForm)
    (hf : ∀ i, IsForm F (κ i)) (ht : IsFreeTower g κ C) :
    ∀ i, (step (i = 0) (g i) (κ i) (C i)).IsRegularStep (g i) Ag F c₀ c B
      (κ i) (C i) (levelRoot c₀ root κ i) (levelRoot c₀ root κ (i+1)) := by
  have hlev (i : ℕ) : (levelRoot c₀ root κ i).IsRoot (κ i) c₀ c B := by
    unfold levelRoot
    split_ifs with hi
    · subst i; rw [hbase]; exact hroot₀
    · exact hroot _ (hf i)
  intro i
  have hf' : IsForm F ((g i).nextForm (C i)) := ht.next i ▸ hf (i+1)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hstep _ (i = 0) _ _ (hg i).1 (hg i).2 (hf i) hf'
    (ht.cov i) (fun hi => by rw [of_decide_eq_true hi]; exact hbase)
  have hfirst : (if decide (i = 0) = true then edgeScalar √(1-c₀) else root (κ i)) =
      levelRoot c₀ root κ i := by simp [levelRoot]
  have hnext : root (κ (i+1)) = levelRoot c₀ root κ (i+1) := by simp [levelRoot]
  rw [hfirst, ← ht.next i, hnext] at h₁
  exact ⟨(hg i).1, hf i, hf', ht.cov i, hlev i, ht.next i ▸ hlev (i+1), h₁,h₂,h₃,h₄⟩

private theorem lower_axis_moment {n L l k m : ℕ} {K : StepRules} {β : ℝ}
    {b B : ℕ → ℝ} {p q : ℝ≥0} {A : ℝ} {X : TorusChain}
    [IsProbabilityMeasure (X.locHistoryLaw (n := n) K.grid b β (k+m))]
    (hpq : p ≤ q) (hh : SpinMeanAxes (n := n) K L l k m β b B q A X) :
    SpinMeanAxes (n := n) K L l k m β b B p A X := by
  intro Y line
  obtain ⟨h₁,h₂⟩ := hh Y line
  have hpq' : (p : ℝ≥0∞) ≤ q := by exact_mod_cast hpq
  exact ⟨⟨h₁.1, (eLpNorm_le_eLpNorm_of_exponent_le hpq').trans h₁.2⟩,
    ⟨h₂.1, (eLpNorm_le_eLpNorm_of_exponent_le hpq').trans h₂.2⟩⟩

theorem SpinMeanAxisMoments.proof_of (hIso : Isometry.Stmt)
    (hPred : SpinPrediction.Stmt) (hFields : SpinErrorFields.Stmt)
    (hGrouped : SpinGroupedErrors.Stmt) (hSum : SpinErrorSum.Stmt) :
    SpinMeanAxisMoments.Stmt := by
  classical
  intro n hn φ hφ F
  obtain ⟨Ag,Lr,hReg⟩ := GridInstances.proof φ hφ
  obtain ⟨c₀,c,Cst,Li,root,step,hc₀,_,hc,hCst,hroot,hroot₀,hStep,_,_⟩ := hIso Ag F
  obtain ⟨Lp,hLp,hpred⟩ := hPred n hn φ hφ Ag F c₀ c Cst hc₀ hc hCst
  obtain ⟨Lf,hLf,hfields⟩ := hFields n hn φ hφ F
  obtain ⟨Lg,hLg,hgroup⟩ := hGrouped n hn φ hφ F
  let L₀ := max (max Lr Li) (max Lp (max Lf Lg))
  refine ⟨L₀, hLp.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro L _ hL hdy K σpoly A P Dlog H M₀ hA l p hl hp
  have hL' : Lr ≤ L ∧ Li ≤ L ∧ Lp ≤ L ∧ Lf ≤ L ∧ Lg ≤ L := by
    simpa only [L₀,max_le_iff,and_assoc] using hL
  obtain ⟨hLr,hLi,hLpred,hLfields,hLgroup⟩ := hL'
  have hL₂ : 2 ≤ L := by omega
  have hr := (hReg L hLr).1
  by_cases hpre : LocRegularRules K φ L Ag A σpoly ∧ 1000 ≤ P ∧ 2 ≤ H
  swap
  · refine ⟨1,1,by norm_num,by norm_num,fun _ _ => ⟨2,by norm_num,?_⟩⟩
    intro N β b B Y κ C s hsetup
    exact False.elim (hpre ⟨hsetup.rules hr,hsetup.2.2.2.2.2.2.2.2.1,
      hsetup.2.2.2.2.2.2.2.2.2.1⟩)
  let M₁ := max M₀ 1
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right _ _)
  let M := 5+spinNu n l
  have hν := spinNu_nonneg (l := l) hn
  have hM : 1+spinNu n l < M := by dsimp [M]; linarith
  let q := 2*p
  have hq₂ : 2 ≤ q := by
    simpa only [q,mul_one] using mul_le_mul_of_nonneg_left hp (by norm_num : 0 ≤ (2 : ℝ≥0))
  have hq : 1 ≤ q := one_le_two.trans hq₂
  obtain ⟨A',A₀,Pp,d,dR,Cscore,Cmom,hA',_,hPp,hCmom,hpred⟩ :=
    hpred L hLpred hdy K A σpoly hA hpre.1 P Dlog H M₁ hpre.2.1 hpre.2.2 hM₁ l M hl hM
  let Af := max A' (Cmom q)
  obtain ⟨Cf,Pf,hCf,hPf,hfields⟩ := hfields L hLfields hdy K σpoly A P Dlog H M₁ Af
    hA l q M d hl hq hM
  let Aa := max Af Cf
  obtain ⟨Cg,Pg,hCg,hPg,hgroup⟩ := hgroup L hLgroup hdy K σpoly A P Dlog H M₁ Aa
    hA l q M d hl hq₂ hM
  have hAa : 0 < Aa := hA'.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨G,hG,hGeo⟩ := geometric_sum (n := n) (L := L) (l := l) hn hL₂
  obtain ⟨T,hT,hTail⟩ := hSum (stiffGamma n L) (1/2) (spinNu n l) M
    (gamma_pos hn hL₂) (by norm_num) hν (by linarith)
  let Q := 5*Aa + Cg*(6*G+6*T)
  let P₀ := max Pp (max Pf Pg)
  refine ⟨Q,P₀,by dsimp [Q]; positivity,hPp.trans_le (le_max_left _ _),?_⟩
  intro Pper hPper
  have hPer : Pp ≤ Pper ∧ Pf ≤ Pper ∧ Pg ≤ Pper := by
    simpa only [P₀,max_le_iff] using hPper
  obtain ⟨bp,Bmom,hbp,hBmom,hpred⟩ := hpred Pper hPer.1
  obtain ⟨bf,hbf,hfields⟩ := hfields Pper hPer.2.1
  obtain ⟨bg,hbg,hgroup⟩ := hgroup Pper hPer.2.2
  let b₀ := max (Bmom q) (max bf (max bg (max (2*Aa) (2*M₁+4))))
  have hbp' : bp ≤ b₀ := (hBmom q hq).trans (le_max_left _ _)
  refine ⟨b₀,hbp.trans_le hbp',?_⟩
  intro N β b B Y κ C s hsetup k m hkm hB t w _ _ j X hX hmargin
  have hsetup' := setup_mono_strength hsetup (le_max_left M₀ 1)
  have hsetup_data := hsetup'
  obtain ⟨hgrid,hinput,hform,htower,_,_,_,_,_,_,hsc⟩ := hsetup_data
  have hBs : Bmom q ≤ B j ∧ bf ≤ B j ∧ bg ≤ B j ∧ 2*Aa ≤ B j ∧ 2*M₁+4 ≤ B j := by
    simpa only [b₀,max_le_iff] using hB
  obtain ⟨hBm,hBf,hBg,hBlarge,hBsc⟩ := hBs
  have hscales : MeanScales n L j b B :=
    MeanScales.ofRemaining hn hL₂ (fun i hi => (hsc.2.2.2 i (hi.trans hkm)).2)
      hM₁.le hBsc
  have hBlarge' i (hi : i ≤ j) := hscales.terminal.trans (hscales.B_large hn hL₂ hi)
  have hBpos i (hi : i ≤ j) : 0 < B i := zero_lt_one.trans_le (hBlarge' i hi)
  have hbpos i (hi : i ≤ j) := (hscales.b_pos hi).le
  have hreg := regular_steps (g := K.grid) (κ := κ) (C := C) root step
    (fun κ hκ => (hroot κ hκ).1) hroot₀
    (fun g first κ C hgr hli hκ hκ' hcov hzero => by
      obtain ⟨hs,he,hb,hv,_⟩ := hStep g first κ C hgr hli hκ hκ' hcov hzero
      exact ⟨hs,he,hb,hv⟩)
    (fun i => by rw [hgrid]; exact ⟨hr,hLi⟩) hinput.2.1 hform htower
  have hhist i (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i :=
    ⟨by rw [hgrid]; exact hr,hscales.b_pos hi.le⟩
  let : IsProbabilityMeasure (X.locHistoryLaw (n := n) K.grid b β j) :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β j X hX.compatible hhist).1
  obtain ⟨R,hR,hD⟩ := hpred β N b B Y κ C _ _ hinput hform htower hreg hsc
  obtain ⟨Dp,hDp⟩ := hD k (by omega)
  obtain ⟨_,htest,hmoment⟩ := hDp j (by omega) hkm (hbp'.trans hB)
  have hmom := hmoment (towerSide L t j) (towerSide L w j) hX hmargin q hq hBm
  have htf := htest.mono_budget (A' := Af) (le_max_left _ _) hBpos (by omega) hBlarge'
  have hmf := hmom.mono_budget (A' := Af) (le_max_right _ _) (by omega) hbpos
    (fun i hi => (hBpos i hi).le)
  have hta := htf.mono_budget (A' := Aa) (le_max_left _ _) hBpos (by omega) hBlarge'
  have hma := hmf.mono_budget (A' := Aa) (le_max_left _ _) (by omega) hbpos
    (fun i hi => (hBpos i hi).le)
  have hfields := hfields N β b B Y κ C hsetup' k j (by omega) hkm hBf t w
    hX hmargin Dp htf hmf
  have hgroup := hgroup N β b B Y κ C hsetup' k j (by omega) hkm hBg t w
    hX hmargin Dp hta
  have hGrouph : GroupedHistory Dp X β m q M Cg := by
    intro u hu c Y hY
    have hf x := (hfields u (by omega) x).mono_budget (A' := Aa)
      (le_max_right _ _) (hbpos (k+u) (by omega))
    have hh := hgroup u (by omega) hf c
    have he : groupedDefect Dp X m u c = fun r : X.LocHistory j n =>
        c.sum (fun x a => a • Dp.defect X u x (r ⟨k+u,by omega⟩)
          (r ⟨k+u+1,by omega⟩)) := funext fun r => groupedDefect_at Dp X hu c r
    refine ⟨?_,?_⟩
    · rw [he]
      exact hh.1
    · have hpar := hh.2 ((X.per j).proj Y) (fun x hx => by
        rw [show j-k=m by omega,hY x hx])
      rw [show j-(k+u)=m-u by omega] at hpar
      rw [he]
      simpa only [terminalAxis] using hpar
  have hTail' := hTail B b k j (by omega) hscales.terminal
    (fun i hi => ⟨hscales.lower i hi, by linarith [(hscales.compare i hi).1]⟩)
  have hTail'' : ∑ u ∈ Finset.range m, powerBudget n l k m b B M u ≤ T*(B j)^(1-M) := by
    rw [Finset.sum_Ico_eq_sum_range, show j-k=m by omega] at hTail'
    exact hTail'
  have hAxes : SpinMeanAxes (n := n) K L l k m β b B q Q X := by
    intro Y line
    have hh := axis_estimate hn hl hL₂ hgrid hX.compatible hhist hscales hAa.le hBlarge
      hCg.le hG.le hT.le (by dsimp [M]; linarith) hq hta hma hGrouph
        (hGeo b B k m hscales) hTail'' Y line
    refine ⟨hh.full, ?_⟩
    have hself (r : X.LocHistory j n) :
        inner ℝ (terminalAxis (n := n) (l := l) (k := k) X m Y r)
          (terminalAxis X m Y r) = 1 := by
      rw [real_inner_self_eq_norm_sq, terminalAxis_norm hn hl, one_pow]
    have hpar := hh.parallel
    simp only [Pi.sub_apply, inner_sub_left, hself] at hpar
    simpa only [terminalAxis] using hpar
  exact ⟨lower_axis_moment (le_mul_of_one_le_left (by positivity : 0 ≤ p) (by norm_num))
    hAxes, hAxes⟩

end

end SigmaModel
