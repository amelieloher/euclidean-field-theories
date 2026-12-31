module

public import SigmaModel.Proofs.Gap.GradLoop
public import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# `GapChainProjection` from `GradStepProject.Stmt`: the choice of the constants
P2:L984–997, L3493–3527, L3575–3602. The spatial rate u is any number below uMax; the projection
theorem is used at uMax, so that its exponential rate does not depend on u.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- All steps of one chain. -/
theorem Gap.chain_projection (norm : HistoryNormalisation.Stmt)
    (ker : HistoryObservationKernel.Stmt)
    {d L : ℕ} {r : Del.Rules (d+1) L} {a H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} {D : Chain (r.schedule H β R) hs}
    (hr : r.Valid) (hin : (calRules r a).ChainInput D) (hD : r.ChainValid D)
    {vh Ch ch b₁ M₀ : ℝ}
    (hcc : Gap.ConditionalAt d r.φ r.α vh r.Cmove r.Pmove r.cDrop r.cPath r.s₀ Ch ch b₁)
    (hb₁ : b₁ ≤ H) (hτH : (r.t.τ^2)⁻¹ ≤ H) (hM : ∀ m ≤ 8, r.M m ≤ M₀)
    (hsmall : r.Cc*(4*CompactMargins.expMass r.ac+(4*CompactMargins.expMass r.ac)^2)*r.t.τ < 1/64)
    (hσ : r.t.σ ≤ r.t.τ/128)
    {trunc : PassProfile (1/32) (1/16)} {radial : PassProfile (1/4) (1/2)}
    {penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)} {wallCut : PassProfile 1 2} {aW BW Ct : ℝ}
    (hw : Gap.WeightsOn D r.φ aW BW Ct) {u uM E₁ B₁ c₁ b₂ E₂ B₂ c₂ b₃ : ℝ} (hu : 0 < u)
    (huM : u ≤ uM)
    (hP : Gap.ProjectAt d L r.φ r.c r.B r.aPred r.csp r.M' r.power r.Cc r.ac Ch ch vh M₀ r.Ader r.j
      r.t trunc radial penCut wallCut r.Cmove r.α r.cDrop r.cPath uM r.Pmove r.s₀ aW BW Ct r.Kvel
      E₁ B₁ c₁ b₂) (hb₂ : b₂ ≤ H) (hE₁ : 0 < E₁)
    (hPu : Gap.ProjectAt d L r.φ r.c r.B r.aPred r.csp r.M' r.power r.Cc r.ac Ch ch vh M₀ r.Ader r.j
      r.t trunc radial penCut wallCut r.Cmove r.α r.cDrop r.cPath u r.Pmove r.s₀ aW BW Ct r.Kvel
      E₂ B₂ c₂ b₃) (hb₃ : b₃ ≤ H) {c : ℝ} (hc : c ≤ c₁)
    {K : ReverseKernels (r.schedule H β R) hs false} (hK : ReverseIdentities D r.φ r.t K)
    {f : Config ((r.schedule H β R).LevelSite false 0) (d+1) → ℂ} (hfm : Measurable f) {C : ℝ}
    (hC : ∀ q, ‖f q‖ ≤ C) (h0 : Gap.GoodLevel r D K f 0) (i : Fin (r.schedule H β R).J) :
    Pcost D r.φ r.t r.Kvel K f i.succ ≤
      chainProduct D r.φ E₁ (i.val+1)/chainProduct D r.φ E₁ i.val *
        Pcost D r.φ r.t r.Kvel K f i.castSucc +
      max 1 B₁*Real.exp (-c*D.b i.val)*Rcost D r.φ r.t K f u i ∧
    levelVar D r.t K f i.castSucc - levelVar D r.t K f i.succ ≤
      max 1 B₁*(Pcost D r.φ r.t r.Kvel K f i.castSucc/D.b i.val + Rcost D r.φ r.t K f u i) := by
  have step := fun i hQ => Gap.level_step (trunc := trunc) (radial := radial) (penCut := penCut)
    (wallCut := wallCut) norm ker hr hin hD hcc hb₁ hτH hM hsmall hσ hw hP hb₂ hK hfm hC i hQ
  have good : ∀ i, Gap.GoodLevel r D K f i := by
    intro i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih => exact (step i ih).1
  obtain ⟨-,-,s3,s4⟩ := step i (good i.castSucc)
  obtain ⟨-,t2,-,-⟩ := Gap.level_step (trunc := trunc) (radial := radial) (penCut := penCut)
    (wallCut := wallCut) norm ker hr hin hD hcc hb₁ hτH hM hsmall hσ hw hPu hb₃ hK hfm hC i
    (good i.castSucc)
  let := (D.steps false i).order
  have : NeZero ((r.schedule H β R).sideAt false i.succ) :=
    (r.schedule H β R).levelNeZero hs false i.succ
  have : NeZero ((r.schedule H β R).sideAt false i.castSucc) :=
    (r.schedule H β R).levelNeZero hs false i.castSucc
  obtain ⟨-,hO⟩ := Gap.stepData_input hr hin hD hcc hb₁ hτH hM trunc radial penCut wallCut i
  obtain ⟨m1,m2,m3,m4,m5⟩ := Gap.step_kernel norm ker hr trunc radial penCut wallCut i hO
  obtain ⟨hFm,hFb⟩ := Gap.projected_bounded hK.1 hK.2.1 hfm hC i.castSucc
  have hbpos : ∀ i : Fin (r.schedule H β R).J, 0 < D.b i.val := fun i =>
    (hD.1 false).1.1.2.2.1 i.val i.isLt.le
  have hbi := hbpos i
  have hmono : Rcost D r.φ r.t K f uM i ≤ Rcost D r.φ r.t K f u i := by
    rw [← Gap.Rcost_eq hD trunc radial penCut wallCut K f uM i,
      ← Gap.Rcost_eq hD trunc radial penCut wallCut K f u i]
    exact Gap.removalCost_mono t2 (Gap.residualRemoval_mono trunc radial penCut wallCut i m1 m2 m3
      m4 (fun V hV => (m5 V hV).1) _ hFm _ hFb u uM hu.le huM)
  have hR0 : 0 ≤ Rcost D r.φ r.t K f uM i := by
    rw [← Gap.Rcost_eq hD trunc radial penCut wallCut K f uM i]
    refine gradRemovalCost_nonneg _ _ _ _ fun o V => ?_
    exact integral_nonneg fun q => gradHistoryRemoval_nonneg _ _ _ _ _
  have hP0 : 0 ≤ Pcost D r.φ r.t r.Kvel K f i.castSucc := gradCost_nonneg _ _ _ _ _ _
  have hL0 : 0 < L := by have := hr.2.1; omega
  have hG := Gap.chainProduct_succ D r.φ hE₁.le hL0 hbpos (fun i => (hw.2.1 i).2.2) i
  have hBm : B₁ ≤ max 1 B₁ := le_max_right _ _
  have hBm0 : 0 < max 1 B₁ := lt_max_of_lt_left one_pos
  rw [hG]
  refine ⟨s3.trans (add_le_add le_rfl ?_),s4.trans ?_⟩
  · have he : Real.exp (-c₁*D.b i.val) ≤ Real.exp (-c*D.b i.val) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul (mul_le_mul hBm he (Real.exp_pos _).le hBm0.le) hmono hR0
      (mul_nonneg hBm0.le (Real.exp_pos _).le)
  · exact mul_le_mul hBm (add_le_add le_rfl hmono) (add_nonneg (div_nonneg hP0 hbi.le) hR0) hBm0.le

/-- The second half of the joint for rules whose weights, radii and conditional constants are
known: the choice of uMax, cMax and, after u and c, of E', B and H₀. P2:L3516–3524. -/
theorem Gap.projection_constants (norm : HistoryNormalisation.Stmt)
    (ker : HistoryObservationKernel.Stmt) (grad : GradInitialGradient.Stmt)
    {d L : ℕ} {r : Del.Rules (d+1) L} {a : ℝ} (hr : r.Valid)
    (hres : ∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u) {vh M₀ : ℝ} {aW BW Ct Hw : ℝ}
    (cc : ∀ (Cmove : ℝ) (Pmove : ℕ) (cDrop cPath : ℝ) (s₀ : ℕ), 1 ≤ Cmove → 0 < cDrop → 0 < cPath →
      ∃ Ch ch b₀ : ℝ, 0 < Ch ∧ 0 < ch ∧ 1 ≤ b₀ ∧
        Gap.ConditionalAt d r.φ r.α vh Cmove Pmove cDrop cPath s₀ Ch ch b₀)
    (hM : ∀ m ≤ 8, r.M m ≤ M₀)
    (hsmall : r.Cc*(4*CompactMargins.expMass r.ac+(4*CompactMargins.expMass r.ac)^2)*r.t.τ < 1/64)
    (hσ : r.t.σ ≤ r.t.τ/128)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (proj : ∀ (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2),
      ∀ (j : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ), 0 < Ch → 0 < ch →
      ∀ C α c₀ cPath u₀ : ℝ, 1 ≤ C → 0 < α → 0 < c₀ → 0 < cPath → 0 < u₀ → u₀ ≤ α/16 →
      ∀ P sStar : ℕ, ∃ E' B' c' b₀ : ℝ, 0 < E' ∧ 0 < B' ∧ 0 < c' ∧ 1 ≤ b₀ ∧
        Gap.ProjectAt d L r.φ r.c r.B r.aPred r.csp r.M' r.power r.Cc r.ac Ch ch vh M₀ Ader j
          r.t trunc radial penCut wallCut C α c₀ cPath u₀ P sStar aW BW Ct r.Kvel E' B' c' b₀)
    (weights : ∀ H ≥ Hw, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D →
        Gap.WeightsOn D r.φ aW BW Ct) :
    ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧ uMax ≤ r.α/32 ∧
    ∀ u c : ℝ, 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∃ E' B H₀ : ℝ, 0 ≤ E' ∧ 1 ≤ B ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D → r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) (d+1) → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      ∀ i : Fin (r.schedule H β R).J,
        Pcost D r.φ r.t r.Kvel K f i.succ ≤
          chainProduct D r.φ E' (i.val+1)/chainProduct D r.φ E' i.val *
            Pcost D r.φ r.t r.Kvel K f i.castSucc +
          B*Real.exp (-c*D.b i.val)*Rcost D r.φ r.t K f u i ∧
        levelVar D r.t K f i.castSucc - levelVar D r.t K f i.succ ≤
          B*(Pcost D r.φ r.t r.Kvel K f i.castSucc/D.b i.val + Rcost D r.φ r.t K f u i) := by
  have hn := hr.1
  have hα : 0 < r.α := hr.2.2.2.2.2.2.2.2.2.1
  have hCmv : 1 ≤ r.Cmove := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcD : 0 < r.cDrop := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcP : 0 < r.cPath := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKv : 1 ≤ r.Kvel := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hσ0 : 0 < r.t.σ := hr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2)
    (by nlinarith [sq_pos_of_pos hσ0])
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨Ch,ch,b₁,hCh,hch,-,hcc⟩ := cc r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCmv hcD hcP
  have P := fun u₀ h0 h1 => proj penCut wallCut r.j r.Ader Ch ch hCh hch r.Cmove r.α r.cDrop r.cPath
    u₀ hCmv hα hcD hcP h0 h1 r.Pmove r.s₀
  obtain ⟨E₁,B₁,c₁,b₂,hE₁,-,hc₁,-,hP⟩ := P (r.α/32) (by positivity) (by linarith)
  refine ⟨r.α/32,c₁,by positivity,hc₁,le_rfl,fun u c hu huM _ hc => ?_⟩
  obtain ⟨E₂,B₂,c₂,b₃,-,-,-,-,hPu⟩ := P u hu (by linarith)
  obtain ⟨Bg,cg,b₄,-,-,-,grad⟩ := grad (d+1) hn r.t hres r.Cmove r.α r.cDrop r.cPath (r.α/16) r.Kvel
    hCmv hα hcD hcP (by positivity) le_rfl hKv r.Pmove r.s₀
  let H₀ := max 1 (max Hw (max b₁ (max (r.t.τ^2)⁻¹ (max b₂ (max b₃ b₄)))))
  refine ⟨E₁,max 1 B₁,H₀,hE₁.le,le_max_left _ _,le_max_left _ _,?_⟩
  intro H hH β R hs D hin hD K hK f hfm hf i
  have hH' := hH
  simp only [H₀, ge_iff_le, max_le_iff] at hH'
  obtain ⟨-,h1,h2,h3,h4,h5,h6⟩ := hH'
  let := (r.schedule H β R).levelNeZero hs false 0
  have : NeZero ((r.schedule H β R).sideAt false 0) := (r.schedule H β R).levelNeZero hs false 0
  obtain ⟨C,hC⟩ := Gap.bounded_of_continuous (gradContinuous_of_smooth hf)
  exact Gap.chain_projection norm ker hr hin hD hcc h2 h3 hM hsmall hσ (weights H h1 β R hs D hin)
    hu huM hP h4 hE₁ hPu h5 hc hK hfm hC
    (Gap.good_zero norm hr hin hD h6 grad hK hfm hf hC) i

/-- (S7) t.grad.project on every step of the chain. -/
theorem GapChainProjection.proof_of (w : GradChainWeights.Stmt) (cc : ChainConditional.Stmt)
    (met : GradMetricEquivalence.Stmt) (proj : GradStepProject.Stmt)
    (norm : HistoryNormalisation.Stmt) (ker : HistoryObservationKernel.Stmt)
    (grad : GradInitialGradient.Stmt) : GapChainProjection.Stmt := by
  rintro ⟨n,_,φ,F,_,h,_,csp,η,α,A,E,cK,_,_,_,c,B,aPred,_,_,_,_,_⟩ hn hφ hh hcsp _ hα hA hE hcK hc hB
    haP _ _ _ _
  obtain ⟨d,rfl⟩ : ∃ d, n = d+1 := ⟨n-1,by change 3 ≤ n at hn; omega⟩
  have hd : 2 ≤ d := by change 3 ≤ d+1 at hn; omega
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨aW,BW,haW,hBW,L₁,hL₁,w⟩ :=
    Gap.weights_of w (d+1) hn φ hφ F h cK csp α A E hh hcK hcsp hα hA hE
  obtain ⟨vh,hvh,cc⟩ := cc d hd φ hφ α hα
  obtain ⟨Cm,τm,hCm,hτm,met⟩ := met aW BW haW hBW
  obtain ⟨L₂,hL₂,proj⟩ := proj d hd φ hφ c B aPred vh aW BW hc hB haP hvh haW hBW trunc radial
    csp hcsp
  refine ⟨max L₁ L₂,by omega,fun L hL _ core hcore hcL _ _ _ _ _ _ _ => ?_⟩
  by_cases hpos : 0 < core.CL ∧ (∀ m, 0 < core.M m) ∧ 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧
      0 < core.ac ∧ 8 ≤ (L:ℝ)*csp
  swap
  · refine ⟨1,one_pos,fun _ _ _ => ⟨1,one_pos,fun rc hrc hv _ _ _ _ _ _ _ => ?_⟩⟩
    exfalso
    apply hpos
    subst hrc hcL
    obtain ⟨-,-,-,-,-,v6,-,v8,v9,v10,-,-,-,-,v15,v16,-,-,-,-,-,-,-,-,-,v26,v27,-⟩ := hv
    have hcsp' : rc.csp = csp := by
      simp only [Cal.RuleCore.starred, Prod.mk.injEq] at hcore
      exact hcore.2.2.2.2.1
    refine ⟨v15,v8,v9,v10,v26,v27,v6.trans ?_⟩
    rw [← hcsp']
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg _)
  obtain ⟨hCL,hM,hM',hp,hCc,hac,hL8⟩ := hpos
  obtain ⟨Ct,Hw,hCt,hHw,w⟩ := w L ((le_max_left _ _).trans hL) core.CL core.C₁ core.cρ core.ρ hCL
  let M₀ := ∑ m ∈ Finset.range 9, core.M m
  have hM₀ : 0 < M₀ := Finset.sum_pos (fun m _ => hM m) ⟨0,by simp⟩
  have hMle : ∀ m ≤ 8, core.M m ≤ M₀ := fun m hm =>
    Finset.single_le_sum (f := core.M) (fun m _ => (hM m).le) (Finset.mem_range.mpr (by omega))
  obtain ⟨K₀,hK₀,proj⟩ := proj L ((le_max_right _ _).trans hL) hL8 M₀ core.M' core.p core.Cc core.ac
    Ct hM₀ hM' hp hCc hac hCt
  obtain ⟨τ₁,σ₁,hτ₁,hτ₁1,hσ₁,hσ₁1,proj⟩ := proj K₀ le_rfl
  let Cg := core.Cc*(4*CompactMargins.expMass core.ac+(4*CompactMargins.expMass core.ac)^2)
  have hCg : 0 < Cg := by
    have := CompactMargins.expMass_pos hac
    positivity
  let τ₀ := min (min τ₁ τm) (1/(128*(Cg+1)))
  have hτ₀ : 0 < τ₀ := lt_min (lt_min hτ₁ hτm) (by positivity)
  refine ⟨τ₀,hτ₀,fun τ hτ0 hττ => ⟨min (σ₁*τ) (τ/128),lt_min (by positivity) (by positivity),
    fun rc hrc hv _ _ _ htτ hσ hδ1 hδ2 => ?_⟩⟩
  have hp2 : (0:ℝ) ≤ 2^Compact.p := Real.rpow_nonneg (by norm_num) _
  refine ⟨K₀,5/4+Cm+16*K₀+2^Compact.p,hK₀,by linarith,?_⟩
  intro n' L' r a hcal hKv hmB
  subst hcal hrc
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :
    n' = d+1 ∧ r.φ = φ ∧ r.F = F ∧ r.h = h ∧ r.csp = csp ∧ r.η = η ∧ r.α = α ∧ r.A = A ∧ r.E = E ∧
      r.cK = cK ∧ r.c = c ∧ r.B = B ∧ r.aPred = aPred := by
    simpa only [Cal.RuleCore.starred, calRules, Prod.mk.injEq] using hcore
  obtain rfl : L' = L := hcL
  subst hKv
  obtain rfl : r.t.τ = τ := htτ
  have hv' := hv
  obtain ⟨-,-,-,-,ht,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hCmv,hcD,hcP,hκ,hf,
    ⟨C₀,htow⟩,hres⟩ := hv'
  have hττ1 : r.t.τ ≤ τ₁ := hττ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hττm : r.t.τ ≤ τm := hττ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ1 : r.t.τ < 1 := hττ1.trans_lt hτ₁1
  have hτg : Cg*r.t.τ < 1/64 := by
    have h1 : r.t.τ ≤ 1/(128*(Cg+1)) := hττ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hσ1 : r.t.σ ≤ σ₁*r.t.τ := hσ.trans (min_le_left _ _)
  have hσ2 : r.t.σ ≤ r.t.τ/128 := hσ.trans (min_le_right _ _)
  have hσ0 : 0 < r.t.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hrad : ConditionalRadii r.t τ₁ σ₁ := ⟨hτ0,hττ1,hσ0,hσ1,hδ1,hδ2⟩
  have weights : ∀ H ≥ Hw, ∀ (β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
      (D : Chain (r.schedule H β R) hs), (calRules r a).ChainInput D →
        Gap.WeightsOn D r.φ aW BW Ct := by
    intro H hH β R hs D hin
    obtain ⟨x1,x2,x3⟩ := w _ hs D rfl rfl hH r.κ₀ C₀ hκ hf htow r.t r.η r.M r.M' r.power r.s₀
      hτ0 hM hM' hin.2.2.2.2.2.2.2.1 hin.2.2.2.2.2.2.2.2.2.1 fun ref i =>
        (hin.2.2.2.2.2.2.2.2.1 ref i).1
    exact ⟨x1,fun i => ⟨(x2 i).1,(x2 i).2.1,(x2 i).2.2.2⟩,x3⟩
  refine ⟨⟨Hw,hHw,fun H hH β R hs D hin => ?_⟩,fun hr => ?_⟩
  · exact Gap.metricClause_of (weights H hH β R hs D hin) hCm
      (fun R n _ hR W hw1 hw2 q hq v hv => met r.Kvel r.t.τ (by linarith) hτ0 hττm R n hR W hw1 hw2
        q hq v hv) hτ0 hτ1 hmB
  · exact Gap.projection_constants norm ker grad hr hres cc hMle hτg hσ2 trunc radial
      (fun penCut wallCut j Ader Ch ch hCh hch => proj r.t ht hrad penCut wallCut j Ader Ch ch hCh
        hch hres) weights

end SigmaModel
