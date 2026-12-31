module

public import SigmaModel.Statements.Grad.Step
public import SigmaModel.Statements.Grad.Assembly
public import SigmaModel.Statements.Grad.Metric
public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Statements.Compact.Kernels

/-!
# Assembly of l.grad.lift with p.grad.velocity, and of t.grad.project, on one step
(P2:L3089–3602). All hypotheses are named statements.
-/

@[expose] public section

open MeasureTheory Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Pred SigmaModel.Hist
open scoped ContDiff NNReal ENNReal Topology Matrix

namespace SigmaModel

noncomputable section

theorem grad_precision_mono {g : Grid} {d : ℕ} (D : ConditionalData g d) {c B a c' B' a' : ℝ}
    (hc : c' ≤ c) (hB : B ≤ B') (ha : a' ≤ a) (h : D.Precision c B a) :
    D.Precision c' B' a' := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨h1,fun f => ?_,fun x => ?_,h4,h5,fun x Y μ => ?_⟩
  · refine le_trans ?_ (h2 f)
    have : 0 ≤ ∑ x, f x^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  · refine le_trans (Finset.sum_le_sum fun y _ => ?_) ((h3 x).trans hB)
    gcongr
  · have h := h6 x Y μ
    have hB0 : 0 ≤ B := by
      have h0 : 0 ≤ B * Real.exp (-a * siteDist (g.index x) Y) := le_trans (by positivity) h
      exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
    refine h.trans ?_
    have : Real.exp (-a * siteDist (g.index x) Y) ≤ Real.exp (-a' * siteDist (g.index x) Y) :=
      Real.exp_le_exp.2 (by
        have : (0:ℝ) ≤ siteDist (g.index x) Y := Nat.cast_nonneg _
        nlinarith)
    exact mul_le_mul hB this (Real.exp_pos _).le (hB0.trans hB)

theorem grad_quad_mono {R : ℕ} [NeZero R] {c C r c' C' : ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hc : c' ≤ c) (hC : C ≤ C') (h : IsQuadratic c C r K) : IsQuadratic c' C' r K := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨h1,h2,fun f => ?_,fun x y => (h4 x y).trans (by gcongr)⟩
  refine le_trans ?_ (h3 f)
  have : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  gcongr

theorem grad_potential_mono {g : Grid} {d : ℕ} {W : EuclidCoords g.X d → ℝ} {γ γ' : ℝ}
    (h0 : 0 < γ') (hg : γ' ≤ γ) (h : EuclidPotential W γ) : EuclidPotential W γ' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨h0,h2,fun z v => le_trans ?_ (h3 z v),h4⟩
  have : 0 ≤ ∑ a, v a^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  gcongr

theorem grad_inverseBound_mono {g : Grid} {d : ℕ} {W : EuclidCoords g.X d → ℝ} {b a C a' C' : ℝ}
    (ha : a' ≤ a) (hC0 : 0 ≤ C) (hC : C ≤ C') (h : ConditionalInverseBound b a C W) :
    ConditionalInverseBound b a' C' W := by
  intro j h1 h7 p hp f hf
  obtain ⟨u,du,hs,hu⟩ := h j h1 h7 p hp f hf
  refine ⟨u,du,hs,fun x => ⟨(hu x).1,(hu x).2.trans ?_⟩⟩
  have hl : ∀ y, 0 ≤ euclidLp (euclidLaw b W) p (fun z => euclidBlock (f z) y) :=
    fun _ => ENNReal.toReal_nonneg
  have hs : ∀ y : Fin j → g.X, (0:ℝ) ≤ ∑ k, (siteDist (x k) (y k) : ℝ) :=
    fun y => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h1 : ∑ y, Real.exp (-a * (∑ k, (siteDist (x k) (y k) : ℝ)) / g.L) *
        euclidLp (euclidLaw b W) p (fun z => euclidBlock (f z) y) ≤
      ∑ y, Real.exp (-a' * (∑ k, (siteDist (x k) (y k) : ℝ)) / g.L) *
        euclidLp (euclidLaw b W) p (fun z => euclidBlock (f z) y) := by
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hl y)
    have := hs y
    gcongr
  exact mul_le_mul (by gcongr) h1
    (Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_pos _).le (hl y))
    (mul_nonneg (hC0.trans hC) (sq_nonneg _))

theorem grad_posDef_of_precision {g : Grid} {d : ℕ} (D : ConditionalData g d) {c B a : ℝ}
    (hc : 0 < c) (hL : 0 < g.L) (h : D.Precision c B a) :
    (g.A D.φ D.incoming.K).PosDef := by
  obtain ⟨h1,h2,-⟩ := h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact h1
  · have h := h2 x
    have hpos : 0 < ∑ y, x y^2 := by
      obtain ⟨y,hy⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨y,Finset.mem_univ _,by
        have : x y ≠ 0 := hy
        positivity⟩
    have hL' : (0:ℝ) < g.L := by exact_mod_cast hL
    refine lt_of_lt_of_le (by positivity) (h.trans (le_of_eq ?_))
    simp only [quadratic, dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem grad_chart_of_coord {X : Type} {n : ℕ} (S : Set (Config X n)) (v : X → Amb n)
    (h1 : ∀ x, ‖v x‖ = 1)
    (h : ∀ q : Config X n, (∀ x, (q x : Amb n) = v x) → q ∈ S) : v ∈ ambientChart S := by
  have hne : ∀ x, v x ≠ 0 := fun x hx => by
    have := h1 x
    rw [hx, norm_zero] at this
    norm_num at this
  refine ⟨hne,h _ fun x => ?_⟩
  simp [unitSpin, hat, h1 x]

/-- The lift and its velocity cost on one step. -/
theorem gradStepLift_of (inv : ConditionalInverse.Stmt) (fr : GradFrameRule.Stmt)
    (tay : ConditionalTaylor.Stmt) (part : CompactGridPartition.Stmt)
    (rl : GradRegularLift.Stmt) (cl : GradCompactLift.Stmt) (vc : GradVelocityCost.Stmt) :
    GradStepLift.Stmt := by
  intro d hd φ hφ c B a vh aW BW hc hB ha hvh haW hBW trunc radial
  obtain ⟨cs,Cs,hcs,hcsa,hCs,inv⟩ := inv d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨CE,hCE,fr⟩ := fr a B ha hB
  have fr := fr cs hcs hcsa
  obtain ⟨rate,hrate,tay⟩ := tay d hd c B a hc hB ha trunc
  obtain ⟨Bq,hBq,Lq,hLq,part⟩ := part φ hφ
  let γ := min c cs
  let Bm := max B Cs
  have hγ : 0 < γ := lt_min hc hcs
  have hBm : 0 < Bm := hB.trans_le (le_max_left _ _)
  have hcsa' : cs ≤ a := by linarith
  obtain ⟨Lv,hLv,vc⟩ := vc d hd trunc cs Bm γ aW BW hcs hBm hγ haW hBW
  refine ⟨cs,hcs,?_⟩
  intro csp hcsp
  obtain ⟨Li,hLi,inv⟩ := inv csp hcsp
  obtain ⟨Lt,hLt,tay⟩ := tay csp hcsp
  refine ⟨max (max Li Lt) (max Lv Lq),hLi.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro L hL hLcsp M M' p Cc ac Ctrace hM hM' hp hCc hac hCtr
  have hL1 : Li ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL2 : Lt ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL3 : Lv ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL4 : Lq ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL2' : 2 ≤ L := hLv.trans hL3
  obtain ⟨τi,σi,CL,cL,hτi,hτi1,hσi,hσi1,hCL,hcL,inv⟩ :=
    inv L hL1 hLcsp M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨Ct,τt,hCt,hτt,hτt1,tay⟩ := tay L hL2 hLcsp M M' hM hM'
  obtain ⟨K₀,hK₀,vc⟩ := vc L hL3 (fun _ => M) M' p csp Ctrace hcsp hCtr
  refine ⟨K₀,hK₀,?_⟩
  intro Kvel hKvel
  obtain ⟨τv,Ecost,hτv,hEcost,vc⟩ := vc Kvel hKvel
  obtain ⟨α₀,τr,Cr,hα₀,hτr,hCr,rl⟩ :=
    rl d L hd hL2' trunc (fun _ => M) M' p cs Bm γ csp 1 hcs hBm hγ hcsp one_pos
  obtain ⟨C2,hC2,rl⟩ := rl α₀ hα₀ le_rfl 2 le_rfl
  let τ₀ := min (min τi τt) (min τv τr)
  refine ⟨τ₀,σi,Ecost,lt_min (lt_min hτi hτt) (lt_min hτv hτr),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hτi1,hσi,hσi1,hEcost,?_⟩
  intro tests ht hrad penCut wallCut j Ader Ch ch hCh hch
  have hτ0 : 0 < tests.τ := hrad.1
  have hτ : tests.τ ≤ τ₀ := hrad.2.1
  have hτ1 : tests.τ ≤ τi := hτ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2 : tests.τ ≤ τt := hτ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3 : tests.τ ≤ τv := hτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ4 : tests.τ ≤ τr := hτ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b₁,hb₁,N₀,hN₀,Cp,cp,hCp,inv⟩ := inv tests ht ⟨hrad.1,hτ1,hrad.2.2⟩ penCut wallCut
    j Ader Ch ch CE hCh hch hCE
  obtain ⟨b₂,hb₂,vc⟩ := vc tests.τ hτ0 hτ3
  obtain ⟨b₃,hb₃,rl⟩ := rl tests.τ hτ0 hτ4
  obtain ⟨Bc,cc,hBc,hcc,cl⟩ := cl d hd trunc cs CE hcs hCE Cp cp hCp
  refine ⟨max b₁ (max b₂ b₃),Bc,cc,hb₁.trans (le_max_left _ _),hBc,hcc,?_⟩
  intro g hg D hDφ hDt hDtr hDrad hDw hDp hb hin hguard W W' ctr hctr hctr' hWt hWr hWr' V hV w hw
  have hb1 : b₁ ≤ D.b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ D.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb3 : b₃ ≤ D.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  rw [hDt] at hV
  have hV2 : V ∈ chart (2*tests.τ) := by
    intro e
    exact (hV e).trans (by linarith)
  obtain ⟨hlegal,hbump,-,hprec,hquad,hreg,hbτ,hcen,hist⟩ := id hin
  have hdef := inv g hg D hDφ hDt hDtr hDrad hDw hDp hb1 hin V hV2
  obtain ⟨hpred,⟨E,hE⟩,hall⟩ := hdef
  obtain ⟨zstar,-,-,-,hN,hcoup⟩ := hall E hE
  have hreg0 := hN none (by simp)
  obtain ⟨hpot,-,-,-,-,-,hinvb⟩ := hreg0
  have hty := tay g hg hlegal D hbump hDtr (by rw [hDt]; exact hτ0) (by rw [hDt]; exact hτ2)
    hbτ hprec hquad p hreg V (by rw [hDt]; exact hV2) E hE
  have hLpos : 0 < g.L := by rw [hg]; omega
  have hQ : ∀ Y, ∑ x, g.Q D.φ Y x = 1 := by
    rw [hDφ]; exact (part g hlegal (by rw [hg]; exact hL4)).2.2.1
  have hLr : (0:ℝ) < g.L := by exact_mod_cast hLpos
  have hpred' : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖ := fun x => by
    rw [hDφ]; exact (hpred x).le
  have hRI : GradRegularInput D (fun _ => M) M' p cs Bm γ csp V E := by
    refine ⟨hlegal,by rw [hDt]; exact ht,hbump,hreg,
      grad_precision_mono D (min_le_left _ _) (le_max_left _ _) hcsa' hprec,
      grad_quad_mono (min_le_left _ _) (le_max_left _ _) hquad,hbτ,hQ,
      fun z => ⟨fun x => hty.1 z x,
        grad_chart_of_coord _ _ (hty.1 z) fun q hq => (hty.2.1 z q hq).1⟩,
      grad_posDef_of_precision D hc hLpos hprec,hE,hpred',?_,
      grad_inverseBound_mono le_rfl hCs.le (le_max_right _ _) hinvb⟩
    refine grad_potential_mono (by positivity) ?_ hpot
    rw [hg]
    have : γ ≤ cs := min_le_right _ _
    gcongr
  obtain ⟨u,hum,hur,-⟩ := rl g D hg (by rw [hDt]) hDtr hb3 V hV E hRI w hw
  have hfr := fr g d D hlegal hprec.2.2.2.2.2 V hpred' E hE w hw
  have hcpl := cl g D c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j hDtr hin V
    (by rw [hDt]; exact hV) E hE (by rw [hDt]; exact (hguard V hV).2)
    (fun z => ⟨fun x => hty.1 z x,grad_chart_of_coord _ _ (hty.1 z) fun q hq => (hty.2.1 z q hq).1⟩)
    ⟨cs/(L:ℝ)^2,N₀,by positivity,fun m hm =>
      (hN (some m) (by rintro k hk; cases hk; exact hm)).1⟩
    (hguard V hV).1 ⟨N₀,hcoup⟩ w hw hfr.1 u hum hur
  obtain ⟨ν,hν⟩ := hcpl
  have hmain := vc g D hg (by rw [hDt]) hDtr hb2 V hV E hRI w hw u hum hur W W' ctr hctr hctr'
    hWt hWr hWr'
  exact ⟨E,hE,u,hum,hur,ν,hν,hmain.1,hmain.2⟩

/-- Both lines of t.grad.project on one step. -/
theorem gradStepProject_of (lift : GradStepLift.Stmt) (inv : ConditionalInverse.Stmt)
    (tay : ConditionalTaylor.Stmt) (met : GradMetricEquivalence.Stmt)
    (reg : GradProjectedRegularity.Stmt) (grad : GradProjectionGradient.Stmt)
    (poin : GradResidualPoincare.Stmt) (var : GradProjectionVariance.Stmt) :
    GradStepProject.Stmt := by
  intro d hd φ hφ c B a vh aW BW hc hB ha hvh haW hBW trunc radial
  obtain ⟨a',ha',lift⟩ := lift d hd φ hφ c B a vh aW BW hc hB ha hvh haW hBW trunc radial
  obtain ⟨cs,Cs,hcs,-,hCs,inv⟩ := inv d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨rate,hrate,tay⟩ := tay d hd c B a hc hB ha trunc
  obtain ⟨Cm,τm,hCm,hτm,met⟩ := met aW BW haW hBW
  obtain ⟨Bp,hBp,poin⟩ := poin d hd trunc cs hcs
  intro csp hcsp
  obtain ⟨Ll,hLl,lift⟩ := lift csp hcsp
  obtain ⟨Li,hLi,inv⟩ := inv csp hcsp
  obtain ⟨Lt,hLt,tay⟩ := tay csp hcsp
  refine ⟨max Ll (max Li Lt),hLl.trans (le_max_left _ _),?_⟩
  intro L hL hLcsp M M' p Cc ac Ctrace hM hM' hp hCc hac hCtr
  have hL0 : Ll ≤ L := (le_max_left _ _).trans hL
  have hL1 : Li ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL2 : Lt ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL2' : 2 ≤ L := by omega
  obtain ⟨K₀,hK₀,lift⟩ := lift L hL0 hLcsp M M' p Cc ac Ctrace hM hM' hp hCc hac hCtr
  obtain ⟨τi,σi,CL,cL,hτi,hτi1,hσi,hσi1,hCL,hcL,inv⟩ :=
    inv L hL1 hLcsp M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨Ct,τt,hCt,hτt,hτt1,tay⟩ := tay L hL2 hLcsp M M' hM hM'
  refine ⟨K₀,hK₀,?_⟩
  intro Kvel hKvel
  have hK1 : 1 ≤ Kvel := hK₀.trans hKvel
  obtain ⟨τl,σl,Ec,hτl,hτl1,hσl,hσl1,hEc,lift⟩ := lift Kvel hKvel
  let τ₀ := min (min τl τi) (min τt τm)
  refine ⟨τ₀,min σl σi,lt_min (lt_min hτl hτi) (lt_min hτt hτm),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hτl1,lt_min hσl hσi,
    (min_le_left _ _).trans_lt hσl1,?_⟩
  intro tests ht hrad penCut wallCut j Ader Ch ch hCh hch hres C α c₀ cPath u₀ hC hα hc₀ hcP hu huα
    P sStar
  have hτ0 : 0 < tests.τ := hrad.1
  have hτ : tests.τ ≤ τ₀ := hrad.2.1
  have hτ1 : tests.τ ≤ τl := hτ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2 : tests.τ ≤ τi := hτ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3 : tests.τ ≤ τt := hτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ4 : tests.τ ≤ τm := hτ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrl : ConditionalRadii tests τl σl := by
    have h := hrad.2.2
    exact ⟨hτ0,hτ1,h.1,h.2.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ0.le),h.2.2⟩
  have hri : ConditionalRadii tests τi σi := by
    have h := hrad.2.2
    exact ⟨hτ0,hτ2,h.1,h.2.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ0.le),h.2.2⟩
  obtain ⟨b₁,Bl,cl,hb₁,hBl,hcl,lift⟩ := lift tests ht hrl penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨b₂,hb₂,N₀,hN₀,Cp,cp,hCp,inv⟩ := inv tests ht hri penCut wallCut j Ader Ch ch 1
    hCh hch one_pos
  let Bmet := 5/4+Cm*tests.τ^2+16*Kvel+(2*tests.τ)^Compact.p
  have hBmet : 0 < Bmet := by positivity
  let Ball := max Bl (max Bmet (Bp*(L:ℝ)^2))
  have hBall : 0 < Ball := hBl.trans_le (le_max_left _ _)
  obtain ⟨C₁,c₁,E',b₃,hC₁,hc₁,hE',hb₃,grad⟩ := grad d L hd hL2' C α c₀ cPath u₀ a' Ball cl Kvel
    aW BW Ec hC hα hc₀ hcP hu huα ha' hBall hcl hK1 haW hBW hEc.le tests hres P sStar
  obtain ⟨C₂,b₄,hC₂,hb₄,var⟩ := var d L hd hL2' C α c₀ cPath u₀ Ball Kvel hC hα hc₀ hcP hu huα
    hBall hK1 P sStar
  refine ⟨E',max C₁ C₂,c₁,max (max b₁ b₂) (max b₃ b₄),hEc.trans_le hE',
    hC₁.trans_le (le_max_left _ _),hc₁,(hb₁.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
  intro g _ hg D hDφ hDt hDtr hDrad hDw hDp hb hin hguard h θ alloc hobs W W' ctr hctr hctr' hlam
    hWt hWr hWr' f hf hfs hfi U' F P₀ R₀ loss
  have hb1 : b₁ ≤ D.b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb2 : b₂ ≤ D.b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hb3 : b₃ ≤ D.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb4 : b₄ ≤ D.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hbpos : 0 < D.b := by linarith
  have hlift := lift g hg D hDφ hDt hDtr hDrad hDw hDp hb1 hin hguard W W' ctr hctr hctr'
      hWt hWr hWr'
  obtain ⟨hlegal,hbump,-,hprec,hquad,hreg,hbτ,hcen,hist⟩ := id hin
  have hcoarse : 3 ≤ g.coarse := hlegal.1
  have hfine : 3 ≤ g.fine := by
    have h1 := hlegal.2.2.1
    have h2 : 2*3 ≤ g.L*g.coarse := Nat.mul_le_mul hlegal.2.1 hcoarse
    omega
  have hWm := hWt.2.2.1
  have hWm' := hWt.2.2.2.1
  have hmf := met Kvel tests.τ (by linarith) hτ0 hτ4 g.fine (d+1) hfine W hWr hWm
  have hmc := met Kvel tests.τ (by linarith) hτ0 hτ4 g.coarse (d+1) hcoarse W' hWr' hWm'
  have hmf' : ∀ q : Config g.X (d+1), q ∈ chart D.tests.τ → ∀ v, Tangent q v →
      countSq v/2 ≤ metric Kvel W q v ∧ metric Kvel W q v ≤ Ball*countSq v := by
    intro q hq v hv
    rw [hDt] at hq
    have h1 := hmf q hq v hv
    refine ⟨h1.2.2,h1.2.1.trans ?_⟩
    have : 0 ≤ countSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : Bmet ≤ Ball := (le_max_left _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right h2 this
  have hmc' : ∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ → ∀ w, Tangent V w →
      countSq w/2 ≤ metric Kvel W' V w := by
    intro q hq v hv
    rw [hDt] at hq
    exact (hmc q hq v hv).2.2
  have hpoin : ∀ V : Config g.Y (d+1), V ∈ chart D.tests.τ →
      ∀ F : Config g.X (d+1) → ℂ,
        ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart D.tests.τ)) →
        varL2 (compactResidual D V) F ≤ Ball/D.b *
          ∫ q, ∑ x, complexSiteSq F q x ∂compactResidual D V := by
    intro V hV G hG
    have hV1 : V ∈ chart tests.τ := by rwa [hDt] at hV
    have hV2 : V ∈ chart (2*tests.τ) := fun e => (hV1 e).trans (by linarith)
    obtain ⟨hpred,⟨E,hE⟩,hall⟩ := inv g hg D hDφ hDt hDtr hDrad hDw hDp hb2 hin V hV2
    obtain ⟨zstar,-,-,-,hN,-⟩ := hall E hE
    have hty := tay g hg hlegal D hbump hDtr (by rw [hDt]; exact hτ0) (by rw [hDt]; exact hτ3)
      hbτ hprec hquad p hreg V (by rw [hDt]; exact hV2) E hE
    refine (poin g D c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j hDtr hin V hV E hE
      (by rw [hDt]; exact (hguard V hV1).2)
      (fun z => ⟨fun x => hty.1 z x,
        grad_chart_of_coord _ _ (hty.1 z) fun q hq => (hty.2.1 z q hq).1⟩)
      ⟨N₀,fun m hm => by
        have := (hN (some m) (by rintro k hk; cases hk; exact hm)).1
        rw [hg]; exact this⟩ (hguard V hV1).1 G hG).trans ?_
    have h1 : Bp*(L:ℝ)^2 ≤ Ball := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 0 ≤ ∫ q, ∑ x, complexSiteSq G q x ∂compactResidual D V :=
      integral_nonneg fun q => Finset.sum_nonneg fun x _ => gradSiteSq_nonneg G q x
    rw [hg]
    gcongr
  have hreg' := reg d hd g D h θ alloc C α c₀ cPath P sStar hobs f hf hfs
  have hlift' : GradObservationLift D W W' Kvel a' Ball cl (multiplier (d+1) L D.b ctr Ec) := by
    intro V hV w hw
    obtain ⟨E,hE,u,hum,hur,ν,hν,h1,h2⟩ := hlift V hV w hw
    refine ⟨E,hE,u,hum,hur,ν,?_,h1,h2⟩
    obtain ⟨n1,n2,n3,n4,n5,n6⟩ := hν
    refine ⟨n1,n2,n3,n4,fun x => ?_,n6⟩
    obtain ⟨m1,m2,m3,m4,m5,m6,m7⟩ := n5 x
    have hBB : Bl ≤ Ball := le_max_left _ _
    have hH : 0 ≤ D.H a' w x := Finset.sum_nonneg fun _ _ => by positivity
    exact ⟨m1,m2,m3,m4,m5.trans (by gcongr),m6.trans (by gcongr),m7.trans (by gcongr)⟩
  have h1 := grad g D h θ alloc hg hb3 hDt hobs W W' ctr hctr hlam hWr hmf' hmc' hlift' f hf hfs hfi
  have h2 := var g D h θ alloc hg hb4 hobs hpoin W hmf' f hf hfs hfi
  have hc1 := hreg'.2.2 Kvel W' hmc'
  have hP0 : 0 ≤ P₀ := gradCost_nonneg _ _ _ _ _ _
  have hR0 : 0 ≤ R₀ := gradRemovalCost_nonneg _ _ _ _ fun o V =>
    integral_nonneg fun q => gradHistoryRemoval_nonneg h u₀ o f (q,V)
  refine ⟨hreg'.1,hreg'.2.1,hc1.1,hc1.2 u₀ hu huα,h1.trans ?_,h2.1,h2.2.trans ?_⟩
  · have : C₁ ≤ max C₁ C₂ := le_max_left _ _
    gcongr
  · have : C₂ ≤ max C₁ C₂ := le_max_right _ _
    gcongr

end
end SigmaModel
