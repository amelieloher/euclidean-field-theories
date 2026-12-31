module

public import SigmaModel.Proofs.Del.Insertion.Face
import SigmaModel.Proofs.Gap.GradProjected

/-!
# The second line of p.del.insert
The step from the insertion on level i+1 to a uniform child on level i, from the paired
reverse law, the paths between insertions and the product balls. P2:L4003-4066.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.DelDiskChange
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelInsertion

theorem level_sfinite {s : Schedule} {hs : s.Valid} {ref : Bool} (F : LawData s hs ref)
    (t : Tests) (b : ℤ → ℝ) (i : Fin (s.J+1)) (hn : s.n = 3) : SFinite (F.LevelLaw t b i) := by
  let _ := s.levelNeZero hs ref i
  have : IsProbabilityMeasure (productUnif (s.LevelSite ref i) s.n) := by
    have := isProbabilityMeasure_sphUnif (n := s.n) (by omega)
    unfold productUnif; infer_instance
  unfold LawData.LevelLaw compactLaw
  infer_instance

/-- The numbers of the last line. -/
theorem step_numbers {A₀ b b' G e η : ℝ} (he : e = η/1000) (hη : 0 < η) (hη1 : η < 1/10)
    (hG : 0 < G) (hA₀ : A₀ = Real.exp ((4*Real.pi+1)*G)) (hb' : b' ≤ b+G) :
    ENNReal.ofReal (Real.exp ((4*Real.pi+e)*b')) ≤
      ENNReal.ofReal (A₀*Real.exp ((4*Real.pi+e)*b)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hA₀,← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hp := Real.pi_pos
  have h1 : (4*Real.pi+e)*b' ≤ (4*Real.pi+e)*(b+G) :=
    mul_le_mul_of_nonneg_left hb' (by rw [he]; positivity)
  have h2 : e*G ≤ 1*G := mul_le_mul_of_nonneg_right (by linarith) hG.le
  nlinarith

theorem final_numbers {A₀ Bb N₁ m Cp Cb e η b P U : ℝ} (hA : 1 ≤ A₀) (hB : 0 < Bb)
    (hN : 0 < N₁) (hm : 0 < m) (hCp : 0 < Cp) (hCb : 0 < Cb) (he : e = η/1000) (hη : 0 < η)
    (hb : 1 ≤ b) (hPU : P ≤ U) {X V c₃ : ℝ≥0∞}
    (hX : X ≤ ENNReal.ofReal N₁*ENNReal.ofReal (m*P))
    (hV : V ≤ ENNReal.ofReal Cb*ENNReal.ofReal U)
    (hc₃ : c₃ ≤ ENNReal.ofReal (A₀*Real.exp ((4*Real.pi+e)*b))) :
    6*(ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+2*e)*b))*
        (ENNReal.ofReal (Bb*Real.exp (7*e*b))*X))+
      6*((1+c₃)*(ENNReal.ofReal (Cp*Real.exp (e*b))*V)) ≤
      ENNReal.ofReal ((12*A₀*Bb*N₁*m+12*A₀*Cp*Cb)*Real.exp ((4*Real.pi+η)*b)*U) := by
  have hp := Real.pi_pos
  have he0 : 0 < e := by rw [he]; positivity
  have hA0 : 0 < A₀ := by linarith
  have hE := Real.exp_pos ((4*Real.pi+η)*b)
  have hηb : 0 < η*b := by positivity
  have e1 : Real.exp ((4*Real.pi+2*e)*b)*Real.exp (7*e*b) ≤ Real.exp ((4*Real.pi+η)*b) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [he]; nlinarith
  have e2 : Real.exp ((4*Real.pi+e)*b)*Real.exp (e*b) ≤ Real.exp ((4*Real.pi+η)*b) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [he]; nlinarith
  have six : (6:ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
  have h1 : 6*(ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+2*e)*b))*
        (ENNReal.ofReal (Bb*Real.exp (7*e*b))*X)) ≤
      ENNReal.ofReal ((12*A₀*Bb*N₁*m)*Real.exp ((4*Real.pi+η)*b))*ENNReal.ofReal U := by
    calc _ ≤ 6*(ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+2*e)*b))*
          (ENNReal.ofReal (Bb*Real.exp (7*e*b))*(ENNReal.ofReal N₁*
            (ENNReal.ofReal m*ENNReal.ofReal U)))) := by
          gcongr
          refine hX.trans (mul_le_mul_right ?_ _)
          rw [← ENNReal.ofReal_mul hm.le]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPU hm.le)
      _ = (ENNReal.ofReal 6*(ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+2*e)*b))*
          (ENNReal.ofReal (Bb*Real.exp (7*e*b))*(ENNReal.ofReal N₁*ENNReal.ofReal m))))*
          ENNReal.ofReal U := by rw [six]; ring
      _ = ENNReal.ofReal (6*(2*A₀*Real.exp ((4*Real.pi+2*e)*b)*(Bb*Real.exp (7*e*b)*(N₁*m))))*
          ENNReal.ofReal U := by
          rw [← ENNReal.ofReal_mul hN.le,← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h0 : (0:ℝ) ≤ 12*A₀*Bb*N₁*m := by positivity
          calc _ = 12*A₀*Bb*N₁*m*(Real.exp ((4*Real.pi+2*e)*b)*Real.exp (7*e*b)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left e1 h0
  have h3 : 1+c₃ ≤ ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+e)*b)) := by
    have h4 : (1:ℝ) ≤ A₀*Real.exp ((4*Real.pi+e)*b) :=
      one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by positivity))
    refine (add_le_add le_rfl hc₃).trans ?_
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : 6*((1+c₃)*(ENNReal.ofReal (Cp*Real.exp (e*b))*V)) ≤
      ENNReal.ofReal ((12*A₀*Cp*Cb)*Real.exp ((4*Real.pi+η)*b))*ENNReal.ofReal U := by
    calc _ ≤ 6*(ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+e)*b))*
          (ENNReal.ofReal (Cp*Real.exp (e*b))*(ENNReal.ofReal Cb*ENNReal.ofReal U))) := by
          gcongr
      _ = (ENNReal.ofReal 6*(ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+e)*b))*
          (ENNReal.ofReal (Cp*Real.exp (e*b))*ENNReal.ofReal Cb)))*
          ENNReal.ofReal U := by rw [six]; ring
      _ = ENNReal.ofReal (6*(2*A₀*Real.exp ((4*Real.pi+e)*b)*(Cp*Real.exp (e*b)*Cb)))*
          ENNReal.ofReal U := by
          rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h0 : (0:ℝ) ≤ 12*A₀*Cp*Cb := by positivity
          calc _ = 12*A₀*Cp*Cb*(Real.exp ((4*Real.pi+e)*b)*Real.exp (e*b)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left e2 h0
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The squares about the fine corners have bounded overlap. -/
theorem square_sum {R : ℕ} [NeZero R] {Y : Type*} [Fintype Y] (o : Y → Site R R)
    (ho : Function.Injective o) (ρ : ℕ) (μ : Measure (Spins R 3)) (F : Spins R 3 → ℂ)
    (hm : ∀ x, AEMeasurable (fun q => ENNReal.ofReal (complexSiteSq F q x)) μ) {B : ℝ≥0∞}
    (h : ∫⁻ q, ∑ x, ENNReal.ofReal (complexSiteSq F q x) ∂μ ≤ B) :
    ∑ y, ∫⁻ q, ENNReal.ofReal (∑ x ∈ Compact.ball (o y) ρ, complexSiteSq F q x) ∂μ ≤
      ENNReal.ofReal (((2*ρ+1)^2 : ℕ) : ℝ)*B := by
  have h1 : ∀ y q, ENNReal.ofReal (∑ x ∈ Compact.ball (o y) ρ, complexSiteSq F q x) =
      ∑ x ∈ Compact.ball (o y) ρ, ENNReal.ofReal (complexSiteSq F q x) := fun y q =>
    ENNReal.ofReal_sum_of_nonneg fun x _ => siteSq_nonneg F q x
  simp only [h1]
  rw [← lintegral_finsetSum' _ fun y _ => Finset.aemeasurable_fun_sum _ fun x _ => hm x,
    ENNReal.ofReal_natCast]
  refine (lintegral_mono fun q => overlap o ho ρ _).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact mul_le_mul_right h _

/-- The first marginal bound of the paired reverse law is close to one. -/
theorem small_excess {Cp c₁ H b : ℝ} (hc₁ : 0 < c₁) (h : 3*Cp/c₁ ≤ H) (hb : H ≤ b) :
    1+Cp*Real.exp (-c₁*b) ≤ 4/3 := by
  have h1 : 3*Cp ≤ c₁*b := by
    rw [div_le_iff₀ hc₁] at h
    nlinarith
  have h2 : 3*Cp*Real.exp (-c₁*b) ≤ 1 := by
    have h3 : c₁*b ≤ Real.exp (c₁*b) := by linarith [Real.add_one_le_exp (c₁*b)]
    calc 3*Cp*Real.exp (-c₁*b) ≤ Real.exp (c₁*b)*Real.exp (-c₁*b) :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  linarith

/-- The two domination factors of the pairs compared by product balls. -/
theorem pair_factors {A₀ b e k₁ : ℝ} (hA : 1 ≤ A₀) (hb : 1 ≤ b) (he : 0 < e) (hk : k₁ ≤ 4/3)
    {c₃ : ℝ≥0∞} (hc₃ : c₃ ≤ ENNReal.ofReal (A₀*Real.exp ((4*Real.pi+e)*b))) :
    ENNReal.ofReal k₁*ENNReal.ofReal (Real.exp ((4*Real.pi+e)*b)) ≤
        ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+2*e)*b)) ∧
      ENNReal.ofReal (Real.exp (e*b))*c₃ ≤
        ENNReal.ofReal (2*A₀*Real.exp ((4*Real.pi+2*e)*b)) := by
  have h0 : Real.exp ((4*Real.pi+2*e)*b) = Real.exp (e*b)*Real.exp ((4*Real.pi+e)*b) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : 1 ≤ Real.exp (e*b) := Real.one_le_exp (by positivity)
  have h2 := Real.exp_pos ((4*Real.pi+e)*b)
  constructor
  · rw [← ENNReal.ofReal_mul' h2.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h0,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h2.le
    nlinarith
  · refine (mul_le_mul_right hc₃ _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h0]
    have h3 : 0 ≤ A₀*(Real.exp (e*b)*Real.exp ((4*Real.pi+e)*b)) := by positivity
    linarith

theorem insert_step (hN : HistoryNormalisation.Stmt) (hJ : HistoryJointLaw.Stmt)
    (hO : HistoryObservationKernel.Stmt) (hPR : DelPairedReverse.Stmt)
    (hIm : DelInsertionImage.Stmt) (hCh : DelChildInsertionPath.Stmt)
    (hE : DelBallPathEnvelope.Stmt) (hB : DelProductBalls.Stmt) (hF : DelChildFaces.Stmt)
    (hC : DelCombinedCost.Stmt) (hG : DelInsertionGeometry.Stmt) (hT : DelLevelTests.Stmt)
    (hS : CompactScheduleLegal.Stmt) (hLG : CompactLawGuards.Stmt)
    (hA : GradAllOmissionGradients.Stmt) :
    ∀ (L : ℕ) (r : Rules 3 L), r.Valid → ∀ (a : ℝ), 0 < a →
    ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧
    ∀ (u c : ℝ), 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∀ η : ℝ, 0 < η → η < 1/10 →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ C H₀ : ℝ, 0 < C ∧ scale^2 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      ∀ l : Fin (r.schedule H β R).J,
        Jcost (r := r) D ψ ratio scale frame K f l.succ ≤
          ENNReal.ofReal (2/(L : ℝ)^2) * Jcost (r := r) D ψ ratio scale frame K f l.castSucc +
          ENNReal.ofReal (C * Real.exp ((4*Real.pi+η)*D.b l.val) *
            Ucost D r.φ r.t r.Kvel u c K f l) := by
  intro L r hr a ha
  have hr' := hr
  obtain ⟨-,hL10,hLd,-,ht,-,-,hcsp,hrη,hα,-,-,-,-,-,-,hC1,-,-,-,hrc,hrB,hrp,-,hrac,-,hCm,hcD,
    hcP,-,hmb,-,-,hrch,hrvh,hrC,hrct,hrat,-⟩ := hr'
  obtain ⟨u₀,c₀,C₀,t₀,hu₀,hc₀,hC₀,ht₀,-,hPR⟩ := hPR L hL10 r.t ht r.c r.B r.aPred r.csp r.M'
    r.power r.Cc r.ac r.Ch r.ch r.vh r.η r.Cmove r.cDrop r.cPath r.α r.Ctail r.ctail r.atail
    r.M r.Ader r.j r.s₀ r.Pmove hrc hrB hrp hcsp hrac hrch hrvh hrη hCm hcD hcP hα hrC hrct hrat
  refine ⟨min u₀ (r.α/16),c₀,lt_min hu₀ (by linarith),hc₀,?_⟩
  intro u c hu hu' hc hc' ψ hψ frame hf η hη hη1
  let e := η/1000
  have he : 0 < e := by positivity
  have he1 : e < 1 := by simp only [e]; linarith
  have hPR := hPR u c hu (hu'.trans (min_le_left _ _)) hc hc' e
  obtain ⟨D₁,hD₁,hIm⟩ := hIm L r hr ψ hψ frame hf e he
  obtain ⟨D₂,hD₂,hCh⟩ := hCh L r hr ψ hψ frame hf (e/2) (by linarith) (by linarith)
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),fun ratio hratio => ?_⟩
  simp only [ge_iff_le,max_le_iff] at hratio
  have h1D : 1 ≤ ratio := hD₁.trans hratio.1
  obtain ⟨s₁,hs₁,hIm⟩ := hIm ratio hratio.1
  obtain ⟨s₂,hs₂,hCh⟩ := hCh ratio hratio.2
  obtain ⟨s₃,hs₃,hwid⟩ := width_small hC₀ he h1D
  refine ⟨max (max s₁ s₂) (max s₃ (max 4 (1/t₀))),(hs₁.trans (le_max_left _ _)).trans
    (le_max_left _ _),fun scale hscale => ?_⟩
  simp only [ge_iff_le,max_le_iff] at hscale
  obtain ⟨⟨hsc1,hsc2⟩,hsc3,hsc4,hsc5⟩ := hscale
  have h1s : 1 ≤ scale := by linarith
  have hs0 : 0 < scale := by linarith
  have hDs : 4 ≤ ratio*scale := by nlinarith
  let acc := scale^(-6:ℝ)
  have hacc : 0 < acc := Real.rpow_pos_of_pos hs0 _
  have hacc' : acc ≤ t₀ := by
    have h1 : acc ≤ scale^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1s (by norm_num)
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [inv_le_comm₀ hs0 ht₀]
    simpa using hsc5
  let radA := (Nat.ceil (2*ratio*scale)+1)+Nat.ceil (10*ratio*scale)
  obtain ⟨Cp,c₁,Hp,hCp,hc₁,hHp,hPR⟩ := hPR acc he he1 hacc hacc' radA
  obtain ⟨H₁,hH₁,hIm⟩ := hIm scale hsc1
  obtain ⟨H₂,length,δ,N,hH₂,hlen,hδ,hCh⟩ := hCh scale hsc2
  obtain ⟨Ce,ae,hCe,hae,hreg⟩ := chain_regular r hr
  let ρ := Nat.ceil (6*L*ratio*scale)+2
  obtain ⟨Bb,hBb,hB⟩ := hB r.t ht Ce ae hCe hae ψ hψ ratio scale h1D h1s frame hf e (δ/2)
    (length+1) (N+2) ρ he (by linarith) (by linarith)
  obtain ⟨Cb,Hb,hCb,hHb,hbias⟩ := bias_sum hC r hr u c hu (hu'.trans (min_le_right _ _)) hc
  obtain ⟨Hm,hHm,hbm⟩ := bias_level hC r hr u c hu (hu'.trans (min_le_right _ _)) hc
  obtain ⟨Ht,hHt,hT⟩ := hT L r hr
  obtain ⟨G,hG0,hstr⟩ := strength_up r hr
  obtain ⟨Hs,hHs,hS⟩ := hS 3 L le_rfl (le_trans (by norm_num) hL10) hLd a (r.C₁+2) r.t.mesh
    (Nat.ceil (100000*(L*ratio*scale+r.s₀+1))+1) ha (by linarith)
    ht.2.2.2.2.2.2.2.2.2.2.2.2.1
  let A₀ := Real.exp ((4*Real.pi+1)*G)
  have hA₀ : 0 < A₀ := Real.exp_pos _
  let N₁ : ℝ := ((2*ρ+1)^2 : ℕ)
  have hN₁ : 0 < N₁ := by simp only [N₁]; positivity
  refine ⟨12*A₀*Bb*N₁*(r.metricBound+1)+12*A₀*Cp*Cb,
    max H₁ (max H₂ (max Hp (max Hb (max Hm (max Ht (max Hs (3*Cp/c₁))))))),by positivity,
    hH₁.trans (le_max_left _ _),?_⟩
  intro H hH
  simp only [ge_iff_le,max_le_iff] at hH
  obtain ⟨G1,G2,G3,G4,G5,G6,G7,G8⟩ := hH
  obtain ⟨βs,hβs,hS⟩ := hS H G7
  refine ⟨βs,hβs,?_⟩
  intro β R hβ hR hs D hD hDT K hK f hf1 hf2 l
  obtain ⟨hs',hside,hleg⟩ := hS β hβ R hR
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (D.steps false l).order
  let g := (r.schedule H β R).grid hs false l
  let p₀ := (D.steps false l).data
  obtain ⟨W,w1,w2,w3,w4,w5,w6,hWin,Sstar,hSs,hRC⟩ := hDT l
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14⟩ :=
    observation_input hr hD l W w1 w2 w3 w4 w5 w6 ⟨Sstar,hSs⟩
  obtain ⟨hKform,hKbind,hproj⟩ := level_facts hN hJ hO hr hD hK l W w1 w2 w3 w4 w5 w6 ⟨Sstar,hSs⟩
  -- the sides
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL10)
  have hgen := fun m (hm : m ≤ (r.schedule H β R).J) => side_bounds hL1
    (by linarith only [hDs] : 0 ≤ ratio*scale) (Nat.cast_nonneg r.s₀) (hside false m hm)
  obtain ⟨-,hsX,hsX'⟩ := hgen l.val l.isLt.le
  obtain ⟨hsY'',hsY,hsY'⟩ := hgen (l.val+1) l.isLt
  have h3X : 3 ≤ (r.schedule H β R).sideAt false l.castSucc :=
    hs.2.2.2.2.2.2.2.2.1 false _ l.isLt.le
  -- the strengths
  have hH1 : 1 ≤ H := hs.2.2.2.2.1
  have hbj : H ≤ D.b l.val := hD.2.2.2.1.2.2.1 _ l.isLt.le
  have hb1 : 1 ≤ D.b l.val := hH1.trans hbj
  have hT0 : 0 < r.t.T := ht.2.2.2.2.2.2.2.1
  have hup := hstr H β R hs D hD l.val l.isLt
  -- the tests
  obtain ⟨Cf,hCf⟩ : ∃ C, ∀ q, ‖f q‖ ≤ C := by
    let _ := (r.schedule H β R).levelNeZero hs false 0
    obtain ⟨Cf,-,h⟩ := bounded_smooth hf2
    exact ⟨Cf,h⟩
  obtain ⟨-,hFb⟩ := Gap.projected_bounded hK.1 hK.2.1 hf1 hCf l.castSucc
  obtain ⟨F1,F2,F3,F4⟩ := hT H β R G6 hs D hD hDT K hK f hf1 hf2 l.castSucc
  obtain ⟨F1',-,-,-⟩ := hT H β R G6 hs D hD hDT K hK f hf1 hf2 l.succ
  have hbl := hbm H β R hs G5 D hD K f l F1 F3 F4 W w1 w2 w3 w4 w5 w6 ⟨Sstar,hSs⟩
  -- the laws
  have hguard := (hD.2.2.2.2.1 false l.castSucc).1
  have hguard' := (hD.2.2.2.2.1 false l.succ).1
  have hregj : IsRegularEnergy r.t.τ Ce ae ((D.laws false).U l.castSucc) :=
    hreg H β R hs D hD l
  have hcont : ContinuousOn ((D.laws false).U l.castSucc) (chart r.t.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension hregj.1.continuousOn
  obtain ⟨-,-,hZ,hprob,-⟩ := hLG 3 _ le_rfl h3X r.t ht hguard.2.1 hguard.2.2 (D.b l.val)
    ((D.laws false).U l.castSucc) (by linarith only [hb1]) hcont
  -- the squares and the paths
  let A : g.Y → Finset g.Y := fun p => Compact.ball p (Nat.ceil (2*ratio*scale)+1)
  let W' : g.Y → Finset g.Y := fun p => Compact.ball p (Nat.ceil (10*ratio*scale))
  let w : g.Y → ℕ := fun p => Nat.ceil (C₀*(1+Real.log ((2+((A p).card : ℝ))/(e*acc))))
  let P : g.Y → Finset g.X := fun p => Compact.ball (refineCorner g p) ρ
  have hg1 : ((r.schedule H β R).grid hs false l).Legal := q1
  have hwall : ∀ p, A p ∪ W' p ⊆ Compact.ball p radA := fun p =>
    Finset.union_subset (DelPairedReverse.ball_mono (Nat.le_add_right _ _))
      (DelPairedReverse.ball_mono (Nat.le_add_left _ _))
  have hself : ∀ p, p ∈ A p := fun p => mem_ball_of_coord (by simp) (by simp)
  have hw6 : ∀ p, (w p : ℝ)+6 ≤ ratio*scale := fun p =>
    hwid scale hsc3 _ (DelPairedReverse.card_ball p _)
  have hagree : ∀ p, ∀ x : g.X, g.index x ∈ neighbourhood (A p) (w p) →
      x ∈ Compact.ball (refineCorner g p) (Nat.ceil (3*L*ratio*scale)) := by
    intro p x hx
    exact agree_square hF hg1 (by linarith only [hDs]) p (w p) (hw6 p) x hx
  choose Sc hSc1 hSc2 hSc3 using fun p : g.Y => hE _ r.t ht (P p) ∅
    ((D.laws false).U l.castSucc) hcont ψ hψ ratio scale h1D h1s hsX' frame hf (by simp)
    e (δ/2) length N he (half_pos hδ) hlen
  -- the constants of the level
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL10
  have hA1 : 1 ≤ A₀ := Real.one_le_exp (by positivity)
  have hk43 : 1+Cp*Real.exp (-c₁*D.b l.val) ≤ 4/3 := small_excess hc₁ G8 hbj
  have hc3 : ENNReal.ofReal (Real.exp ((4*Real.pi+e)*D.b (l.val+1 : ℕ))) ≤
      ENNReal.ofReal (A₀*Real.exp ((4*Real.pi+e)*D.b l.val)) :=
    step_numbers rfl hη hη1 hG0 rfl hup
  obtain ⟨hf1',hf2'⟩ := pair_factors hA1 hb1 he hk43 hc3
  have hinc : IncrementMatch true r.t.τ 1 r.η r.s₀ W.incoming.U W.incoming.U := by
    rw [w4]; exact ((hD.2.1 l.castSucc).1 false).2
  -- the paired reverse laws
  have hκ := fun p : g.Y => hPR g rfl W p₀ ((r.schedule H β R).trialRatio D.b l)
    (D.allocation false l) w2 q5 (by rw [w3]; exact G3.trans hbj) (by rw [← w2]; exact q7)
    (by rw [← w2]; exact q8) hWin hinc q6.symm q9 q10 q11 (by rw [← w2]; exact q13) q12 q3 q4
    Sstar (by rw [w1]; exact hSs) hRC p (A p) (W' p) (hself p) (hwall p)
  -- the bound of one face
  let F : Spins ((r.schedule H β R).sideAt false l.castSucc) 3 → ℂ := projected K f l.castSucc
  let μ := (D.laws false).LevelLaw r.t D.b l.castSucc
  let Am : ℝ := 2*A₀*Real.exp ((4*Real.pi+2*e)*D.b l.val)
  have hAm : 0 < Am := by positivity
  let Q : g.Y → ℝ≥0∞ := fun p => ENNReal.ofReal Am*(ENNReal.ofReal (Bb*Real.exp (7*e*D.b l.val))*
    ∫⁻ q, ENNReal.ofReal (∑ x ∈ P p, complexSiteSq F q x) ∂μ)
  have hballs : ∀ (p : g.Y) (ρ' : Measure (Config g.X 3 × Config g.X 3)),
      ρ'.map Prod.fst ≤ ENNReal.ofReal Am • μ → ρ'.map Prod.snd ≤ ENNReal.ofReal Am • μ →
      (∀ᵐ z ∂ρ', z ∈ Sc p) → pairCost F ρ' ≤ Q p := by
    intro p ρ' h1 h2 h3
    refine pairCost_scaled (μ := μ) F hAm h1 h2 h3 fun q hq1 hq2 hq3 => ?_
    have h4 := hB _ h3X hsX' (D.b l.val) _ hb1 hregj hZ hprob (refineCorner g p) ∅ (by simp)
      q hq1 hq2 ⟨Sc p,hSc1 p,hq3,hSc3 p⟩ F F1 F2 F3
    refine h4.trans (mul_le_mul_right (le_of_eq ?_) _)
    refine (congrArg₂ (·+·) rfl (congrArg (_*·) Finset.sum_empty)).trans ?_
    rw [mul_zero,add_zero]
    rfl
  have gY := hG ψ hψ frame hf ratio scale h1D h1s hDs
    ((r.schedule H β R).sideAt false l.succ) hsY'
  have gX := hG ψ hψ frame hf ratio scale h1D h1s hDs
    ((r.schedule H β R).sideAt false l.castSucc) hsX'
  have hSm : g.MinimumFamily r.φ (D.b l.val) r.t.τ (D.incoming false l) Sstar := by
    rw [← w3,← w4]; exact hSs.1
  have key := level_step hF D hL0 l hg1 hT0 K f ψ ratio scale frame W p₀ F1' F1
    (level_sfinite _ _ _ _ rfl) (level_sfinite _ _ _ _ rfl) hKbind hKform
    (hproj f hf1 ⟨Cf,hCf⟩) hFb F2 F3
    (fun p => DelReverseCost W p₀ u c F p) (fun p => (hbl p).1) Sstar A W' w (acc := acc)
    (k₁ := 1+Cp*Real.exp (-c₁*D.b l.val)) (k₂ := Real.exp (e*D.b l.val))
    (kp := Cp*Real.exp (e*D.b l.val)) (by linarith only [hk43]) (by positivity) ?_
    hguard' hguard ?_ ?_ ?_ (c₃ := ENNReal.ofReal (Real.exp ((4*Real.pi+e)*D.b (l.val+1 : ℕ))))
    (c₄ := ENNReal.ofReal (Real.exp ((4*Real.pi+e)*D.b l.val)))
    (fun p v s => hIm H β R G1 hs D hD l.succ hsY p v s)
    (fun p v s => hIm H β R G1 hs D hD l.castSucc hsX p v s) Q Sc hSc1 ?_ ?_
  · refine key.trans (add_le_add le_rfl ?_)
    have hX := square_sum (refineCorner g) (corner_inj hF hg1) ρ μ F (fun x =>
        ((F4.2 x ∅).aemeasurable.mono_measure
          (omitted_empty hguard (D.b l.val) ((D.laws false).U l.castSucc)).ge).ennreal_ofReal)
      (gradient_term hA h3X hguard (by linarith only [hmb]) hZ
        (hD.2.2.2.2.2.1 l.castSucc) F3 F4)
    have hV := (Finset.sum_le_sum fun p _ => (hbl p).2).trans
      (hbias H β R hs G4 D hD hDT K f l F1 F3 F4)
    have h := final_numbers hA1 hBb hN₁ (by linarith only [hmb] : 0 < r.metricBound+1) hCp hCb
      rfl hη hb1 (ucost_ge D u c r.Kvel K f l) hX hV hc3
    refine le_trans (le_of_eq ?_) h
    simp only [Q,Finset.sum_add_distrib,← Finset.mul_sum]
    rfl
  · intro p
    obtain ⟨κ,k1,k2⟩ := hκ p
    refine ⟨κ,k1,fun V V' a1 a2 a3 => ?_⟩
    obtain ⟨x1,x2,x3,x4⟩ := k2 V V' a1 a2 a3
    rw [w3] at x2 x3 x4
    exact ⟨x1,x2,x3,fun f' b1 b2 b3 b4 => by subst b4; exact x4 _ b1 b2 b3⟩
  · exact fun p => (gY.2 scale hs0.le le_rfl p).1
  · exact fun p => (gX.2 scale hs0.le le_rfl p).1
  · intro p v s V x hx
    refine ((gY.2 scale hs0.le le_rfl p).2.1 v s V x ?_).symm
    by_contra h
    exact hx (mem_ball_of_norm (not_le.1 h).le)
  · intro p v s V hV T h1 h2 X X' h3 h4 h5 h6 x hx
    obtain ⟨g1,g2⟩ := hCh H β R G2 hs D hD l hsY'' Sstar hSm p V v s hV h1 h2 X X' h3 h4
      (fun y hy => h5 y fun h => hy (hagree p y h)) h6 x hx
    refine ⟨g1,fun v' => hSc2 p _ _ ?_⟩
    have h7 := g2 v'
    rw [show 2*(δ/2) = δ by ring]
    exact h7
  · intro p ρ' h1 h2 h3
    exact hballs p ρ' (h1.trans (smul_mono hf1')) (h2.trans (smul_mono hf2')) h3

end SigmaModel.DelInsertion
