module

public import SigmaModel.Statements.Gap.Split
public import SigmaModel.Statements.Stiff.Clock
public import SigmaModel.Proofs.Gap.Geometry
public import SigmaModel.Proofs.Cost.TraceLow.Scales

/-!
# `GapChainSetup.Stmt` from `CompactStiffness.Stmt`
The order of the constants from the clock of Section 6, P2:L980–988, L1463–1469, L2947–3064.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

theorem GapChainSetup.majorant_nonneg {n : ℕ} (g : Grid) (rate : ℝ) (V : Config g.Y n)
    (x : g.X) : 0 ≤ g.majorant rate V x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

/-- The bounds of the centres become weaker when their rate decreases, P2:L1076–1093. -/
theorem GapChainSetup.centres_mono {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {I : Incoming g n}
    {b τ k δ σ D ac ac' : ℝ} {A : ℕ → ℝ} {j : ℕ} {Sstar S : Config g.Y n → Config g.X n}
    (hD : 0 ≤ D) (hA : ∀ m, 0 ≤ A m) (h : ac' ≤ ac)
    (hc : CompactCentreEstimates g φ I b τ k δ σ D ac A j Sstar S) :
    CompactCentreEstimates g φ I b τ k δ σ D ac' A j Sstar S := by
  have hexp : ∀ m : ℕ, Real.exp (-ac * m) ≤ Real.exp (-ac' * m) := fun m =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  obtain ⟨h1,h2,h3,h4,h5⟩ := hc
  refine ⟨h1,h2,fun V hV x m hm hm' J v hv => (h3 V hV x m hm hm' J v hv).trans ?_,
    fun r V hV x m hm hm' J v hv => (h4 r V hV x m hm hm' J v hv).trans ?_,
    fun V hV x => ⟨(h5 V hV x).1,(h5 V hV x).2.1,(h5 V hV x).2.2.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (hexp _) hD
  · exact mul_le_mul_of_nonneg_left (hexp _) (hA r)
  · have hm : g.majorant ac V x ≤ g.majorant ac' V x :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hexp _) (norm_nonneg _)
    have h0 := GapChainSetup.majorant_nonneg g ac V x
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (pow_le_pow_left₀ h0 hm 2)) hD
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg τ)

/-- The existence of the chains, P2:L2947–3064 with L1463–1469, from the clock theorem. The rate
of the centres is decreased below the given function of the rest of the core. -/
theorem GapChainSetup.proof_of (hS : CompactStiffness.Stmt) : GapChainSetup.Stmt := by
  intro n hn a ha P hP acMax hacMax chordMin meshMin pathChord
  obtain ⟨φ,hφ⟩ : ∃ φ : ℝ → ℝ, IsBump φ := CostTraceLow.exists_bump
  let pc := fun x => max (pathChord x) (3*x)
  have hpc : ∀ a₂ > 8, 3*a₂ ≤ pc a₂ := fun a₂ _ => le_max_right _ _
  obtain ⟨F,c,B,aPred,h,cK,csp,η,α,A,E,ε,hh,hhF,hcK,hcsp,hη,hα,hcc,hck,hαc,hαη,hαs,hα2,hA,hE,hc,hB,
    haP,hε,L₀,hL₀,hS⟩ := hS n hn φ hφ chordMin
  let k₀ : Cal.RuleCore := ⟨n,1,φ,F,fun _ => laplaceForm,
      h,1,csp,η,α,A,E,cK,fun _ => 1,1,1,c,B,aPred,1,1,1,1,1⟩
  obtain ⟨L₁,hL₁,hP⟩ := hP k₀ hn hφ hh hcsp hη hα hA hE hcK hc hB haP hcc hck hαc hαη
  have hmin : 0 < min cK (min csp η) := lt_min hcK (lt_min hcsp hη)
  obtain ⟨k,hk⟩ := exists_nat_ge (8 / min cK (min csp η) + L₀ + L₁)
  have hk0 : (0:ℝ) ≤ 8 / min cK (min csp η) := by positivity
  let L := 2^k
  have hkL : (k:ℝ) ≤ (L:ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
  have hLd : IsDyadic L := ⟨k,rfl⟩
  have p0 : (0:ℝ) ≤ L₀ := by positivity
  have p1 : (0:ℝ) ≤ L₁ := by positivity
  have hkk := hk.trans hkL
  have e0 : L₀ ≤ L := by
    have : (L₀:ℝ) ≤ L := by linarith
    exact_mod_cast this
  have e1 : L₁ ≤ L := by
    have : (L₁:ℝ) ≤ L := by linarith
    exact_mod_cast this
  have e3 : 8 ≤ (L:ℝ)*min cK (min csp η) := by
    have : 8 / min cK (min csp η) ≤ L := by linarith
    exact (div_le_iff₀ hmin).mp this
  obtain ⟨κ₀,C₀,hκ,hform,htower,M,M',p,CL,C₁,cρ,ρ,Cc,ac,hNoise,kpen,ζ,τ₀,hM,hM',hp,hCL,hC₁,hcρ,
    hρ,hρ1,hCc,hac,hhN,hkp,hζ,hζ1,hτ₀,hτ₀1,hS⟩ := hS L e0 hLd e3
  let ac' := min ac (acMax ⟨n,L,φ,F,κ₀,h,CL,csp,η,α,A,E,cK,M,M',p,c,B,aPred,Cc,1,C₁,cρ,ρ⟩)
  have hac' : 0 < ac' := lt_min hac (hacMax _)
  let core : Cal.RuleCore := ⟨n,L,φ,F,κ₀,h,CL,csp,η,α,A,E,cK,M,M',p,c,B,aPred,Cc,ac',C₁,cρ,ρ⟩
  obtain ⟨τ₁,hτ₁,hP⟩ := hP L e1 hLd core rfl rfl hNoise kpen ζ hhN hkp hζ hζ1
  let τ := min τ₀ τ₁
  have hτ : 0 < τ := lt_min hτ₀ hτ₁
  obtain ⟨σ₁,hσ₁,hP⟩ := hP τ hτ (min_le_right _ _)
  obtain ⟨σ₀,hσ₀,hσ₀τ,hS⟩ := hS τ hτ (min_le_left _ _) ((τ/16)^Compact.p/8) (by positivity)
  obtain ⟨t₀,a₂,cut,S,ht,htτ,htσ,hth,htk,htζ,hT,ha₂,hamin,hmesh,hSp,hδ1,hδ2,hS⟩ :=
    hS (min σ₀ σ₁) (lt_min hσ₀ hσ₁) (min_le_left _ _) (fun x => max (meshMin x) 2) pc hpc
  obtain ⟨j,s₀,radius,Ader,hAd,hs₀,hs₀',hsS,Cmove,Pmove,cDrop,cPath,hCm,hcD,hcP,hS⟩ :=
    hS t₀.δ ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1 le_rfl
  obtain ⟨H₀,hH₀,hDH,hS⟩ := hS a ha
  let r : Del.Rules n L :=
    { φ := φ, t := t₀, a₂ := a₂, cut := cut, F := F, κ₀ := κ₀, h := h, CL := CL, csp := csp, η := η,
      α := α, A := A, E := E, cK := cK, M := M, M' := M', power := p, s₀ := s₀, C₁ := C₁, cρ := cρ,
      ρ := ρ, c := c, B := B, aPred := aPred, Cc := Cc, ac := ac', j := j, Ader := Ader,
      Cmove := Cmove, Pmove := Pmove, cDrop := cDrop, cPath := cPath, Kvel := 1, metricBound := 1,
      moveRadius := (L+1)*(4*radius+2), pathSpeed := Cmove, Cpred := 1, Cquad := 1, τzero := 1,
      Ch := 1, ch := 1, vh := 1, Ctail := 1, ctail := 1, atail := 1 }
  have hres : ∀ u ≥ t₀.ε, 0 < t₀.B t₀.δ u := by
    obtain ⟨β₀,_,h⟩ := hS H₀ le_rfl
    obtain ⟨hs,D,hX⟩ := h β₀ le_rfl ⌈a*rBeta n β₀⌉₊ (Nat.le_ceil _)
    exact hX.reserved
  have hr : (calRules r a).Valid := ⟨hn,by change 10 ≤ L; omega,hLd,hφ,ht,e3,hs₀,hM,hM',hp,ha,ha₂,
    (le_max_right _ _).trans hmesh,hh,hCL,hcsp,hη,hα,hA,hE,hcK,hcc,hc,hB,haP,hCc,hac',hC₁,hcρ,
    hρ,hρ1,hCm,hcD,hcP,hκ,hform,⟨C₀,htower⟩,hres⟩
  have hδ3 : Real.sqrt (t₀.kpen*t₀.δ) ≤ t₀.σ/8 := by rw [htk,htσ]; exact hδ2
  have hTτ : 8*t₀.T ≤ (t₀.τ/16)^Compact.p := by rw [htτ]; linarith
  have hCpos : 0 < Cmove := by linarith
  refine ⟨L,r,hr,hP _ rfl hr hth htk htζ htτ (htσ.le.trans (min_le_right _ _)) hδ1 hδ3,
    min_le_right _ _,hamin,
    (le_max_left _ _).trans hmesh,hTτ,hAd,hs₀',hCpos,H₀,hH₀,?_⟩
  intro H hH
  obtain ⟨β₀,hβ₀,hS⟩ := hS H hH
  refine ⟨β₀,hβ₀,?_⟩
  intro β hβ R hR3 hR
  obtain ⟨hs,D,hX⟩ := hS β hβ R hR
  have h1 := hX.equations
  have h2 := hX.inputs
  have h3 := hX.levels
  have h5 : D.ObservationBounds φ t₀ c B aPred csp Cc ac' j Ader := fun ref i => by
    obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,⟨Sstar,o9⟩,o10⟩ := hX.observations ref i
    exact ⟨o1,o2,o3,o4,o5,o6,o7,o8,⟨Sstar,GapChainSetup.centres_mono hCc.le (fun m => (hAd m).le)
      (min_le_left _ _) o9⟩,o10⟩
  have h6 := hX.guards
  have h7 := hX.terminalGuard
  have h8 := hX.clock
  have h9 := hX.symmetries
  have h10 := hX.matched
  have h11 := hX.appended
  refine ⟨hs,D,?_,hX.schur,?_,?_,h10,?_⟩
  · refine ⟨rfl,rfl,rfl,rfl,hR,?_,h1,h3,h5,h8,h9,?_,radius,h2⟩
    · intro ref i hi
      have h := (h7.2 ref ⟨i,Nat.lt_succ_of_le hi⟩).1
      refine (Nat.le_div_iff_mul_le ht.2.2.2.2.2.2.2.2.2.2.2.2.1).mpr ?_
      change 2000*(10*t₀.mesh+s₀+1) < _ at h
      exact le_trans (by omega) h.le
    · intro ref i
      refine ⟨(h6 ref i).1,(h6 ref i).2.2,?_⟩
      intro q hq
      have h := (h7.2 ref i).2 q (fun e => (hq e).trans ?_)
      · exact ⟨h.2,h.1⟩
      · have := hpc a₂ ha₂
        change 2*a₂/(t₀.mesh:ℝ) ≤ pc a₂/t₀.mesh
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · exact Gap.stageClause_of r D radius rfl rfl h1 h2 fun i => (h5 false i).1
  · apply Gap.margin_mono (le_max_left _ (3*a₂))
    refine ⟨h7.1,fun ref => ⟨(h7.2 ref (Fin.last _)).1,fun q hq => ?_⟩⟩
    have h := (h7.2 ref (Fin.last _)).2 q hq
    refine ⟨fun e => (h.1 e).trans ?_,h.2⟩
    have := ht.2.2.2.2.1
    change t₀.τ/8 < t₀.τ
    linarith
  · intro ref
    obtain ⟨A',hA',h⟩ := h11 ref
    refine ⟨A',hA',fun i => ?_⟩
    obtain ⟨k1,k2,k3,k4,k5⟩ := h i
    exact ⟨k1,k2,(by obtain ⟨_,_,hrot,_⟩ := k3; exact hrot),k4,k5,radius,k3⟩

end SigmaModel
