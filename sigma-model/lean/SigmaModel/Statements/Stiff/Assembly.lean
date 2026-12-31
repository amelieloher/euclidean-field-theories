module

public import SigmaModel.Statements.Stiff.Clock
public import SigmaModel.Statements.Stiff.ClockSteps
public import SigmaModel.Statements.Stiff.Construction

/-!
# Clock assembly, t.grad.scales, P2:L2973–3060
The induction on the reached prefix from the clock arithmetic, and the main theorem from the
construction statement and that arithmetic.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff

namespace SigmaModel

/-- The induction on prefixes. A prefix type may live in any universe (a chain lives in
`Type 1`). The one-step extension, with the new common strength and all earlier strengths
fixed, is the mathematical work of P2:L2993–3032. -/
theorem compactPrefix_of (exit : CompactClockExit.Stmt) :
    ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∀ C ρ : ℝ, 0 < C → 0 < ρ → ρ < 1 →
    ∃ C₁ C' H₀ : ℝ, 0 < C₁ ∧ 0 < C' ∧ 1 ≤ H₀ ∧ C₁+2 ≤ H₀ ∧
    ∀ s : Schedule, s.n = n → s.L = L → H₀ ≤ s.H →
      s.D₀ = C₁+2 → s.Valid →
    ∀ (P : ℕ → Type*) (b : ∀ k, P k → ℤ → ℝ),
      (∃ D : P 0, b 0 D 0 = s.β) →
      (∀ k < s.J, ∀ D : P k,
        b k D 0 = s.β →
        (∀ i ≤ k, s.H ≤ b k D (i : ℕ)) →
        (∀ i ≤ k, b k D (i : ℕ) ≤ C'*(s.H+(s.J-i : ℕ))) →
        ∃ D' : P (k+1), (∀ i ≤ k, b (k+1) D' (i : ℕ) = b k D (i : ℕ)) ∧
          |b (k+1) D' (k+1 : ℕ)-b (k+1) D' (k : ℕ)+stiffGamma n L+
            stiffGamma n L/(2*Real.pi*b (k+1) D' (k : ℕ))| ≤
              C*(ρ^k+(b (k+1) D' (k : ℕ))^(-(3/2 : ℝ)))) →
      ∃ D : P s.J,
        b s.J D 0 = s.β ∧
        (∀ i ≤ s.J, s.H ≤ b s.J D (i : ℕ)) ∧
        (∀ i < s.J, |b s.J D (i+1 : ℕ)-b s.J D (i : ℕ)+stiffGamma n L+
            stiffGamma n L/(2*Real.pi*b s.J D (i : ℕ))| ≤
              C*(ρ^i+(b s.J D (i : ℕ))^(-(3/2 : ℝ)))) ∧
        (∀ k ≤ s.J, ∑ i ∈ Finset.range k, |logLength n (b s.J D (i+1 : ℕ)) -
          logLength n (b s.J D (i : ℕ)) + Real.log L| ≤ C₁) ∧
        (∀ i ≤ s.J, |logLength n (b s.J D (i : ℕ)) -
          logLength n s.β + i*Real.log L| ≤ C₁) ∧
        (∀ i ≤ s.J, (s.H+(s.J-i : ℕ))/C' ≤ b s.J D (i : ℕ) ∧
          b s.J D (i : ℕ) ≤ C'*(s.H+(s.J-i : ℕ))) ∧
        b s.J D (s.J : ℕ) ≤ s.H+C' := by
  intro n L hn hL C ρ hC hρ hρ1
  obtain ⟨C₁,C',hC₁,hC',H₀,hH₀,hbuf,he⟩ := exit n L hn hL C ρ hC hρ hρ1
  refine ⟨C₁,C',H₀,hC₁,hC',hH₀,hbuf,?_⟩
  intro s hsn hsL hH hD hs P b base step
  have hD₀ : 0 ≤ s.D₀ := by rw [hD]; positivity
  have hDH : s.D₀ ≤ s.H := by rw [hD]; exact hbuf.trans hH
  have hd : C₁+2 ≤ s.D₀ := le_of_eq hD.symm
  have build : ∀ k ≤ s.J, ∃ D : P k,
      b k D 0 = s.β ∧
      (∀ i < k, s.H ≤ b k D (i : ℕ)) ∧
      (∀ i < k, |b k D (i+1 : ℕ)-b k D (i : ℕ)+stiffGamma n L+
          stiffGamma n L/(2*Real.pi*b k D (i : ℕ))| ≤
            C*(ρ^i+(b k D (i : ℕ))^(-(3/2 : ℝ)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨D,hD⟩ := base
      exact ⟨D,hD,by omega,by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨D,hb,hl,hsteps⟩ := ih (by omega)
      have hout := he s hsn hsL hH hD₀ hDH hs (b k D) hb k (by omega) hl hsteps
      have hstay := hout.2.2.2.2.2.1 hd
      have hup := hout.2.2.2.1
      obtain ⟨D',hprefix,hinc⟩ :=
        step k (by omega) D hb (fun i hi => (hstay i hi).1) hup
      refine ⟨D',?_,?_,?_⟩
      · simpa using (hprefix 0 (by omega)).trans hb
      · intro i hi
        rw [hprefix i (by omega)]
        exact (hstay i (by omega)).1
      · intro i hi
        by_cases hik : i = k
        · subst i
          exact hinc
        · rw [hprefix i (by omega), hprefix (i+1) (by omega)]
          exact hsteps i (by omega)
  obtain ⟨D,hb,hl,hi⟩ := build s.J le_rfl
  have hout := he s hsn hsL hH hD₀ hDH hs (b s.J D) hb s.J le_rfl hl hi
  exact ⟨D,hb,fun i hi => (hout.2.2.2.2.2.1 hd i hi).1,hi,
    fun k hk => (he s hsn hsL hH hD₀ hDH hs (b s.J D) hb k hk
      (fun i h => hl i (by omega)) (fun i h => hi i (by omega))).2.1,
    hout.2.2.1,fun i h => ⟨(hout.2.2.2.2.2.1 hd i h).2,hout.2.2.2.1 i h⟩,
    hout.2.2.2.2.2.2 rfl hD⟩

/-- The main theorem from the construction and the clock arithmetic. -/
theorem compactStiffness_of (exit : CompactClockExit.Stmt)
    (hc : CompactClockConstruction.Stmt) : CompactStiffness.Stmt := by
  intro n hn φ hφ a₂Min
  obtain ⟨d,rfl⟩ : ∃ d, n = d+1 := ⟨n-1,by omega⟩
  obtain ⟨F,c,B,aPred,h,cK,csp,η,α,A,E,ε,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,
    x17,x18,L₀,hL₀,hc⟩ := hc d (by omega) φ hφ a₂Min
  refine ⟨F,c,B,aPred,h,cK,csp,η,α,A,E,ε,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,
    x17,x18,L₀,hL₀,?_⟩
  intro L hL hLd hL8
  obtain ⟨κ₀,C₀,y1,y2,y3,T,e,h₁,Cinc,ρ,hh₁,he,hC,hρ,hρ1,hc⟩ := hc L hL hLd hL8
  obtain ⟨C₁,C',H₁,hC₁,hC',hH₁,hb,hpre⟩ :=
    compactPrefix_of exit (d+1) L (by omega) (by omega) Cinc ρ hC hρ hρ1
  obtain ⟨M,M',p,CL,Cc,ac,hNoise,kpen,ζ,τ₀,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,hc⟩ :=
    hc (max Cinc C')
  have hCi : Cinc ≤ CL := (le_max_left _ _).trans z5
  have hC'L : C' ≤ CL := (le_max_right _ _).trans z5
  refine ⟨κ₀,C₀,y1,y2,y3,M,M',p,CL,C₁,1,ρ,Cc,ac,hNoise,kpen,ζ,τ₀,z1,z2,z3,z4,hC₁,one_pos,hρ,hρ1,
    z6,z7,z8,z9,z10,z11,z12,z13,?_⟩
  intro τ hτ hττ Tmax hT
  obtain ⟨σ₀,hσ₀,hσ₀τ,hc⟩ := hc τ hτ hττ Tmax hT
  refine ⟨σ₀,hσ₀,hσ₀τ,?_⟩
  intro σ hσ hσσ meshMin pathChord hpc
  obtain ⟨t₀,a₂,cut,S,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,hc⟩ :=
    hc σ hσ hσσ meshMin pathChord hpc
  refine ⟨t₀,a₂,cut,S,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,?_⟩
  intro δ hδ hδδ
  obtain ⟨j,s₀,radius,Ader,v1,v2,v3,v4,Cmove,Pmove,cDrop,cPath,v5,v6,v7,hc⟩ := hc δ hδ hδδ
  refine ⟨j,s₀,radius,Ader,v1,v2,v3,v4,Cmove,Pmove,cDrop,cPath,v5,v6,v7,?_⟩
  intro a ha
  obtain ⟨hext,hfin⟩ := hc a ha C₁
  set r : ClockRules d := _ with hr
  obtain ⟨H₂,hH₂,hext⟩ := hext (C₁+2) C' (by positivity) hC'
  obtain ⟨H₃,hH₃,hfin⟩ := hfin (C₁+2) C' (by positivity) hC'
  refine ⟨max H₁ (max H₂ H₃),hH₁.trans (le_max_left _ _),hb.trans (le_max_left _ _),?_⟩
  intro H hH
  have hH1 := (le_max_left _ _).trans hH
  have hH2 := (le_max_left _ _).trans ((le_max_right H₁ _).trans hH)
  have hH3 := (le_max_right _ _).trans ((le_max_right H₁ _).trans hH)
  obtain ⟨β₂,hβ₂,hext⟩ := hext H hH2
  obtain ⟨β₃,hβ₃,hfin⟩ := hfin H hH3
  refine ⟨max β₂ β₃,hβ₂.trans (le_max_left _ _),?_⟩
  intro β hβ R hR
  obtain ⟨hs,⟨D0,h0⟩,hstep⟩ := hext β ((le_max_left _ _).trans hβ) R hR
  let P : ℕ → Type 1 := fun k => {D : Chain (r.schedule (C₁+2) H β R) hs // D.Reached r k}
  obtain ⟨⟨D,hD⟩,h1,h2,h3,h4,h5,h6,h7⟩ := hpre (r.schedule (C₁+2) H β R) rfl rfl hH1
    rfl hs P (fun k D => D.val.b) ⟨⟨D0,h0⟩,h0.start.2⟩
    (by
      rintro k hk ⟨D,hD⟩ _ hl hu
      obtain ⟨D',hD',he,hi⟩ := hstep k hk D hD hl hu
      refine ⟨⟨D',hD'⟩,he,?_⟩
      have e := he k le_rfl
      simp only at e ⊢
      rw [e]
      exact hi)
  obtain ⟨D',hbb,hD'⟩ := hfin β ((le_max_right _ _).trans hβ) R hR hs D hD h2
    (fun i hi => (h6 i hi).2)
  have hpos : ∀ i : ℕ, i ≤ (r.schedule (C₁+2) H β R).J →
      0 ≤ H+(((r.schedule (C₁+2) H β R).J-i : ℕ) : ℝ) := fun i _ => by
    have : (1:ℝ) ≤ H := hH₁.trans hH1
    positivity
  refine ⟨hs,D',{ toComplete := hD', freeTower := ⟨y1,y2,C₀,y3⟩, clock := ?_ }⟩
  unfold Chain.ClockBounds
  rw [hbb]
  refine ⟨⟨hD.start.1,hD.start.2,hD.ratio.1,hD.ratio.2⟩,fun i hi _ => ?_,h2,fun i => ?_,
    fun i hi => ⟨h5 i hi,?_,?_⟩,h7.trans (add_le_add (le_refl H) hC'L)⟩
  · exact_mod_cast h4 i hi
  · refine (h3 i.val i.isLt).trans ?_
    have hbi : 0 < D.b i.val := hD.ratio.1 i.val i.isLt.le
    have q1 : (0:ℝ) ≤ ρ^i.val := by positivity
    have q2 : (0:ℝ) ≤ (D.b i.val)^(-(3/2 : ℝ)) := by positivity
    exact mul_le_mul hCi (le_add_of_nonneg_right (Real.exp_nonneg _)) (by positivity) z4.le
  · refine le_trans ?_ (h6 i hi).1
    exact div_le_div_of_nonneg_left (hpos i hi) hC' hC'L
  · exact (h6 i hi).2.trans (mul_le_mul_of_nonneg_right hC'L (hpos i hi))

end SigmaModel
