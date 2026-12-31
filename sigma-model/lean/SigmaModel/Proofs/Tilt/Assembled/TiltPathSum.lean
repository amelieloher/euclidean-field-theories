module

public import SigmaModel.Proofs.Tilt.PathSumAssembly.Average
public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity

/-!
# # u.tilt.pathsum (P2:L5713–5752) from its parts -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Tilt SigmaModel.Tilt.PathSumAsm
open scoped ENNReal

namespace SigmaModel.Tilt.PathSumAsm

/-- `C (1 + log b)^P` is increasing in `b ≥ 1`. -/
theorem logPower_mono {C : ℝ} (hC : 0 ≤ C) (P : ℕ) {b b' : ℝ} (hb : 1 ≤ b) (h : b ≤ b') :
    C*(1+Real.log b)^P ≤ C*(1+Real.log b')^P := by
  have h0 : 0 ≤ Real.log b := Real.log_nonneg hb
  have h1 : Real.log b ≤ Real.log b' := Real.log_le_log (by linarith) h
  gcongr

end SigmaModel.Tilt.PathSumAsm

namespace SigmaModel

/-- `TiltPathSum` from its parts. -/
theorem TiltPathSum.proof_of (hRec : TiltDescentRecurrence.Stmt) (hBox : TiltPathBoxes.Stmt)
    (hExp : TiltPathExpand.Stmt) (hCount : TiltPathCount.Stmt)
    (hTrans : TiltPathTranslates.Stmt) (hTerm : TiltPathTerm.Stmt)
    (hNum : TiltPathNumbers.Stmt) (hExc : TiltExceptionalCount.Stmt) : TiltPathSum.Stmt := by
  classical
  refine Tilt.forLargeRules_mono (fun r hv hTerm => ?_) hTerm
  have hv' := hv
  unfold Cal.Rules.Valid at hv'
  obtain ⟨hn, hL, -, hφ, -, hv'⟩ := hv'
  have hc' : 0 < r.CL ∧ 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2,
      h3, -⟩ := hv'
    exact ⟨h0, h1, h2, h3⟩
  obtain ⟨hCL, hCm, hcD, hcP⟩ := hc'
  intro C P Cs hC hCs
  obtain ⟨H₀, hH₀, hTerm⟩ := hTerm C P Cs hC hCs
  refine ⟨H₀, hH₀, fun H hH C₀ c₀ hC₀ hc₀ => ?_⟩
  have hH1 : 1 ≤ H := hH₀.trans hH
  obtain ⟨p, hp, hp1, hNum⟩ := hNum r.L c₀ (by omega) hc₀
  have hp0 : 0 < p := by linarith
  obtain ⟨K, c₁, K', hK, hc₁, hTerm⟩ := hTerm H hH C₀ c₀ hC₀ hc₀ p hp hp1
  obtain ⟨C', P', hC', hExc⟩ := hExc r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
  obtain ⟨r₀, Cw, c, hr₀, hCw, hc, hNum⟩ :=
    hNum r.CL H C' K c₁ P' K' hCL hH1 (by linarith) hK hc₁
  refine ⟨r₀, 2*Cw, c, hr₀, by positivity, hc, fun j hj A hA i hij => ?_⟩
  obtain ⟨bm, hbm⟩ : ∃ bm : ℝ, bm = r.CL*(H+i) := ⟨_, rfl⟩
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℕ, Mb = Nat.ceil (C'*(1+Real.log bm)^P') := ⟨_, rfl⟩
  refine ⟨Mb, fun ρ hρ m hm δ hδ => ?_⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = (r.L:ℝ)^2 + ∑ a ∈ Finset.Icc 1 m, (2*(Mb:ℝ)^2)^a := ⟨_, rfl⟩
  have hL1 : (1:ℝ) ≤ r.L := by exact_mod_cast (by omega : 1 ≤ r.L)
  have hB₀1 : 1 ≤ B₀ := by
    rw [hB₀]
    have h1 : (1:ℝ) ≤ (r.L:ℝ)^2 := one_le_pow₀ hL1
    have h2 : 0 ≤ ∑ a ∈ Finset.Icc 1 m, (2*(Mb:ℝ)^2)^a := by positivity
    linarith
  have hNm0 : 0 < B₀^i := by positivity
  have hAc : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ/(2*A.card*B₀^i) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨δ', hδ', hTerm⟩ :=
    hTerm j i hij (pathRadius r.L ρ m (offsetRadius A) j i) m η hη0
  refine ⟨δ', hδ', fun k hk => ?_⟩
  obtain ⟨h₀, β₀, ε, hh₀, hβ₀, hε, hTerm⟩ := hTerm k hk
  refine ⟨max h₀ (6*(Nat.ceil (Hist.logarithmic r.Cmove r.Pmove bm) + 1)), β₀, ε,
    hh₀.trans_le (le_max_left _ _), hβ₀, hε, ?_⟩
  intro s hs D hsH hβ hjJ E hE hsupp o h hh hw T hTp hKL
  have hTerm := hTerm s hs D hsH hβ hjJ E hE hsupp o h ((le_max_left _ _).trans hh) hw T hKL
  intro hkJ hiJ ik ii ij G κ hκ π hπ hcost Q hQ
  have hTerm := hTerm hkJ hiJ κ hκ π hπ Q hQ
  have hac : T ≪ E.P := by
    by_contra hcon
    exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL) (klDiv_of_not_ac hcon)
  have hCI := hE.1
  have hsL : s.L = r.L := hCI.2.1
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hCI.2.2.2.2.2.2.2.2.2.1
  have hleg : ∀ l, (s.grid hs true l).Legal := fun l => (hCI.2.2.2.2.2.2.2.2.1 true l).1
  have hstep := fun l => (hCI.2.2.2.2.2.2.1 true).2.2.1 l
  have hblock : ∀ l, (D.steps true l).data.block = (s.grid hs true l).index :=
    fun l => (hstep l).2.2.1.1
  have hki : ik ≤ ii := by change s.J-k ≤ s.J-i; omega
  have hii : ii ≤ ij := by change s.J-i ≤ s.J-j; omega
  have hij' : s.J-ij.val = j := by change s.J-(s.J-j) = j; omega
  have hii' : s.J-ii.val = i := by change s.J-(s.J-i) = i; omega
  have hsteps : ∀ l ∈ stepsIn s ii ij, s.J-l.val ≤ i := fun l hl => ((step_depth hiJ hjJ l).mp hl).2
  -- the strengths
  have hb1 : ∀ l : Fin s.J, 1 ≤ D.b l.val := fun l => by
    have := hclock.2.2.1 l.val l.isLt.le
    rw [hsH] at this; linarith
  have hbm' : ∀ l ∈ stepsIn s ii ij, D.b l.val ≤ bm := fun l hl => by
    have h1 := (hclock.2.2.2.2.1 l.val l.isLt.le).2.2
    have h2 : ((s.J-l.val : ℕ):ℝ) ≤ i := by exact_mod_cast hsteps l hl
    rw [hsH] at h1
    rw [hbm]
    exact h1.trans (by gcongr)
  -- the exceptional sets of one step
  let M := fun l : Fin s.J => Nat.ceil (C'*(1+Real.log (D.b l.val))^P')
  have hMle : ∀ l ∈ stepsIn s ii ij, M l ≤ Mb := fun l hl => by
    rw [hMb]
    exact Nat.ceil_le_ceil (logPower_mono (by linarith) P' (hb1 l) (hbm' l hl))
  have hexc := exceptional_step (hs := hs) hCI hExc
  have hρ' : ∀ l ∈ stepsIn s ii ij,
      letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ y, ∀ A ∈ connectedTouching d y, ∀ z ∈ componentChildren d A,
        siteDist ((s.grid hs true l).index z) y ≤ ρ*A.card :=
    fun l hl y A' hA' z hz => ((hexc l y).2 A' hA' z hz).trans
      (Nat.mul_le_mul_right _ ((hMle l hl).trans hρ))
  -- translates of the paths of one anchor
  have hside : ∀ l ∈ stepsIn s ii ij,
      6*(Nat.ceil (Hist.logarithmic r.Cmove r.Pmove (D.b l.val)) + 1) ≤ s.sideAt true s.J := by
    intro l hl
    have h1 : Nat.ceil (Hist.logarithmic r.Cmove r.Pmove (D.b l.val)) ≤
        Nat.ceil (Hist.logarithmic r.Cmove r.Pmove bm) :=
      Nat.ceil_le_ceil (logPower_mono (by linarith) _ (hb1 l) (hbm' l hl))
    have h2 := (le_max_right h₀ _).trans hh
    omega
  obtain ⟨τ, hbij, hτ⟩ := hTrans r hv s hs D hCI ii ij hii m hside o
  rw [hij'] at hbij
  let S := fun a : Site 0 0 => pathsFrom D ii ij m (placed s.L j o a)
  let J := fun (x : G) (γ : BlockPath s hs) =>
    ∫⁻ ω, (pathWeight r.φ C P ii ij ω (τ x.val γ))^p *
      (chordAt ω ii ((τ x.val γ).1 ii))^p ∂Q x
  let E₀ : ℝ := K*(D.b ii.val/D.b ij.val)^2*Real.exp (-c₀*p*(H+i))
  let f := fun (l : Fin s.J) (a : ℕ) => (K*D.b l.val^K')^a * Real.exp (-c₁*D.b l.val*a)
  let w := fun γ : BlockPath s hs => ∏ l ∈ stepsIn s ii ij, if (γ.2 l).card = 0 then
    ((s.grid hs true l).Q r.φ (γ.1 l.succ) (γ.1 l.castSucc))^p else f l (γ.2 l).card
  have hb0 : ∀ l : Fin s.J, 0 < D.b l.val := fun l => lt_of_lt_of_le one_pos (hb1 l)
  have hf0 : ∀ l a, 0 ≤ f l a := fun l a => by
    have := hb0 l
    change 0 ≤ (K*D.b l.val^K')^a * Real.exp (-c₁*D.b l.val*a)
    positivity
  have hE₀ : 0 ≤ E₀ := by
    change 0 ≤ K*(D.b ii.val/D.b ij.val)^2*Real.exp (-c₀*p*(H+i))
    positivity
  have hQ0 : ∀ l y z, 0 ≤ (s.grid hs true l).Q r.φ y z := fun l y z =>
    CompactMinimumComparison.Q_nonneg hφ _ y z
  have hw0 : ∀ γ, 0 ≤ w γ := fun γ => Finset.prod_nonneg fun l _ => by
    split_ifs
    · exact Real.rpow_nonneg (hQ0 _ _ _) _
    · exact hf0 _ _
  -- one anchor
  have hI : ∀ x : G, (∫⁻ ω in (largeBad D ii ij ρ m (offsetRadius A) j x.val)ᶜ,
      ∑ a ∈ A, edist ((ω.1 ij).1 (placed s.L j x.val a))
        ((ω.1 ij).2 (placed s.L j x.val a)) ∂Q x) ≤ ∑ a ∈ A, 2 * ∑ γ ∈ S a, J x γ := by
    intro x
    have h1 := anchor_bound hBox hExp hblock r.φ C P hii ρ m hp0 hp1.le hρ' A
      (fun a ha => mem_offsetRadius A ha) hij'.symm x.val (Q x)
      (hRec r hv s hs D E hE C P Cs κ hκ ik ii ij hki hii T hac (π x) (hπ x) (Q x) (hQ x))
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun a _ => congrArg _ ?_))
    have h2 := hbij x.val a
    exact (Finset.sum_nbij (τ x.val) (fun γ hγ => h2.mapsTo hγ) h2.injOn h2.surjOn
      (fun _ _ => rfl)).symm
  -- one family of translates
  have hJ : ∀ a ∈ A, ∀ γ ∈ S a, (∑ x, J x γ) / (G.card : ℝ≥0∞) ≤
      ENNReal.ofReal (w γ * E₀ + η) := by
    intro a ha γ hγ
    obtain ⟨hγ1, hγ2⟩ := mem_pathsFrom.mp hγ
    obtain ⟨t1, t2, t3, t4⟩ := hτ γ hγ1
    obtain ⟨b, hb⟩ := path_offsets hBox hblock hiJ hjJ hij.le (by omega) ρ m hρ' A ha o hγ1 hγ2
    rw [hsL] at hb
    have h1 := hTerm (fun x => τ x γ) (fun l => (γ.2 l).card)
      (fun l => (s.grid hs true l).Q r.φ (γ.1 l.succ) (γ.1 l.castSucc)) b
      (fun x _ => (mem_pathsFrom.mp ((hbij x a).mapsTo hγ)).1)
      (fun x _ l => t1 x l)
      (fun x _ l hl h0 => t3 x l hl (Finset.card_eq_zero.mp h0))
      (fun k hk1 hk2 => ⟨(hb k hk1 hk2).1, fun x _ => t2 x k hk1 hk2 _
        (by rw [hsL]; exact (hb k hk1 hk2).2)⟩)
      (fun x _ => t4 G x)
      (hcost (b ii) (by rw [hsL]; exact (hb ii le_rfl hii).1))
    exact h1
  have hT : ∀ a ∈ A, ∑ γ ∈ S a, w γ * E₀ ≤ Cw*Real.exp (-c*i) := by
    intro a ha
    have h1 := (hCount s hs D hleg (by omega) r.φ hφ p hp0 hp1.le ii ij hii m
      (fun l => 2*(M l:ℝ)^2) (fun l _ y => (hexc l y).1) (placed s.L j o a)).1 f hf0
    have h2 := hNum j hj i hij m (fun d => D.b ((s.J-d : ℕ))) (fun d hd => by
      have h3 := (hclock.2.2.2.2.1 (s.J-d) (Nat.sub_le _ _)).2
      rw [hsH, show s.J-(s.J-d) = d by omega] at h3
      exact h3)
    rw [← Finset.sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_right h1 hE₀) (le_trans (le_of_eq ?_) h2)
    refine congrArg₂ _ ?_ rfl
    rw [hsL]
    exact prod_steps_strengths (D := D) hiJ hjJ fun b => (r.L:ℝ)^(2*(1-p)) +
      ∑ a ∈ Finset.Icc 1 m, (2*(Nat.ceil (C'*(1+Real.log b)^P') : ℝ)^2)^a *
        ((K*b^K')^a * Real.exp (-c₁*b*a))
  have hNm : ∀ a ∈ A, ((S a).card : ℝ) ≤ B₀^i := by
    intro a ha
    refine (hCount s hs D hleg (by omega) r.φ hφ p hp0 hp1.le ii ij hii m
      (fun l => 2*(M l:ℝ)^2) (fun l _ y => (hexc l y).1) (placed s.L j o a)).2.trans ?_
    refine prod_le_pow _ _ B₀ hB₀1 i (card_steps hiJ hjJ) (fun l _ => by positivity)
      fun l hl => ?_
    rw [hB₀, hsL]
    have h3 : (M l:ℝ) ≤ Mb := by exact_mod_cast hMle l hl
    gcongr
  have h9 := average_paths _ A S J (G.card : ℝ≥0∞) (fun γ => w γ * E₀) η
    (Cw*Real.exp (-c*i)) (B₀^i) (fun a _ γ _ => mul_nonneg (hw0 γ) hE₀) hη0.le hI hJ hT hNm
  refine h9.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hη]
  exact final_number hAc hNm0

end SigmaModel
