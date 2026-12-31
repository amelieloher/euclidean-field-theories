module

public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Statements.Del.Recurrences

/-! # Choice of parameters for the three-component sum, P2:L6266–6312. -/

@[expose] public section

open SigmaModel SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

-- P2:L6266–6312. The raw recurrences are from the three actual Del statements.
-- uMax,cMax are the common limits fixed by the projection readout.
theorem gapThreeChoose (remove : DelRegularRemoval.Stmt)
    (insert : DelInsertion.Stmt) (disk : DelDiskChange.Stmt)
    (L : ℕ) (r : Del.Rules 3 L) (hr : r.Valid)
    (b₁ : ℕ) (hb₁ : 10*r.t.mesh < b₁) (hradius : r.moveRadius ≤ b₁)
    (a : ℝ) (ha : 0 < a) (uMax cMax : ℝ)
    (huMax : 0 < uMax) (hcMax : 0 < cMax) (huα : uMax ≤ r.α/32)
    (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ)
    (frame : Sph 3 → Sph 3) (hframe : Del.IsFrame frame) :
    ∃ u c η ratio scale : ℝ, ∃ k : ℕ, ∃ C_R C_I C_Q H₀ : ℝ,
      0 < u ∧ u ≤ uMax ∧ 0 < c ∧ c ≤ cMax ∧
      0 < η ∧ η < min (c/10) (1/10) ∧ 1 ≤ k ∧
      0 < C_R ∧ 0 < C_I ∧ 0 < C_Q ∧ 1 ≤ H₀ ∧
      ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
        ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta 3 β ≤ R →
        ∀ hs : (r.schedule H β R).Valid,
        let s := r.schedule H β R
        ∀ D : Chain s hs, r.ChainValid D → DelThreeControls r D →
        ∀ K : ReverseKernels s hs false, ReverseIdentities D r.φ r.t K →
        letI := s.levelNeZero hs false 0
        ∀ f : Config (s.LevelSite false 0) 3 → ℂ,
        Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
        let Jins := Jcost (r := r) D ψ ratio scale frame K f
        let Q := Qcost D r.t b₁ K f
        let P := Pcost D r.φ r.t r.Kvel K f
        let U := Ucost D r.φ r.t r.Kvel u c K f
        (∀ i : Fin s.J, ENNReal.ofReal (Rcost D r.φ r.t K f u i) ≤
          ENNReal.ofReal C_R * Q i.castSucc) ∧
        Jins 0 ≤ ENNReal.ofReal (C_I*Real.exp ((4*Real.pi+η)*β)*Ecost hs f) ∧
        (∀ i : Fin s.J, Jins i.succ ≤ ENNReal.ofReal (2/(L:ℝ)^2)*Jins i.castSucc +
          ENNReal.ofReal (C_I*Real.exp ((4*Real.pi+η)*D.b i.val)*U i)) ∧
        ∀ i : Fin (s.J+1),
          let j : Fin (s.J+1) := ⟨i.val-k, by have := i.isLt; omega⟩
          let flow := ∑ l ∈ (Finset.univ : Finset (Fin s.J)).filter
            (fun l => i.val-k ≤ l.val ∧ l.val < i.val), ENNReal.ofReal (U l)
          Q i ≤ ENNReal.ofReal (C_Q*Real.exp (η*D.b i.val)) *
            (flow + if i.val < k then ENNReal.ofReal (Ecost hs f) else
              ENNReal.ofReal (P j)+ENNReal.ofReal (Real.exp (-4*Real.pi*D.b j.val))*Jins j) := by
  obtain ⟨uI,cI,huI,hcI,ins⟩ := insert L r hr a ha
  obtain ⟨uQ,cQ,huQ,hcQ,dis⟩ := disk L r hr b₁ hb₁ hradius a ha
  let u := min uMax (min uI uQ)
  let c := min cMax (min cI cQ)
  have hu : 0 < u := lt_min huMax (lt_min huI huQ)
  have hc : 0 < c := lt_min hcMax (lt_min hcI hcQ)
  have huu : u ≤ uMax := min_le_left _ _
  have hcc : c ≤ cMax := min_le_left _ _
  obtain ⟨ηI,hηI,hηI',ins⟩ := ins u c hu
    ((min_le_right _ _).trans (min_le_left _ _)) hc
    ((min_le_right _ _).trans (min_le_left _ _)) ψ hψ frame hframe
  obtain ⟨ηQ,hηQ,hηQ',dis⟩ := dis u c hu
    ((min_le_right _ _).trans (min_le_right _ _)) hc
    ((min_le_right _ _).trans (min_le_right _ _)) ψ hψ frame hframe
  let η := min ηI ηQ / 2
  have hη : 0 < η := div_pos (lt_min hηI hηQ) (by norm_num)
  have hηi : η < ηI := (half_lt_self (lt_min hηI hηQ)).trans_le (min_le_left _ _)
  have hηq : η < ηQ := (half_lt_self (lt_min hηI hηQ)).trans_le (min_le_right _ _)
  obtain ⟨DI,hDI,ins⟩ := ins η hη hηi
  obtain ⟨DQ,hDQ,dis⟩ := dis η hη hηq
  let ratio := max DI DQ
  obtain ⟨sI,hsI,ins⟩ := ins ratio (le_max_left _ _)
  obtain ⟨sQ,hsQ,dis⟩ := dis ratio (le_max_right _ _)
  let scale := max sI sQ
  obtain ⟨CI,HI,hCI,hHI,ins⟩ := ins scale (le_max_left _ _)
  obtain ⟨k,CQ,HQ,hk,hCQ,hHQ,dis⟩ := dis scale (le_max_right _ _)
  obtain ⟨CR,HR,hCR,hHR,rem⟩ := remove 3 L r hr b₁ hb₁ hradius u hu
    (huu.trans huα) a ha
  let H₀ := max HR (max HI HQ)
  refine ⟨u,c,η,ratio,scale,k,CR,CI,CQ,H₀,hu,huu,hc,hcc,hη,
    hηi.trans_le hηI',hk,hCR,hCI,hCQ,hHR.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨βR,hβR,rem⟩ := rem H ((le_max_left _ _).trans hH)
  obtain ⟨βI,hβI,ins⟩ := ins H ((le_max_left HI HQ).trans ((le_max_right HR _).trans hH))
  obtain ⟨βQ,hβQ,dis⟩ := dis H ((le_max_right HI HQ).trans ((le_max_right HR _).trans hH))
  let β₀ := max βR (max βI βQ)
  refine ⟨β₀,hβR.trans (le_max_left _ _),?_⟩
  intro β hβ R hR hs
  dsimp only
  intro D hD hthree K hK f hf hfs
  have hβR' := (le_max_left βR (max βI βQ)).trans hβ
  have hβI' := (le_max_left βI βQ).trans ((le_max_right βR _).trans hβ)
  have hβQ' := (le_max_right βI βQ).trans ((le_max_right βR _).trans hβ)
  have hrem := rem β R hβR' hR hs D hD K hK f hf hfs
  obtain ⟨hi₀,hi⟩ := ins β R hβI' hR hs D hD hthree K hK f hf hfs
  exact ⟨fun i => (hrem i).2 rfl,hi₀,hi,dis β R hβQ' hR hs D hD hthree K hK f hf hfs⟩

end SigmaModel
