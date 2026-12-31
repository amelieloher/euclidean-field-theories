module

public import SigmaModel.Proofs.Cal.CancelContraction.LawBounds
public import SigmaModel.Proofs.Cal.CancelContraction.Generator
public import SigmaModel.Proofs.Cal.CancelContraction.PredictionBonds
public import SigmaModel.Proofs.Cal.CancelContraction.ScaledLift
public import SigmaModel.Proofs.Compact.Profiles.PassProfile
import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
import SigmaModel.Proofs.Stiff.Inverse.Proof
import SigmaModel.Proofs.Grad.Assembled.Closed.GradLocalTaylor
import SigmaModel.Proofs.Grad.Assembled.Closed.GradRegularLift

/-!
# Choice of the lift and prediction constants for CalCancelContraction, P2:L4930–4947
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Grad MeasureTheory Bg

/-- Monotone finite-order bound on the whole seven-jet and the zeroth bound. -/
private theorem maximum_early_regularity (M : ℕ → ℝ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ m ≤ 8, M m ≤ M₀ := by
  let C := ∑ m ∈ Finset.range 9, |M m|
  exact ⟨1+C, by dsimp [C]; positivity, fun m hm =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (M j))
      (Finset.mem_range.2 (by omega : m < 9))).trans (le_add_of_nonneg_left zero_le_one))⟩

theorem ready_rules : ForLargeRules ReadyRules := by
  intro k hn hφ hh hcsp hη hα hA hE hcK hc hB hap h₁ h₂ h₃ h₄
  let d := k.n-1
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdim : k.n = d+1 := by dsimp [d]; omega
  obtain ⟨tr⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨rad⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨wall⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨v, hv, hhist⟩ := ChainConditional.proof d hd k.φ hφ k.α hα
  obtain ⟨a, ha, hu⟩ := uniform_lift_of ConditionalInverse.proof GradLocalTaylor.proof
    GradRegularLift.proof d hd k.φ hφ k.c k.B k.aPred v hc hB hap hv tr rad
  obtain ⟨Lu, hLu, hu⟩ := hu k.csp hcsp
  obtain ⟨Lp, η, hη, hpred⟩ := prediction_bonds (d := d) (φ := k.φ) hap hB
  obtain ⟨A, hA₀, hrel⟩ := relative_velocity hap hB
  refine ⟨max Lu (max Lp ⌈4*A⌉₊), by omega, ?_⟩
  intro L hL hdy core he hcoreL hNoise kpen ζ hNoise₀ hpen₀ hζ₀ hζ₁
  have hLu' : Lu ≤ L := by omega
  have hLp' : Lp ≤ L := by omega
  have hAL : 4*A ≤ (L : ℝ) := (Nat.le_ceil (4*A)).trans (by
    exact_mod_cast (show ⌈4*A⌉₊ ≤ L by omega))
  have hL₀ : 0 < (L : ℝ) := (by positivity : 0 < 4*A).trans_le hAL
  have haL : A / L ≤ 1/4 := (div_le_iff₀ hL₀).2 (by linarith)
  have hcored : core.n = d+1 := (congrArg Prod.fst he).trans hdim
  have hcoreφ : core.φ = k.φ := congrArg (fun t => t.2.1) he
  have hcorecsp : core.csp = k.csp := congrArg (fun t => t.2.2.2.2.1) he
  have hcoreα : core.α = k.α := congrArg (fun t => t.2.2.2.2.2.2.1) he
  have hcorec : core.c = k.c := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.1) he
  have hcoreB : core.B = k.B := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.2.1) he
  have hcoreap : core.aPred = k.aPred := congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2.2.2) he
  by_cases hcvalid : 8 ≤ L*k.csp ∧ 0 < core.M' ∧ 0 < core.p ∧ 0 < core.Cc ∧ 0 < core.ac
  · obtain ⟨M₀, hM₀, hM⟩ := maximum_early_regularity core.M
    obtain ⟨τ₀, σ₀, hτ₀, hσ₀, hu⟩ := hu L hLu' hcvalid.1 M₀ core.M' core.p core.Cc core.ac
      hM₀ hcvalid.2.1 hcvalid.2.2.1 hcvalid.2.2.2.1 hcvalid.2.2.2.2
    refine ⟨τ₀, hτ₀, fun τ hτ hτ' => ⟨σ₀*τ, by positivity, ?_⟩⟩
    intro r hr hvalid hh' hkpen hζ hτr hσr hδ hδ'
    have htail := hvalid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, hmove, hdrop, hpath, _⟩ := htail
    obtain ⟨hCh, hch, bh, hCh₀, hch₀, hbh, hh⟩ :=
      hhist r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hmove hdrop hpath
    have ht : r.t.Valid := hvalid.2.2.2.2.1
    have hσpos : 0 < r.t.σ := ht.2.2.2.2.2.2.2.2.2.2.1
    have hσsq : 2*r.t.σ^2 < 4*r.t.σ^2 := by nlinarith [sq_pos_of_pos hσpos]
    obtain ⟨pen⟩ := CompactPassProfileExists.proof _ _ hσsq
    have hrads : ConditionalRadii r.t τ₀ σ₀ :=
      ⟨hτr.symm ▸ hτ, hτr.symm ▸ hτ', hσpos, hτr.symm ▸ hσr,
        hτr.symm ▸ hδ, hδ'⟩
    obtain ⟨bu, B', c', α', C, hbu, hB', hc', hα', hC, hu⟩ :=
      hu r.t ht hrads pen wall r.j r.Ader hCh hch hCh₀ hch₀
    have hCL : 0 < r.CL := hvalid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨K, hK, hscaled⟩ := scaled_lift_moments ha hB' hc' hα' hC
      (show 0 < 2*r.CL^2 by positivity)
    let H₀ := max bu (max bh (r.t.τ^2)⁻¹)
    refine ⟨d, H₀, η, A, K, hr.symm ▸ hcored, hbu.trans (le_max_left _ _), hη, hA₀, hK,
      hr.symm ▸ hcoreL.symm ▸ haL, ?_⟩
    intro L' R mesh H β D₀ hs s D hD hH i
    have hL' : L' = L := hD.2.1.trans (hr.symm ▸ hcoreL)
    have hφ' : r.φ = k.φ := hr.symm ▸ hcoreφ
    have hα' : r.α = k.α := hr.symm ▸ hcoreα
    have hcc : Gap.ConditionalAt d r.φ r.α v r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCh hch bh :=
      hφ'.symm ▸ hα'.symm ▸ hh
    obtain ⟨W, hWφ, hWt, hb, hI, hS, hZ, htr, hrad, hwall, hpen, hin, hres⟩ :=
      reference_step_data r hvalid D hD hcc
        ((le_max_left _ _).trans ((le_max_right _ _).trans hH))
        ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
        (fun m hm => hr.symm ▸ hM m hm) tr rad pen wall i
    have hWφ' := hWφ.trans hφ'
    have HG : (s.grid hs true i).L = L := hL'
    have hrow := hin.2.2.2.1.2.2.2.2.1
    have hp := hin.2.2.2.1.2.2.2.2.2
    have hp' : (s.grid hs true i).PredictionBound W.φ W.incoming.K k.aPred k.B :=
      (hr.symm ▸ hcoreap) ▸ (hr.symm ▸ hcoreB) ▸ hp
    have hin' : W.Input k.c k.B k.aPred k.csp core.M' core.p core.Cc core.ac
        hCh hch v (fun _ => M₀) r.Ader r.j := by
      simpa only [← hcorec, ← hcoreB, ← hcoreap, ← hcorecsp, ← hr] using hin
    have hbH : H ≤ W.b := hb.symm ▸ (hD.2.2.2.2.2.2.2.2.2.1.2.2.1 _ i.isLt.le)
    have hbu' : bu ≤ W.b := (le_max_left _ _).trans (hH.trans hbH)
    refine ⟨W, hWt, hb, hres, hrow, ?_, hrel hin.1 W hp', ?_⟩
    · exact hpred W hin.1 (HG.symm ▸ hLp') hWφ' hrow hp'
    · intro b hb₁ hcomp V hV hshort w hw U hU hwU
      obtain ⟨E, u, ν, hν, _, hguard⟩ :=
        hu _ HG W hWφ' hWt htr hrad hwall hpen hbu' hin' V hV w hw
      exact ⟨E, u, ν, a, B', c', hν.coupling, regular_density_of_input hin hguard,
        hscaled hν b U hb₁ (hbu.trans hbu') hcomp hU hwU hshort⟩
  · refine ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, ?_⟩⟩
    intro r hr hv _ _ _ _ _ _ _
    exfalso
    apply hcvalid
    have hineq := hv.2.2.2.2.2.1
    have hh' : (r.L : ℝ)*min r.cK (min r.csp r.η) ≤ r.L*r.csp :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
    have h := hineq.trans hh'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [← hcoreL, ← hcorecsp, ← hr] using h
    · exact hr ▸ hv.2.2.2.2.2.2.2.2.1
    · exact hr ▸ hv.2.2.2.2.2.2.2.2.2.1
    · exact hr ▸ hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr ▸ hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end SigmaModel.CalCancelContraction


