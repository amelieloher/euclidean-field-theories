module

public import SigmaModel.Proofs.Mob.ResponseLower.Wave
public import SigmaModel.Proofs.Mob.ResponseLower.Scales
public import SigmaModel.Proofs.Mob.WaveScales.Proof
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Cost.TraceLow.Scales

/-! MobResponseLower, Theorem D/i, L5633–L5649 and L5682. -/

public section

open MeasureTheory
open Real

namespace SigmaModel.MobResponseLowerProof

private theorem exists_wave_cutoff : ∃ ζ : ℝ → ℝ, IsMobWaveCutoff ζ := by
  refine ⟨fun x => Real.smoothTransition ((x-2)/4), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact Real.smoothTransition.monotone.comp (fun x y h => by linarith)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro x hx
    exact Real.smoothTransition.one_of_one_le (by linarith)

private theorem floor_level_le {L N : ℕ} (hL : 1 < (L : ℝ)) {r : ℝ}
    (hr : 1 ≤ r) (hrN : r ≤ (L : ℝ)^N) : ⌊Real.logb L r⌋₊ ≤ N := by
  have h := Nat.floor_le (Real.logb_nonneg hL hr)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hr) hrN
  rw [Real.log_pow] at hlog
  have hl := Real.log_pos hL
  have hf : (⌊Real.logb (L : ℝ) r⌋₊ : ℝ) * Real.log L ≤ Real.log r :=
    (le_div_iff₀ hl).mp h
  exact_mod_cast (show (⌊Real.logb (L : ℝ) r⌋₊ : ℝ) ≤ N by nlinarith only [hf,hlog,hl])

/-- The box lower bound, the packing loss and the stiffness change give
a uniform bound at the observation stiffness. -/
private theorem response_bound (hadd : FormCalc.ResponseAdditive.Stmt)
    {R n L N J : ℕ} [NeZero R] (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β r b B P C A : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) (hb : 1 < b) (hB : 0 < B)
    (hcomp : B ≤ 2*b) (hP : 1 ≤ P) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hR : 2*L^J ≤ R) (hm : LocMargin L N J R R b P)
    (hratio : r/(L : ℝ)^J ≤ C*mobEpsilon b)
    (hscale : |mobilityScale n β b / mobilityScale n β B - 1| ≤ C*mobEpsilon b)
    (k : Site R R)
    (hlocal : ∀ a : Site R R, MobExteriorBound (n := n) β (square a (L^J)) 2
      (A*mobEpsilon b) fun η E =>
        let e := mobRightDir a (L^J) η
        mobilityScale n β b*(‖Matrix.toEuclideanLin (mobTrialRotation e) e‖^2/
          (1+r^2*torusSymbol k)-E) ≤
          responseMin (condLaw β (square a (L^J)) η)
            (mobTrialWave (square a (L^J)) (mobWaveProfile k (L^J))) (β/r^2)) :
    1/(1+r^2*torusSymbol k) -
      responseMin (torusLaw β R R n) (spinWave k) (β/r^2) / mobilityScale n β B ≤
      (2*(C+(1+C)*(2*C+4+2*A)))*mobEpsilon B := by
  have hs : 0 < L^J := Nat.pow_pos (by omega)
  have hsR : L^J ≤ R := by omega
  have hu : 0 ≤ r^2*torusSymbol k := by unfold torusSymbol; positivity
  have hθ : 0 < mobilityScale n β b := Real.rpow_pos_of_pos (div_pos (by linarith) hβ) _
  have hθ' : 0 < mobilityScale n β B := Real.rpow_pos_of_pos (div_pos hB hβ) _
  have hε : 0 ≤ mobEpsilon b := Real.rpow_nonneg (by linarith) _
  have hz : 0 < β/r^2 := div_pos hβ (by positivity)
  have h := packed_lower hadd hn hs hsR β (β/r^2) (mobilityScale n β b)
    (A*mobEpsilon b) (r^2*torusSymbol k) hz hθ (mul_nonneg hA hε) hu k hlocal
  have hcov := coverage_error hL hb.le hP hr hR hm hratio
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : (n : ℝ)/((n : ℝ)-1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hlow := h.trans (add_le_add hcov
    (mul_le_mul_of_nonneg_right hK (mul_nonneg hA hε)))
  have hlow' : 1/(1+r^2*torusSymbol k) -
      responseMin (torusLaw β R R n) (spinWave k) (β/r^2) / mobilityScale n β b ≤
      (2*C+4+2*A)*mobEpsilon b := by
    exact hlow.trans_eq (by ring)
  exact transfer_lower (by positivity) (by apply (div_le_one (by linarith)).mpr; linarith)
    hθ hθ' hb.le hB hcomp hC (by positivity) hscale hlow'

end SigmaModel.MobResponseLowerProof

namespace SigmaModel

open MobResponseLowerProof

theorem MobResponseLower.proof_of (hadd : FormCalc.ResponseAdditive.Stmt) :
    MobResponseLower.Stmt := by
  intro hLocal n hn
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨ζ, hζ⟩ := exists_wave_cutoff
  obtain ⟨Ag,F,cg,cs,Cst,Ls,hcg,hcs,hCst,hLs,hsetup⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Ll,hLl,hlocal⟩ := hLocal n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Ls Ll, fun L hL hdy => ?_⟩
  have hL2 : 2 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  obtain ⟨K,A,σ,κ,C₀,O,η,hA,hreg,P₀,hP₀,hsetup⟩ :=
    hsetup L ((le_max_left _ _).trans hL) hdy
  obtain ⟨D₀,hD₀,hsetup⟩ := hsetup P₀ le_rfl
  obtain ⟨Hs,M₀,hHs,hM₀,hsetup⟩ := hsetup D₀ le_rfl
  obtain ⟨Hl,hHl,hlocal⟩ := hlocal L ((le_max_right _ _).trans hL) hdy
    K A σ (by linarith) hreg κ C₀ O η P₀ D₀ M₀ hP₀ hM₀
  refine ⟨max Hs Hl, fun H hH => ?_⟩
  have hH2 : 2 ≤ H := hHs.trans ((le_max_left _ _).trans hH)
  have hsetup := hsetup H ((le_max_left _ _).trans hH)
  refine ⟨1, le_rfl, fun m hm => ?_⟩
  obtain ⟨Aerr,Pmin,hAerr,hPmin,hlocal⟩ := hlocal H ((le_max_right _ _).trans hH) m hm ζ hζ
  let P := max 1 Pmin
  have hP : 1 ≤ P := le_max_left _ _
  obtain ⟨Bmin,hBmin,hlocal⟩ := hlocal P (le_max_right _ _)
  obtain ⟨C,T,hC,hT,hscales⟩ := MobWaveScales.proof n L hn hL2 H hH2 m hm
    1 (by norm_num) (2*Real.log L+1) (by linarith) P (by linarith)
  obtain ⟨T',hT',hbox⟩ := MobWaveScaleBounds.choose_box hn hL2 hH2 hm Bmin
  let D := 2*(C+(1+C)*(2*C+4+2*Aerr))
  refine ⟨D,max T T',by dsimp [D]; positivity,by linarith [le_max_left T T'], ?_⟩
  intro β hβ R _ hfull r hr hrN B hB hlarge k
  obtain ⟨b,Bseq,Y,hregsetup⟩ := hsetup β hβ
  let N := gridTop n L H β
  let j := ⌊Real.logb L r⌋₊
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hjN : j ≤ N := floor_level_le hL' hr hrN
  have hrem : ∀ q ≤ N, IsRemaining n β ((L : ℝ)^q) (Bseq q) :=
    fun q hq => (hregsetup.strength q hq).2.1
  have hBseq : Bseq j = B := isRemaining_unique hn (hrem j hjN) hB
  have hlargeT : T ≤ Bseq j := by rw [hBseq]; exact (le_max_left _ _).trans hlarge
  have hlargeT' : T' ≤ Bseq j := by rw [hBseq]; exact (le_max_right _ _).trans hlarge
  obtain ⟨Br,hBr,hki,hij,hjJ,hJN,hb,h2r,hRs,hmargin,hdiff,hrat,hsrat,hmid,hgap,hscale⟩ :=
    hscales β r Bseq hβ hr hrN hrem hlargeT R hfull
  obtain ⟨Br',hBr',hjJ',hJN',hBbox,hbb,hbr,hbrj,hcomp,hboxlo,hboxhi⟩ :=
    hbox β r Bseq hβ hr hrN hrem hlargeT' R hfull
  have heq : Br' = Br := isRemaining_unique hn hBr' hBr
  subst Br'
  let J := mobWaveBoxLevel L r Br
  have hwin : MobRectWindow L N J R R (Bseq J) P :=
    ⟨hJN,hfull.1,hfull.1,hRs,by dsimp [J]; omega,hmargin⟩
  have hlocal' := hlocal β b Bseq Y hregsetup R hfull r Br hBr hBbox hwin
  have hbpos : 0 < β := by linarith
  have hBpos : 0 < B := by linarith [le_max_left T T']
  rw [hBseq] at hscale hcomp
  exact response_bound hadd hn hL2 hbpos hr hb hBpos hcomp hP hC.le hAerr
    hRs hmargin hrat hscale k (fun a => hlocal' a k)

end SigmaModel
