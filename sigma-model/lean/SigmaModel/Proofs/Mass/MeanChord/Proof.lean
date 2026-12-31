module

public import SigmaModel.Proofs.Mass.MeanChord.TowerChord
public import SigmaModel.Proofs.Mass.MeanChord.Transfer
public import SigmaModel.Proofs.Mass.LocalPeriod.Period
public import SigmaModel.Proofs.Cost.TraceLow.Scales

/-! MassLocalMeanChord, L6243–L6269.
Compare microscopic directions with their observed spins and use vertical chords
to a common ancestor at level j+k+1. The translated pair fits in the common
patch for the integer-period transfer. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open MassMeanChord

theorem MassLocalMeanChord.proof_of (hsetup : RegularSetupExists.Stmt)
    (hmean : SpinMeanCloseness.Stmt) (hcost : CostAngleChord.Stmt) :
    MassLocalMeanChord.Stmt := by
  intro n hn
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hCst, hLs, setup⟩ := hsetup n hn φ hφ
  obtain ⟨Lm, _, mean⟩ := hmean n hn φ hφ F
  obtain ⟨Lc, _, cost⟩ := hcost n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Ls (max Lm Lc), by have := le_max_left Ls (max Lm Lc); omega, ?_⟩
  intro L hL hdy
  have hL8 : 8 ≤ L := hLs.trans ((le_max_left _ _).trans hL)
  have : NeZero L := ⟨by omega⟩
  have hLm : Lm ≤ L := ((le_max_left Lm Lc).trans (le_max_right Ls _)).trans hL
  have hLc : Lc ≤ L := ((le_max_right Lm Lc).trans (le_max_right Ls _)).trans hL
  obtain ⟨K, A, σ, κ, Cfree, O, ε, hA, hreg, P, hP, setup⟩ :=
    setup L ((le_max_left _ _).trans hL) hdy
  obtain ⟨D, _, setup⟩ := setup P le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, setup⟩ := setup D le_rfl
  obtain ⟨Hc, hHc, cost⟩ := cost L hLc hdy K A σ (by linarith) hreg κ Cfree O ε P D M₀ hP hM₀
  refine ⟨max Hs Hc, hHs.trans (le_max_left _ _), ?_⟩
  intro H hH mStar hm a C₀ ha hC₀ p hp
  have hH2 : 2 ≤ H := hHs.trans ((le_max_left _ _).trans hH)
  let q : ℝ≥0 := ⟨4 * p, by linarith⟩
  have hq : 1 ≤ q := by change (1 : ℝ) ≤ 4 * p; linarith
  have hqp : (q : ℝ≥0∞) = ENNReal.ofReal (4 * p) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  obtain ⟨Cm, Pm, hCm, hPm, mean⟩ :=
    mean L hLm hdy K σ A P D H M₀ (by linarith) 1 q le_rfl hq
  obtain ⟨Cc, Pc, hCc, hPc, cost⟩ :=
    cost H ((le_max_right _ _).trans hH) (4 * p) (by linarith)
  let Pper := max 7 (max Pm Pc)
  have hPper : 7 ≤ Pper := le_max_left _ _
  obtain ⟨Bm, hBm, mean⟩ := mean Pper ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Bc, hBc, cost⟩ := cost Pper ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Be, hBe, ext⟩ := LocPrefixExtension.proof n L hn (by omega)
    A hA P D M₀ H hM₀.le hH2 1 1 one_pos one_pos Pper (by linarith)
  obtain ⟨Cs, hCs, transfer⟩ := transfer_signed hC₀
  let C := (1 + Cs) * (8 * Cm + 4 * Cc + 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro h hh
  obtain ⟨Bp, hBp, period⟩ := select_period MassLocalPeriod.proof hn (by omega : 2 ≤ L)
    hdy hH2 hm ha hC₀ h hh (by linarith : 0 < Pper)
  let T := max (max Bm Bc) (max Be (M₀ + 2))
  refine ⟨max Bp (2 * T), hBp.trans (le_max_left _ _), ?_⟩
  intro β B j R _ hg hb hR
  let N := gridTop n L H β
  let J := j + h + 2
  have hβ : 0 < β := by linarith [hg.1]
  obtain ⟨hJN, hhalf, hdepth, hfit, R', hR'3, hRR', hmargin⟩ :=
    period β B j R hg ((le_max_left _ _).trans hb) hR
  change J ≤ N at hJN
  change B j / 2 ≤ B J at hhalf
  have hT : T ≤ B J := by linarith [le_trans (le_max_right Bp (2 * T)) hb]
  have hBmono (i : ℕ) (hi : i ≤ J) : B J ≤ B i :=
    SpinPredictionBounds.remaining_anti hn (by omega) (hg.2.2 i (hi.trans hJN))
      (hg.2.2 J hJN) hi
  have hBlarge (i : ℕ) (hi : i ≤ J) : T ≤ B i := hT.trans (hBmono i hi)
  have hBmj : Bm ≤ B j := ((le_max_left Bm Bc).trans (le_max_left _ _)).trans
    (hBlarge j (by dsimp [J]; omega))
  have hBj : 0 < B j := by linarith
  obtain ⟨b, B', Y, hs⟩ := setup H ((le_max_left _ _).trans hH) β hg.1
  let s : StepScales n := ⟨L, H, P, D, N⟩
  have hs' : RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ Cfree O ε :=
    setup_remaining hn hs hg.2.2
  have hstrength (i : ℕ) (hi : i ≤ N) := (hs'.strength i hi).2
  obtain ⟨d, hd⟩ := hmargin J le_rfl
  obtain ⟨J', hJ'd, hlag, hlong⟩ := ext β hg.1 B b
    hstrength J d R' R' hR'3 hR'3 (((le_max_left Be (M₀ + 2)).trans
      (le_max_right (max Bm Bc) _)).trans hT) hd
  have hJJ' : J ≤ J' := by have := hlag J le_rfl; omega
  obtain ⟨r, hr, hR'eq, hside⟩ := tower_admission (s := s) (A := A)
    (by omega : 0 < R') hJJ' hJ'd hd.2.2.1 (fun i hi => (hlong i hi).2.2.2.1)
  have : NeZero r := ⟨hr.ne'⟩
  let t := towerSide L r J
  have hR't : R' = t 0 := hR'eq
  have hAd : (rectChain t t).IsAdmitted K.grid s A J := by
    rw [hs'.grid]
    exact rectChain_isAdmitted φ L r r J s A hJN (fun i hi => ⟨hside i hi, hside i hi⟩)
  have hReg (i : ℕ) (hi : i < J) : (K.grid i).IsRegular Ag ∧ 0 < b i :=
    ⟨by rw [hs'.grid]; exact hreg.1, zero_lt_one.trans_le
      (Tools.one_le_strength (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH2
        (hs'.strength i (hi.le.trans hJN)).1)⟩
  have : NeZero R' := ⟨by omega⟩
  have hℓP : L ^ j ≤ R' := by
    rw [hR'eq, towerSide, Nat.sub_zero]
    exact (Nat.pow_le_pow_right (by omega : 0 < L) (show j ≤ J by dsimp [J]; omega)).trans
      (Nat.le_mul_of_pos_right _ hr)
  have hJj : j ≤ J := by dsimp [J]; omega
  have hshort : (rectChain (towerSide L (t j) j) (towerSide L (t j) j)).IsAdmitted
      K.grid s A j := by
    rw [hs'.grid]
    exact tower_short_admitted φ hJj hJN hside
  have hmargj := hmargin j hJj
  have hshortzero : towerSide L (t j) j 0 = R' :=
    (tower_short hJj 0 (Nat.zero_le j)).trans hR'eq.symm
  have hmargj' : LocMargin L N j (towerSide L (t j) j 0) (towerSide L (t j) j 0) (B j) Pper := by
    rwa [hshortzero]
  have hmeanj := mean N β b B Y κ Cfree (SpinMeanSetup.ofRegular hs') 0 j
    (by simpa using hJj.trans hJN) (by simpa using hBmj) (t j) (t j)
    (by simpa only [Nat.zero_add] using hshort)
    (by simpa only [Nat.zero_add] using hmargj')
  have hAxes : SpinMeanAxes (n := n) K L 1 0 j β b B q Cm
      (rectChain (towerSide L (t j) j) (towerSide L (t j) j)) := by
    simpa only [Nat.zero_add] using hmeanj.1
  have hZ : 0 < spinAmplitude n 1 (B 0) (B j) := by
    have hB0 := (hg.2.2 0 (Nat.zero_le N)).2.2.1
    unfold spinAmplitude
    exact Real.rpow_pos_of_pos (div_pos hBj (lt_of_lt_of_le (by positivity) hB0)) _
  have hbj : B j / 2 ≤ b j := by
    have hdiff := abs_le.mp (hs'.strength j (hJj.trans hJN)).2.2
    have hbig : M₀ + 2 ≤ T := (le_max_right Be _).trans (le_max_right _ _)
    have hbig' : 2 * T ≤ B j := (le_max_right _ _).trans hb
    linarith
  dsimp only
  intro o k hk u v huv
  have hkm : j + (k + 1) ≤ J := by dsimp [J]; omega
  have hBcj : Bc ≤ B (j + (k + 1)) :=
    ((le_max_right Bm Bc).trans (le_max_left _ _)).trans (hBlarge _ hkm)
  have hmargin' : LocMargin L N (j + (k + 1)) (t 0) (t 0)
      (B (j + (k + 1))) Pper := by
    rw [← hR't]
    exact hmargin _ hkm
  have hdepth' : (k + 1 : ℕ) ≤ 2 * B (j + (k + 1)) ^ (2 / 3 : ℝ) := by
    have hpos : 0 ≤ B J := by linarith
    have hmono := Real.rpow_le_rpow hpos (hBmono _ hkm) (by norm_num : 0 ≤ (2 / 3 : ℝ))
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (h + 2 : ℕ) := by exact_mod_cast (by omega : k+1 ≤ h+2)
    linarith
  have hcostk := cost β b B Y hs' J t t (by rwa [← hR't]) (by rwa [← hR't])
    hAd j (k + 1) hkm hBcj hmargin' hdepth'
  have hOnP (x y x' y' : ℕ) (hx : x ≤ 4 * L ^ k) (hy : y ≤ 4 * L ^ k)
      (hx' : x' ≤ 4 * L ^ k) (hy' : y' ≤ 4 * L ^ k) :
      eLpNorm (fun q => meanDir q (square (((x * L ^ j : ℕ) : ZMod R'),
        ((y * L ^ j : ℕ) : ZMod R')) (L ^ j)) -
        meanDir q (square (((x' * L ^ j : ℕ) : ZMod R'),
          ((y' * L ^ j : ℕ) : ZMod R')) (L ^ j)))
        (ENNReal.ofReal (4 * p)) (torusLaw β R' R' n) ≤
          ENNReal.ofReal ((8 * Cm + 4 * Cc) * Real.sqrt ((1 + (k : ℝ)) / B j)) := by
    have hch := tower_chord hn hL8 hkm hq hs'.grid hAd.compatible hReg hBj hbj
      (hhalf.trans (hBmono _ hkm)) hZ hCm.le hCc hAxes
      (by rw [hqp]; exact hcostk) x y x' y' hx hy hx' hy'
    rw [hqp] at hch
    subst R'
    exact hch
  have htr := transfer hn (by omega : 2 ≤ L) hk hR.1 hR'3 hℓP hfit hβ hRR'
    p hp _ (by positivity) hOnP o u v huv
  refine htr.trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp [C]
  nlinarith [Real.sqrt_nonneg ((1 + (k : ℝ)) / B j)]

end SigmaModel
