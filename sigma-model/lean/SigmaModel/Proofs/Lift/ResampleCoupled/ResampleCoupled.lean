module

public import SigmaModel.Proofs.Lift.ResampleCoupled.Long
public import SigmaModel.Proofs.Lift.ResampleCoupled.InitialSetup

/-! `LiftResampleCoupled`, L3830–L3844. The initial pair is supplied by
`LiftResampleInitial.Stmt` (L3823–L3829); the rotation, maximal coupling, and
bond-tail estimates are proved. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

private theorem small_gap_bound (a C : ℝ) (ha : 0 < a) (hC : 4^a ≤ C)
    (h : ℕ) (hh : h < 4) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C*(1+(h:ℝ))^(-a)) := by
  apply ENNReal.one_le_ofReal.mpr
  have hp : 0 < 1+(h:ℝ) := by positivity
  have hle : 1+(h:ℝ) ≤ 4 := by exact_mod_cast (show 1+h ≤ 4 by omega)
  rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hp _), one_mul]
  exact (Real.rpow_le_rpow hp.le hle ha.le).trans hC

private theorem dyadic_four {L : ℕ} (hL : 4 ≤ L) (hdy : IsDyadic L) : 4 ∣ L := by
  obtain ⟨v,rfl⟩ := hdy
  have hv : 2 ≤ v := by by_contra! h; interval_cases v <;> omega
  exact pow_dvd_pow 2 hv

end SigmaModel.ResampleCoupled

namespace SigmaModel

open ResampleCoupled

theorem LiftResampleCoupled.proof_of (hInitial : LiftResampleInitial.Stmt) :
    LiftResampleCoupled.Stmt := by
  classical
  intro n hn φ A F hφ
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  obtain ⟨Li,hInitial⟩ := hInitial n hn φ A F hφ
  obtain ⟨Lr,hrot⟩ := rotation_steps n hn A
  obtain ⟨Cm,hCm,hmax⟩ := maximal_steps n hn A
  refine ⟨max 4 (max Li Lr), ?_⟩
  intro L _ hL hlarge hdy K C_L σ hR P D H M₀ hP hH hM₀ a ha
  have hLi : Li ≤ L := (le_max_left Li Lr).trans ((le_max_right 4 _).trans hlarge)
  have hLr : Lr ≤ L := (le_max_right Li Lr).trans ((le_max_right 4 _).trans hlarge)
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hlarge
  obtain ⟨Ci,P₀,hCi,hP₀,hInitial⟩ :=
    hInitial L hL hLi hdy K C_L σ hR P D H M₀ hP hH hM₀ a ha
  obtain ⟨Cg,hCg,hgeom⟩ := geometric_halfLag a ha
  let δ := testThreshold A L
  have hδ : 0 < δ := testThreshold_pos A L
  obtain ⟨Btail,hBtail,htail⟩ := bond_tail_uniform hn hL (dyadic_four hL4 hdy)
    φ A K C_L σ hR P D H M₀ hP hH hM₀ δ (a+1) hδ
  let Dlag := 2*(1+4/stiffGamma n L)
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  have hDlag : 0 < Dlag := by dsimp [Dlag]; positivity
  let C := 4^a + longCoeff a Ci Cm Cg Dlag φ L
  have hlong : 0 ≤ longCoeff a Ci Cm Cg Dlag φ L := by
    unfold longCoeff exceptionalCoeff
    positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity) hlong
  refine ⟨C,P₀,hC,hP₀,?_⟩
  intro Pper hPper
  obtain ⟨Bi,hBi,hInit⟩ := hInitial Pper hPper
  let B₀ := max Bi (max Btail (2*M₀+2))
  refine ⟨B₀,hBi.trans_le (le_max_left _ _),?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hκ hκ0 hfree hh hB
  dsimp only
  let X := rectChain t w
  intro l k hlk hkm S hS hl
  have hmJ := hh.2.2.2.2.1
  have hJ := hh.2.1.le
  have hs := hh.1
  have hcompat := hh.2.1.compatible
  have hchain : Tools.ChainSetup n L X K.grid A b J :=
    Tools.chainSetup hn hL (congrArg StepScales.L hs.1) (by rw [hs.1]; exact hH) hJ
      (fun i hi => (hs.2.2.2 i (hi.trans hJ)).1) hcompat
      (fun i _ => by rw [hR.2.1]; exact hR.1)
  have hreg := hchain.steps
  have hμ := LocHistoryMarginals.proof n hn K.grid A b β J X hcompat hreg
  let : IsProbabilityMeasure (X.locHistoryLaw (n := n) K.grid b β J) := hμ.1
  obtain ⟨ν,hν,hInitial⟩ := hInit s β b B Y κ Cfree J m₀ t w hκ hκ0 hfree hh
    ((le_max_left _ _).trans hB) l k hlk hkm S hS hl
  let : IsProbabilityMeasure (ν.map Prod.fst) := hν.1 ▸ hμ.1
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  by_cases hgap : k-l < 4
  · refine ⟨ν,hν,?_⟩
    exact (measure_mono (Set.subset_univ _)).trans
      ((show ν Set.univ = 1 by simp).le.trans
        (small_gap_bound a C ha (le_add_of_nonneg_right hlong) (k-l) hgap))
  obtain ⟨Hdata,Q,hQ⟩ := initial_setup hn hcompat hreg
    (X.liftResamplingSites K.grid l S) ν hν
  obtain ⟨hagree,hΔ,hmean⟩ := hInitial
  rw [← hQ] at hagree hΔ hmean
  obtain ⟨S₀,hS₀,hs₀,hd₀⟩ := initial_prefix Q l hl S hS (Ci*(B l)^(-(1/2:ℝ)))
    hagree hΔ hmean
  have hrem (i : ℕ) (hi : i ≤ m₀) := (hs.2.2.2 i (by omega : i ≤ s.N)).2.1
  have hclose (i : ℕ) (hi : i ≤ m₀) := (hs.2.2.2 i (by omega : i ≤ s.N)).2.2
  have hlargeB : 2*M₀+2 ≤ B m₀ :=
    (le_max_right Btail _).trans ((le_max_right Bi _).trans hB)
  have hB' := strength_bounds hn hL hrem hclose hM₀.le hlargeB l (hlk.trans hkm)
  have hBl : 1 ≤ B l := by linarith [hB'.1]
  have hwindow (i : ℕ) (hli : l ≤ i) (hi : i ≤ l+(k-l)/2) :=
    halfLag_strength hn hL hrem hclose hM₀.le hlargeB hli hi hlk hkm
  have hscale : 1+((k-l:ℕ):ℝ) ≤ Dlag*B l := by
    have hh := hwindow l le_rfl (by omega)
    refine hh.1.trans ?_
    unfold Dlag
    calc
      _ ≤ (1+4/stiffGamma n L)*(2*B l) := mul_le_mul_of_nonneg_left hh.2.1 (by positivity)
      _ = _ := by ring
  have hstrength (i : ℕ) (hli : l ≤ i) (hi : i ≤ l+(k-l)/2) :
      1 ≤ b i ∧ b i ≤ 2*B l ∧ B l ≤ 6*b i :=
    ⟨hchain.one_le i (by omega), (hwindow i hli hi).2⟩
  have htail' (i : ℕ) (hli : l ≤ i) (hi : i ≤ l+(k-l)/2)
      (e : EdgeOf (X.Grp i)) :
      (X.locMarginal (n := n) K.grid b β i) {q | δ < ‖(X.per i).diff q e‖} ≤
        ENNReal.ofReal ((b i)^(-(a+1))) :=
    htail Pper s β b B Y J m₀ t w hh
      ((le_max_left Btail _).trans ((le_max_right Bi _).trans hB)) i (by omega) e
  have hrot' (i : ℕ) (hi : i < J) : Nonempty (RotateStep n (K.grid i) (b i)) :=
    hrot (K.grid i) (by rw [hR.2.1]; exact hLr) (hreg i hi).1 _ (hreg i hi).2
  have hmax' (i : ℕ) (hi : i < J) (hb : 1 ≤ b i) :
      Nonempty (MergeStep n (K.grid i) (b i) (Cm * Real.sqrt (b i)/(K.grid i).side^2)) :=
    hmax (K.grid i) (hreg i hi).1 _ hb
  obtain ⟨V,hV⟩ := couple_long φ hR.2.1 hL l k hlk (by omega) (by omega)
    (Q.restrict l hl) S₀ hS₀ hs₀ a Ci Cm Cg Dlag (B l) ha hCi.le hCm.le hDlag hBl
    hd₀ hscale (hgeom (k-l)) hstrength htail' hrot' hmax'
  have hjoint := V.joint_eq.trans Q.joint_eq.symm
  rw [hQ] at hjoint
  refine ⟨V.law,weak_pair_of_joint_eq K.grid b β hν V.fst_eq V.snd_eq hjoint,?_⟩
  refine hV.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  exact le_add_of_nonneg_left (by positivity : 0 ≤ (4:ℝ)^a)

end SigmaModel
