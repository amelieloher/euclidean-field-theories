module

public import SigmaModel.Proofs.Cost.Copied.Pairing

/-! CostCopiedBound, L4921–L4951. Select the common orders of the primitive
and the label estimates, apply the adjoint identity, and sum the scale bounds. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix
namespace SigmaModel

open FormCalc CostCopied

theorem CostCopiedBound.proof_of
    (hPin : PinPrimitiveInputs.Stmt) (hId : PinPrimitiveIdentity.Stmt)
    (hBounds : PinPrimitiveBounds.Stmt) (hAdj : CostCopiedAdjoint.Stmt)
    (hOne : CostLabelOneLift.Stmt) (hTwo : CostLabelTwoLift.Stmt) :
    CostCopiedBound.Stmt := by
  classical
  intro n hn φ hφ Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨Lpin, hPin⟩ := hPin n hn φ Ag Fclass hφ
  obtain ⟨Lone, hLone, hOne⟩ := hOne n hn φ Ag Fclass hφ
  obtain ⟨Ltwo, hLtwo, hTwo⟩ := hTwo n hn φ hφ Ag Fclass cg cs Cst hcg hcs hCst
  let L₀ := max Lpin (max Lone Ltwo)
  refine ⟨L₀, hLtwo.trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro L _ hL hdy K A σpoly hA hRules κ Cfree O ε P D M₀ hP hM₀
  have hLp : Lpin ≤ L := (le_max_left _ _).trans hL
  have hL1 : Lone ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL2 : Ltwo ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL3 : 3 ≤ L := hLtwo.trans hL2
  have hL' : 2 ≤ L := by omega
  have hLreal : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hγ := SpinPredictionBounds.gamma_pos hn hL'
  obtain ⟨H₀, hH₀, hTwo⟩ := hTwo L hL2 hdy K A σpoly hA hRules κ Cfree O ε P D M₀ hP hM₀
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH d c₀ C₀ hsigma hc₀ hC₀ p p₀ hp hp₀ Cstar hCs m hm hmp
  have hH2 := hH₀.trans hH
  obtain ⟨Cr, transport, hCr, htransport, hPin⟩ :=
    hPin L hL' hLp hdy K A σpoly d c₀ C₀ hRules hsigma hc₀ hC₀
  have hPin := hPin transport le_rfl P D H M₀ hP hH2 hM₀
  obtain ⟨qone, hqone, hOne⟩ := hOne L hL1 hdy K A σpoly hRules d c₀ C₀
    hsigma hc₀ hC₀ P D H M₀ p p₀ hA hP hH2 hM₀ hp hp₀ m hm hmp
  obtain ⟨qtwo, hqtwo, hTwo⟩ :=
    hTwo H hH d c₀ C₀ hsigma hc₀ hC₀ p p₀ hp hp₀ Cstar hCs m hm hmp
  refine ⟨max qone qtwo, hqone.trans (le_max_left _ _), ?_⟩
  intro q hq
  have hq2 := hqone.trans ((le_max_left _ _).trans hq)
  obtain ⟨C1, Cs1, hC1, hCs1, hOne⟩ := hOne q ((le_max_left _ _).trans hq)
  obtain ⟨C2, Cs2, hC2, hCs2, hTwo⟩ := hTwo q ((le_max_right _ _).trans hq)
  obtain ⟨Cp, C₂p, hCp, hC₂p, hPin⟩ := hPin q hq2
  obtain ⟨aOrder, actionMin, liftMin, pinMin, qScore, haOrder, hactionMin, hqScore, hPin⟩ :=
    hPin 10 (by norm_num)
  refine ⟨actionMin, liftMin, qScore, by linarith only [haOrder, hactionMin, hC₂p], hqScore, ?_⟩
  intro actionOrder ha Jorder hJorder Cjet Cscore hCscore
  obtain ⟨Ce, Ppin, hCe, hPpin, hPin⟩ :=
    hPin qScore le_rfl actionOrder ha Jorder hJorder pinMin le_rfl Cjet Cscore hCscore
  obtain ⟨Pone, hPone, hOne⟩ := hOne Jorder Cjet
  obtain ⟨Ptwo, hPtwo, hTwo⟩ := hTwo Jorder Cjet
  obtain ⟨Dsum, Bsum, hDsum, hBsum, hSum⟩ :=
    CostCopiedScaleSum.proof L hL' (stiffGamma n L) (2 * stiffGamma n L) Cstar Cp
      (Cstar + 12) hγ (by positivity) hCs hCp.le le_rfl
  let Kcollar := Cr + Cs1 + Cs2
  have hKcollar : 0 < Kcollar := by dsimp [Kcollar]; linarith only [hCr, hCs1, hCs2]
  obtain ⟨Bcollar, hBcollar, hCollar⟩ :=
    collar_scales hL' (by positivity : 0 ≤ 2 * stiffGamma n L) hKcollar
  let Pmin := max Ppin (max Pone Ptwo)
  let C1' := C1 * Real.sqrt (Fintype.card (Bg.RotPlane n)) * Ce
  let C2' := C2 * Cp
  let C := max C1' C2' * Dsum
  have hC1' : 0 ≤ C1' := by dsimp [C1']; positivity
  have hC2' : 0 ≤ C2' := by dsimp [C2']; positivity
  refine ⟨C, Pmin, by dsimp [C]; positivity, hPpin.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Bpin, hBpin, hPin⟩ := hPin Pper ((le_max_left _ _).trans hPper)
  obtain ⟨B1, hB1, hOne⟩ := hOne Pper ((le_max_left _ _).trans
    ((le_max_right _ _).trans hPper))
  obtain ⟨B2, hB2, hTwo⟩ := hTwo Pper ((le_max_right _ _).trans
    ((le_max_right _ _).trans hPper))
  let Bmin := max 8 (max Bpin (max B1 (max B2 (max Bsum Bcollar))))
  let D₀ := max Pper (Cstar + 12)
  refine ⟨D₀, Bmin, le_rfl, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 8)
    (le_max_left _ _), ?_⟩
  intro β b B Y s setup J t _ X j m₀ hBig hadm ht hm₀ hmargin htarget hpast htrace
  have hjN := htarget.2.1
  have hmj := htarget.1
  have hHist := setup.liftRegularHistory rfl hadm ht ht hm₀ hmargin
  have hβ : 0 < β := by
    have hh : H ≤ β := setup.beta_ge
    linarith only [hH2, hh]
  have hrem (i : ℕ) (hi : i ≤ j) : IsRemaining n β ((L : ℝ) ^ i) (B i) :=
    (setup.strength i (hi.trans hjN)).2.1
  have hmono (i j' : ℕ) (hij : i ≤ j') (hj' : j' ≤ j) : B j' ≤ B i :=
    SpinPredictionBounds.remaining_anti hn hL' (hrem i (hij.trans hj'))
      (hrem j' hj') hij
  have hBm : Bmin ≤ B m₀ := hBig.trans (hmono m₀ j hmj.le le_rfl)
  have hB (i : ℕ) (hi : i ≤ j) : 1 ≤ B i := by
    have h8 : 8 ≤ Bmin := le_max_left _ _
    exact (by norm_num : (1 : ℝ) ≤ 8).trans (h8.trans (hBig.trans (hmono i j hi le_rfl)))
  have hspace (i j' : ℕ) (hij : i ≤ j') (hj' : j' ≤ m₀) :=
    SpinPredictionBounds.remaining_spacing hn hL' (hrem i (hij.trans (hj'.trans hmj.le)))
      (hrem j' (hj'.trans hmj.le)) hij (hB j' (hj'.trans hmj.le))
  have ⟨h8, hBpin', _, _, hBsum', hBcollar'⟩ :
      8 ≤ B m₀ ∧ Bpin ≤ B m₀ ∧ B1 ≤ B m₀ ∧ B2 ≤ B m₀ ∧
        Bsum ≤ B m₀ ∧ Bcollar ≤ B m₀ := by
    simpa only [Bmin, max_le_iff] using hBm
  have ⟨_, _, hB1', hB2', _, _⟩ :
      8 ≤ B j ∧ Bpin ≤ B j ∧ B1 ≤ B j ∧ B2 ≤ B j ∧ Bsum ≤ B j ∧ Bcollar ≤ B j := by
    simpa only [Bmin, max_le_iff] using hBig
  intro U hU hscore a r hr hr' Q w inside k hk S F hF hsupp
  let R : PinRun n L := ⟨K.grid, b, β, U, pinMin, transport⟩
  have hPrimitive := hPin s β b B Y κ Cfree J m₀ j t t setup.form setup.base
    setup.tower hHist htarget hBpin' U hU hscore
  obtain ⟨hError, hRange, hReady, hCount⟩ := hPrimitive k hk S F hF
  have hId' := hId t t R k F S hF hReady
  have hAlt := fun i hi => (hReady.2.2.2.2.2.2.2 i hi).2.1
  have hzero : ((0 : ZMod (t 0)), (0 : ZMod (t 0))) = (0 : Site (t 0) (t 0)) := rfl
  have hQ : (inside : Set (Site (t 0) (t 0))) ⊆ Q := by
    intro x hx
    have hd : (Periods.square (t 0) (t 0)).dist x x ≤ ((w - 0 : ℕ) : ℝ) := by
      have he := ObsTorus.dist_le (Periods.square (t 0) (t 0)) (x := x) (y := x)
        (z := 0) (by simp)
      exact he.trans (by simp [euclNorm])
    simpa [CostTuples.squareCorner, hzero, Q] using
      square_collar (v := 0) (y := x) hx (Nat.zero_le w) hd
  obtain ⟨o, ho⟩ := square_project_subset a (L ^ j)
  have hSq : PinInSquare X R k j S := ⟨o, hsupp.trans (hQ.trans (by
    simpa using ho))⟩
  have hBounds' := hBounds R X B k F q 10 Cp Ce Cp j hq2 hCp hCe hCp.le le_rfl (hCount hSq)
  have hScale (l : ℕ) (hl : l ≤ m₀) :=
    hCollar B m₀ l hl hBcollar' (hmono l m₀ hl hmj.le) (hspace l m₀ hl le_rfl).2
  let z := (L : ℝ) ^ m₀ * B m₀
  have hz : 8 ≤ z := by
    dsimp [z]
    nlinarith only [h8, one_le_pow₀ hLreal (n := m₀),
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hLreal (n := m₀)))
        (show 0 ≤ B m₀ - 8 by linarith only [h8])]
  have hRad : Cr * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30 ≤ z / 8 := by
    refine le_trans ?_ (hScale k hk)
    dsimp [Kcollar]
    gcongr
    linarith only [hCr, hCs1, hCs2]
  have hSmall (C' : ℝ) (hC' : 0 ≤ C') (hC'K : C' ≤ Kcollar) (i : ℕ) (hi : i ≤ m₀) :
      C' * (L : ℝ) ^ i * (1 + Real.log (B i)) ^ 18 ≤ z / 8 := by
    refine le_trans ?_ (hScale i hi)
    gcongr
    · linarith only [Real.log_nonneg (hB i (hi.trans hmj.le))]
    · norm_num
  have hNear (C' : ℝ) (hC' : 0 ≤ C') (hC'K : C' ≤ Kcollar) (i : ℕ) (hi : i ≤ m₀) :
      X.pinNear R.grid k S (Cr * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30) ⊆
        (square (a + ((⌈C' * (L : ℝ) ^ i * (1 + Real.log (B i)) ^ 18⌉₊ : ZMod (t 0)),
          (⌈C' * (L : ℝ) ^ i * (1 + Real.log (B i)) ^ 18⌉₊ : ZMod (t 0))))
          (L ^ j - 2 * ⌈C' * (L : ℝ) ^ i * (1 + Real.log (B i)) ^ 18⌉₊) :
          Set (Site (t 0) (t 0))) := by
    obtain ⟨hv, hd⟩ := collar_ceil hz hRad (hSmall C' hC' hC'K i hi)
    rintro x ⟨y, hy, hxy⟩
    exact square_collar (hsupp hy) hv (hxy.trans hd)
  have hFits : PinFits R X k F Q := pinFits_of_range X R B k F S Cr Q hF hRange hAlt
    (by
      have h := hNear 0 (by norm_num) hKcollar.le 0 (Nat.zero_le _)
      simpa [hzero, Q] using h)
  have hD : Cstar + 12 ≤ D₀ := le_max_right _ _
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrScale (i : ℕ) (hi : i ≤ m₀) : (L : ℝ) ^ i ≤ r := by
    calc
      _ ≤ (L : ℝ) ^ m₀ := pow_le_pow_right₀ hLreal hi
      _ ≤ (L : ℝ) ^ m₀ * B m₀ ^ D₀ :=
        le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (hB m₀ hmj.le) (hCs.trans (by linarith only [hD])))
      _ ≤ r := hr
  have hOneAt (i : ℕ) (hi : i < k.val) :
      OneLabelsAt (J := J) R B j i a r m q C1 Cs1 := by
    unfold OneLabelsAt
    exact hOne s β b B Y κ Cfree J t setup.form setup.base setup.tower
      j m₀ i (hi.le.trans hk) hB1' hHist htarget hpast U hU a r (hrScale i (hi.le.trans hk))
  have hTwoAt (i : ℕ) (hi : i < k.val) :
      TwoLabelsAt (J := J) R B j i a r m q C2 Cs2 Cstar := by
    unfold TwoLabelsAt
    exact hTwo β b B Y setup J t j m₀ i (hi.le.trans hk) hB2' hadm ht hm₀ hmargin
      htarget hpast htrace U hU a r (hrScale i (hi.le.trans hk))
  have hrD : (L : ℝ) ^ m₀ * B m₀ ^ (Cstar + 12) ≤ r :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hB m₀ hmj.le) hD)
      (by positivity)).trans hr
  have hs := hSum m₀ k B hk hBsum' hspace r hrD
  have hs1 : 0 ≤ Cs1 := zero_le_one.trans hCs1
  have hs2 : 0 ≤ Cs2 := zero_le_one.trans hCs2
  have hs1K : Cs1 ≤ Kcollar := by
    dsimp [Kcollar]
    linarith only [hCr, hCs2]
  have hs2K : Cs2 ≤ Kcollar := by
    dsimp [Kcollar]
    linarith only [hCr, hCs1]
  exact bound_of_primitive hAdj R B k F S hF hReady hError hId' j a r m q C1 C2 Cs1 Cs2
    Cstar Cr Cp Ce Dsum hL' hβ hr0 hm hC1 hC2 hCp.le hCe.le
    (fun i hi => hB i (hi.trans (hk.trans hmj.le))) hRange hBounds' hFits hOneAt hTwoAt
    (fun C' hC' i hi => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC'
      rcases hC' with he | he
      · subst C'
        exact hNear Cs1 hs1 hs1K i (hi.le.trans hk)
      · subst C'
        exact hNear Cs2 hs2 hs2K i (hi.le.trans hk))
    hs

end SigmaModel
