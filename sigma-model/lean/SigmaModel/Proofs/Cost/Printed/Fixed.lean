module

public import SigmaModel.Proofs.Cost.FixedRotation.Finish
public import SigmaModel.Proofs.Cost.FixedRotation.Room
public import SigmaModel.Proofs.Cost.FixedRotation.Kernel
public import SigmaModel.Proofs.Cost.LiftOne.Closed.CostLabelOneLift
public import SigmaModel.Proofs.Lift.ProductGradient.Family
public import SigmaModel.Proofs.Lift.Edge.Closed.LiftOneEdge
public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Statements.Cost.Printed
public import SigmaModel.Proofs.Cost.Printed.Copied

/-! `CostFixedRotation` for every `D₀ ≥ max(P_per, C_* + 12)` (L4928). The proof is the one of
`Proofs/Cost/FixedRotation/Proof.lean` with the exponent `C_*` given. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open FormCalc

/-- `CostFixedRotation.Stmt` with all admissible `D₀`. -/
def CostPrinted.FixedAll : Prop :=
  ∀ n : ℕ, 3 ≤ n →
  ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (Fclass : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ p : ℝ, 2 ≤ p → ∀ Cstar : ℝ, 0 < Cstar → CostHigherAt n p Cstar →
  ∀ p₀ : ℝ, 1 ≤ p₀ →
  ∀ m : ℝ, 1 < m → m < p → ∃ q₀ : ℝ, 2 ≤ q₀ ∧
  ∀ q ≥ q₀, ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin,
  ∃ Bmin : ℝ, 1 < Bmin ∧ ∀ D₀ ≥ max Pper (Cstar + 12),
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag Fclass cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t : ℕ → ℕ) [∀ i, NeZero (t i)],
    let X := rectChain t t
    ∀ (j m₀ k : ℕ) (hk : k ≤ m₀) (hm : m₀ ≤ J), Bmin ≤ B j →
    X.IsAdmitted K.grid s A J → 3 ≤ t 0 → m₀ < J →
    (∃ i, J ≤ i ∧ LocMarginAt L s.N m₀ i (t 0) (t 0) (B m₀) Pper) →
    LocMarginAt L s.N m₀ j (t 0) (t 0) (B m₀) Pper →
    IsCostPast n L β p₀ p B j →
    ∀ (a : Site (t 0) (t 0)) (r : ℝ), (L : ℝ) ^ m₀ * B m₀ ^ D₀ ≤ r →
      r ≤ (L : ℝ) ^ j →
    let Q := square a (L ^ j)
    let w := ⌈(L : ℝ) ^ m₀ * B m₀⌉₊
    let inside := square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (L ^ j - 2 * w)
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let ν := torusLaw β (t 0) (t 0) n
    let Λ := LiftLabel (X.Grp (0 + k)) n
    ∀ (F : Λ → X.LocHistory J n → ℝ), (∀ α, X.IsLocFuture k (F α)) →
      (∃ G : (∀ i : Fin (J + 1), X.Grp i → Amb n) → (Λ → ℝ), ContDiff ℝ ∞ G ∧
        ∀ state α, G (fun i => Bg.ambientConfig (state i)) α = F α state) →
      (∀ α state, F α state ≠ 0 → X.liftResamplingSites K.grid k {α.1} ⊆ inside) →
      let size := fun (x : X.Grp (0 + k)) (state : X.LocHistory J n) =>
        Real.sqrt (∑ τ : Bg.RotPlane n, F (x, τ) state ^ 2)
      (∀ x state, size x state ≤ B k) →
      let i : Fin (J + 1) := ⟨0 + k, Nat.lt_succ_of_le (by
        simpa only [Nat.zero_add] using hk.trans hm)⟩
      (∀ x state, liftGenerator (fun α => F α state) x (state i x) = 0) →
      let h := X.liftCopy K.grid 0 k
      let U := fun η I => X.liftHat K.grid b
        (fun state => costOneAction h (fun α => F α state) (state 0) I) η
      let Am := ((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, ∫⁻ state,
        ENNReal.ofReal (size (X.liftAncestor K.grid 0 k x) state ^ (2 * q)) ∂μ) ^
        (2 * q)⁻¹
      slowNorm β r Q (2 * m) U ν ≤
        ENNReal.ofReal (C * (L : ℝ) ^ j * Real.sqrt (B k / β)) *
          (ENNReal.ofReal (B k ^ (-1 / 2 : ℝ)) * Am + ENNReal.ofReal (B k ^ (-5 : ℝ)))

end SigmaModel

end

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix
namespace SigmaModel

open FormCalc CostFixedRotation CostLiftOne CostCopied

theorem CostFixedRotation.printedAll_of (hCopied : CostPrinted.CopiedAll)
    (hDual : NormDual.Stmt) : CostPrinted.FixedAll := by
  classical
  intro n hn φ hφ Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨Lc,hLc,hCopied⟩ := hCopied n hn φ hφ Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨Ll,hLl,hLabels⟩ := CostLabelOneLift.proof n hn φ Ag Fclass hφ
  obtain ⟨Lf,hFamily⟩ := LiftFamilyExists.proof n hn φ Ag Fclass hφ
  obtain ⟨Lg,hGradient⟩ := LiftGradient.proof n hn φ Ag Fclass
  obtain ⟨Lp,hLp,hPred⟩ := CostFixedPrediction.proof n hn φ hφ Ag Fclass cg cs Cst hcg hcs hCst
  obtain ⟨Lz,hChord⟩ := LiftChordLag.proof n hn φ Ag Fclass
  let L₀ := max 3 (max Lc (max Ll (max Lf (max Lg (max Lp Lz)))))
  refine ⟨L₀,le_max_left _ _,?_⟩
  intro L _ hL hdy K A σpoly hA hRules κ Cfree O ε P D M₀ hP hM₀
  have ⟨hL3,hLc',hLl',hLf',hLg',hLp',hLz'⟩ :
      3 ≤ L ∧ Lc ≤ L ∧ Ll ≤ L ∧ Lf ≤ L ∧ Lg ≤ L ∧ Lp ≤ L ∧ Lz ≤ L := by
    simpa only [L₀,max_le_iff] using hL
  have hL2 : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2 :=
    fun p hp => ((hRules.2.2.2.2.2 0) p hp).1
  have hγ := SpinPredictionBounds.gamma_pos hn hL2
  obtain ⟨Hc,hHc,hCopied⟩ :=
    hCopied L hLc' hdy K A σpoly hA hRules κ Cfree O ε P D M₀ hP hM₀
  obtain ⟨Hp,hHp,hPred⟩ :=
    hPred L hLp' hdy K A σpoly hA hRules κ Cfree O ε P D M₀ hP hM₀
  obtain ⟨c₀,C₀,hc₀,hC₀,hFamily⟩ := hFamily L hL2 hLf' hdy K A σpoly hA hRules
  refine ⟨max Hc Hp,hHc.trans (le_max_left _ _),?_⟩
  intro H hH p hp Cstar hCs hHigher p₀ hp₀ m hm hmp
  have hH2 := hHc.trans ((le_max_left _ _).trans hH)
  obtain ⟨d,hFamily⟩ := hFamily P D H M₀ hP hH2 hM₀
  obtain ⟨Bhigh,hBhigh,hHigher⟩ := hHigher L hL2 hdy H p₀ (by linarith) hp₀
  obtain ⟨qC,hqC,hCopied⟩ := hCopied H ((le_max_left _ _).trans hH)
    d c₀ C₀ hσ hc₀ hC₀ p p₀ hp hp₀ Cstar hCs.le m hm hmp
  obtain ⟨qL,hqL,hLabels⟩ := hLabels L hLl' hdy K A σpoly hRules d c₀ C₀ hσ hc₀ hC₀
    P D H M₀ p p₀ hA hP hH2 hM₀ hp hp₀ m hm hmp
  obtain ⟨ρ,Hg,hρ,hρ',hHg,hGradient⟩ :=
    hGradient L hL2 hLg' σpoly A d c₀ C₀ hσ hA hc₀ hC₀
  obtain ⟨Ke,rate,hKe,hrate,hEdge⟩ :=
    LiftOneEdge.proof n hn L hL2 φ Ag Fclass σpoly A d c₀ C₀ hσ hA hc₀ hC₀
  obtain ⟨Cz,hCz,hChord⟩ :=
    hChord L hL2 hLz' hdy K A σpoly hRules P D H M₀ rate hP hH2 hM₀ hrate
  obtain ⟨R,hR,hMass⟩ := LiftPreliminary.polynomial_mass
  obtain ⟨Sv,hSv,hSumV⟩ := vertical_sum hγ
  obtain ⟨Sh,hSh,hSumH⟩ := horizontal_sum hL2 (show 0 ≤ 2*stiffGamma n L by positivity)
  refine ⟨max qC qL,hqC.trans (le_max_left _ _),?_⟩
  intro q hq
  have hq2 := hqC.trans ((le_max_left _ _).trans hq)
  obtain ⟨Cv, Csupp, hCv, hCsupp, hLabels⟩ := hLabels q ((le_max_right _ _).trans hq)
  obtain ⟨aOrder,liftMin,qScore,haOrder,hqScore,hCopied⟩ :=
    hCopied q ((le_max_left _ _).trans hq)
  obtain ⟨Cjet,Cscore,Pfam,hCscore,hPfam,hFamily⟩ := hFamily aOrder haOrder
  have hsco : 1 ≤ (qScore : ℝ) := by linarith
  have hCscore' := hCscore qScore (by exact_mod_cast hsco)
  obtain ⟨Ccop,Pcop,hCcop,hPcop,hCopied⟩ :=
    hCopied aOrder le_rfl liftMin le_rfl Cjet (Cscore qScore) hCscore'
  obtain ⟨Plabel,hPlabel,hLabels⟩ := hLabels liftMin Cjet
  obtain ⟨Cp,Ppred,hCp,hPpred,hPred⟩ := hPred H ((le_max_right _ _).trans hH) q hq2
  obtain ⟨Z,cc,Pch,hZ,hcc,hPch,hChord⟩ := hChord (2*q) (by linarith)
  obtain ⟨bg,hbg,hGradient⟩ := hGradient liftMin Cjet
  obtain ⟨be,hbe,hEdge⟩ := hEdge liftMin Cjet
  obtain ⟨br,hbr,hRange⟩ :=
    LiftOneRange.proof n hn L hL2 φ Ag Fclass σpoly A d Cjet liftMin
  obtain ⟨_,hSmooth⟩ :=
    LiftOneSmooth.proof n hn L hL2 φ Ag Fclass σpoly A d c₀ C₀ 2 hc₀ hC₀ (by norm_num) 0
  obtain ⟨_,bs,_,hbs,hSmooth⟩ := hSmooth liftMin Cjet
  obtain ⟨T,hT,hPeriod⟩ := period_size n L hL2 M₀ hM₀.le
  let Kcollar := (L : ℝ) + (1+increment n L+M₀)^18 + Csupp + 1
  have hKcollar : 0 < Kcollar := by dsimp [Kcollar]; positivity
  obtain ⟨Bcollar,hBcollar,hCollar⟩ :=
    collar_scales hL2 (show 0 ≤ 2*stiffGamma n L by positivity) hKcollar
  let Pmin := max 31 (max Pfam (max Pcop (max Plabel (max Ppred Pch))))
  let C := max (max 1 (2*Hg)*Ccop*Sv)
    ((Cv * Real.sqrt (Fintype.card (Bg.RotPlane n)) *
      (Cp + (2*Ke) * (Real.sqrt 2 * L * R) * (2*Z) * Real.sqrt 32))*Sh)
  refine ⟨C,Pmin,by dsimp [C]; positivity,by
    exact (show (0:ℝ) < 31 by norm_num).trans_le (le_max_left _ _),?_⟩
  intro Pper hPper
  have ⟨hP31,hPfam',hPcop',hPlabel',hPpred',hPch'⟩ :
      31 ≤ Pper ∧ Pfam ≤ Pper ∧ Pcop ≤ Pper ∧ Plabel ≤ Pper ∧
        Ppred ≤ Pper ∧ Pch ≤ Pper := by simpa only [Pmin,max_le_iff] using hPper
  obtain ⟨Bfam,hBfam,hFamily⟩ := hFamily Pper hPfam'
  obtain ⟨Bcop,hBcop,hCopied⟩ := hCopied Pper hPcop'
  obtain ⟨Bl,hBl,hLabels⟩ := hLabels Pper hPlabel'
  obtain ⟨Bp,hBp,hPred⟩ := hPred Pper hPpred'
  obtain ⟨Bz,hBz,hChord⟩ := hChord Pper hPch'
  let Bmin : ℝ := max 8 (max Bfam (max Bcop (max Bl (max Bp (max Bz
    (max Bhigh (max Bcollar (max T (max (increment n L+4*M₀+8)
      (max (bg+M₀) (max (be+M₀) (max (br+M₀) (bs+M₀)))))))))))))
  refine ⟨Bmin,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro D₀ hD₀ β b B Y s setup J t _ X j m₀ k hk hm₀ hBig hadm ht hmJ hmargin htarget hpast
  have ⟨h8,hBfam',hBcop',hBl',hBp',hBz',hBhigh',hBcollar',hT',hinc,hbg',hbe',hbr',hbs'⟩ :
      8 ≤ B j ∧ Bfam ≤ B j ∧ Bcop ≤ B j ∧ Bl ≤ B j ∧ Bp ≤ B j ∧ Bz ≤ B j ∧
        Bhigh ≤ B j ∧ Bcollar ≤ B j ∧ T ≤ B j ∧ increment n L+4*M₀+8 ≤ B j ∧
        bg+M₀ ≤ B j ∧ be+M₀ ≤ B j ∧ br+M₀ ≤ B j ∧ bs+M₀ ≤ B j := by
    simpa only [Bmin,max_le_iff] using hBig
  have hjN := htarget.2.1
  have hmj := htarget.1
  have hkJ : k ≤ J := hk.trans hm₀
  have history := setup.liftRegularHistory rfl hadm ht ht hmJ hmargin
  have sc := scaleBounds hn hL2 hH2 history.1 hjN (by linarith : 1 ≤ B j)
  have hβ := sc.beta_pos
  have hb' (i : ℕ) (hi : i ≤ j) := sc.strength i hi
  have hmono := sc.monotone
  have hBm := hmono m₀ j hmj.le le_rfl
  have hrem i (hi : i ≤ j) : IsRemaining n β ((L : ℝ)^i) (B i) :=
    (setup.strength i (hi.trans hjN)).2.1
  have hspace (i l : ℕ) (hil : i ≤ l) (hl : l ≤ j) :=
    SpinPredictionBounds.remaining_spacing hn hL2 (hrem i (hil.trans hl)) (hrem l hl)
      hil (hb' l hl)
  have htrace := hHigher β setup.beta_ge j hjN B hrem hBhigh' hpast
  have hAction : SpinActionInput K s Fclass κ σpoly A β b Y :=
    ⟨setup.prefix,setup.base,setup.strength_zero,setup.poly_zero,setup.lawful,fun i hi =>
      ⟨setup.form i,setup.coeff i,(setup.strength i hi).1,setup.root i⟩⟩
  obtain ⟨Urem,hUrem⟩ := hFamily s β b B Y κ Cfree m₀ setup.form setup.tower hAction
    history.1 (hmj.le.trans hjN) (hBfam'.trans hBm)
  let U : ℕ → LiftStepData n L :=
    fun i => ⟨K,i,b i,b (i+1),κ i,Cfree i,Urem i,C₀,liftMin⟩
  have ⟨hU,hscore⟩ := hUrem liftMin
  have hscore' := hscore J t t history qScore (by exact_mod_cast hsco)
  let g : ℕ → StepGrid := fun _ => ordinaryGrid φ L
  have hg : K.grid = g := setup.grid
  have hc : X.IsCompatible g J := hg ▸ hadm.compatible
  have hreg (i : ℕ) (hi : i < J) : (g i).IsRegular Ag ∧ 0 < b i :=
    ⟨hRules.1,zero_lt_one.trans_le (Tools.one_le_strength
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH2
        (setup.strength i (hi.le.trans hadm.le)).1)⟩
  let μ := X.locHistoryLaw (n := n) g b β J
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g Ag b β J X hc hreg).1
  have hSize (i : ℕ) (hi : i ≤ m₀) : Real.log (b i)^30 ≤ (t i : ℝ) := by
    apply (hPeriod j m₀ β b B sc hmj.le hT' Pper hP31 htarget.2.2.2.2 i hi).trans
    have hside := rectangular_side hc i (by omega)
    obtain ⟨u,hu⟩ := htarget.2.2.1
    have hmul : L^i*t i = L^i*(L^(j-i)*u) := by
      rw [← hside,hu,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i ≤ j)]
    have htu : t i = L^(j-i)*u := Nat.eq_of_mul_eq_mul_left (pow_pos hLpos _) hmul
    exact_mod_cast Nat.le_of_dvd (NeZero.pos (t i)) ⟨u,htu⟩
  let z := chordWeight (n := n) (J := J) (L := L) (φ := φ) (t := t) b rate
  let P' (i : ℕ) := X.liftPred g Cfree i 1
  have localK : LocalKernel (φ := φ) U b ρ Hg Ke rate k P' := by
    apply local_kernel_of U K Ag Fclass σpoly A d c₀ C₀ liftMin Cjet b κ Cfree
      ρ Hg Ke rate bg be br bs hc₀ hC₀ hk hg hU ?_ ?_ ?_ hGradient hEdge hRange
      (fun D hb ho hl hu hspec hr1 hr2 X i hpatch =>
        (hSmooth D hb ho hl hu hspec hr1 hr2 X i hpatch).1)
    · intro i hi
      refine ⟨by rw [show (U i).grid = g i from congrFun hg i]; exact hc i (by omega),?_⟩
      change (X.per i).Long (Real.log (b i)^30)
      intro z hz hpz
      exact (hSize i (by omega)).trans (DriftMapFold.square_long (t i) z hz hpz)
    · intro i hi
      have hbl := sc.b_lower (by omega : i ≤ j)
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · intro i hi
      exact sc.ratio hM₀.le (by linarith) (show i < j by omega)
  have hsmooth := localK.smooth
  have hdata : StepData (φ := φ) U b B β q ρ Hg R (2*Z) (2*Ke) Cp k P' z := by
    apply stepData_of U b B β q ρ Hg R (2*Z) Ke rate Cp k hkJ hLpos hR hKe P'
      localK (zero_lt_one.trans_le (hb' k (by omega))) ?_ (fun i _ y => hMass _ y) ?_ ?_
    · intro i hi
      refine ⟨sc.nominal i (by omega),?_⟩
      have h := (abs_le.mp (sc.close i (by omega))).1
      have hm := hmono i k hi.le (by omega)
      have hk' := hmono k j (by omega) le_rfl
      have hInc : 0 ≤ increment n L := le_max_left _ _
      linarith only [h,hm,hk',hinc,hInc,hM₀]
    · intro i hi x
      let : IsProbabilityMeasure (X.locHistoryLaw (n := n) K.grid b β J) := by
        rw [hg]
        exact (inferInstance : IsProbabilityMeasure μ)
      have hCh := hChord s β b B Y κ Cfree J m₀ t t setup.form setup.base setup.tower
        history (hBz'.trans hBm) ⟨i,by omega⟩ (hi.trans_le hk)
        (fun _ => (1 : ℝ)) ⟨measurable_const,fun _ _ _ => rfl⟩
        (memLp_const _) x 1 (Or.inl rfl)
      apply chord_moment (by positivity) hZ hcc b rate i (by omega) x (sc.nominal i (by omega))
      rw [hg] at hCh
      have hnorm (p : ℝ) (hp : 0 < p) :
          eLpNorm (fun _ : X.LocHistory J n => (1 : ℝ)) (ENNReal.ofReal p)
            (X.locHistoryLaw g b β J) = 1 := by
        rw [eLpNorm_const _ (by simpa using hp) (IsProbabilityMeasure.ne_zero μ),
          measure_univ,ENNReal.one_rpow,mul_one]
        simp
      let l : Fin J := ⟨i,by omega⟩
      have hEq : (fun ω : X.LocHistory J n => min (Real.log (b i))
          (X.liftChordWeight (g i) (b i) (b (i+1)) rate i x (ω l.castSucc) (ω l.succ))) =
          z i x := funext fun ω => (chordWeight_at b rate i l.isLt x ω).symm
      simp only [pow_one,mul_one] at hCh
      change MemLp (z i x) (ENNReal.ofReal (2*q)) μ ∧
        eLpNorm (z i x) (ENNReal.ofReal (2*q)) μ ≤
          ENNReal.ofReal Z + ENNReal.ofReal (Z*Real.exp (-cc*Real.log (b i)^5))
      rw [← hEq]
      refine ⟨hCh.1,hCh.2.trans_eq ?_⟩
      change ENNReal.ofReal Z * eLpNorm (fun _ : X.LocHistory J n => (1 : ℝ))
          (ENNReal.ofReal (2*q)) (X.locHistoryLaw g b β J) +
        ENNReal.ofReal (Z*Real.exp (-cc*Real.log (b i)^5)) *
          eLpNorm (fun _ : X.LocHistory J n => (1 : ℝ))
            (ENNReal.ofReal (2*(2*q))) (X.locHistoryLaw g b β J) = _
      rw [hnorm (2*q) (by positivity),hnorm (2*(2*q)) (by positivity),mul_one,mul_one]
    · intro i h he F hfix M E e
      have hki : i+1+h ≤ J := by omega
      dsimp only [M,E,e]
      apply prediction_of_matrix hki F (P' i) ?_ hfix
      intro M' hM hMfix
      have hp := hPred β b B Y setup J m₀ t (hBp'.trans hBm) hadm ht hmJ hmargin
        i h hki (by omega : i+1+h ≤ m₀) M' (by simpa [hg] using hM) hMfix
      rw [hg] at hp
      refine hp.trans_eq ?_
      rw [show i+1+h-i = h+1 by omega,congrArg B he]
      ring
  intro a r hr hr'
  let Z₀ := (L : ℝ)^m₀ * B m₀
  let v := ⌈Z₀/2⌉₊
  let w := ⌈Z₀⌉₊
  let w' (l : ℕ) := ⌈Csupp*(L : ℝ)^l*(1+Real.log (B l))^18⌉₊
  have hZ₀ : 8 ≤ Z₀ := by
    have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hLpos
    dsimp [Z₀]
    exact (h8.trans hBm).trans (le_mul_of_one_le_left (by linarith only [h8.trans hBm])
      (one_le_pow₀ hLr))
  have hrLevel (l : ℕ) (hl : l ≤ m₀) : (L : ℝ)^l ≤ r := by
    have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hLpos
    calc
      _ ≤ (L : ℝ)^m₀ := pow_le_pow_right₀ hLr hl
      _ ≤ (L : ℝ)^m₀ * B m₀^D₀ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (hb' m₀ hmj.le) (by linarith [(le_max_left Pper (Cstar+12)).trans hD₀]))
      _ ≤ _ := hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (hrLevel k hk)
  have hBound := hCopied D₀ hD₀ β b B Y setup J t j m₀ hBcop' hadm ht hmJ hmargin htarget hpast
    (fun l hl => htrace l (hl.trans hmj.le)) U hU hscore' a r hr hr'
  have hCosts : CostBounds (φ := φ) (J := J) (t := t)
      U b B β r m q Ccop Cv j k a v w' := by
    refine cost_bounds_at K.grid hg hDual U b B Ag β r m q Ccop Cv Csupp j k hkJ a v
      hn hβ hr0 hm hCv hreg hsmooth (fun l hl => hBound l (hl.trans hk)) ?_
    intro l hl
    exact hLabels s β b B Y κ Cfree J t setup.form setup.base setup.tower
      j m₀ l (hl.le.trans hk) hBl' history htarget hpast U hU a r (hrLevel l (hl.le.trans hk))
  have hRoom (l : ℕ) (hl : l ≤ k) :
      (L : ℝ)^l * (L+Real.log (b l)^18) + (v : ℝ) ≤ w ∧
        (L : ℝ)^l * (L+Real.log (b l)^18) + (w' l : ℝ) ≤ w := by
    have hl' := hl.trans hk
    exact room_of_scale sc hM₀.le Csupp hCsupp (increment n L) rfl Z₀ hZ₀
      l (hl'.trans hmj.le) (hCollar B m₀ l hl' (hBcollar'.trans hBm)
        (hmono l m₀ hl' hmj.le) (hspace l m₀ hl' hmj.le).2)
  have hQcard : (square a (L^j)).card = (L^j)^2 := CostTuples.square_card a
    (Nat.le_of_dvd (NeZero.pos (t 0)) htarget.2.2.1)
  have hSumV' := hSumV B k (hb' k (by omega)) (fun l hl => by
    have h := (hspace l k hl (by omega)).1
    linarith only [h])
  have hSumH' := hSumH B k (hb' k (by omega)) (fun l hl =>
    ⟨hmono l k hl (by omega), by linarith only [(hspace l k hl (by omega)).2]⟩)
  exact finish_literal K.grid hg hL2 hc U b B Ag β r m q Ccop Cv j k a w v w' hCosts
    ρ Hg R (2*Z) (2*Ke) Cp Sv Sh P' z hdata hn hreg hβ hm hq2 hCcop hCv
    hHg hR (by positivity) (by positivity) hCp hSv hSh hkJ
    (fun l hl => hb' l (by omega)) hRoom hQcard hSumV' hSumH'

end SigmaModel
