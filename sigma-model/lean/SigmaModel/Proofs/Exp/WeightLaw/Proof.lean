module

public import SigmaModel.Proofs.Exp.WeightLaw.RegionalAssembly
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Exp.SmoothTerms.Proof
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-! # WeightLawContinuity (L7073–7092)
The uniform step thresholds precede the finite regional modulus. -/

public section

namespace SigmaModel

open WeightLaw DensityTransferBound

/-- Continuity of the sampling law at fixed physical factors, under the open estimates
for the compulsory and optional factors and the large-step scales. -/
theorem WeightLawContinuity.proof_of (hLarge : LargeStep.Stmt) (hLocal : LocalTerms.Stmt)
    (hMatrix : MatrixTerms.Stmt) (hResidual : ResidualTerms.Stmt) (hTail : TailTerms.Stmt)
    (hPoly : PolynomialTerms.Stmt) (hMarked : MarkedJet.Stmt) : WeightLawContinuity.Stmt := by
  intro n Cl hn hCl
  have hK := kinds_of (t := 0) hn hCl le_rfl hLocal hMatrix hResidual hTail hPoly SmoothTerms.proof
  obtain ⟨ml,Ll,Pl,hK⟩ := hK.atAccuracy 1
  obtain ⟨mm,Lm,Pm,hMarked⟩ := hMarked n Cl hn hCl
  obtain ⟨mp,Lp,Pp,hPrec⟩ := PrecisionAt.proof n Cl hn hCl
  let s := max 1 ml
  obtain ⟨Ps,hLarge⟩ := hLarge n s Cl hn
  let L₀ := max 2 (max Ll (max Lm Lp))
  let P₀ := max Ps (max Pl (max Pm Pp))
  refine ⟨L₀,P₀,?_⟩
  intro L hL σ U a ha
  have ⟨hL₂,hLl,hLm,hLp⟩ : 2 ≤ L ∧ Ll ≤ L ∧ Lm ≤ L ∧ Lp ≤ L := by
    simpa only [L₀,max_le_iff] using hL
  obtain ⟨Wl,hWl,hK⟩ := hK L hLl σ U
  obtain ⟨Wm,hWm,hMarked⟩ := hMarked L hLm σ U
  obtain ⟨Wp,hWp,hPrec⟩ := hPrec L hLp σ U
  let W₀ := max Wl (max Wm Wp)
  refine ⟨W₀,hWl.trans (le_max_left _ _),fun W hW => ?_⟩
  have ⟨hWl',hWm',hWp'⟩ : Wl ≤ W ∧ Wm ≤ W ∧ Wp ≤ W := by
    simpa only [W₀,max_le_iff] using hW
  obtain ⟨Cl₀,hCl₀,hK⟩ := hK W hWl'
  obtain ⟨Cm₀,hCm₀,hMarked⟩ := hMarked W hWm'
  obtain ⟨Cp₀,hCp₀,hPrec⟩ := hPrec W hWp'
  let C₀ := max Cl₀ (max Cm₀ Cp₀)
  refine ⟨C₀,hCl₀.trans (le_max_left _ _),fun Kc hKc => ?_⟩
  have ⟨hCl₀',hCm₀',hCp₀'⟩ : Cl₀ ≤ Kc ∧ Cm₀ ≤ Kc ∧ Cp₀ ≤ Kc := by
    simpa only [C₀,max_le_iff] using hKc
  obtain ⟨Kl,hKl,hK⟩ := hK Kc hCl₀'
  obtain ⟨Km,hKm,hMarked⟩ := hMarked Kc hCm₀'
  obtain ⟨Kp,hKp,hPrec⟩ := hPrec Kc hCp₀'
  let Kmin := max Kl (max Km Kp)
  have hKc' := hCl₀.trans hCl₀'
  obtain ⟨c,C,R,hc,hC,hwin⟩ := window_budget Kp hKp
  obtain ⟨D,hD,hd⟩ := TorusSiteDist.proof
  let S := max 1 (max (500*(L:ℝ)+4) (max (8*Cl.R)
    (max (40*(L:ℝ)*Cl.R) (max (96*Kc) (max (100000*(max R 0+1)) Kl)))))
  have hS₀ : 1 ≤ S := le_max_left _ _
  have hS' : (500*(L:ℝ)+4 ≤ S) ∧ 8*Cl.R ≤ S ∧ 40*(L:ℝ)*Cl.R ≤ S ∧
      96*Kc ≤ S ∧ 100000*(max R 0+1) ≤ S ∧ Kl ≤ S := by
    have hh : S ≤ S := le_rfl
    simp only [S, max_le_iff] at hh
    exact hh.2
  refine ⟨Kmin,hKl.trans (le_max_left _ _),fun K hKge P hP => ?_⟩
  have hKml : Kl ≤ K := (le_max_left _ _).trans hKge
  have hKmm : Km ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hKge
  have ⟨hPs,hPl,hPm,hPp⟩ : Ps ≤ P ∧ Pl ≤ P ∧ Pm ≤ P ∧ Pp ≤ P := by
    simpa only [P₀,max_le_iff] using hP
  obtain ⟨Hl,hK⟩ := hK P hPl
  obtain ⟨Hm,hMarked⟩ := hMarked P hPm
  obtain ⟨Hp,hPrec⟩ := hPrec P hPp
  obtain ⟨Hs,hLarge⟩ := hLarge P hPs L hL₂ S hS₀
  let H₀ := max 2 (max Hs (max Hl (max Hm Hp)))
  refine ⟨H₀,(by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _),?_⟩
  intro H hH k hk G G' _ _ g T T' Csel τ hτ
  have ⟨hH₂,hHs,hHl,hHm,hHp⟩ : 2 ≤ H ∧ Hs ≤ H ∧ Hl ≤ H ∧ Hm ≤ H ∧ Hp ≤ H := by
    simpa only [H₀,max_le_iff] using hH
  let p : LawParameters := ⟨n,Cl,L,σ,U,W,Kc,P,H,k⟩
  have hLg (X : StepData) (hX : p.Regular X) : X.IsLarge s S :=
    hLarge H hHs σ U W Kc k hk X hX
  have hInput : LawInputs p K Kl Km Kp R ml := by
    refine ⟨hn,hCl,hWl.trans hWl',hKc',hKl,hKm,hKp,?_,?_,?_,?_,?_⟩
    · intro X hX
      exact law_scales hCl hX hKc' (le_max_left _ _) (hLg X hX) hS₀ hS'.1
        hS'.2.1 hS'.2.2.1 hS'.2.2.2.1 hS'.2.2.2.2.1
    · intro X hX
      have hL := hLg X hX
      refine le_trans ?_ hL.small
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hS'.2.2.2.2.2 (pow_le_pow_right₀ hL.normal.big (le_max_right _ _))
          (by positivity [hL.normal.big]) (zero_le_one.trans hS₀))
        (by unfold StepData.eps; positivity)
    · intro X hX
      exact hPrec H hHp k hk X hX
    · intro 𝕜 _ G G' _ _ X hX δ κ hReg
      exact hK H hHl k hk X.toStepData hX 𝕜 G G' X 8 δ κ rfl (hReg.mono hKml)
    · intro 𝕜 _ G G' _ _ X hX δ κ hReg
      exact hMarked H hHm k hk X.toStepData hX 𝕜 G G' X 8 δ κ rfl (hReg.mono hKmm)
  classical
  obtain ⟨t,ht,hreg⟩ := regional_assembly p K Kl Km Kp R c C D a ml hInput hc hD ha.le
    (fun G _ T => hd G T) hwin G G' g T T' Csel τ hτ
  refine ⟨t,ht,?_⟩
  intro X X' hg hX hX' hnear 𝕜 _ F Kf δ κ Y Y' hY hY' _ _
  exact hreg X X' hg hX hX' hnear 𝕜 F Kf δ κ hY hY'

end SigmaModel
