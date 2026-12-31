module

public import YMFlow.M2.Proofs.DetInterp.DerivE

/-!
# x.detinterp, helper: the ends of the path (11:354)

`𝒜_0 = 1`, so `𝒦_0 = 𝒬`, `∇_0 = 𝒢`, `𝔧(𝒜_0) = 0`. At `ϑ = 1`, `𝒜_1² = 𝒜𝒜*` (multiplicativity of the calculus),
`𝒰 = 𝒜_1⁻¹𝒜` is unitary, the pair of `𝔈_1` is conjugate by `𝒰`, `𝒰'` to the pair `𝒜*𝒬𝒜`, `𝒜⁻¹𝒢ℬ` of `𝔈_n`, and
`𝔧(𝒜_1) = 𝔧(𝒜)`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section One

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `f(1) = f(1)·1`. -/
theorem holoC_at_one [Nonempty ι] {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z | 0 < z.re}) :
    (TKernel.one : TKernel ι ι).holoC f = f 1 • TKernelC.one := by
  have hpd : ∀ k, (tSymbol (oneZr (ι := ι)) 0 k).PosDef := fun k => by
    rw [tSymbol_oneZr]; exact Matrix.PosDef.one
  have hA := around0 (cov_one (0 : Matrix ι ι ℝ)) hpd
  have h1 := hA.2.2 1 one_mem_spec
  have hd : DifferentiableOn ℂ f (closedBall (TKernel.one : TKernel ι ι).contourC
      (TKernel.one : TKernel ι ι).contourR) := hf.mono fun z hz => hA.ball_sub hz
  have hC := hd.circleIntegral_sub_inv_smul (w := 1) (by rw [mem_ball]; exact_mod_cast h1)
  funext n y y' i j
  simp only [TKernel.holoC, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  have e : (∮ z in C((TKernel.one : TKernel ι ι).contourC, (TKernel.one : TKernel ι ι).contourR),
      f z * (TKernel.one : TKernel ι ι).resolvent z n y y' i j) =
      ∮ z in C((TKernel.one : TKernel ι ι).contourC, (TKernel.one : TKernel ι ι).contourR),
        (TKernelC.one n y y' i j : ℂ) * ((z - 1)⁻¹ • f z) := by
    refine circleIntegral.integral_congr hA.1 fun z hz => ?_
    have hz1 : z ≠ 1 := fun e => by
      rw [mem_sphere] at hz; rw [e] at hz; exact_mod_cast (lt_irrefl _ (hz ▸ h1))
    simp only [res_one hz1, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e, circleIntegral.integral_const_mul, hC, smul_eq_mul]
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

theorem inv_one' : (TKernel.one : TKernel ι ι).inv = TKernel.one := by
  obtain ⟨hIc, -, h2⟩ := inv_props (isCov_one (adE := (0 : Matrix ι ι ℝ))) (posCov_pd one_pos_cov)
  have k1 : KBt (TKernel.one : TKernel ι ι).toC := by rw [one_toC]; exact KBt_one
  exact rinv_unique k1 (isCov_kbt hIc) k1 h2 (rone_mul k1)

omit [Fintype ι] in
theorem pathK_zero (W : TKernel ι ι) : pathK W 0 = TKernel.one := by
  simp [pathK]

omit [Fintype ι] in
theorem pathK_one (W : TKernel ι ι) : pathK W 1 = W := by
  simp [pathK]

end One

section Gen

variable {ιP ιT ιF ιG : Type} [Fintype ιP] [DecidableEq ιP] [Fintype ιT] [DecidableEq ιT]
  [Fintype ιF] [DecidableEq ιF] [Fintype ιG] [DecidableEq ιG]
  {adP : Matrix ιP ιP ℝ} {adT : Matrix ιT ιT ℝ} {adF : Matrix ιF ιF ℝ} {adG : Matrix ιG ιG ℝ}

omit [DecidableEq ιT] in
theorem pathA_zero [Nonempty ιP] (A : TKernel ιP ιT) : pathA A 0 = TKernel.one := by
  show ((pathK (A.mul A.adj).inv 0).holoC rsq).re = _
  rw [pathK_zero, holoC_at_one diff_rsqrt]
  simp only [one_cpow, one_smul]
  rw [← one_toC, re_toC]

omit [DecidableEq ιT] [DecidableEq ιG] in
/-- **`ϑ = 0`**: `𝒦_0 = 𝒬`, `∇_0 = 𝒢`, `𝔧(𝒜_0) = 0`. -/
theorem end_zero [Nonempty ιP] {A : TKernel ιP ιT} {B : TKernel ιF ιG} [Nonempty ιF] {Q : TKernel ιP ιP}
    (hQ : M2.IsCov adP adP Q) {Gr : TKernel ιP ιF} (hGr : M2.IsCov adP adF Gr) (n : Fin 3) :
    Kth Q A 0 = Q ∧ Dth Gr A B 0 = Gr ∧ jfrak (pathA A 0) n = 0 ∧ jfrak (pathA B 0) n = 0 := by
  have kQ := isCov_kbt hQ
  have kG := isCov_kbt hGr
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (pathA A 0).adj.mul (Q.mul (pathA A 0)) = Q
    rw [pathA_zero, adj_one, rmul_one kQ, rone_mul kQ]
  · show (pathA A 0).inv.mul (Gr.mul (pathA B 0)) = Gr
    rw [pathA_zero, pathA_zero, inv_one', rmul_one kG, rone_mul kG]
  · rw [pathA_zero, jfrak_one]
  · rw [pathA_zero, jfrak_one]

omit [DecidableEq ιT] in
theorem inv_inv' {P : TKernel ιP ιP} (hP : M2.IsPosCov adP P) : P.inv.inv = P := by
  obtain ⟨hIc, -, h2⟩ := inv_props ⟨_, hP.choose_spec.1⟩ (posCov_pd hP)
  have hq := posCov_inv hP
  obtain ⟨hIIc, -, h2'⟩ := inv_props ⟨_, hq.choose_spec.1⟩ (posCov_pd hq)
  exact rinv_unique (isCov_kbt hIc) (isCov_kbt hIIc) (isCov_kbt ⟨_, hP.choose_spec.1⟩) h2' h2

/-- **`𝒜_1² = 𝒜𝒜*`.** -/
theorem pathA_one_sq [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) :
    (pathA A 1).mul (pathA A 1) = A.mul A.adj := by
  have hW := posCov_W hP hT hA hAi
  obtain ⟨Wz, hc, -, hp⟩ := posCov_W hP hT hA hAi
  have e := holo_mul_re hW (-(1 / 2)) (-(1 / 2))
  have e2 : ((A.mul A.adj).inv.holoC fun z => z ^ (((-(1 / 2) + -(1 / 2) : ℝ)) : ℂ)) =
      (A.mul A.adj).inv.holoC fun z => z⁻¹ :=
    holoC_congr hc hp fun z _ => by
      rw [show ((-(1 / 2) + -(1 / 2) : ℝ) : ℂ) = -1 by push_cast; ring, cpow_neg_one]
  rw [e2, holoC_inv hc hp] at e
  show ((pathK (A.mul A.adj).inv 1).holoC rsq).re.mul ((pathK (A.mul A.adj).inv 1).holoC rsq).re = _
  rw [pathK_one, rsq_eq, e]
  exact inv_inv' (posCov_AA hP hT hA hAi)

end Gen

section Conj

variable {ιP ιT ιF ιG : Type} [Fintype ιP] [DecidableEq ιP] [Fintype ιT] [DecidableEq ιT]
  [Fintype ιF] [DecidableEq ιF] [Fintype ιG] [DecidableEq ιG]
  {adP : Matrix ιP ιP ℝ} {adT : Matrix ιT ιT ℝ} {adF : Matrix ιF ιF ℝ} {adG : Matrix ιG ιG ℝ}

/-- `𝔈(𝒰*𝒦𝒰, 𝒰*∇𝒰') = 𝔈(𝒦, ∇)` for unitary `𝒰`, `𝒰'` (`trLog_unitary`). -/
theorem regEnergy_conj (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    (hF : adF.transpose = -adF) (hG : adG.transpose = -adG)
    {U : TKernel ιP ιT} (hU : M2.IsCov adP adT U) (hU1 : U.mul U.adj = TKernel.one)
    (hU2 : U.adj.mul U = TKernel.one) {U' : TKernel ιF ιG} (hU' : M2.IsCov adF adG U')
    (hU1' : U'.mul U'.adj = TKernel.one) (hU2' : U'.adj.mul U' = TKernel.one)
    {Kk : TKernel ιP ιP} (hK : M2.IsCov adP adP Kk) {D : TKernel ιP ιF} (hD : M2.IsCov adP adF D) {η : ℝ}
    (hbox : M2.IsPosCov adP (Kk + D.mul D.adj + (η ^ 2) • TKernel.one))
    (hlap : M2.IsPosCov adF (D.adj.mul D + (η ^ 2) • TKernel.one)) (n : Fin 3) :
    regEnergy (U.adj.mul (Kk.mul U)) (U.adj.mul (D.mul U')) η n = regEnergy Kk D η n := by
  have hUa := isCov_adj hP hT hU
  have hUa' := isCov_adj hF hG hU'
  have hDa := isCov_adj hP hF hD
  have kU := isCov_kbt hU
  have kUa := isCov_kbt hUa
  have kU' := isCov_kbt hU'
  have kUa' := isCov_kbt hUa'
  have kK := isCov_kbt hK
  have kD := isCov_kbt hD
  have kDa := isCov_kbt hDa
  have kI : KBt (TKernel.one : TKernel ιP ιP).toC := by rw [one_toC]; exact KBt_one
  have kI' : KBt (TKernel.one : TKernel ιF ιF).toC := by rw [one_toC]; exact KBt_one
  have kKU := isCov_kbt (isCov_mul hK hU)
  have kDU := isCov_kbt (isCov_mul hD hU')
  have kDaU := isCov_kbt (isCov_mul hDa hU)
  have kDDa := isCov_kbt (isCov_mul hD hDa)
  have kDaD := isCov_kbt (isCov_mul hDa hD)
  have kDDaU := isCov_kbt (isCov_mul (isCov_mul hD hDa) hU)
  have kDaDU := isCov_kbt (isCov_mul (isCov_mul hDa hD) hU')
  have kIU := isCov_kbt (isCov_mul (isCov_one (adE := adP)) hU)
  have kIU' := isCov_kbt (isCov_mul (isCov_one (adE := adF)) hU')
  have kY := isCov_kbt (isCov_mul (isCov_mul hUa' hDa) hU)
  have kUaDa := isCov_kbt (isCov_mul hUa' hDa)
  have kZ := isCov_kbt (isCov_mul hUa (isCov_mul hD hU'))
  have eDD : (U.adj.mul (D.mul U')).mul (U.adj.mul (D.mul U')).adj = U.adj.mul ((D.mul D.adj).mul U) := by
    rw [YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj,
      rmul_assoc kUa kDU kY, rmul_assoc kD kU' kY, ← rmul_assoc kU' kUaDa kU, ← rmul_assoc kU' kUa' kDa, hU1',
      rone_mul kDa, ← rmul_assoc kD kDa kU]
  have eDD' : (U.adj.mul (D.mul U')).adj.mul (U.adj.mul (D.mul U')) = U'.adj.mul ((D.adj.mul D).mul U') := by
    rw [YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj,
      rmul_assoc kUaDa kU kZ, ← rmul_assoc kU kUa kDU, hU1, rone_mul kDU, rmul_assoc kUa' kDa kDU,
      ← rmul_assoc kDa kD kU']
  have eI : (η ^ 2) • (TKernel.one : TKernel ιT ιT) = U.adj.mul (((η ^ 2) • TKernel.one).mul U) := by
    rw [rsmul_mul _ kI kU, rone_mul kU, rmul_smul _ kUa kU, hU2]
  have eI' : (η ^ 2) • (TKernel.one : TKernel ιG ιG) = U'.adj.mul (((η ^ 2) • TKernel.one).mul U') := by
    rw [rsmul_mul _ kI' kU', rone_mul kU', rmul_smul _ kUa' kU', hU2']
  have kηI := isCov_kbt (isCov_smul (η ^ 2) (isCov_one (adE := adP)))
  have kηI' := isCov_kbt (isCov_smul (η ^ 2) (isCov_one (adE := adF)))
  have eB : U.adj.mul (Kk.mul U) + (U.adj.mul (D.mul U')).mul (U.adj.mul (D.mul U')).adj +
      (η ^ 2) • TKernel.one = U.adj.mul ((Kk + D.mul D.adj + (η ^ 2) • TKernel.one).mul U) := by
    rw [eDD, eI, radd_mul (isCov_kbt (isCov_add hK (isCov_mul hD hDa))) kηI kU, radd_mul kK kDDa kU,
      rmul_add kUa (isCov_kbt (isCov_add (isCov_mul hK hU) (isCov_mul (isCov_mul hD hDa) hU)))
        (isCov_kbt (isCov_mul (isCov_smul (η ^ 2) (isCov_one (adE := adP))) hU)),
      rmul_add kUa kKU kDDaU]
  have eL : (U.adj.mul (D.mul U')).adj.mul (U.adj.mul (D.mul U')) + (η ^ 2) • TKernel.one =
      U'.adj.mul ((D.adj.mul D + (η ^ 2) • TKernel.one).mul U') := by
    rw [eDD', eI', radd_mul kDaD kηI' kU',
      rmul_add kUa' kDaDU (isCov_kbt (isCov_mul (isCov_smul (η ^ 2) (isCov_one (adE := adF))) hU'))]
  simp only [regEnergy]
  rw [eB, eL, trLog_unitary hP hT hbox hU hU1 hU2, trLog_unitary hF hG hlap hU' hU1' hU2']

end Conj

section End1

variable {ιP ιT ιF ιG : Type} [Fintype ιP] [DecidableEq ιP] [Fintype ιT] [DecidableEq ιT]
  [Fintype ιF] [DecidableEq ιF] [Fintype ιG] [DecidableEq ιG]
  {adP : Matrix ιP ιP ℝ} {adT : Matrix ιT ιT ℝ} {adF : Matrix ιF ιF ℝ} {adG : Matrix ιG ιG ℝ}

/-- **`𝒰 = 𝒜_1⁻¹𝒜` is unitary**, and `𝒜 = 𝒜_1𝒰`. -/
theorem unitary_one [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) :
    M2.IsCov adP adT ((pathA A 1).inv.mul A) ∧
      ((pathA A 1).inv.mul A).mul ((pathA A 1).inv.mul A).adj = TKernel.one ∧
      ((pathA A 1).inv.mul A).adj.mul ((pathA A 1).inv.mul A) = TKernel.one ∧
      (pathA A 1).mul ((pathA A 1).inv.mul A) = A := by
  obtain ⟨hAc, -, hIc, hIa, h1, h2⟩ := pathA_props hP hT hA hAi ⟨zero_le_one, le_rfl⟩
  obtain ⟨Bi, hBic, hb1, hb2⟩ := hAi
  have kA := isCov_kbt hA
  have kAa := isCov_kbt (isCov_adj hP hT hA)
  have kAr := isCov_kbt hAc
  have kIr := isCov_kbt hIc
  have kBi := isCov_kbt hBic
  have hU := isCov_mul hIc hA
  have kU := isCov_kbt hU
  have kUa := isCov_kbt (isCov_adj hP hT hU)
  have kV := isCov_kbt (isCov_mul hBic hAc)
  have eU1 : ((pathA A 1).inv.mul A).mul ((pathA A 1).inv.mul A).adj = TKernel.one := by
    rw [YMFlow.Lib.SUChart.adj_mul, hIa, rmul_assoc kIr kA (isCov_kbt (isCov_mul (isCov_adj hP hT hA) hIc)),
      ← rmul_assoc kA kAa kIr, ← pathA_one_sq hP hT hA ⟨Bi, hBic, hb1, hb2⟩, rmul_assoc kAr kAr kIr, h1,
      rmul_one kAr, h2]
  have eV : (Bi.mul (pathA A 1)).mul ((pathA A 1).inv.mul A) = TKernel.one := by
    rw [rmul_assoc kBi kAr kU, ← rmul_assoc kAr kIr kA, h1, rone_mul kA, hb2]
  have eVU : Bi.mul (pathA A 1) = ((pathA A 1).inv.mul A).adj := rinv_unique kU kV kUa eV eU1
  refine ⟨hU, eU1, ?_, ?_⟩
  · rw [← eVU, eV]
  · rw [← rmul_assoc kAr kIr kA, h1, rone_mul kA]

omit [DecidableEq ιP] [DecidableEq ιT] [DecidableEq ιF] [DecidableEq ιG] in
theorem conjK (Ar Q : TKernel ιP ιP) (U : TKernel ιP ιT) (kAr : KBt Ar.toC) (kQ : KBt Q.toC)
    (kU : KBt U.toC) (hP : adP.transpose = -adP) (hT : adT.transpose = -adT) (hU : M2.IsCov adP adT U)
    (hAr : M2.IsCov adP adP Ar) :
    (Ar.mul U).adj.mul (Q.mul (Ar.mul U)) = U.adj.mul ((Ar.adj.mul (Q.mul Ar)).mul U) := by
  have kUa := isCov_kbt (isCov_adj hP hT hU)
  have kAra := isCov_kbt (isCov_adj hP hP hAr)
  have kQA : KBt (Q.mul Ar).toC := by rw [toC_mul kQ kAr]; exact KBt_cmul kQ kAr
  have kAQA : KBt (Ar.adj.mul (Q.mul Ar)).toC := by
    rw [toC_mul kAra kQA]; exact KBt_cmul kAra kQA
  have kAU : KBt (Ar.mul U).toC := by rw [toC_mul kAr kU]; exact KBt_cmul kAr kU
  rw [YMFlow.Lib.SUChart.adj_mul, rmul_assoc kUa kAra (by rw [toC_mul kQ kAU]; exact KBt_cmul kQ kAU),
    ← rmul_assoc kQ kAr kU, ← rmul_assoc kAra kQA kU]

omit [DecidableEq ιP] [DecidableEq ιT] [DecidableEq ιF] [DecidableEq ιG] [Fintype ιT] [Fintype ιG] in
theorem conjD (U : TKernel ιP ιT) (Ari : TKernel ιP ιP) (Gr : TKernel ιP ιF) (Br : TKernel ιF ιF)
    (U' : TKernel ιF ιG) (kUa : KBt U.adj.toC) (kI : KBt Ari.toC) (kG : KBt Gr.toC) (kB : KBt Br.toC)
    (kU' : KBt U'.toC) :
    (U.adj.mul Ari).mul (Gr.mul (Br.mul U')) = U.adj.mul ((Ari.mul (Gr.mul Br)).mul U') := by
  have kGB : KBt (Gr.mul Br).toC := by rw [toC_mul kG kB]; exact KBt_cmul kG kB
  have kBU : KBt (Br.mul U').toC := by rw [toC_mul kB kU']; exact KBt_cmul kB kU'
  have kGBU : KBt (Gr.mul (Br.mul U')).toC := by rw [toC_mul kG kBU]; exact KBt_cmul kG kBU
  have kIGB : KBt (Ari.mul (Gr.mul Br)).toC := by rw [toC_mul kI kGB]; exact KBt_cmul kI kGB
  rw [rmul_assoc kUa kI kGBU, ← rmul_assoc kG kB kU', ← rmul_assoc kI kGB kU']

/-- **`ϑ = 1`** (11:354): `𝔈_1 = 𝔈(𝒜*𝒬𝒜, 𝒜⁻¹𝒢ℬ)` for the covariant inverse `𝒜⁻¹`, and `𝔧(𝒜_1) = 𝔧(𝒜)`. -/
theorem end_one [Nonempty ιP] [Nonempty ιF] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    (hF : adF.transpose = -adF) (hG : adG.transpose = -adG)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A)
    {B : TKernel ιF ιG} (hB : M2.IsCov adF adG B) (hBi : M2.HasCovInv adF adG B)
    {Q : TKernel ιP ιP} (hQ : M2.IsCov adP adP Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adP adP Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    {Gr : TKernel ιP ιF} (hGr : M2.IsCov adP adF Gr) {η : ℝ} (hη : 0 < η)
    {Ainv : TKernel ιT ιP} (hAinv : M2.IsCov adT adP Ainv) (hA2 : Ainv.mul A = TKernel.one) (n : Fin 3) :
    regEnergy (Kth Q A 1) (Dth Gr A B 1) η n = regEnergy (A.adj.mul (Q.mul A)) (Ainv.mul (Gr.mul B)) η n ∧
      jfrak (pathA A 1) n = jfrak A n ∧ jfrak (pathA B 1) n = jfrak B n := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hAc, -, hIc, -, hA1, hA2'⟩ := pathA_props hP hT hA hAi h1
  obtain ⟨hBc, -, hBIc, -, hB1, hB2'⟩ := pathA_props hF hG hB hBi h1
  obtain ⟨hU, hU1, hU2, hAU⟩ := unitary_one hP hT hA hAi
  obtain ⟨hU', hU1', hU2', hBU⟩ := unitary_one hF hG hB hBi
  have hdom := (pathDomain_gen hP hT hF hG hA hAi hB hBi hQ hQa hQp hGr hη).2.2.2 1 h1
  have kA := isCov_kbt hA
  have kAr := isCov_kbt hAc
  have kIr := isCov_kbt hIc
  have kU := isCov_kbt hU
  have kUa := isCov_kbt (isCov_adj hP hT hU)
  have kAinv := isCov_kbt hAinv
  -- `𝒜⁻¹ = 𝒰*𝒜_1⁻¹`
  have eAinv : Ainv = ((pathA A 1).inv.mul A).adj.mul (pathA A 1).inv := by
    refine rinv_unique kA kAinv (isCov_kbt (isCov_mul (isCov_adj hP hT hU) hIc)) hA2 ?_
    have e0 : A.mul (((pathA A 1).inv.mul A).adj.mul (pathA A 1).inv) =
        ((pathA A 1).mul ((pathA A 1).inv.mul A)).mul (((pathA A 1).inv.mul A).adj.mul (pathA A 1).inv) := by
      rw [hAU]
    rw [e0, rmul_assoc kAr kU (isCov_kbt (isCov_mul (isCov_adj hP hT hU) hIc)), ← rmul_assoc kU kUa kIr, hU1,
      rone_mul kIr, hA1]
  have eK := conjK (pathA A 1) Q ((pathA A 1).inv.mul A) kAr (isCov_kbt hQ) kU hP hT hU hAc
  rw [hAU] at eK
  have eD := conjD ((pathA A 1).inv.mul A) (pathA A 1).inv Gr (pathA B 1) ((pathA B 1).inv.mul B) kUa kIr
    (isCov_kbt hGr) (isCov_kbt hBc) (isCov_kbt hU')
  rw [hBU, ← eAinv] at eD
  refine ⟨?_, ?_, ?_⟩
  · rw [eK, eD]
    exact (regEnergy_conj hP hT hF hG hU hU1 hU2 hU' hU1' hU2' (isCov_mul (isCov_adj hP hP hAc)
      (isCov_mul hQ hAc)) (isCov_mul hIc (isCov_mul hGr hBc)) hdom.2.2.2.2.1 hdom.2.2.2.2.2 n).symm
  · have e := part4a ιP ιP ιT adP adP adT hP hP hT (pathA A 1) ((pathA A 1).inv.mul A) hAc
      ⟨_, hIc, hA1, hA2'⟩ hU ⟨_, isCov_adj hP hT hU, hU1, hU2⟩ n
    rw [hAU] at e
    have hj : jfrak ((pathA A 1).inv.mul A) n = 0 := by rw [jfrak, hU1, trLog_one, mul_zero]
    rw [e, hj, add_zero]
  · have e := part4a ιF ιF ιG adF adF adG hF hF hG (pathA B 1) ((pathA B 1).inv.mul B) hBc
      ⟨_, hBIc, hB1, hB2'⟩ hU' ⟨_, isCov_adj hF hG hU', hU1', hU2'⟩ n
    rw [hBU] at e
    have hj : jfrak ((pathA B 1).inv.mul B) n = 0 := by rw [jfrak, hU1', trLog_one, mul_zero]
    rw [e, hj, add_zero]

end End1

end YMFlow.M2.Proofs.DetInterp
