module

public import YMFlow.M2.Proofs.DetInterp.Inst

/-!
# x.detinterp, helper: the trace identity of (e.variation) at one `ϑ` (11:356-366)

With `□ = 𝒦 + ∇∇*`, `𝒪 = (□ + η²)⁻¹`, `𝒪' = (∇*∇ + η²)⁻¹`, `𝒦∇ = 0`, `∂𝒦 = 𝒳*𝒦 + 𝒦𝒳` and `∂∇ = ∇𝒵 - 𝒳∇`:
`½Tr(𝒪∂□) - Tr(𝒪'∂(∇*∇)) = Tr𝒳 - Tr𝒵 - η²(Tr𝒪𝒳 - Tr𝒪'𝒵)`, every coefficient in `t`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section Alg

variable {ιP ιF : Type} [Fintype ιP] [DecidableEq ιP] [Fintype ιF] [DecidableEq ιF]
  {adP : Matrix ιP ιP ℝ} {adF : Matrix ιF ιF ℝ}

theorem Tr_sub {ι : Type} [Fintype ι] (X Y : TKernel ι ι) (n : Fin 3) : (X - Y).Tr n = X.Tr n - Y.Tr n := by
  simp only [TKernel.Tr, Pi.sub_apply, Matrix.trace_sub]

theorem Tr_mul_adj {ι : Type} [Fintype ι] {O Y : TKernel ι ι} {adE : Matrix ι ι ℝ}
    (hE : adE.transpose = -adE) (hO : M2.IsCov adE adE O) (hY : M2.IsCov adE adE Y) (hOa : O.adj = O)
    (n : Fin 3) : (O.mul Y.adj).Tr n = (O.mul Y).Tr n := by
  rw [← Tr_adj, YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj, hOa, tr_comm hE hE hY hO]

/-- `Tr(𝒪(𝒴𝑴)) = Tr(𝒪(𝑴𝒴)) = Tr 𝒴` for `𝒪𝑴 = 𝑴𝒪 = 1`. -/
theorem Tr_inv_mul {ι : Type} [Fintype ι] [DecidableEq ι] {O M Y : TKernel ι ι} {adE : Matrix ι ι ℝ}
    (hE : adE.transpose = -adE) (hO : M2.IsCov adE adE O) (hM : M2.IsCov adE adE M)
    (hY : M2.IsCov adE adE Y) (h1 : O.mul M = TKernel.one) (h2 : M.mul O = TKernel.one) (n : Fin 3) :
    (O.mul (Y.mul M)).Tr n = Y.Tr n ∧ (O.mul (M.mul Y)).Tr n = Y.Tr n := by
  have kO := isCov_kbt hO
  have kM := isCov_kbt hM
  have kY := isCov_kbt hY
  constructor
  · rw [tr_comm hE hE hO (isCov_mul hY hM), rmul_assoc kY kM kO, h2, rmul_one kY]
  · rw [← rmul_assoc kO kM kY, h1, rone_mul kY]

variable (hP : adP.transpose = -adP) (hF : adF.transpose = -adF)
  {O : TKernel ιP ιP} {O' : TKernel ιF ιF} {Kk : TKernel ιP ιP} {D : TKernel ιP ιF} {η : ℝ}

include hP hF in
/-- `𝒪∇ = ∇𝒪'` from `𝒦∇ = 0`. -/
theorem inv_comm (hO : M2.IsCov adP adP O) (hO' : M2.IsCov adF adF O') (hK : M2.IsCov adP adP Kk)
    (hD : M2.IsCov adP adF D) (hKD : Kk.mul D = 0)
    (h1 : O.mul (Kk + D.mul D.adj + (η ^ 2) • TKernel.one) = TKernel.one)
    (h2' : (D.adj.mul D + (η ^ 2) • TKernel.one).mul O' = TKernel.one) :
    O.mul D = D.mul O' := by
  have hDa := isCov_adj hP hF hD
  have kO := isCov_kbt hO
  have kO' := isCov_kbt hO'
  have kK := isCov_kbt hK
  have kD := isCov_kbt hD
  have kDa := isCov_kbt hDa
  have kDD := isCov_kbt (isCov_mul hD hDa)
  have kDaD := isCov_kbt (isCov_mul hDa hD)
  have k1 : KBt ((TKernel.one : TKernel ιP ιP)).toC := by rw [one_toC]; exact KBt_one
  have k1' : KBt ((TKernel.one : TKernel ιF ιF)).toC := by rw [one_toC]; exact KBt_one
  have hK1 := isCov_add (isCov_add hK (isCov_mul hD hDa)) (isCov_smul (η ^ 2) (isCov_one (adE := adP)))
  have hK1' := isCov_add (isCov_mul hDa hD) (isCov_smul (η ^ 2) (isCov_one (adE := adF)))
  -- `(□ + η²)∇ = ∇(∇*∇ + η²)`
  have e : (Kk + D.mul D.adj + (η ^ 2) • TKernel.one).mul D =
      D.mul (D.adj.mul D + (η ^ 2) • TKernel.one) := by
    rw [radd_mul (isCov_kbt (isCov_add hK (isCov_mul hD hDa))) (isCov_kbt (isCov_smul (η ^ 2)
        (isCov_one (adE := adP)))) kD, radd_mul kK kDD kD, hKD, zero_add, rmul_add kD kDaD
        (isCov_kbt (isCov_smul (η ^ 2) (isCov_one (adE := adF)))), rmul_assoc kD kDa kD,
      rsmul_mul (η ^ 2) k1 kD, rmul_smul (η ^ 2) kD k1', rone_mul kD, rmul_one kD]
  calc O.mul D = O.mul (D.mul TKernel.one) := by rw [rmul_one kD]
    _ = O.mul (D.mul ((D.adj.mul D + (η ^ 2) • TKernel.one).mul O')) := by rw [h2']
    _ = (O.mul ((Kk + D.mul D.adj + (η ^ 2) • TKernel.one).mul D)).mul O' := by
        rw [e, ← rmul_assoc kD (isCov_kbt hK1') kO', ← rmul_assoc kO (isCov_kbt (isCov_mul hD hK1')) kO']
    _ = D.mul O' := by
        rw [← rmul_assoc kO (isCov_kbt hK1) kD, h1, rone_mul kD]

omit [DecidableEq ιP] [DecidableEq ιF] in
/-- `∇*𝒪 = 𝒪'∇*`. -/
theorem inv_comm_adj (hOa : O.adj = O) (hO'a : O'.adj = O') (h : O.mul D = D.mul O') :
    D.adj.mul O = O'.mul D.adj := by
  have e := congrArg TKernel.adj h
  rwa [YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_mul, hOa, hO'a] at e

omit [DecidableEq ιP] [DecidableEq ιF] in
include hP hF in
/-- `Tr(𝒪(∇∇*)𝒴) = Tr(𝒪(𝒴∇∇*)) = Tr(𝒪'∇*𝒴∇)`. -/
theorem Tr_DDY (hO : M2.IsCov adP adP O) (hO' : M2.IsCov adF adF O') (hD : M2.IsCov adP adF D)
    {Y : TKernel ιP ιP} (hY : M2.IsCov adP adP Y) (hc : O.mul D = D.mul O')
    (hc' : D.adj.mul O = O'.mul D.adj) (n : Fin 3) :
    (O.mul ((D.mul D.adj).mul Y)).Tr n = (O'.mul (D.adj.mul (Y.mul D))).Tr n ∧
    (O.mul (Y.mul (D.mul D.adj))).Tr n = (O'.mul (D.adj.mul (Y.mul D))).Tr n := by
  have hDa := isCov_adj hP hF hD
  have kO := isCov_kbt hO
  have kO' := isCov_kbt hO'
  have kD := isCov_kbt hD
  have kDa := isCov_kbt hDa
  have kY := isCov_kbt hY
  have kDaY := isCov_kbt (isCov_mul hDa hY)
  have kYD := isCov_kbt (isCov_mul hY hD)
  constructor
  · rw [rmul_assoc kD kDa kY, ← rmul_assoc kO kD kDaY, hc, rmul_assoc kD kO' kDaY,
      tr_comm hP hF hD (isCov_mul hO' (isCov_mul hDa hY)), rmul_assoc kO' kDaY kD, rmul_assoc kDa kY kD]
  · rw [← rmul_assoc kY kD kDa, ← rmul_assoc kO kYD kDa,
      tr_comm hP hF (isCov_mul hO (isCov_mul hY hD)) hDa, ← rmul_assoc kDa kO kYD, hc',
      rmul_assoc kO' kDa kYD]

omit [DecidableEq ιP] in
include hP hF in
/-- `Tr(𝒪(∇𝒲)∇*) = Tr 𝒲 - η²Tr(𝒪'𝒲)`. -/
theorem Tr_DWD (hO : M2.IsCov adP adP O) (hO' : M2.IsCov adF adF O') (hD : M2.IsCov adP adF D)
    {W : TKernel ιF ιF} (hW : M2.IsCov adF adF W) (hc : O.mul D = D.mul O')
    (h2' : (D.adj.mul D + (η ^ 2) • TKernel.one).mul O' = TKernel.one) (n : Fin 3) :
    (O.mul ((D.mul W).mul D.adj)).Tr n = W.Tr n - η ^ 2 * (O'.mul W).Tr n := by
  have hDa := isCov_adj hP hF hD
  have kO := isCov_kbt hO
  have kO' := isCov_kbt hO'
  have kD := isCov_kbt hD
  have kDa := isCov_kbt hDa
  have kW := isCov_kbt hW
  have kDW := isCov_kbt (isCov_mul hD hW)
  have kOW := isCov_kbt (isCov_mul hO' hW)
  have k1 : KBt ((TKernel.one : TKernel ιF ιF)).toC := by rw [one_toC]; exact KBt_one
  have kM' := isCov_kbt (isCov_add (isCov_mul hDa hD) (isCov_smul (η ^ 2) (isCov_one (adE := adF))))
  have eDD : D.adj.mul D = (D.adj.mul D + (η ^ 2) • TKernel.one) - (η ^ 2) • TKernel.one := by abel
  rw [← rmul_assoc kO kDW kDa, ← rmul_assoc kO kD kW, hc, tr_comm hP hF
      (isCov_mul (isCov_mul hD hO') hW) hDa, rmul_assoc kD kO' kW,
    ← rmul_assoc kDa kD kOW, eDD, rsub_mul kM' (isCov_kbt (isCov_smul (η ^ 2) (isCov_one (adE := adF)))) kOW,
    Tr_sub, ← rmul_assoc kM' kO' kW, h2', rone_mul kW, rsmul_mul (η ^ 2) k1 kOW, rone_mul kOW, Tr_smul]

include hP hF in
/-- **The trace identity of (e.variation)**: with `∂𝒦 = 𝒳*𝒦 + 𝒦𝒳`, `∂∇ = ∇𝒵 - 𝒳∇`,
`½Tr(𝒪∂□) - Tr(𝒪'∂(∇*∇)) = Tr𝒳 - Tr𝒵 - η²(Tr𝒪𝒳 - Tr𝒪'𝒵)`. -/
theorem variation_trace (hO : M2.IsCov adP adP O) (hO' : M2.IsCov adF adF O') (hK : M2.IsCov adP adP Kk)
    (hD : M2.IsCov adP adF D) {X : TKernel ιP ιP} {Z : TKernel ιF ιF} (hX : M2.IsCov adP adP X)
    (hZ : M2.IsCov adF adF Z) (hKD : Kk.mul D = 0) (hOa : O.adj = O) (hO'a : O'.adj = O')
    (h1 : O.mul (Kk + D.mul D.adj + (η ^ 2) • TKernel.one) = TKernel.one)
    (h2 : (Kk + D.mul D.adj + (η ^ 2) • TKernel.one).mul O = TKernel.one)
    (h1' : O'.mul (D.adj.mul D + (η ^ 2) • TKernel.one) = TKernel.one)
    (h2' : (D.adj.mul D + (η ^ 2) • TKernel.one).mul O' = TKernel.one) (n : Fin 3) :
    1 / 2 * (O.mul ((X.adj.mul Kk + Kk.mul X) + ((D.mul Z - X.mul D).mul D.adj +
        D.mul (D.mul Z - X.mul D).adj))).Tr n -
      (O'.mul ((D.mul Z - X.mul D).adj.mul D + D.adj.mul (D.mul Z - X.mul D))).Tr n =
      X.Tr n - Z.Tr n - η ^ 2 * ((O.mul X).Tr n - (O'.mul Z).Tr n) := by
  have hc := inv_comm hP hF hO hO' hK hD hKD h1 h2'
  have hc' := inv_comm_adj hOa hO'a hc
  have hDa := isCov_adj hP hF hD
  have hXa := isCov_adj hP hP hX
  have hZa := isCov_adj hF hF hZ
  have hI := isCov_one (adE := adP) (ι := ιP)
  have hI' := isCov_one (adE := adF) (ι := ιF)
  have hDD := isCov_mul hD hDa
  have hDaD := isCov_mul hDa hD
  have hM := isCov_add (isCov_add hK hDD) (isCov_smul (η ^ 2) hI)
  have hM' := isCov_add hDaD (isCov_smul (η ^ 2) hI')
  have kO := isCov_kbt hO
  have kO' := isCov_kbt hO'
  have kD := isCov_kbt hD
  have kDa := isCov_kbt hDa
  have kX := isCov_kbt hX
  have kXa := isCov_kbt hXa
  have kZ := isCov_kbt hZ
  have kZa := isCov_kbt hZa
  have kDD := isCov_kbt hDD
  have kDaD := isCov_kbt hDaD
  have kM := isCov_kbt hM
  have kM' := isCov_kbt hM'
  have kI := isCov_kbt hI
  have kI' := isCov_kbt hI'
  have kηI := isCov_kbt (isCov_smul (η ^ 2) hI)
  have kηI' := isCov_kbt (isCov_smul (η ^ 2) hI')
  have kDZ := isCov_kbt (isCov_mul hD hZ)
  have kXD := isCov_kbt (isCov_mul hX hD)
  set M := Kk + D.mul D.adj + (η ^ 2) • TKernel.one with hMdef
  set M' := D.adj.mul D + (η ^ 2) • TKernel.one with hM'def
  have eK : Kk = M - D.mul D.adj - (η ^ 2) • TKernel.one := by rw [hMdef]; abel
  have eDD : D.adj.mul D = M' - (η ^ 2) • TKernel.one := by rw [hM'def]; abel
  have kMDD := isCov_kbt (isCov_sub hM hDD)
  set P := (O'.mul (D.adj.mul (X.mul D))).Tr n
  set Ps := (O'.mul (D.adj.mul (X.adj.mul D))).Tr n
  have T1 : (O.mul (X.adj.mul Kk)).Tr n = X.Tr n - Ps - η ^ 2 * (O.mul X).Tr n := by
    rw [eK, rmul_sub kXa kMDD kηI, rmul_sub kXa kM kDD, rmul_smul (η ^ 2) kXa kI, rmul_one kXa,
      rmul_sub kO (isCov_kbt (isCov_sub (isCov_mul hXa hM) (isCov_mul hXa hDD)))
        (isCov_kbt (isCov_smul (η ^ 2) hXa)),
      rmul_sub kO (isCov_kbt (isCov_mul hXa hM)) (isCov_kbt (isCov_mul hXa hDD)),
      rmul_smul (η ^ 2) kO kXa, Tr_sub, Tr_sub, Tr_smul, (Tr_inv_mul hP hO hM hXa h1 h2 n).1, Tr_adj,
      (Tr_DDY hP hF hO hO' hD hXa hc hc' n).2, Tr_mul_adj hP hO hX hOa]
  have T2 : (O.mul (Kk.mul X)).Tr n = X.Tr n - P - η ^ 2 * (O.mul X).Tr n := by
    rw [eK, rsub_mul kMDD kηI kX, rsub_mul kM kDD kX, rsmul_mul (η ^ 2) kI kX, rone_mul kX,
      rmul_sub kO (isCov_kbt (isCov_sub (isCov_mul hM hX) (isCov_mul hDD hX)))
        (isCov_kbt (isCov_smul (η ^ 2) hX)),
      rmul_sub kO (isCov_kbt (isCov_mul hM hX)) (isCov_kbt (isCov_mul hDD hX)),
      rmul_smul (η ^ 2) kO kX, Tr_sub, Tr_sub, Tr_smul, (Tr_inv_mul hP hO hM hX h1 h2 n).2,
      (Tr_DDY hP hF hO hO' hD hX hc hc' n).1]
  have T3 : (O.mul ((D.mul Z).mul D.adj)).Tr n = Z.Tr n - η ^ 2 * (O'.mul Z).Tr n :=
    Tr_DWD hP hF hO hO' hD hZ hc h2' n
  have T4 : (O.mul ((X.mul D).mul D.adj)).Tr n = P := by
    rw [rmul_assoc kX kD kDa]; exact (Tr_DDY hP hF hO hO' hD hX hc hc' n).2
  have T5 : (O.mul (D.mul (D.mul Z).adj)).Tr n = Z.Tr n - η ^ 2 * (O'.mul Z).Tr n := by
    rw [YMFlow.Lib.SUChart.adj_mul, ← rmul_assoc kD kZa kDa, Tr_DWD hP hF hO hO' hD hZa hc h2' n, Tr_adj,
      Tr_mul_adj hF hO' hZ hO'a]
  have T6 : (O.mul (D.mul (X.mul D).adj)).Tr n = Ps := by
    rw [YMFlow.Lib.SUChart.adj_mul, ← rmul_assoc kD kDa kXa]
    exact (Tr_DDY hP hF hO hO' hD hXa hc hc' n).1
  have T7 : (O'.mul ((D.mul Z).adj.mul D)).Tr n = Z.Tr n - η ^ 2 * (O'.mul Z).Tr n := by
    rw [YMFlow.Lib.SUChart.adj_mul, rmul_assoc kZa kDa kD, eDD, rmul_sub kZa kM' kηI',
      rmul_smul (η ^ 2) kZa kI', rmul_one kZa,
      rmul_sub kO' (isCov_kbt (isCov_mul hZa hM')) (isCov_kbt (isCov_smul (η ^ 2) hZa)),
      rmul_smul (η ^ 2) kO' kZa, Tr_sub, Tr_smul, (Tr_inv_mul hF hO' hM' hZa h1' h2' n).1, Tr_adj,
      Tr_mul_adj hF hO' hZ hO'a]
  have T8 : (O'.mul ((X.mul D).adj.mul D)).Tr n = Ps := by
    rw [YMFlow.Lib.SUChart.adj_mul, rmul_assoc kDa kXa kD]
  have T9 : (O'.mul (D.adj.mul (D.mul Z))).Tr n = Z.Tr n - η ^ 2 * (O'.mul Z).Tr n := by
    rw [← rmul_assoc kDa kD kZ, eDD, rsub_mul kM' kηI' kZ, rsmul_mul (η ^ 2) kI' kZ, rone_mul kZ,
      rmul_sub kO' (isCov_kbt (isCov_mul hM' hZ)) (isCov_kbt (isCov_smul (η ^ 2) hZ)),
      rmul_smul (η ^ 2) kO' kZ, Tr_sub, Tr_smul, (Tr_inv_mul hF hO' hM' hZ h1' h2' n).2]
  have kXaK := isCov_kbt (isCov_mul hXa hK)
  have kKX := isCov_kbt (isCov_mul hK hX)
  have kdD := isCov_kbt (isCov_sub (isCov_mul hD hZ) (isCov_mul hX hD))
  have kdDa := isCov_kbt (isCov_adj hP hF (isCov_sub (isCov_mul hD hZ) (isCov_mul hX hD)))
  have kDZa := isCov_kbt (isCov_adj hP hF (isCov_mul hD hZ))
  have kXDa := isCov_kbt (isCov_adj hP hF (isCov_mul hX hD))
  have kA1 := isCov_kbt (isCov_mul (isCov_mul hD hZ) hDa)
  have kA2 := isCov_kbt (isCov_mul (isCov_mul hX hD) hDa)
  have kA3 := isCov_kbt (isCov_mul hD (isCov_adj hP hF (isCov_mul hD hZ)))
  have kA4 := isCov_kbt (isCov_mul hD (isCov_adj hP hF (isCov_mul hX hD)))
  have kB1 := isCov_kbt (isCov_mul (isCov_adj hP hF (isCov_mul hD hZ)) hD)
  have kB2 := isCov_kbt (isCov_mul (isCov_adj hP hF (isCov_mul hX hD)) hD)
  have kB3 := isCov_kbt (isCov_mul hDa (isCov_mul hD hZ))
  have kB4 := isCov_kbt (isCov_mul hDa (isCov_mul hX hD))
  have L : (O.mul ((X.adj.mul Kk + Kk.mul X) + ((D.mul Z - X.mul D).mul D.adj +
        D.mul (D.mul Z - X.mul D).adj))).Tr n =
      (O.mul (X.adj.mul Kk)).Tr n + (O.mul (Kk.mul X)).Tr n + ((O.mul ((D.mul Z).mul D.adj)).Tr n -
        (O.mul ((X.mul D).mul D.adj)).Tr n + ((O.mul (D.mul (D.mul Z).adj)).Tr n -
        (O.mul (D.mul (X.mul D).adj)).Tr n)) := by
    rw [rsub_mul kDZ kXD kDa, YMFlow.Lib.Misc.adj_sub, rmul_sub kD kDZa kXDa,
      rmul_add kO (isCov_kbt (isCov_add (isCov_mul hXa hK) (isCov_mul hK hX)))
        (isCov_kbt (isCov_add (isCov_sub (isCov_mul (isCov_mul hD hZ) hDa) (isCov_mul (isCov_mul hX hD) hDa))
          (isCov_sub (isCov_mul hD (isCov_adj hP hF (isCov_mul hD hZ)))
            (isCov_mul hD (isCov_adj hP hF (isCov_mul hX hD)))))),
      rmul_add kO kXaK kKX,
      rmul_add kO (isCov_kbt (isCov_sub (isCov_mul (isCov_mul hD hZ) hDa) (isCov_mul (isCov_mul hX hD) hDa)))
        (isCov_kbt (isCov_sub (isCov_mul hD (isCov_adj hP hF (isCov_mul hD hZ)))
          (isCov_mul hD (isCov_adj hP hF (isCov_mul hX hD))))),
      rmul_sub kO kA1 kA2, rmul_sub kO kA3 kA4, Tr_add, Tr_add, Tr_add, Tr_sub, Tr_sub]
  have L' : (O'.mul ((D.mul Z - X.mul D).adj.mul D + D.adj.mul (D.mul Z - X.mul D))).Tr n =
      (O'.mul ((D.mul Z).adj.mul D)).Tr n - (O'.mul ((X.mul D).adj.mul D)).Tr n +
        ((O'.mul (D.adj.mul (D.mul Z))).Tr n - (O'.mul (D.adj.mul (X.mul D))).Tr n) := by
    rw [YMFlow.Lib.Misc.adj_sub, rsub_mul kDZa kXDa kD, rmul_sub kDa kDZ kXD,
      rmul_add kO' (isCov_kbt (isCov_sub (isCov_mul (isCov_adj hP hF (isCov_mul hD hZ)) hD)
          (isCov_mul (isCov_adj hP hF (isCov_mul hX hD)) hD)))
        (isCov_kbt (isCov_sub (isCov_mul hDa (isCov_mul hD hZ)) (isCov_mul hDa (isCov_mul hX hD)))),
      rmul_sub kO' kB1 kB2, rmul_sub kO' kB3 kB4, Tr_add, Tr_sub, Tr_sub]
  rw [L, L', T1, T2, T3, T4, T5, T6, T7, T8, T9]
  ring

end Alg

end YMFlow.M2.Proofs.DetInterp
