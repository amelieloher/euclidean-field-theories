module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Misc.Misc23
public import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.Series.Series06

/-!
# YMFlow.Lib.Misc.Misc25

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.Trace`
- `YMFlow.M2.Proofs.Covariant.Hol`
- `YMFlow.M2.Proofs.Covariant.Symbol`
- `YMFlow.M2.Proofs.Covariant.Resolv`
- `YMFlow.M2.Proofs.Covariant.Moyal`
- `YMFlow.M2.Proofs.Covariant.Smooth`
- `YMFlow.M2.Proofs.Covariant.Part1`
- `YMFlow.M2.Proofs.Covariant.Jfr`
- `YMFlow.M2.Proofs.Covariant.Conj`
- `YMFlow.M2.Proofs.Covariant.P45`
- `YMFlow.M2.Proofs.Covariant.Part0`
- `YMFlow.M2.Proofs.Covariant.Part2`
- `YMFlow.M2.Proofs.Covariant.SpecO`
- `YMFlow.M2.Proofs.Covariant.Dom`
- `YMFlow.M2.Proofs.PertConv.Comp`
- `YMFlow.M2.Proofs.Covariant.InvDecay`
- `YMFlow.M2.Proofs.Covariant.TrS`
- `YMFlow.M2.Proofs.Covariant.InvTI`
- `YMFlow.M2.Proofs.Covariant.Calc`
- `YMFlow.M2.Proofs.Covariant.TrI`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory
variable {ι ι' : Type}

theorem integral_sym {a : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) (i : ι) (l : ι') :
    ∫ k in kbox, YMFlow.Lib.Series.sym a k i l = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * a 0 i l := by
  have hint : ∀ z, Integrable (fun k => a z i l * ewave k z) (volume.restrict kbox) := fun z =>
    (continuous_const.mul (YMFlow.Lib.Misc.continuous_wave z)).integrableOn_Icc
  have hsum : Summable fun z => ∫ k in kbox, ‖a z i l * ewave k z‖ := by
    refine ((ha.summable' i l).mul_left ((volume.restrict kbox).real Set.univ)).congr fun z => ?_
    simp [YMFlow.Lib.Misc.norm_wave, integral_const, smul_eq_mul]
  simp only [YMFlow.Lib.Series.sym]
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [integral_const_mul, YMFlow.Lib.SUChart.integral_wave_box, mul_ite, mul_zero]
  rw [tsum_ite_eq]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}

theorem hol_holo {a : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) : ∃ c : ℝ, 0 < c ∧ ∀ i j,
    DifferentiableOn ℂ (fun w => hol a w i j) (stripS c) := holo_ext ha

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem sym_sub {a b : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (a - b) k = YMFlow.Lib.Series.sym a k - YMFlow.Lib.Series.sym b k := by
  rw [sub_eq_add_neg, sym_add ha hb.neg, show -b = (-1 : ℂ) • b by simp, sym_smul]; simp [sub_eq_add_neg]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem sym_res {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} (hQ : IsCovC A A Q Qz) (z : ℂ)
    (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (fun w => (z • oneZ - Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ) w 0) k = z • (1 : Matrix ι ι ℂ) - YMFlow.Lib.Series.sym (fun w => Q 0 0 w) k := by
  have h1 : YMFlow.Lib.Series.ED fun w => (oneZ (ι := ι)) w 0 := (isCovC_one A).ed 0
  have h2 : YMFlow.Lib.Series.ED fun w => Qz w 0 := hQ.ed 0
  have e : (fun w => (z • oneZ - Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ) w 0) = z • (fun w => (oneZ (ι := ι)) w 0) - fun w => Qz w 0 := rfl
  rw [e, sym_sub (h1.smul z) h2, sym_smul, sym_oneZ, hQ.row0]

theorem res_hyp {Q : TKernelC ι ι} {Qz : Pt ℤ → Fin 3 → Matrix ι ι ℂ} (hQ : IsCovC A A Q Qz) {z : ℂ}
    (hz : Good Q z) : InvHyp (z • TKernelC.one - Q) :=
  (hQ.res z).invHyp fun k => by rw [sym_res hQ]; exact hz k

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem momDeriv_sym {a : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) (j : Dir) :
    momDeriv (YMFlow.Lib.Series.sym a) j = YMFlow.Lib.Series.sym (I • wt j a) := by
  funext k
  ext i l
  simp only [momDeriv, YMFlow.Lib.Series.sym]
  have hu := (ha.wt j).summable' i l
  have hD := hasDerivAt_tsum (u := fun z => ‖wt j a z i l‖) hu
    (g := fun z (s : ℝ) => a z i l * ewave (k + s • Pi.single j 1) z)
    (g' := fun z s => a z i l * ewave (k + s • Pi.single j 1) z * (((z j : ℝ) : ℂ) * I))
    (fun z s => hasDerivAt_wave k j z _ s)
    (fun z s => by
      simp only [YMFlow.Lib.Misc.wt, Matrix.smul_apply, smul_eq_mul, norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one,
        Complex.norm_I]
      rw [mul_comm])
    (y₀ := 0) (by simpa using (ha.summable k i l).of_norm) 0
  rw [hD.deriv]
  refine tsum_congr fun z => ?_
  simp [YMFlow.Lib.Misc.wt]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem sym_wt {a : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) (j : Dir) :
    YMFlow.Lib.Series.sym (wt j a) = (-I) • momDeriv (YMFlow.Lib.Series.sym a) j := by
  rw [momDeriv_sym ha]
  funext k
  rw [Pi.smul_apply, sym_smul, smul_smul]
  simp

theorem sym_wt2 {a : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) (j l : Dir) :
    YMFlow.Lib.Series.sym (wt l (wt j a)) = -momDeriv (momDeriv (YMFlow.Lib.Series.sym a) j) l := by
  rw [momDeriv_sym ha, momDeriv_sym ((ha.wt j).smul I), wt_smul]
  funext k
  rw [Pi.neg_apply, sym_smul, sym_smul, smul_smul]
  simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
  {A'' : Matrix ι'' ι'' ℂ} {K : TKernelC ι ι'} {L : TKernelC ι' ι''}
  {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ}

theorem coef1 (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz) :
    (fun z => kz0 A (M2.cmul K L) z 1) = fun z =>
      (1 : ℂ) • conv (fun u => Kz u 0) (fun u => Lz u 1) z +
      ((1 : ℂ) • conv (fun u => Kz u 1) (fun u => Lz u 0) z +
      ((1 / 2 : ℂ) • conv (fun u => A * wt 0 (fun u => Kz u 0) u) (wt 1 fun u => Lz u 0) z +
      (-(1 / 2) : ℂ) • conv (fun u => A * wt 1 (fun u => Kz u 0) u) (wt 0 fun u => Lz u 0) z)) := by
  funext z
  rw [kz0_cmul hK hL, tsum_congr fun u => expand1 (A := A) (Kz u) (Lz (z - u)) u (z - u)]
  have a3 := ((hK.ed 0).wt 0).mul_left A
  have b3 := (hL.ed 0).wt 1
  have a4 := ((hK.ed 0).wt 1).mul_left A
  have b4 := (hL.ed 0).wt 0
  exact (tsum_cons (hK.ed 0) (hL.ed 1) 1 z (summable_cons (hK.ed 1) (hL.ed 0) 1 z
    (summable_cons a3 b3 _ z (summable_one a4 b4 _ z)))).trans (congrArg _
    ((tsum_cons (hK.ed 1) (hL.ed 0) 1 z (summable_cons a3 b3 _ z (summable_one a4 b4 _ z))).trans
    (congrArg _ ((tsum_cons a3 b3 _ z (summable_one a4 b4 _ z)).trans
    (congrArg _ (tsum_one a4 b4 _ z))))))

theorem coef2 (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz) :
    (fun z => kz0 A (M2.cmul K L) z 2) = fun z =>
      (1 : ℂ) • conv (fun u => Kz u 0) (fun u => Lz u 2) z +
      ((1 : ℂ) • conv (fun u => Kz u 1) (fun u => Lz u 1) z +
      ((1 : ℂ) • conv (fun u => Kz u 2) (fun u => Lz u 0) z +
      ((1 / 2 : ℂ) • conv (fun u => A * wt 0 (fun u => Kz u 0) u) (wt 1 fun u => Lz u 1) z +
      ((-(1 / 2) : ℂ) • conv (fun u => A * wt 1 (fun u => Kz u 0) u) (wt 0 fun u => Lz u 1) z +
      ((1 / 2 : ℂ) • conv (fun u => A * wt 0 (fun u => Kz u 1) u) (wt 1 fun u => Lz u 0) z +
      ((-(1 / 2) : ℂ) • conv (fun u => A * wt 1 (fun u => Kz u 1) u) (wt 0 fun u => Lz u 0) z +
      ((1 / 8 : ℂ) • conv (fun u => A * (A * wt 0 (wt 0 fun u => Kz u 0) u)) (wt 1 (wt 1 fun u => Lz u 0)) z +
      ((1 / 8 : ℂ) • conv (fun u => A * (A * wt 1 (wt 1 fun u => Kz u 0) u)) (wt 0 (wt 0 fun u => Lz u 0)) z +
      ((-(1 / 4) : ℂ) • conv (fun u => A * (A * wt 1 (wt 0 fun u => Kz u 0) u)) (wt 1 (wt 0 fun u => Lz u 0)) z))))))))) := by
  funext z
  rw [kz0_cmul hK hL, tsum_congr fun u => expand2 (A := A) (Kz u) (Lz (z - u)) u (z - u)]
  have a0 := (hK.ed 0)
  have b0 := (hL.ed 2)
  have a1 := (hK.ed 1)
  have b1 := (hL.ed 1)
  have a2 := (hK.ed 2)
  have b2 := (hL.ed 0)
  have a3 := (((hK.ed 0).wt 0).mul_left A)
  have b3 := ((hL.ed 1).wt 1)
  have a4 := (((hK.ed 0).wt 1).mul_left A)
  have b4 := ((hL.ed 1).wt 0)
  have a5 := (((hK.ed 1).wt 0).mul_left A)
  have b5 := ((hL.ed 0).wt 1)
  have a6 := (((hK.ed 1).wt 1).mul_left A)
  have b6 := ((hL.ed 0).wt 0)
  have a7 := ((((hK.ed 0).wt 0).wt 0).mul_left A |>.mul_left A)
  have b7 := (((hL.ed 0).wt 1).wt 1)
  have a8 := ((((hK.ed 0).wt 1).wt 1).mul_left A |>.mul_left A)
  have b8 := (((hL.ed 0).wt 0).wt 0)
  have a9 := ((((hK.ed 0).wt 0).wt 1).mul_left A |>.mul_left A)
  have b9 := (((hL.ed 0).wt 0).wt 1)
  exact ((tsum_cons a0 b0 _ z (summable_cons a1 b1 _ z (summable_cons a2 b2 _ z (summable_cons a3 b3 _ z (summable_cons a4 b4 _ z (summable_cons a5 b5 _ z (summable_cons a6 b6 _ z (summable_cons a7 b7 _ z (summable_cons a8 b8 _ z (summable_one a9 b9 _ z)))))))))).trans (congrArg _ ((tsum_cons a1 b1 _ z (summable_cons a2 b2 _ z (summable_cons a3 b3 _ z (summable_cons a4 b4 _ z (summable_cons a5 b5 _ z (summable_cons a6 b6 _ z (summable_cons a7 b7 _ z (summable_cons a8 b8 _ z (summable_one a9 b9 _ z))))))))).trans (congrArg _ ((tsum_cons a2 b2 _ z (summable_cons a3 b3 _ z (summable_cons a4 b4 _ z (summable_cons a5 b5 _ z (summable_cons a6 b6 _ z (summable_cons a7 b7 _ z (summable_cons a8 b8 _ z (summable_one a9 b9 _ z)))))))).trans (congrArg _ ((tsum_cons a3 b3 _ z (summable_cons a4 b4 _ z (summable_cons a5 b5 _ z (summable_cons a6 b6 _ z (summable_cons a7 b7 _ z (summable_cons a8 b8 _ z (summable_one a9 b9 _ z))))))).trans (congrArg _ ((tsum_cons a4 b4 _ z (summable_cons a5 b5 _ z (summable_cons a6 b6 _ z (summable_cons a7 b7 _ z (summable_cons a8 b8 _ z (summable_one a9 b9 _ z)))))).trans (congrArg _ ((tsum_cons a5 b5 _ z (summable_cons a6 b6 _ z (summable_cons a7 b7 _ z (summable_cons a8 b8 _ z (summable_one a9 b9 _ z))))).trans (congrArg _ ((tsum_cons a6 b6 _ z (summable_cons a7 b7 _ z (summable_cons a8 b8 _ z (summable_one a9 b9 _ z)))).trans (congrArg _ ((tsum_cons a7 b7 _ z (summable_cons a8 b8 _ z (summable_one a9 b9 _ z))).trans (congrArg _ ((tsum_cons a8 b8 _ z (summable_one a9 b9 _ z)).trans (congrArg _ (tsum_one a9 b9 _ z)))))))))))))))))))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type}

theorem hasFDerivAt_sym {a : Pt ℤ → Matrix ι ι' ℂ} (ha : YMFlow.Lib.Series.ED a) (i : ι) (l : ι') (x : Dir → ℝ) :
    HasFDerivAt (fun x => YMFlow.Lib.Series.sym a x i l) (∑ j, YMFlow.Lib.Series.sym (I • wt j a) x i l • projC j) x := by
  have hu : Summable fun z => ∑ j, ‖wt j a z i l‖ :=
    summable_sum fun j _ => (ha.wt j).summable' i l
  have hD := hasFDerivAt_tsum hu (f := fun z x => a z i l * ewave x z)
    (f' := fun z x => a z i l • (ewave x z • mz z))
    (fun z x => (hasFDerivAt_ewave x z).const_mul (a z i l))
    (fun z x => by
      rw [norm_smul, norm_smul, YMFlow.Lib.Misc.norm_wave, one_mul]
      refine (mul_le_mul_of_nonneg_left (norm_mz_le z) (norm_nonneg _)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [wt, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring)
    (x₀ := 0) (by simpa using (ha.summable 0 i l).of_norm) x
  refine hD.congr_fderiv ?_
  have hs : ∀ j, Summable fun z => (I • wt j a) z i l * ewave x z := fun j =>
    (((ha.wt j).smul I).summable x i l).of_norm
  simp only [YMFlow.Lib.Series.sym]
  rw [Finset.sum_congr rfl fun j _ => ((hs j).tsum_smul_const (projC j)).symm,
    ← Summable.tsum_finsetSum fun j _ => (hs j).smul_const (projC j)]
  · refine tsum_congr fun z => ?_
    simp only [mz, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [wt, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι']

theorem sym_cons {a : Pt ℤ → Matrix ι ι' ℂ} {b : Pt ℤ → Matrix ι' ι'' ℂ} (ha : YMFlow.Lib.Series.ED a) (hb : YMFlow.Lib.Series.ED b)
    (c : ℂ) {G : Pt ℤ → Matrix ι ι'' ℂ} (hG : YMFlow.Lib.Series.ED G) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (fun z => c • conv a b z + G z) k = c • (YMFlow.Lib.Series.sym a k * YMFlow.Lib.Series.sym b k) + YMFlow.Lib.Series.sym G k := by
  rw [show (fun z => c • conv a b z + G z) = c • conv a b + G from rfl,
    sym_add ((ha.conv hb).smul c) hG, sym_smul, sym_conv ha hb]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
  {A'' : Matrix ι'' ι'' ℂ} {K : TKernelC ι ι'} {L : TKernelC ι' ι''}
  {Kz : Pt ℤ → Fin 3 → Matrix ι ι' ℂ} {Lz : Pt ℤ → Fin 3 → Matrix ι' ι'' ℂ}

theorem sym_coef1 (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (fun z => kz0 A (M2.cmul K L) z 1) k =
      YMFlow.Lib.Series.sym (fun u => Kz u 0) k * YMFlow.Lib.Series.sym (fun u => Lz u 1) k +
      YMFlow.Lib.Series.sym (fun u => Kz u 1) k * YMFlow.Lib.Series.sym (fun u => Lz u 0) k +
      (-(1 / 2) : ℂ) • (A * (momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 0) 0 k * momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 0) 1 k -
        momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 0) 1 k * momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 0) 0 k)) := by
  have a3 := ((hK.ed 0).wt 0).mul_left A
  have b3 := (hL.ed 0).wt 1
  have a4 := ((hK.ed 0).wt 1).mul_left A
  have b4 := (hL.ed 0).wt 0
  rw [coef1 hK hL, sym_cons (hK.ed 0) (hL.ed 1) _ ((hK.ed 1).cons (hL.ed 0) _ (a3.cons b3 _ (a4.one b4 _))),
    sym_cons (hK.ed 1) (hL.ed 0) _ (a3.cons b3 _ (a4.one b4 _)), sym_cons a3 b3 _ (a4.one b4 _),
    sym_one a4 b4, sym_mul_left A ((hK.ed 0).wt 0), sym_mul_left A ((hK.ed 0).wt 1),
    sym_wt (hK.ed 0), sym_wt (hK.ed 0), sym_wt (hL.ed 0), sym_wt (hL.ed 0)]
  simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_mul_neg, I_mul_I,
    one_smul, Matrix.mul_sub, Matrix.mul_assoc]
  module

theorem sym_coef2 (hK : IsCovC A A' K Kz) (hL : IsCovC A' A'' L Lz) (k : Dir → ℝ) :
    YMFlow.Lib.Series.sym (fun z => kz0 A (M2.cmul K L) z 2) k =
      YMFlow.Lib.Series.sym (fun u => Kz u 0) k * YMFlow.Lib.Series.sym (fun u => Lz u 2) k +
      YMFlow.Lib.Series.sym (fun u => Kz u 1) k * YMFlow.Lib.Series.sym (fun u => Lz u 1) k +
      YMFlow.Lib.Series.sym (fun u => Kz u 2) k * YMFlow.Lib.Series.sym (fun u => Lz u 0) k +
      (-(1 / 2) : ℂ) • (A * (momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 0) 0 k * momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 1) 1 k -
        momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 0) 1 k * momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 1) 0 k)) +
      (-(1 / 2) : ℂ) • (A * (momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 1) 0 k * momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 0) 1 k -
        momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 1) 1 k * momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 0) 0 k)) +
      (1 / 8 : ℂ) • (A * (A *
        (momDeriv (momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 0) 0) 0 k * momDeriv (momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 0) 1) 1 k +
          momDeriv (momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 0) 1) 1 k * momDeriv (momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 0) 0) 0 k -
          2 • (momDeriv (momDeriv (YMFlow.Lib.Series.sym fun u => Kz u 0) 0) 1 k *
            momDeriv (momDeriv (YMFlow.Lib.Series.sym fun u => Lz u 0) 0) 1 k)))) := by
  have a0 := (hK.ed 0)
  have b0 := (hL.ed 2)
  have a1 := (hK.ed 1)
  have b1 := (hL.ed 1)
  have a2 := (hK.ed 2)
  have b2 := (hL.ed 0)
  have a3 := (((hK.ed 0).wt 0).mul_left A)
  have b3 := ((hL.ed 1).wt 1)
  have a4 := (((hK.ed 0).wt 1).mul_left A)
  have b4 := ((hL.ed 1).wt 0)
  have a5 := (((hK.ed 1).wt 0).mul_left A)
  have b5 := ((hL.ed 0).wt 1)
  have a6 := (((hK.ed 1).wt 1).mul_left A)
  have b6 := ((hL.ed 0).wt 0)
  have a7 := ((((hK.ed 0).wt 0).wt 0).mul_left A |>.mul_left A)
  have b7 := (((hL.ed 0).wt 1).wt 1)
  have a8 := ((((hK.ed 0).wt 1).wt 1).mul_left A |>.mul_left A)
  have b8 := (((hL.ed 0).wt 0).wt 0)
  have a9 := ((((hK.ed 0).wt 0).wt 1).mul_left A |>.mul_left A)
  have b9 := (((hL.ed 0).wt 0).wt 1)
  rw [coef2 hK hL, sym_cons a0 b0 _ (a1.cons b1 _ (a2.cons b2 _ (a3.cons b3 _ (a4.cons b4 _ (a5.cons b5 _ (a6.cons b6 _ (a7.cons b7 _ (a8.cons b8 _ (a9.one b9 _))))))))),
    sym_cons a1 b1 _ (a2.cons b2 _ (a3.cons b3 _ (a4.cons b4 _ (a5.cons b5 _ (a6.cons b6 _ (a7.cons b7 _ (a8.cons b8 _ (a9.one b9 _)))))))),
    sym_cons a2 b2 _ (a3.cons b3 _ (a4.cons b4 _ (a5.cons b5 _ (a6.cons b6 _ (a7.cons b7 _ (a8.cons b8 _ (a9.one b9 _))))))),
    sym_cons a3 b3 _ (a4.cons b4 _ (a5.cons b5 _ (a6.cons b6 _ (a7.cons b7 _ (a8.cons b8 _ (a9.one b9 _)))))),
    sym_cons a4 b4 _ (a5.cons b5 _ (a6.cons b6 _ (a7.cons b7 _ (a8.cons b8 _ (a9.one b9 _))))),
    sym_cons a5 b5 _ (a6.cons b6 _ (a7.cons b7 _ (a8.cons b8 _ (a9.one b9 _)))),
    sym_cons a6 b6 _ (a7.cons b7 _ (a8.cons b8 _ (a9.one b9 _))),
    sym_cons a7 b7 _ (a8.cons b8 _ (a9.one b9 _)),
    sym_cons a8 b8 _ (a9.one b9 _),
    sym_one a9 b9]
  simp only [sym_mul_left A (((hK.ed 0).wt _).wt _), sym_mul_left A ((((hK.ed 0).wt _).wt _).mul_left A),
    sym_mul_left A ((hK.ed 0).wt _), sym_mul_left A ((hK.ed 1).wt _),
    sym_wt2 (hK.ed 0), sym_wt2 (hL.ed 0), sym_wt (hK.ed 0), sym_wt (hK.ed 1), sym_wt (hL.ed 0),
    sym_wt (hL.ed 1)]
  simp only [Pi.smul_apply, Pi.neg_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_mul_neg,
    I_mul_I, one_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg]
  module

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
  {adE'' : Matrix ι'' ι'' ℝ}

theorem prod_symbol {O : TKernel ι ι'} {O' : TKernel ι' ι''} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    {Oz' : Pt ℤ → Fin 3 → Matrix ι' ι'' ℝ} {Pz : Pt ℤ → Fin 3 → Matrix ι ι'' ℝ}
    (h : O.IsCovariantWith adE adE' Oz) (h' : O'.IsCovariantWith adE' adE'' Oz')
    (hP : (O.mul O').IsCovariantWith adE adE'' Pz) (k : Dir → ℝ) :
    tSymbol Pz 0 k = tSymbol Oz 0 k * tSymbol Oz' 0 k ∧
    tSymbol Pz 1 k = tSymbol Oz 0 k * tSymbol Oz' 1 k + tSymbol Oz 1 k * tSymbol Oz' 0 k +
      moyal1 adE (tSymbol Oz 0) (tSymbol Oz' 0) k ∧
    tSymbol Pz 2 k = tSymbol Oz 0 k * tSymbol Oz' 2 k + tSymbol Oz 1 k * tSymbol Oz' 1 k +
      tSymbol Oz 2 k * tSymbol Oz' 0 k + moyal1 adE (tSymbol Oz 0) (tSymbol Oz' 1) k +
      moyal1 adE (tSymbol Oz 1) (tSymbol Oz' 0) k + moyal2 adE (tSymbol Oz 0) (tSymbol Oz' 0) k := by
  have hK := cov_toC h
  have hL := cov_toC h'
  refine ⟨?_, ?_, ?_⟩
  · rw [tSymbol_eq, prod_coef h h' hP]; exact sym_coef0 hK hL k
  · rw [tSymbol_eq, prod_coef h h' hP]; exact sym_coef1 hK hL k
  · rw [tSymbol_eq, prod_coef h h' hP]; exact sym_coef2 hK hL k

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem part1 : _root_.YMFlow.M2.Covariant.Part1 := by
  intro ι ι' ι'' _ _ _ adE adE' adE'' hA hA' _ O O' Oz Oz' h h'
  exact ⟨⟨_, cov_mul_real h h'⟩, ⟨_, cov_adj_real hA hA' h⟩,
    fun Pz hP n k => adj_symbol hA hA' h hP n k, fun Pz hP k => prod_symbol h h' hP k⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

omit [Fintype ι''] in
theorem sym_mul_one [DecidableEq ι] {A : TKernel ι ι'} {B : TKernel ι' ι}
    {Az : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {Bz : Pt ℤ → Fin 3 → Matrix ι' ι ℝ}
    (hA : A.IsCovariantWith adE adE' Az) (hB : B.IsCovariantWith adE' adE Bz) (h : A.mul B = TKernel.one)
    (k : Dir → ℝ) : tSymbol Az 0 k * tSymbol Bz 0 k = 1 := by
  have hP := cov_mul_real hA hB
  rw [← (prod_symbol hA hB hP k).1]
  have e := coef_unique hP (by rw [h]; exact cov_one adE)
  rw [e, tSymbol_oneZr]

omit [Fintype ι''] in
/-- `𝒜𝒜*` is self-adjoint with positive definite symbols. -/
theorem pos_AA [DecidableEq ι] (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE') {A : TKernel ι ι'}
    {B : TKernel ι' ι} {Az : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {Bz : Pt ℤ → Fin 3 → Matrix ι' ι ℝ}
    (hAc : A.IsCovariantWith adE adE' Az) (hBc : B.IsCovariantWith adE' adE Bz) (h : A.mul B = TKernel.one) :
    (A.mul A.adj).adj = A.mul A.adj ∧
      ∀ Oz, (A.mul A.adj).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef := by
  refine ⟨by rw [YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj], fun Oz hO k => ?_⟩
  have hP := cov_adj_real hA hA' hAc
  rw [(prod_symbol hAc hP hO k).1, adj_symbol hA hA' hAc hP 0 k]
  exact Matrix.PosDef.mul_conjTranspose_self _ (vecMul_inj (sym_mul_one hAc hBc h k))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
variable [DecidableEq ι] [DecidableEq ι'] (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
  {A : TKernel ι ι'} {B : TKernel ι' ι} {V W : TKernel ι' ι'}

include hA hA' in
omit [DecidableEq ι'] in
theorem pos_conj (hAc : M2.IsCov adE adE' A) (hBc : M2.IsCov adE' adE B) (h1 : A.mul B = TKernel.one)
    (hV : M2.IsCov adE' adE' V) (hVa : V.adj = V)
    (hVp : ∀ Oz, V.IsCovariantWith adE' adE' Oz → ∀ k, (tSymbol Oz 0 k).PosDef) :
    (A.mul (V.mul A.adj)).adj = A.mul (V.mul A.adj) ∧
      ∀ Oz, (A.mul (V.mul A.adj)).IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef := by
  obtain ⟨Az, hAz⟩ := hAc
  obtain ⟨Bz, hBz⟩ := hBc
  obtain ⟨Vz, hVz⟩ := hV
  have hAa := cov_adj_real hA hA' hAz
  refine ⟨?_, fun Oz hO k => ?_⟩
  · rw [YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj, hVa, rmul_assoc (kbt_of_cov hAz) (kbt_of_cov hVz) (kbt_of_cov hAa)]
  · have hVA := cov_mul_real hVz hAa
    rw [(prod_symbol hAz hVA hO k).1, (prod_symbol hVz hAa hVA k).1, adj_symbol hA hA' hAz hAa 0 k,
      ← Matrix.mul_assoc]
    exact Matrix.PosDef.mul_mul_conjTranspose_same (hVp Vz hVz k) (vecMul_inj (sym_mul_one hAz hBz h1 k))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder

/-- `𝒜𝒜*` is positive (as `IsPosCov`) for `𝒜` with a covariant inverse. -/
theorem posCov_AA {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
    {A : TKernel ι ι'} (hAc : M2.IsCov adE adE' A) (hinv : M2.HasCovInv adE adE' A) :
    M2.IsPosCov adE (A.mul A.adj) := by
  obtain ⟨B, hBc, h1, -⟩ := hinv
  have hp := pos_AA hA hA' hAc.choose_spec hBc.choose_spec h1
  have hc := cov_mul_real hAc.choose_spec (cov_adj_real hA hA' hAc.choose_spec)
  exact ⟨_, hc, hp.1, hp.2 _ hc⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type}

theorem contDiff_sym (m : ℕ) : ∀ {a : Pt ℤ → Matrix ι ι' ℂ}, YMFlow.Lib.Series.ED a → ∀ (i : ι) (l : ι'),
    ContDiff ℝ m fun x => YMFlow.Lib.Series.sym a x i l := by
  induction m with
  | zero => exact fun ha i l => contDiff_zero.2 (YMFlow.Lib.Series.continuous_sym ha i l)
  | succ m ih =>
    intro a ha i l
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => ∑ j, YMFlow.Lib.Series.sym (I • wt j a) x i l • projC j, ?_,
      hasFDerivAt_sym ha i l⟩
    exact ContDiff.sum fun j _ => (ih ((ha.wt j).smul I) i l).smul contDiff_const

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem cov_regular [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} (h : O.IsCovariantWith adE adE' Oz) :
    (∀ n, (O n).IsKernel) ∧ ∀ n : Fin 3,
      (∀ (i : ι) (j : ι') (m : ℕ), ContDiff ℝ m fun k => tSymbol Oz n k i j) ∧
      ∃ (s : ℝ) (H : (Dir → ℂ) → Matrix ι ι' ℂ), 0 < s ∧
        (∀ i j, DifferentiableOn ℂ (fun k => H k i j) (stripS s)) ∧ ∀ k, H (realK k) = tSymbol Oz n k := by
  refine ⟨fun n => (KB_toC_iff _).2 (kbt_of_cov h n), fun n => ⟨fun i j m => ?_, ?_⟩⟩
  · exact contDiff_sym m ((cov_toC h).ed n) i j
  · obtain ⟨s, hs, hH⟩ := holo_ext ((cov_toC h).ed n)
    refine ⟨s, fun k i l => ∑' z, cC (Oz z n) i l * Complex.exp (nz z k), hs, hH, fun k => ?_⟩
    ext i l
    simp only [realK_ewave]
    rfl

theorem part0 : _root_.YMFlow.M2.Covariant.Part0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ hO hO' hO'' => mul_assoc_real hO hO' hO'',
    fun _ _ _ _ _ _ _ _ h => cov_regular h⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory
variable {ι ι' : Type}

theorem integral_trace [Fintype ι] {a : Pt ℤ → Matrix ι ι ℂ} (ha : YMFlow.Lib.Series.ED a) :
    ∫ k in kbox, (YMFlow.Lib.Series.sym a k).trace = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * (a 0).trace := by
  simp only [Matrix.trace, Matrix.diag]
  have hI : ∀ i, Integrable (fun k => YMFlow.Lib.Series.sym a k i i) (volume.restrict kbox) := fun i =>
    (YMFlow.Lib.Series.continuous_sym ha i i).integrableOn_Icc
  rw [integral_finsetSum _ fun i _ => hI i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => integral_sym ha i i

theorem integrable_trace_sym [Fintype ι] {a : Pt ℤ → Matrix ι ι ℂ} (ha : YMFlow.Lib.Series.ED a) :
    Integrable (fun k => (YMFlow.Lib.Series.sym a k).trace) (volume.restrict kbox) := by
  have : Continuous fun k => (YMFlow.Lib.Series.sym a k).trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuous_finsetSum _ fun i _ => YMFlow.Lib.Series.continuous_sym ha i i
  exact this.integrableOn_Icc

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}

/-- `Tr(𝒪𝒪') = ∫ Σ_{a+b=n} tr(𝒪̂_a 𝒪̂'_b) dk/(2π)⁴`. -/
theorem trace_mul_integral {O : TKernel ι ι'} {O' : TKernel ι' ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    {Oz' : Pt ℤ → Fin 3 → Matrix ι' ι ℝ} (h : O.IsCovariantWith adE adE' Oz)
    (h' : O'.IsCovariantWith adE' adE Oz') (n : Fin 3) :
    (((O.mul O').Tr n : ℝ) : ℂ) = ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) *
      ∫ k in kbox, ∑ a : Fin 3, ∑ b : Fin 3,
        if (a : ℕ) + b = n then (tSymbol Oz a k * tSymbol Oz' b k).trace else 0 := by
  have hK := cov_toC h
  have hL := cov_toC h'
  have hI : ∀ a b : Fin 3, Integrable (fun k => (tSymbol Oz a k * tSymbol Oz' b k).trace)
      (volume.restrict kbox) := fun a b => by
    simp only [tSymbol_eq, ← sym_conv (hK.ed a) (hL.ed b)]
    exact integrable_trace_sym ((hK.ed a).conv (hL.ed b))
  have hI2 : ∀ a b : Fin 3, Integrable (fun k => if (a : ℕ) + b = n then
      (tSymbol Oz a k * tSymbol Oz' b k).trace else 0) (volume.restrict kbox) := fun a b => by
    split_ifs
    · exact hI a b
    · exact integrable_zero _ _ _
  rw [trace_mul_eq h h', integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI2 a b,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hI2 a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [tSymbol_eq, ← sym_conv (hK.ed a) (hL.ed b)]
    rw [integral_trace ((hK.ed a).conv (hL.ed b)), cast_inv_mul]
  · simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex MeasureTheory
variable {ι ι' : Type}

theorem part2 : _root_.YMFlow.M2.Covariant.Part2 := by
  refine ⟨fun ι _ adE _ O Oz h n => ⟨fun y => ?_, ?_⟩,
    fun ι ι' _ _ adE adE' _ _ O O' Oz Oz' h h' n => ⟨?_, trace_mul_integral h h' n⟩⟩
  · rw [TKernel.Tr, diag_eq h n y, diag_eq h n 0]
  · rw [tSymbol_eq, integral_trace ((cov_toC h).ed n), cast_inv_mul, TKernel.Tr, diag_eq h n 0,
      trace_cC]
  · have e1 := trace_mul_integral h h' n
    have e2 := trace_mul_integral h' h n
    have e3 : ∀ k, (∑ a : Fin 3, ∑ b : Fin 3,
        if (a : ℕ) + b = n then (tSymbol Oz a k * tSymbol Oz' b k).trace else 0) =
        ∑ a : Fin 3, ∑ b : Fin 3,
        if (a : ℕ) + b = n then (tSymbol Oz' a k * tSymbol Oz b k).trace else 0 := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [add_comm, Matrix.trace_mul_comm]
    simp_rw [e3] at e1
    exact_mod_cast e1.trans e2.symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {O : TKernel ι ι} (hed : YMFlow.Lib.Series.ED fun w => O.toC 0 0 w) (hpd : ∀ k, (msym O k).PosDef)

include hed in
omit [DecidableEq ι] in
theorem bddHi : BddAbove (range fun k => frobC (msym O k)) :=
  bdd_frob (YMFlow.Lib.Series.continuous_sym hed) (sym_period_box _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

omit [Fintype ι''] in
/-- Cyclicity of the trace (`Part2`). -/
theorem tr_comm (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE') {X : TKernel ι ι'}
    {Y : TKernel ι' ι} (hX : M2.IsCov adE adE' X) (hY : M2.IsCov adE' adE Y) (n : Fin 3) :
    (X.mul Y).Tr n = (Y.mul X).Tr n :=
  (part2.2 ι ι' adE adE' hA hA' X Y _ _ hX.choose_spec hY.choose_spec n).1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}
variable [DecidableEq ι] [DecidableEq ι'] (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
  {A A' : TKernel ι ι'} {B : TKernel ι' ι}

include hA hA' in
omit [Fintype ι''] [DecidableEq ι] in
theorem tr_AA (hAc : M2.IsCov adE adE' A) (hA'c : M2.IsCov adE adE' A') (hBc : M2.IsCov adE' adE B)
    (h2 : B.mul A = TKernel.one) (n : Fin 3) :
    1 / 2 * ((B.adj.mul B).mul (A'.mul A.adj + A.mul A'.adj)).Tr n = (B.mul A').Tr n := by
  have hAa := isCov_adj hA hA' hAc
  have hA'a := isCov_adj hA hA' hA'c
  have hBa := isCov_adj hA' hA hBc
  have kA := isCov_kbt hAc
  have kA' := isCov_kbt hA'c
  have kB := isCov_kbt hBc
  have kAa := isCov_kbt hAa
  have kA'a := isCov_kbt hA'a
  have kBa := isCov_kbt hBa
  have T1 : ((B.adj.mul B).mul (A'.mul A.adj)).Tr n = (B.mul A').Tr n := by
    rw [rmul_assoc kBa kB (isCov_kbt (isCov_mul hA'c hAa)),
      tr_comm hA hA' hBa (isCov_mul hBc (isCov_mul hA'c hAa)),
      ← rmul_assoc kB kA' kAa, rmul_assoc (isCov_kbt (isCov_mul hBc hA'c)) kAa kBa, ← YMFlow.Lib.SUChart.adj_mul, h2, adj_one,
      rmul_one (isCov_kbt (isCov_mul hBc hA'c))]
  have T2 : ((B.adj.mul B).mul (A.mul A'.adj)).Tr n = (B.mul A').Tr n := by
    rw [rmul_assoc kBa kB (isCov_kbt (isCov_mul hAc hA'a)), ← rmul_assoc kB kA kA'a, h2, rone_mul kA'a,
      ← YMFlow.Lib.SUChart.adj_mul, Tr_adj, tr_comm hA hA' hA'c hBc]
  rw [rmul_add (isCov_kbt (isCov_mul hBa hBc)) (isCov_kbt (isCov_mul hA'c hAa))
    (isCov_kbt (isCov_mul hAc hA'a)), Tr_add, T1, T2]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
variable [DecidableEq ι] [DecidableEq ι'] (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
  {A : TKernel ι ι'} {B : TKernel ι' ι} {V W : TKernel ι' ι'}

include hA hA' in
omit [DecidableEq ι] in
theorem tr_conj (hAc : M2.IsCov adE adE' A) (hBc : M2.IsCov adE' adE B) (h2 : B.mul A = TKernel.one)
    {VI : TKernel ι' ι'} (hVI : M2.IsCov adE' adE' VI) (hW : M2.IsCov adE' adE' W) (n : Fin 3) :
    ((B.adj.mul (VI.mul B)).mul (A.mul (W.mul A.adj))).Tr n = (VI.mul W).Tr n := by
  have hAa := isCov_adj hA hA' hAc
  have hBa := isCov_adj hA' hA hBc
  have kA := isCov_kbt hAc
  have kB := isCov_kbt hBc
  have kAa := isCov_kbt hAa
  have kBa := isCov_kbt hBa
  have kVI := isCov_kbt hVI
  have kW := isCov_kbt hW
  have kWA := isCov_kbt (isCov_mul hW hAa)
  have kAWA := isCov_kbt (isCov_mul hAc (isCov_mul hW hAa))
  have kVB := isCov_kbt (isCov_mul hVI hBc)
  rw [rmul_assoc kBa kVB kAWA, tr_comm hA hA' hBa (isCov_mul (isCov_mul hVI hBc)
      (isCov_mul hAc (isCov_mul hW hAa))),
    rmul_assoc kVI kB kAWA, ← rmul_assoc kB kA kWA, h2, rone_mul kWA, rmul_assoc kVI kWA kBa,
    rmul_assoc kW kAa kBa, ← YMFlow.Lib.SUChart.adj_mul, h2, adj_one, rmul_one kW]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory

/-- The Fourier sums of a covariant `t`-kernel converge absolutely; its symbols are integrable (11:111). -/
theorem dom4 : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ)
    (O : TKernel ι ι') (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ), O.IsCovariantWith adE adE' Oz →
      ∀ (n : Fin 3) (i : ι) (j : ι'),
      (∀ k : Dir → ℝ, (Summable fun z => ‖((Oz z n i j : ℝ) : ℂ) * ewave k z‖) ∧
        Summable fun z => ‖O.toC n 0 z i j * ewave k z‖) ∧
      IntegrableOn (fun k => tSymbol Oz n k i j) kbox := by
  intro ι ι' _ _ adE adE' O Oz h n i j
  obtain ⟨c, C, hc, hb⟩ := h.2.1
  obtain ⟨c', C', p, hc', -, hb'⟩ := kbt_of_cov h n
  refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
  · refine Summable.of_nonneg_of_le (fun z => norm_nonneg _) (fun z => ?_)
      ((YMFlow.Lib.Series.summable_exp_pt hc).mul_left C)
    rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hb z n i j
  · have hs := (YMFlow.Lib.Series.summable_row hc' 0 0).mul_left (C' * (1 + (pdist (0 : Pt ℤ) 0 : ℝ)) ^ p)
    simp only [pow_zero, one_mul] at hs
    refine Summable.of_nonneg_of_le (fun z => norm_nonneg _) (fun z => ?_) hs
    rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one]
    exact hb' 0 z i j
  · rw [tSymbol_eq]
    exact (YMFlow.Lib.Series.continuous_sym ((cov_toC h).ed n) i j).integrableOn_Icc

/-- The products of symbols of `Part2` are integrable (11:128-132). -/
theorem dom5 : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (adE : Matrix ι ι ℝ) (adE' : Matrix ι' ι' ℝ)
    (O : TKernel ι ι') (O' : TKernel ι' ι) (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ)
    (Oz' : Pt ℤ → Fin 3 → Matrix ι' ι ℝ), O.IsCovariantWith adE adE' Oz → O'.IsCovariantWith adE' adE Oz' →
      ∀ a b : Fin 3, IntegrableOn (fun k => (tSymbol Oz a k * tSymbol Oz' b k).trace) kbox := by
  intro ι ι' _ _ adE adE' O O' Oz Oz' h h' a b
  simp only [tSymbol_eq, ← sym_conv ((cov_toC h).ed a) ((cov_toC h').ed b)]
  exact integrable_trace_sym (((cov_toC h).ed a).conv ((cov_toC h').ed b))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

theorem pull_sub {J : Kern} {l : ℕ} {F G : Form N l} (hF : M2.ScalingAll.AbsConv J F)
    (hG : M2.ScalingAll.AbsConv J G) : YMFlow.M2.formPullK J (F - G) = YMFlow.M2.formPullK J F - YMFlow.M2.formPullK J G := by
  funext fs
  show ∑' es, (∏ s, J (es s) (fs s)) • (F es - G es) = ∑' es, (∏ s, J (es s) (fs s)) • F es -
    ∑' es, (∏ s, J (es s) (fs s)) • G es
  rw [← (YMFlow.Lib.Series.summable_pull hF fs).tsum_sub (YMFlow.Lib.Series.summable_pull hG fs)]
  exact tsum_congr fun es => smul_sub _ _ _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem differentiableAt_inv_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix ι ι ℂ} {x : E} (h : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) x)
    (hd : (M x).det ≠ 0) (i j : ι) : DifferentiableAt ℂ (fun w => (M w)⁻¹ i j) x := by
  simp only [YMFlow.Lib.Series.inv_entry]
  exact ((differentiableAt_det h).inv hd).mul (differentiableAt_adj h i j)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_contOn {P : Type} [TopologicalSpace P] {s : Set P} {F : P → Matrix ι ι ℂ}
    (hF : ∀ i j, ContinuousOn (fun q => F q i j) s) (hu : ∀ q ∈ s, IsUnit (F q)) (i j : ι) :
    ContinuousOn (fun q => (F q)⁻¹ i j) s := by
  have hc : ContinuousOn F s := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hF i j
  simp only [YMFlow.Lib.Series.inv_entry]
  exact ((continuous_id.matrix_det.comp_continuousOn hc).inv₀ fun q hq =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (hu q hq)).ne_zero).mul
    (((continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)).comp_continuousOn hc)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory
variable {ι ι' : Type}
variable [Fintype ι] [DecidableEq ι]

/-- `a * b = δ`. -/
theorem conv_icoef {a : Pt ℤ → Matrix ι ι ℂ} (ha : YMFlow.Lib.Series.ED a) (hS : ∀ k, IsUnit (YMFlow.Lib.Series.sym a k))
    (hb : YMFlow.Lib.Series.ED (icoef (YMFlow.Lib.Series.sym a))) (z : Pt ℤ) :
    conv a (icoef (YMFlow.Lib.Series.sym a)) z = if z = 0 then 1 else 0 := by
  ext i j
  rw [conv_apply ha hb]
  have hF : ∀ l, Continuous fun k => (YMFlow.Lib.Series.sym a k)⁻¹ l j * star (ewave k z) := fun l =>
    (YMFlow.Lib.Series.continuous_inv_sym ha hS l j).mul (YMFlow.Lib.SUChart.continuous_star_wave z)
  have h1 : ∀ l, ∑' u, a u i l * icoef (YMFlow.Lib.Series.sym a) (z - u) l j =
      ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * ∫ k in kbox, YMFlow.Lib.Series.sym a k i l * ((YMFlow.Lib.Series.sym a k)⁻¹ l j * star (ewave k z)) := by
    intro l
    have e : ∀ u, a u i l * icoef (YMFlow.Lib.Series.sym a) (z - u) l j = ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) *
        (a u i l * ∫ k in kbox, ((YMFlow.Lib.Series.sym a k)⁻¹ l j * star (ewave k z)) * ewave k u) := by
      intro u
      simp only [icoef]
      simp_rw [YMFlow.Lib.SUChart.star_ewave_sub, ← mul_assoc]
      ring
    simp_rw [e]
    rw [tsum_mul_left, YMFlow.Lib.Series.tsum_pair ha (hF l) i l]
  simp_rw [h1, ← Finset.mul_sum]
  have hI : ∀ l, Integrable (fun k => YMFlow.Lib.Series.sym a k i l * ((YMFlow.Lib.Series.sym a k)⁻¹ l j * star (ewave k z)))
      (volume.restrict kbox) := fun l => ((YMFlow.Lib.Series.continuous_sym ha i l).mul (hF l)).integrableOn_Icc
  rw [← integral_finsetSum _ fun l _ => hI l]
  have e2 : ∀ k, ∑ l, YMFlow.Lib.Series.sym a k i l * ((YMFlow.Lib.Series.sym a k)⁻¹ l j * star (ewave k z)) =
      (1 : Matrix ι ι ℂ) i j * star (ewave k z) := by
    intro k
    rw [← Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hS k)), Matrix.mul_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e2]
  rw [integral_const_mul, YMFlow.Lib.SUChart.integral_star_wave]
  exact icoef_final z i j _ rfl

/-- `b * a = δ`. -/
theorem icoef_conv {a : Pt ℤ → Matrix ι ι ℂ} (ha : YMFlow.Lib.Series.ED a) (hS : ∀ k, IsUnit (YMFlow.Lib.Series.sym a k))
    (hb : YMFlow.Lib.Series.ED (icoef (YMFlow.Lib.Series.sym a))) (z : Pt ℤ) :
    conv (icoef (YMFlow.Lib.Series.sym a)) a z = if z = 0 then 1 else 0 := by
  ext i j
  rw [conv_apply hb ha]
  have hF : ∀ l, Continuous fun k => (YMFlow.Lib.Series.sym a k)⁻¹ i l * star (ewave k z) := fun l =>
    (YMFlow.Lib.Series.continuous_inv_sym ha hS i l).mul (YMFlow.Lib.SUChart.continuous_star_wave z)
  have h1 : ∀ l, ∑' u, icoef (YMFlow.Lib.Series.sym a) u i l * a (z - u) l j =
      ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * ∫ k in kbox, YMFlow.Lib.Series.sym a k l j * ((YMFlow.Lib.Series.sym a k)⁻¹ i l * star (ewave k z)) := by
    intro l
    rw [← (Equiv.subLeft z).tsum_eq]
    have e : ∀ v, icoef (YMFlow.Lib.Series.sym a) ((Equiv.subLeft z) v) i l * a (z - (Equiv.subLeft z) v) l j =
        ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) *
        (a v l j * ∫ k in kbox, ((YMFlow.Lib.Series.sym a k)⁻¹ i l * star (ewave k z)) * ewave k v) := by
      intro v
      simp only [icoef, Equiv.subLeft_apply, sub_sub_cancel]
      simp_rw [YMFlow.Lib.SUChart.star_ewave_sub, ← mul_assoc]
      ring
    simp_rw [e]
    rw [tsum_mul_left, YMFlow.Lib.Series.tsum_pair ha (hF l) l j]
  simp_rw [h1, ← Finset.mul_sum]
  have hI : ∀ l, Integrable (fun k => YMFlow.Lib.Series.sym a k l j * ((YMFlow.Lib.Series.sym a k)⁻¹ i l * star (ewave k z)))
      (volume.restrict kbox) := fun l => ((YMFlow.Lib.Series.continuous_sym ha l j).mul (hF l)).integrableOn_Icc
  rw [← integral_finsetSum _ fun l _ => hI l]
  have e2 : ∀ k, ∑ l, YMFlow.Lib.Series.sym a k l j * ((YMFlow.Lib.Series.sym a k)⁻¹ i l * star (ewave k z)) =
      (1 : Matrix ι ι ℂ) i j * star (ewave k z) := by
    intro k
    rw [← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hS k)), Matrix.mul_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e2]
  rw [integral_const_mul, YMFlow.Lib.SUChart.integral_star_wave]
  exact icoef_final z i j _ rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {O : TKernel ι ι} (hed : YMFlow.Lib.Series.ED fun w => O.toC 0 0 w) (hpd : ∀ k, (msym O k).PosDef)

include hed hpd in
theorem bddLo : BddAbove (range fun k => frobC (msym O k)⁻¹) := by
  refine bdd_frob (YMFlow.Lib.Series.continuous_inv_sym hed fun k => (hpd k).isUnit) fun k => ?_
  obtain ⟨k', hk', e⟩ := sym_period_box (fun w => O.toC 0 0 w) k
  exact ⟨k', hk', by simp only [msym] at e ⊢; rw [e]⟩

include hed hpd in
theorem eig_mem (k : Dir → ℝ) (l : ι) :
    O.specLo ≤ (hpd k).1.eigenvalues l ∧ (hpd k).1.eigenvalues l ≤ O.specHi := by
  have hp := (hpd k).eigenvalues_pos
  constructor
  · have h1 := inv_eig_le_frob (hpd k).1 hp l
    have h2 : frobC (msym O k)⁻¹ ≤ ⨆ k, frobC (msym O k)⁻¹ := le_ciSup (bddLo hed hpd) k
    have h3 := (inv_pos.2 (hp l)).trans_le (h1.trans h2)
    unfold TKernel.specLo
    simp only [symbol0_eq]
    calc (⨆ k, frobC (msym O k)⁻¹)⁻¹ ≤ ((hpd k).1.eigenvalues l)⁻¹⁻¹ :=
          inv_anti₀ (inv_pos.2 (hp l)) (h1.trans h2)
      _ = _ := inv_inv _
  · have h1 := (le_abs_self _).trans (eig_le_frob (hpd k).1 l)
    exact h1.trans (le_ciSup (bddHi hed) k)

include hed hpd in
theorem specLo_pos [Nonempty ι] : 0 < O.specLo := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  have hp := (hpd 0).eigenvalues_pos l
  have h1 := inv_eig_le_frob (hpd 0).1 (hpd 0).eigenvalues_pos l
  have h2 : frobC (msym O 0)⁻¹ ≤ ⨆ k, frobC (msym O k)⁻¹ := le_ciSup (bddLo hed hpd) 0
  unfold TKernel.specLo
  simp only [symbol0_eq]
  exact inv_pos.2 ((inv_pos.2 hp).trans_le (h1.trans h2))

include hed hpd in
theorem specLo_le_specHi : O.specLo ≤ O.specHi := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨l⟩⟩
  · simp [TKernel.specLo, TKernel.specHi, frobC_empty]
  · exact (eig_mem hed hpd 0 l).1.trans (eig_mem hed hpd 0 l).2

include hed hpd in
theorem good_of_off {z : ℂ} (hz : ∀ x ∈ Icc O.specLo O.specHi, (x : ℂ) ≠ z) : Good O.toC z := fun k =>
  herm_isUnit_sub (hpd k).1 fun l e => hz _ (eig_mem hed hpd k l) e.symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

include hcov hpd' in
theorem good_goodR : ∀ z ∈ goodR O.specLo O.specHi, Good O.toC z := fun _ hz =>
  good_of_off (ed_row hcov) (pd_msym hcov hpd') (mem_goodR.1 hz).2

include hcov hpd' in
theorem around0 [Nonempty ι] : Around O.specLo O.specHi O.contourC O.contourR :=
  default_around (specLo_pos (ed_row hcov) (pd_msym hcov hpd'))
    (specLo_le_specHi (ed_row hcov) (pd_msym hcov hpd'))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι]
variable [DecidableEq ι]
variable {adE : Matrix ι ι ℝ} {O : TKernel ι ι} {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
  (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)

include hcov hpd' in
theorem holoC_congr [Nonempty ι] {f g : ℂ → ℂ} (h : ∀ z : ℂ, 0 < z.re → f z = g z) :
    O.holoC f = O.holoC g := by
  have hA := around0 hcov hpd'
  rw [holoC_eq, holoC_eq, holoQ_eq', holoQ_eq']
  funext n y y' i j
  refine circleIntegral.integral_congr hA.1 fun z hz => ?_
  simp only [h z (hA.re_pos (mem_sphere.1 hz).le)]

end YMFlow.Lib.Misc
