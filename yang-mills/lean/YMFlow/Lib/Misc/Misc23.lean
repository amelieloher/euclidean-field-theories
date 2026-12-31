module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Series.Series01

/-!
# YMFlow.Lib.Misc.Misc23

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.Real`
- `YMFlow.M2.Proofs.Covariant.Part1`
- `YMFlow.M2.Proofs.Covariant.Part0`
- `YMFlow.M2.Proofs.Covariant.TAlg`
- `YMFlow.M2.Proofs.Covariant.TInvCov`
- `YMFlow.M2.Proofs.Covariant.MagT`
- `YMFlow.M2.Proofs.Covariant.RInv`
- `YMFlow.M2.Proofs.Covariant.CovInv`
- `YMFlow.M2.Proofs.Covariant.Unif`
- `YMFlow.M2.Proofs.Covariant.Resolv`
- `YMFlow.M2.Proofs.Covariant.ResolvU`
- `YMFlow.M2.Proofs.Covariant.Swap`
- `YMFlow.M2.Proofs.Covariant.HoloM`
- `YMFlow.M2.Proofs.Covariant.TrE`
- `YMFlow.M2.Proofs.Covariant.RAlg`
- `YMFlow.M2.Proofs.Covariant.PFam`
- `YMFlow.M2.Proofs.Covariant.PFam2`
- `YMFlow.M2.Proofs.Covariant.Jfr`
- `YMFlow.M2.Proofs.Covariant.Blk`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι'']

/-- Products of real covariant `t`-kernels. -/
theorem cov_mul_real {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}
    {O : TKernel ι ι'} {O' : TKernel ι' ι''} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    {Oz' : Pt ℤ → Fin 3 → Matrix ι' ι'' ℝ} (h : O.IsCovariantWith adE adE' Oz)
    (h' : O'.IsCovariantWith adE' adE'' Oz') :
    (O.mul O').IsCovariantWith adE adE'' (fun z n => cre (kz0 (cC adE) (O.mul O').toC z n)) := by
  have := cov_re (isCovC_cmul (cov_toC h) (cov_toC h'))
  rw [← toC_mul (kbt_of_cov h) (kbt_of_cov h'), re_toC] at this
  exact this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}
variable [Fintype ι] [Fintype ι'] [Fintype ι''] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
  {adE'' : Matrix ι'' ι'' ℝ}

theorem prod_coef {O : TKernel ι ι'} {O' : TKernel ι' ι''} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    {Oz' : Pt ℤ → Fin 3 → Matrix ι' ι'' ℝ} {Pz : Pt ℤ → Fin 3 → Matrix ι ι'' ℝ}
    (h : O.IsCovariantWith adE adE' Oz) (h' : O'.IsCovariantWith adE' adE'' Oz')
    (hP : (O.mul O').IsCovariantWith adE adE'' Pz) (n : Fin 3) :
    (fun z => cC (Pz z n)) = fun z => kz0 (cC adE) (M2.cmul O.toC O'.toC) z n := by
  funext z
  have := congrFun ((cov_toC hP).kz_eq z) n
  rw [toC_mul (kbt_of_cov h) (kbt_of_cov h')] at this
  exact this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}
variable [Fintype ι']

theorem comp_add_left {K K' : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hK' : KB K') (hL : KB L) :
    (K + K').comp L = K.comp L + K'.comp L := by
  funext y y''
  simp only [KernelC.comp, Pi.add_apply, Matrix.add_mul]
  exact (comp_summable_mat hK hL y y'').tsum_add (comp_summable_mat hK' hL y y'')

theorem comp_add_right {K : KernelC ι ι'} {L L' : KernelC ι' ι''} (hK : KB K) (hL : KB L) (hL' : KB L') :
    K.comp (L + L') = K.comp L + K.comp L' := by
  funext y y''
  simp only [KernelC.comp, Pi.add_apply, Matrix.mul_add]
  exact (comp_summable_mat hK hL y y'').tsum_add (comp_summable_mat hK hL' y y'')

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}

theorem cmul_assoc [Fintype ι'] [Fintype ι''] {K : TKernelC ι ι'} {L : TKernelC ι' ι''}
    {M : TKernelC ι'' κ} (hK : KBt K) (hL : KBt L) (hM : KBt M) :
    M2.cmul (M2.cmul K L) M = M2.cmul K (M2.cmul L M) := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_
  · rw [cmul_0, cmul_0, cmul_0, cmul_0, comp_assoc (hK 0) (hL 0) (hM 0)]
  · simp only [cmul_0, cmul_1]
    rw [comp_add_left (KB_comp (hK 0) (hL 1)) (KB_comp (hK 1) (hL 0)) (hM 0),
      comp_add_right (hK 0) (KB_comp (hL 0) (hM 1)) (KB_comp (hL 1) (hM 0)),
      comp_assoc (hK 0) (hL 0) (hM 1), comp_assoc (hK 0) (hL 1) (hM 0), comp_assoc (hK 1) (hL 0) (hM 0)]
    abel
  · simp only [cmul_0, cmul_1, cmul_2]
    rw [comp_add_left (KB_comp (hK 0) (hL 1)) (KB_comp (hK 1) (hL 0)) (hM 1),
      comp_add_left (KB_add (KB_comp (hK 0) (hL 2)) (KB_comp (hK 1) (hL 1))) (KB_comp (hK 2) (hL 0)) (hM 0),
      comp_add_left (KB_comp (hK 0) (hL 2)) (KB_comp (hK 1) (hL 1)) (hM 0),
      comp_add_right (hK 0) (KB_add (KB_comp (hL 0) (hM 2)) (KB_comp (hL 1) (hM 1))) (KB_comp (hL 2) (hM 0)),
      comp_add_right (hK 0) (KB_comp (hL 0) (hM 2)) (KB_comp (hL 1) (hM 1)),
      comp_add_right (hK 1) (KB_comp (hL 0) (hM 1)) (KB_comp (hL 1) (hM 0)),
      comp_assoc (hK 0) (hL 0) (hM 2), comp_assoc (hK 0) (hL 1) (hM 1), comp_assoc (hK 1) (hL 0) (hM 1),
      comp_assoc (hK 0) (hL 2) (hM 0), comp_assoc (hK 1) (hL 1) (hM 0), comp_assoc (hK 2) (hL 0) (hM 0)]
    abel

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}
variable [Fintype ι']

theorem comp_sub_right {K : KernelC ι ι'} {L L' : KernelC ι' ι''} (hK : KB K) (hL : KB L) (hL' : KB L') :
    K.comp (L - L') = K.comp L - K.comp L' := by
  funext y y''
  simp only [KernelC.comp, Pi.sub_apply, Matrix.mul_sub]
  exact (comp_summable_mat hK hL y y'').tsum_sub (comp_summable_mat hK hL' y y'')

theorem comp_sub_left {K K' : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hK' : KB K') (hL : KB L) :
    (K - K').comp L = K.comp L - K'.comp L := by
  funext y y''
  simp only [KernelC.comp, Pi.sub_apply, Matrix.sub_mul]
  exact (comp_summable_mat hK hL y y'').tsum_sub (comp_summable_mat hK' hL y y'')

theorem comp_neg_right {K : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hL : KB L) :
    K.comp (-L) = -K.comp L := by
  rw [← zero_sub, comp_sub_right hK KB_zero hL, ← zero_sub]
  congr 1
  funext y y''; simp [KernelC.comp]

theorem comp_neg_left {K : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hL : KB L) :
    (-K).comp L = -K.comp L := by
  rw [← zero_sub, comp_sub_left KB_zero hK hL, ← zero_sub]
  congr 1
  funext y y''; simp [KernelC.comp]

theorem cmul_sub_right {K : TKernelC ι ι'} {L L' : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L)
    (hL' : KBt L') : M2.cmul K (L - L') = M2.cmul K L - M2.cmul K L' := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_ <;> simp only [cmul_0, cmul_1, cmul_2, Pi.sub_apply]
  · rw [comp_sub_right (hK 0) (hL 0) (hL' 0)]
  · rw [comp_sub_right (hK 0) (hL 1) (hL' 1), comp_sub_right (hK 1) (hL 0) (hL' 0)]; abel
  · rw [comp_sub_right (hK 0) (hL 2) (hL' 2), comp_sub_right (hK 1) (hL 1) (hL' 1),
      comp_sub_right (hK 2) (hL 0) (hL' 0)]; abel

theorem cmul_sub_left {K K' : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hK' : KBt K')
    (hL : KBt L) : M2.cmul (K - K') L = M2.cmul K L - M2.cmul K' L := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_ <;> simp only [cmul_0, cmul_1, cmul_2, Pi.sub_apply]
  · rw [comp_sub_left (hK 0) (hK' 0) (hL 0)]
  · rw [comp_sub_left (hK 0) (hK' 0) (hL 1), comp_sub_left (hK 1) (hK' 1) (hL 0)]; abel
  · rw [comp_sub_left (hK 0) (hK' 0) (hL 2), comp_sub_left (hK 1) (hK' 1) (hL 1),
      comp_sub_left (hK 2) (hK' 2) (hL 0)]; abel

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' κ : Type}
variable [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

theorem inv_unique {O : TKernelC ι ι'} {B B' : TKernelC ι' ι} (hO : KBt O) (hB : KBt B)
    (hB' : KBt B') (h1 : M2.cmul B O = TKernelC.one) (h2 : M2.cmul O B' = TKernelC.one) : B = B' :=
  calc B = M2.cmul B TKernelC.one := (cmul_one B).symm
    _ = M2.cmul B (M2.cmul O B') := by rw [h2]
    _ = M2.cmul (M2.cmul B O) B' := (cmul_assoc hB hO hB').symm
    _ = M2.cmul TKernelC.one B' := by rw [h1]
    _ = B' := one_cmul B'

omit [DecidableEq ι] in
theorem eq_zero_of_cmul {O : TKernelC ι ι'} {B : TKernelC ι' ι} {D : TKernelC ι' κ} (hO : KBt O)
    (hB : KBt B) (hD : KBt D) (h1 : M2.cmul B O = TKernelC.one) (h : M2.cmul O D = 0) : D = 0 :=
  calc D = M2.cmul TKernelC.one D := (one_cmul D).symm
    _ = M2.cmul (M2.cmul B O) D := by rw [h1]
    _ = M2.cmul B (M2.cmul O D) := cmul_assoc hB hO hD
    _ = 0 := by rw [h, cmul_zero_right]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' ι'' : Type}

theorem cmul_lmul_left [Fintype ι] [Fintype ι'] (A : Matrix ι ι ℂ) {K : TKernelC ι ι'}
    {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L) :
    M2.cmul (lmulT A K) L = lmulT A (M2.cmul K L) := by
  funext n y y''
  simp only [M2.cmul, lmulT, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [KernelC.comp]
    rw [mul_tsum A (comp_summable_mat (hK a) (hL b) y y'')]
    exact tsum_congr fun u => Matrix.mul_assoc _ _ _
  · rw [Matrix.mul_zero]

theorem cmul_rmul_right [Fintype ι'] [Fintype ι''] (A : Matrix ι'' ι'' ℂ) {K : TKernelC ι ι'}
    {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L) :
    M2.cmul K (rmulT A L) = rmulT A (M2.cmul K L) := by
  funext n y y''
  simp only [M2.cmul, rmulT, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [KernelC.comp]
    rw [tsum_mul A (comp_summable_mat (hK a) (hL b) y y'')]
    simp only [Matrix.mul_assoc, rmulT]
  · rw [Matrix.zero_mul]

theorem KBt_magT [Fintype ι] {K : TKernelC ι ι'} (A : Matrix ι ι ℂ) (hK : KBt K) (a : Pt ℤ) :
    KBt (magT A a K) := by
  obtain ⟨c, C, p, hc, hC, hb⟩ := hK.uniform
  intro n
  set Ra : ℝ := 1 + pdist a 0
  have hRa : 1 ≤ Ra := by have := YMFlow.Lib.Series.pdist_nonneg' a 0; simp only [Ra]; linarith
  refine ⟨c / 2, (1 + mb A) ^ 2 * C * Ra ^ (p + 2) * YMFlow.Lib.Series.powA 2 c, p, by positivity,
    by have := mb_nonneg A; have := YMFlow.Lib.Series.powA_nonneg 2 hc; positivity, fun y y' i j => ?_⟩
  have hY : (0 : ℝ) ≤ 1 + pdist y 0 := by positivity
  have hd : (0 : ℝ) ≤ pdist y y' := YMFlow.Lib.Series.pdist_nonneg' _ _
  have hya : 1 + (pdist (y + a) 0 : ℝ) ≤ (1 + pdist y 0) * Ra := by
    have := YMFlow.Lib.Series.one_add_le_mul y (y + a)
    rwa [YMFlow.Lib.Series.pdist_eq_sub y (y + a), add_sub_cancel_left] at this
  have hP : ∀ m k l, ‖K m (y + a) (y' + a) k l‖ ≤
      C * ((1 + pdist y 0) * Ra) ^ p * Real.exp (-(c * pdist y y')) := by
    intro m k l
    refine (hb m (y + a) (y' + a) k l).trans ?_
    rw [YMFlow.Lib.Series.pdist_add_right]
    gcongr
  have hm : 1 + ‖(-(mr a y y' : ℂ))‖ ≤ Ra * (1 + pdist y y') := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, mr, abs_mul]
    have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist a 0
    have h2 : |(y' 1 : ℝ) - (y 1 : ℝ)| ≤ pdist y y' := by
      have := YMFlow.Lib.LatticeSym.abs_le_pdist (y' - y) 1
      rw [← YMFlow.Lib.Series.pdist_eq_sub] at this
      simpa using this
    have := YMFlow.Lib.Series.pdist_nonneg' a 0
    simp only [Ra]
    nlinarith [abs_nonneg (a 0 : ℝ), abs_nonneg ((y' 1 : ℝ) - (y 1 : ℝ))]
  have e1 := texp_entry_le (-(mr a y y' : ℂ)) A (fun m => K m (y + a) (y' + a)) (by positivity) hP n i j
  have e3 := YMFlow.Lib.Series.pow_exp_le 2 hc hd
  simp only [magT]
  calc ‖texp (-(mr a y y' : ℂ)) A (fun m => K m (y + a) (y' + a)) n i j‖
      ≤ (1 + ‖(-(mr a y y' : ℂ))‖) ^ 2 * (1 + mb A) ^ 2 *
        (C * ((1 + pdist y 0) * Ra) ^ p * Real.exp (-(c * pdist y y'))) := e1
    _ ≤ (Ra * (1 + pdist y y')) ^ 2 * (1 + mb A) ^ 2 *
        (C * ((1 + pdist y 0) * Ra) ^ p * Real.exp (-(c * pdist y y'))) := by
        have := mb_nonneg A; gcongr
    _ = (1 + mb A) ^ 2 * C * Ra ^ (p + 2) * (1 + (pdist y 0 : ℝ)) ^ p *
        ((1 + pdist y y') ^ 2 * Real.exp (-(c * pdist y y'))) := by simp only [mul_pow, pow_add]; ring
    _ ≤ (1 + mb A) ^ 2 * C * Ra ^ (p + 2) * (1 + (pdist y 0 : ℝ)) ^ p *
        (YMFlow.Lib.Series.powA 2 c * Real.exp (-(c / 2 * pdist y y'))) := by
        have := mb_nonneg A; gcongr
    _ = _ := by ring

theorem magT_cmul [Fintype ι] [Fintype ι'] {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ}
    {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L) (hIK : Intw A A' K) (a : Pt ℤ) :
    magT A a (M2.cmul K L) = M2.cmul (magT A a K) (magT A' a L) := by
  funext n y y''
  rw [cmul_apply (KBt_magT A hK a) (KBt_magT A' hL a)]
  have e1 : ∀ u, tprod (fun m => magT A a K m y u) (fun m => magT A' a L m u y'') n =
      texp (-(mr a y y'' : ℂ)) A
        (tprod (fun m => K m (y + a) (u + a)) (fun m => L m (u + a) (y'' + a))) n :=
    fun u => congrFun (term_magT hIK a y u y'') n
  simp_rw [e1]
  have hs : ∀ m, Summable fun u =>
      tprod (fun m => K m (y + a) (u + a)) (fun m => L m (u + a) (y'' + a)) m := by
    intro m
    have h := (Equiv.addRight a).summable_iff.mpr (summable_tprod hK hL (y + a) (y'' + a) m)
    exact h
  rw [texp_tsum _ A _ hs]
  show texp _ A (fun m => M2.cmul K L m (y + a) (y'' + a)) n = _
  congr 2
  funext m
  rw [cmul_apply hK hL, ← (Equiv.addRight a).tsum_eq]
  rfl

theorem conj_comp [Fintype ι'] {K : KernelC ι ι'} {L : KernelC ι' ι''} (hK : KB K) (hL : KB L) :
    (conjK K).comp (conjK L) = conjK (K.comp L) := by
  funext y y''
  ext i k
  rw [comp_apply (KB_conj hK) (KB_conj hL)]
  simp only [conjK, Matrix.map_apply]
  rw [comp_apply hK hL, Complex.conj_tsum]
  simp [map_sum, map_mul]

theorem conjT_cmul [Fintype ι'] {K : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L) :
    conjT (M2.cmul K L) = M2.cmul (conjT K) (conjT L) := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_
  · simp only [conjT, cmul_0, conj_comp (hK 0) (hL 0)]
  · simp only [conjT, cmul_1, conj_comp (hK 0) (hL 1), conj_comp (hK 1) (hL 0), conjK_add]
  · simp only [conjT, cmul_2, conj_comp (hK 0) (hL 2), conj_comp (hK 1) (hL 1),
      conj_comp (hK 2) (hL 0), conjK_add]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

theorem rmul_one {κ κ' : Type} [Fintype κ'] [DecidableEq κ'] {O : TKernel κ κ'} (h : KBt O.toC) :
    O.mul TKernel.one = O :=
  toC_injective (by rw [toC_mul h (by rw [one_toC]; exact KBt_one), one_toC, cmul_one])

theorem rone_mul {κ κ' : Type} [Fintype κ] [DecidableEq κ] {O : TKernel κ κ'} (h : KBt O.toC) :
    TKernel.one.mul O = O :=
  toC_injective (by rw [toC_mul (by rw [one_toC]; exact KBt_one) h, one_toC, one_cmul])

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.KBq

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

/-- The bound of a composition with explicit constants. -/
theorem comp [Fintype ι'] {c C1 C2 : ℝ} {p1 p2 : ℕ} {K : KernelC ι ι'} {L : KernelC ι' ι''}
    (hc : 0 < c) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hK : KBq c C1 p1 K) (hL : KBq c C2 p2 L) :
    KBq (c / 2) (compC (Fintype.card ι') c C1 C2 p2) (p1 + p2) (K.comp L) := by
  have hKB := hK.kb hc hC1
  have hLB := hL.kb hc hC2
  intro y y'' i k
  rw [comp_apply hKB hLB]
  have hb : ∀ j u, ‖K y u i j * L u y'' j k‖ ≤ C1 * C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) *
      Real.exp (-(c / 2 * pdist y y'')) *
      ((1 + (pdist y u : ℝ)) ^ p2 * Real.exp (-(c / 2 * pdist y u))) :=
    fun j u => term_le hc hC1 hC2 (hK y u i j) (hL u y'' j k)
  have hrow := YMFlow.Lib.Series.summable_row (c := c / 2) (by positivity) p2 y
  have hj : ∀ j : ι', Summable fun u => K y u i j * L u y'' j k :=
    fun j => comp_summable hKB hLB y y'' i j k
  have e : ∑' u, ∑ j, K y u i j * L u y'' j k = ∑ j, ∑' u, K y u i j * L u y'' j k :=
    Summable.tsum_finsetSum fun j _ => hj j
  rw [e]
  calc ‖∑ j, ∑' u, K y u i j * L u y'' j k‖ ≤ ∑ j : ι', ‖∑' u, K y u i j * L u y'' j k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : ι', C1 * C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) *
        Real.exp (-(c / 2 * pdist y y'')) * YMFlow.Lib.Series.sumS p2 (c / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (norm_tsum_le_tsum_norm (comp_summable_norm hKB hLB y y'' i j k)).trans ?_
        rw [← YMFlow.Lib.Series.tsum_row p2 (c / 2) y, ← tsum_mul_left]
        exact Summable.tsum_le_tsum (fun u => hb j u) (comp_summable_norm hKB hLB y y'' i j k)
          (hrow.mul_left _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, compC]; ring

end YMFlow.Lib.Misc.KBq

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology
variable {ι ι' ι'' : Type}

/-- The entries of a composition converge when the factors converge entrywise with uniform bounds. -/
theorem tendsto_comp_apply [Fintype ι'] {α : Type} {l : Filter α} {K : α → KernelC ι ι'}
    {L : α → KernelC ι' ι''} {K0 : KernelC ι ι'} {L0 : KernelC ι' ι''} {c C1 C2 : ℝ} {p1 p2 : ℕ}
    (hc : 0 < c) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hK : ∀ᶠ t in l, KBq c C1 p1 (K t)) (hL : ∀ᶠ t in l, KBq c C2 p2 (L t))
    (hK0 : KBq c C1 p1 K0) (hL0 : KBq c C2 p2 L0)
    (hKt : ∀ y y' i j, Tendsto (fun t => K t y y' i j) l (𝓝 (K0 y y' i j)))
    (hLt : ∀ y y' i j, Tendsto (fun t => L t y y' i j) l (𝓝 (L0 y y' i j)))
    (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    Tendsto (fun t => (K t).comp (L t) y y'' i k) l (𝓝 (K0.comp L0 y y'' i k)) := by
  have e : ∀ᶠ t in l, ∑' u, ∑ j, K t y u i j * L t u y'' j k = (K t).comp (L t) y y'' i k := by
    filter_upwards [hK, hL] with t h1 h2
    exact (comp_apply (h1.kb hc hC1) (h2.kb hc hC2) y y'' i k).symm
  rw [comp_apply (hK0.kb hc hC1) (hL0.kb hc hC2)]
  refine Tendsto.congr' e ?_
  have hrow := YMFlow.Lib.Series.summable_row (c := c / 2) (by positivity) p2 y
  refine tendsto_tsum_of_dominated_convergence (bound := fun u => ∑ _j : ι',
    C1 * C2 * (1 + (pdist y 0 : ℝ)) ^ (p1 + p2) * Real.exp (-(c / 2 * pdist y y'')) *
      ((1 + (pdist y u : ℝ)) ^ p2 * Real.exp (-(c / 2 * pdist y u)))) ?_ ?_ ?_
  · exact summable_sum fun j _ => hrow.mul_left _
  · intro u
    exact tendsto_finsetSum _ fun j _ => (hKt y u i j).mul (hLt u y'' j k)
  · filter_upwards [hK, hL] with t h1 h2
    intro u
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact term_le hc hC1 hC2 (h1 y u i j) (h2 u y'' j k)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.KBqt

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι']

theorem cmul {c C1 C2 : ℝ} {p1 p2 : ℕ} {K : TKernelC ι ι'} {L : TKernelC ι' ι''}
    (hc : 0 < c) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hK : KBqt c C1 p1 K) (hL : KBqt c C2 p2 L) :
    KBqt (c / 2) (3 * compC (Fintype.card ι') c C1 C2 p2) (p1 + p2) (M2.cmul K L) := by
  have h0 := compC_nonneg (Fintype.card ι') c p2 hC1 hC2
  have t := fun a b => (hK a).comp hc hC1 hC2 (hL b)
  intro n
  fin_cases n
  · rw [show ((⟨0, by omega⟩ : Fin 3)) = 0 from rfl, cmul_0]
    exact (t 0 0).mono h0 le_rfl (by linarith) le_rfl
  · rw [show ((⟨1, by omega⟩ : Fin 3)) = 1 from rfl, cmul_1]
    exact ((t 0 1).add (t 1 0)).mono (by linarith) le_rfl (by linarith) le_rfl
  · rw [show ((⟨2, by omega⟩ : Fin 3)) = 2 from rfl, cmul_2]
    exact (((t 0 2).add (t 1 1)).add (t 2 0)).mono (by linarith) le_rfl (by linarith) le_rfl

end YMFlow.Lib.Misc.KBqt

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι']

theorem tendsto_cmul_apply {α : Type} {l : Filter α} {K : α → TKernelC ι ι'}
    {L : α → TKernelC ι' ι''} {K0 : TKernelC ι ι'} {L0 : TKernelC ι' ι''} {c C1 C2 : ℝ} {p1 p2 : ℕ}
    (hc : 0 < c) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hK : ∀ᶠ t in l, KBqt c C1 p1 (K t)) (hL : ∀ᶠ t in l, KBqt c C2 p2 (L t))
    (hK0 : KBqt c C1 p1 K0) (hL0 : KBqt c C2 p2 L0)
    (hKt : ∀ n y y' i j, Tendsto (fun t => K t n y y' i j) l (𝓝 (K0 n y y' i j)))
    (hLt : ∀ n y y' i j, Tendsto (fun t => L t n y y' i j) l (𝓝 (L0 n y y' i j)))
    (n : Fin 3) (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    Tendsto (fun t => M2.cmul (K t) (L t) n y y'' i k) l (𝓝 (M2.cmul K0 L0 n y y'' i k)) := by
  have t : ∀ a b : Fin 3, Tendsto (fun t => (K t a).comp (L t b) y y'' i k) l
      (𝓝 ((K0 a).comp (L0 b) y y'' i k)) := fun a b =>
    tendsto_comp_apply hc hC1 hC2 (hK.mono fun t h => h a) (hL.mono fun t h => h b) (hK0 a) (hL0 b)
      (hKt a) (hLt b) y y'' i k
  fin_cases n
  · simp only [show ((⟨0, by omega⟩ : Fin 3)) = 0 from rfl, cmul_0]; exact t 0 0
  · simp only [show ((⟨1, by omega⟩ : Fin 3)) = 1 from rfl, cmul_1, Pi.add_apply, Matrix.add_apply]
    exact (t 0 1).add (t 1 0)
  · simp only [show ((⟨2, by omega⟩ : Fin 3)) = 2 from rfl, cmul_2, Pi.add_apply, Matrix.add_apply]
    exact ((t 0 2).add (t 1 1)).add (t 2 0)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Bounds of `TKernelC.inv X` from bounds of `(X^{[0]})⁻¹`, `X^{[1]}`, `X^{[2]}`. -/
theorem inv_kbqt {c C0 C : ℝ} {p : ℕ} (hc : 0 < c) (hC0 : 0 ≤ C0) (hC : 0 ≤ C) {X : TKernelC ι ι}
    (h0 : KBq c C0 0 (KernelC.invTI (X 0))) (h1 : KBq c C p (X 1)) (h2 : KBq c C p (X 2)) :
    KBqt (c / 16) (invC (Fintype.card ι) c C0 C p) (2 * p) (TKernelC.inv X) := by
  set n := Fintype.card ι
  set M := KernelC.invTI (X 0)
  have hD0 := compC_nonneg n c 0 hC hC0
  have hD1 := compC_nonneg n (c / 2) p hC0 hD0
  have hD2 := compC_nonneg n (c / 4) p hC hD1
  have hD3 := compC_nonneg n (c / 8) (p + p) hC0 hD2
  have hI : invC n c C0 C p = C0 + compC n (c / 2) C0 (compC n c C C0 0) p +
      compC n (c / 8) C0 (compC n (c / 4) C (compC n (c / 2) C0 (compC n c C C0 0) p) p) (p + p) := rfl
  have m2 : KBq (c / 2) C0 0 M := h0.mono hC0 (by linarith) le_rfl le_rfl
  have m8 : KBq (c / 8) C0 0 M := h0.mono hC0 (by linarith) le_rfl le_rfl
  have b1 : ∀ X' : KernelC ι ι, KBq c C p X' →
      KBq (c / 4) (compC n (c / 2) C0 (compC n c C C0 0) p) p (M.comp (X'.comp M)) := by
    intro X' hX'
    have a1 := (hX'.comp hc hC hC0 h0).mono (p' := p) hD0 le_rfl le_rfl (by omega)
    exact (m2.comp (by positivity) hC0 hD0 a1).mono hD1 (by linarith) le_rfl (by omega)
  have x4 : KBq (c / 4) C p (X 1) := h1.mono hC (by linarith) le_rfl le_rfl
  have a2 := ((x4.comp (by positivity) hC hD1 (b1 _ h1)).mono hD2 (show c / 8 ≤ c / 4 / 2 by linarith)
    le_rfl le_rfl)
  have b2 := m8.comp (by positivity) hC0 hD2 a2
  intro k
  fin_cases k
  · rw [show ((⟨0, by omega⟩ : Fin 3)) = 0 from rfl, inv_0]
    exact h0.mono hC0 (by linarith) (by rw [hI]; linarith) (by omega)
  · rw [show ((⟨1, by omega⟩ : Fin 3)) = 1 from rfl, inv_1]
    exact (b1 _ h1).neg.mono hD1 (by linarith) (by rw [hI]; linarith) (by omega)
  · rw [show ((⟨2, by omega⟩ : Fin 3)) = 2 from rfl, inv_2]
    refine ((b2.mono hD3 (by linarith) le_rfl (by omega)).sub
      ((b1 _ h2).mono hD1 (by linarith) le_rfl (by omega))).mono (by linarith) le_rfl
      (by rw [hI]; linarith) le_rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}
variable [Fintype ι'] {c0 : ℂ} {R : ℝ} {c C H : ℝ} {p : ℕ} {h : ℂ → ℂ}

theorem comp_contOn {K : KernelC ι ι'} {L : ℂ → KernelC ι' ι''} {s : Set ℂ} (hc : 0 < c) (hC : 0 ≤ C)
    (hK : KB K) (hL : ∀ z ∈ s, KBq c C p (L z))
    (hLc : ∀ y y' i j, ContinuousOn (fun z => L z y y' i j) s) (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    ContinuousOn (fun z => K.comp (L z) y y'' i k) s := by
  obtain ⟨c1, C1, p1, hc1, hC1, h1⟩ := hK.kbq
  intro z hz
  exact tendsto_comp_apply (lt_min hc hc1) hC1 hC (K := fun _ => K) (L := L)
    (Eventually.of_forall fun _ => h1.mono hC1 (min_le_right _ _) le_rfl le_rfl)
    (eventually_nhdsWithin_of_forall fun t ht => (hL t ht).mono hC (min_le_left _ _) le_rfl le_rfl)
    (h1.mono hC1 (min_le_right _ _) le_rfl le_rfl) ((hL z hz).mono hC (min_le_left _ _) le_rfl le_rfl)
    (fun _ _ _ _ => tendsto_const_nhds) (fun y y' i j => hLc y y' i j z hz) y y'' i k

theorem comp_contOn_left {K : ℂ → KernelC ι ι'} {L : KernelC ι' ι''} {s : Set ℂ} (hc : 0 < c)
    (hC : 0 ≤ C) (hK : ∀ z ∈ s, KBq c C p (K z)) (hL : KB L)
    (hKc : ∀ y y' i j, ContinuousOn (fun z => K z y y' i j) s) (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    ContinuousOn (fun z => (K z).comp L y y'' i k) s := by
  obtain ⟨c1, C1, p1, hc1, hC1, h1⟩ := hL.kbq
  intro z hz
  exact tendsto_comp_apply (lt_min hc hc1) hC hC1 (K := K) (L := fun _ => L)
    (eventually_nhdsWithin_of_forall fun t ht => (hK t ht).mono hC (min_le_left _ _) le_rfl le_rfl)
    (Eventually.of_forall fun _ => h1.mono hC1 (min_le_right _ _) le_rfl le_rfl)
    ((hK z hz).mono hC (min_le_left _ _) le_rfl le_rfl) (h1.mono hC1 (min_le_right _ _) le_rfl le_rfl)
    (fun y y' i j => hKc y y' i j z hz) (fun _ _ _ _ => tendsto_const_nhds) y y'' i k

/-- `K ∘ ∮ h L = ∮ h (K ∘ L)`. -/
theorem comp_cint_right {K : KernelC ι ι'} {L : ℂ → KernelC ι' ι''} (hR : 0 ≤ R) (hc : 0 < c)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hK : KB K) (hL : ∀ z ∈ sphere c0 R, KBq c C p (L z))
    (hh : ∀ z ∈ sphere c0 R, ‖h z‖ ≤ H) (hLc : ∀ y y' i j, ContinuousOn (fun z => L z y y' i j) (sphere c0 R))
    (hhc : ContinuousOn h (sphere c0 R)) (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    K.comp (fun y y' i j => ∮ z in C(c0, R), h z * L z y y' i j) y y'' i k =
      ∮ z in C(c0, R), h z * K.comp (L z) y y'' i k := by
  have hRa : |R| = R := abs_of_nonneg hR
  rw [comp_apply hK (KB_cint hR hc hC hH hL hh), circleIntegral.integral_congr hR
    (g := fun z => ∑' u, ∑ j, h z * (K y u i j * L z u y'' j k)) fun z hz => by
      simp only; rw [comp_apply hK ((hL z hz).kb hc hC), ← tsum_mul_left]
      exact tsum_congr fun u => Finset.mul_sum _ _ _]
  rw [circleIntegral_tsum (fun u => ∑ j, H * ‖K y u i j * rowB c C p u y'' j k‖)
    (summable_sum fun j _ => (comp_summable_norm hK (KB_rowB hc hC) y y'' i j k).mul_left H)
    (fun u => by
      rw [hRa]
      exact continuousOn_finsetSum _ fun j _ => hhc.mul (continuousOn_const.mul (hLc u y'' j k)))
    (fun u z hz => by
      rw [hRa] at hz
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_rowB hC]
      exact mul_le_mul (hh z hz) (mul_le_mul_of_nonneg_left (hL z hz u y'' j k) (norm_nonneg _))
        (by positivity) hH)]
  refine tsum_congr fun u => ?_
  rw [circleIntegral.integral_fun_sum (f := fun j z => h z * (K y u i j * L z u y'' j k))
    fun j _ => (hhc.mul (continuousOn_const.mul (hLc u y'' j k))).circleIntegrable hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← circleIntegral.integral_const_mul]
  congr 1; funext z; ring

/-- `(∮ h L) ∘ K = ∮ h (L ∘ K)`. -/
theorem comp_cint_left {L : ℂ → KernelC ι ι'} {K : KernelC ι' ι''} (hR : 0 ≤ R) (hc : 0 < c)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hK : KB K) (hL : ∀ z ∈ sphere c0 R, KBq c C p (L z))
    (hh : ∀ z ∈ sphere c0 R, ‖h z‖ ≤ H) (hLc : ∀ y y' i j, ContinuousOn (fun z => L z y y' i j) (sphere c0 R))
    (hhc : ContinuousOn h (sphere c0 R)) (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    KernelC.comp (fun y y' i j => ∮ z in C(c0, R), h z * L z y y' i j) K y y'' i k =
      ∮ z in C(c0, R), h z * (L z).comp K y y'' i k := by
  have hRa : |R| = R := abs_of_nonneg hR
  rw [comp_apply (KB_cint hR hc hC hH hL hh) hK, circleIntegral.integral_congr hR
    (g := fun z => ∑' u, ∑ j, h z * (L z y u i j * K u y'' j k)) fun z hz => by
      simp only; rw [comp_apply ((hL z hz).kb hc hC) hK, ← tsum_mul_left]
      exact tsum_congr fun u => Finset.mul_sum _ _ _]
  rw [circleIntegral_tsum (fun u => ∑ j, H * ‖rowB c C p y u i j * K u y'' j k‖)
    (summable_sum fun j _ => (comp_summable_norm (KB_rowB hc hC) hK y y'' i j k).mul_left H)
    (fun u => by
      rw [hRa]
      exact continuousOn_finsetSum _ fun j _ => hhc.mul ((hLc y u i j).mul continuousOn_const))
    (fun u z hz => by
      rw [hRa] at hz
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_rowB hC]
      exact mul_le_mul (hh z hz) (mul_le_mul_of_nonneg_right (hL z hz y u i j) (norm_nonneg _))
        (by positivity) hH)]
  refine tsum_congr fun u => ?_
  rw [circleIntegral.integral_fun_sum (f := fun j z => h z * (L z y u i j * K u y'' j k))
    fun j _ => (hhc.mul ((hLc y u i j).mul continuousOn_const)).circleIntegrable hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← circleIntegral.integral_const_mul]
  congr 1; funext z; ring

theorem cmul_cint_right {X : TKernelC ι ι'} {L : ℂ → TKernelC ι' ι''} (hR : 0 ≤ R) (hc : 0 < c)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hX : KBt X) (hL : ∀ z ∈ sphere c0 R, KBqt c C p (L z))
    (hh : ∀ z ∈ sphere c0 R, ‖h z‖ ≤ H)
    (hLc : ∀ n y y' i j, ContinuousOn (fun z => L z n y y' i j) (sphere c0 R))
    (hhc : ContinuousOn h (sphere c0 R)) (n : Fin 3) (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    M2.cmul X (fun n y y' i j => ∮ z in C(c0, R), h z * L z n y y' i j) n y y'' i k =
      ∮ z in C(c0, R), h z * M2.cmul X (L z) n y y'' i k := by
  rw [cmul_entry, circleIntegral.integral_congr hR (g := fun z => ∑ a : Fin 3, ∑ b : Fin 3,
      if (a : ℕ) + b = n then h z * (X a).comp (L z b) y y'' i k else 0) fun z _ => by
    simp only; rw [cmul_entry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_ite, mul_zero]]
  rw [circ_sum_ite n (F := fun a b z => h z * (X a).comp (L z b) y y'' i k) fun a b =>
    (hhc.mul (comp_contOn hc hC (hX a) (fun z hz => hL z hz b) (hLc b) y y'' i k)).circleIntegrable hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact comp_cint_right hR hc hC hH (hX a) (fun z hz => hL z hz b) hh (hLc b) hhc y y'' i k
  · rfl

theorem cmul_cint_left {L : ℂ → TKernelC ι ι'} {X : TKernelC ι' ι''} (hR : 0 ≤ R) (hc : 0 < c)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hX : KBt X) (hL : ∀ z ∈ sphere c0 R, KBqt c C p (L z))
    (hh : ∀ z ∈ sphere c0 R, ‖h z‖ ≤ H)
    (hLc : ∀ n y y' i j, ContinuousOn (fun z => L z n y y' i j) (sphere c0 R))
    (hhc : ContinuousOn h (sphere c0 R)) (n : Fin 3) (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    M2.cmul (fun n y y' i j => ∮ z in C(c0, R), h z * L z n y y' i j) X n y y'' i k =
      ∮ z in C(c0, R), h z * M2.cmul (L z) X n y y'' i k := by
  rw [cmul_entry, circleIntegral.integral_congr hR (g := fun z => ∑ a : Fin 3, ∑ b : Fin 3,
      if (a : ℕ) + b = n then h z * (L z a).comp (X b) y y'' i k else 0) fun z _ => by
    simp only; rw [cmul_entry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_ite, mul_zero]]
  rw [circ_sum_ite n (F := fun a b z => h z * (L z a).comp (X b) y y'' i k) fun a b =>
    (hhc.mul (comp_contOn_left hc hC (fun z hz => hL z hz a) (hX b) (hLc a) y y'' i k)).circleIntegrable hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact comp_cint_left hR hc hC hH (hX b) (fun z hz => hL z hz a) hh (hLc a) hhc y y'' i k
  · rfl

theorem cmul_contOn_right {X : TKernelC ι ι'} {L : ℂ → TKernelC ι' ι''} {s : Set ℂ} (hc : 0 < c)
    (hC : 0 ≤ C) (hX : KBt X) (hL : ∀ z ∈ s, KBqt c C p (L z))
    (hLc : ∀ n y y' i j, ContinuousOn (fun z => L z n y y' i j) s) (n : Fin 3) (y y'' : Pt ℤ) (i : ι)
    (k : ι'') : ContinuousOn (fun z => M2.cmul X (L z) n y y'' i k) s := by
  rw [show (fun z => M2.cmul X (L z) n y y'' i k) = fun z => ∑ a : Fin 3, ∑ b : Fin 3,
    if (a : ℕ) + b = n then (X a).comp (L z b) y y'' i k else 0 from funext fun z => cmul_entry _ _ _ _ _ _ _]
  refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
  split_ifs
  · exact comp_contOn hc hC (hX a) (fun z hz => hL z hz b) (hLc b) y y'' i k
  · exact continuousOn_const

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
variable {ι ι' ι'' : Type}

theorem cmul_contOn_both [Fintype ι'] {K : ℂ → TKernelC ι ι'} {L : ℂ → TKernelC ι' ι''} {s : Set ℂ}
    {c C : ℝ} {p : ℕ} (hc : 0 < c) (hC : 0 ≤ C) (hK : ∀ z ∈ s, KBqt c C p (K z))
    (hL : ∀ z ∈ s, KBqt c C p (L z)) (hKc : ∀ n y y' i j, ContinuousOn (fun z => K z n y y' i j) s)
    (hLc : ∀ n y y' i j, ContinuousOn (fun z => L z n y y' i j) s) (n : Fin 3) (y y'' : Pt ℤ) (i : ι)
    (k : ι'') : ContinuousOn (fun z => M2.cmul (K z) (L z) n y y'' i k) s := fun z hz =>
  tendsto_cmul_apply hc hC hC (eventually_nhdsWithin_of_forall hK) (eventually_nhdsWithin_of_forall hL)
    (hK z hz) (hL z hz) (fun n y y' i j => hKc n y y' i j z hz) (fun n y y' i j => hLc n y y' i j z hz)
    n y y'' i k

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology
variable {ι ι' ι'' : Type}
variable [Fintype ι']

theorem cmul_add_right {K : TKernelC ι ι'} {L L' : TKernelC ι' ι''} (hK : KBt K) (hL : KBt L)
    (hL' : KBt L') : M2.cmul K (L + L') = M2.cmul K L + M2.cmul K L' := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_ <;> simp only [cmul_0, cmul_1, cmul_2, Pi.add_apply]
  · rw [comp_add_right (hK 0) (hL 0) (hL' 0)]
  · rw [comp_add_right (hK 0) (hL 1) (hL' 1), comp_add_right (hK 1) (hL 0) (hL' 0)]; abel
  · rw [comp_add_right (hK 0) (hL 2) (hL' 2), comp_add_right (hK 1) (hL 1) (hL' 1),
      comp_add_right (hK 2) (hL 0) (hL' 0)]; abel

theorem cmul_add_left {K K' : TKernelC ι ι'} {L : TKernelC ι' ι''} (hK : KBt K) (hK' : KBt K')
    (hL : KBt L) : M2.cmul (K + K') L = M2.cmul K L + M2.cmul K' L := by
  refine YMFlow.Lib.Misc.fin3_ext ?_ ?_ ?_ <;> simp only [cmul_0, cmul_1, cmul_2, Pi.add_apply]
  · rw [comp_add_left (hK 0) (hK' 0) (hL 0)]
  · rw [comp_add_left (hK 0) (hK' 0) (hL 1), comp_add_left (hK 1) (hK' 1) (hL 0)]; abel
  · rw [comp_add_left (hK 0) (hK' 0) (hL 2), comp_add_left (hK 1) (hK' 1) (hL 1),
      comp_add_left (hK 2) (hK' 2) (hL 0)]; abel

theorem rmul_add {X : TKernel ι ι'} {Y Y' : TKernel ι' ι''} (hX : KBt X.toC) (hY : KBt Y.toC)
    (hY' : KBt Y'.toC) : X.mul (Y + Y') = X.mul Y + X.mul Y' :=
  toC_injective (by
    rw [toC_add, toC_mul hX (by rw [toC_add]; exact KBt_add hY hY'), toC_add, toC_mul hX hY,
      toC_mul hX hY', cmul_add_right hX hY hY'])

theorem radd_mul {X X' : TKernel ι ι'} {Y : TKernel ι' ι''} (hX : KBt X.toC) (hX' : KBt X'.toC)
    (hY : KBt Y.toC) : (X + X').mul Y = X.mul Y + X'.mul Y :=
  toC_injective (by
    rw [toC_add, toC_mul (by rw [toC_add]; exact KBt_add hX hX') hY, toC_add, toC_mul hX hY,
      toC_mul hX' hY, cmul_add_left hX hX' hY])

theorem rmul_sub {X : TKernel ι ι'} {Y Y' : TKernel ι' ι''} (hX : KBt X.toC) (hY : KBt Y.toC)
    (hY' : KBt Y'.toC) : X.mul (Y - Y') = X.mul Y - X.mul Y' :=
  toC_injective (by
    rw [toC_sub, toC_mul hX (by rw [toC_sub]; exact KBt_sub hY hY'), toC_sub, toC_mul hX hY,
      toC_mul hX hY', cmul_sub_right hX hY hY'])

theorem rsub_mul {X X' : TKernel ι ι'} {Y : TKernel ι' ι''} (hX : KBt X.toC) (hX' : KBt X'.toC)
    (hY : KBt Y.toC) : (X - X').mul Y = X.mul Y - X'.mul Y :=
  toC_injective (by
    rw [toC_sub, toC_mul (by rw [toC_sub]; exact KBt_sub hX hX') hY, toC_sub, toC_mul hX hY,
      toC_mul hX' hY, cmul_sub_left hX hX' hY])

theorem rmul_smul (r : ℝ) {X : TKernel ι ι'} {Y : TKernel ι' ι''} (hX : KBt X.toC) (hY : KBt Y.toC) :
    X.mul (r • Y) = r • X.mul Y :=
  toC_injective (by
    rw [toC_smul, toC_mul hX (by rw [toC_smul]; exact KBt_smul _ hY), toC_smul, toC_mul hX hY,
      cmul_smul_right])

theorem rsmul_mul (r : ℝ) {X : TKernel ι ι'} {Y : TKernel ι' ι''} (hX : KBt X.toC) (hY : KBt Y.toC) :
    (r • X).mul Y = r • X.mul Y :=
  toC_injective (by
    rw [toC_smul, toC_mul (by rw [toC_smul]; exact KBt_smul _ hX) hY, toC_smul, toC_mul hX hY,
      cmul_smul_left])

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type}
variable {S : Set ℝ} {X X' : ℝ → TKernel ι ι'}
variable [Fintype ι'] {A A' : ℝ → TKernel ι ι'} {B B' : ℝ → TKernel ι' ι''}

theorem dqR_mul {θ s : ℝ} (hAs : KBt (A s).toC) (hA0 : KBt (A θ).toC) (hBs : KBt (B s).toC)
    (hB0 : KBt (B θ).toC) :
    dqR (fun t => (A t).mul (B t)) θ s =
      M2.cmul (dqR A θ s) (B s).toC + M2.cmul (A θ).toC (dqR B θ s) := by
  simp only [dqR]
  rw [toC_mul hAs hBs, toC_mul hA0 hB0, cmul_smul_left, cmul_smul_right, ← smul_add,
    cmul_sub_left hAs hA0 hBs, cmul_sub_right hA0 hBs hB0]
  congr 1
  abel

theorem mul_hasDeriv (hS : Convex ℝ S) {θ ρ c C : ℝ} {p : ℕ} (hθ : θ ∈ S) (hρ : 0 < ρ) (hc : 0 < c)
    (hC : 0 ≤ C)
    (hb : ∀ t ∈ S, |t - θ| < ρ → KBqt c C p (A t).toC ∧ KBqt c C p (A' t).toC ∧
      KBqt c C p (B t).toC ∧ KBqt c C p (B' t).toC)
    (hA : ∀ t ∈ S, ∀ n y y' i j, HasDerivWithinAt (fun t => A t n y y' i j) (A' t n y y' i j) S t)
    (hB : ∀ t ∈ S, ∀ n y y' i j, HasDerivWithinAt (fun t => B t n y y' i j) (B' t n y y' i j) S t)
    (n : Fin 3) (y y'' : Pt ℤ) (i : ι) (k : ι'') :
    HasDerivWithinAt (fun s => (A s).mul (B s) n y y'' i k)
      (((A' θ).mul (B θ) + (A θ).mul (B' θ)) n y y'' i k) S θ := by
  set S' := S ∩ ball θ ρ
  have hS' : Convex ℝ S' := hS.inter (convex_ball θ ρ)
  have hθ' : θ ∈ S' := ⟨hθ, mem_ball_self hρ⟩
  have hmem : S' ∈ 𝓝[S] θ := inter_mem_nhdsWithin S (ball_mem_nhds θ hρ)
  have hb' : ∀ t ∈ S', KBqt c C p (A t).toC ∧ KBqt c C p (A' t).toC ∧
      KBqt c C p (B t).toC ∧ KBqt c C p (B' t).toC := fun t ht =>
    hb t ht.1 (by rw [← Real.dist_eq]; exact ht.2)
  have hA' : ∀ t ∈ S', ∀ n y y' i j, HasDerivWithinAt (fun t => A t n y y' i j) (A' t n y y' i j) S' t :=
    fun t ht n y y' i j => (hA t ht.1 n y y' i j).mono inter_subset_left
  have hB' : ∀ t ∈ S', ∀ n y y' i j, HasDerivWithinAt (fun t => B t n y y' i j) (B' t n y y' i j) S' t :=
    fun t ht n y y' i j => (hB t ht.1 n y y' i j).mono inter_subset_left
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev : ∀ᶠ t in 𝓝[S' \ {θ}] θ, t ∈ S' ∧ t ≠ θ := self_mem_nhdsWithin
  have hK : ∀ᶠ t in 𝓝[S' \ {θ}] θ, KBqt c C p (dqR A θ t) :=
    hev.mono fun t ht => dqR_kbqt hS' hθ' ht.1 ht.2 hA' fun t ht => (hb' t ht).2.1
  have hL : ∀ᶠ t in 𝓝[S' \ {θ}] θ, KBqt c C p (dqR B θ t) :=
    hev.mono fun t ht => dqR_kbqt hS' hθ' ht.1 ht.2 hB' fun t ht => (hb' t ht).2.2.2
  have hBt : ∀ᶠ t in 𝓝[S' \ {θ}] θ, KBqt c C p (B t).toC := hev.mono fun t ht => (hb' t ht.1).2.2.1
  have hb0 := hb' θ hθ'
  have t1 := tendsto_cmul_apply hc hC hC hK hBt hb0.2.1 hb0.2.2.1
    (dqR_tendsto (fun n y y' i j => hA' θ hθ' n y y' i j)) (toC_tendsto (fun n y y' i j => hB' θ hθ' n y y' i j))
    n y y'' i k
  have t2 := tendsto_cmul_apply hc hC hC (Eventually.of_forall fun _ => hb0.1) hL hb0.1 hb0.2.2.2
    (fun n y y' i j => tendsto_const_nhds) (dqR_tendsto (fun n y y' i j => hB' θ hθ' n y y' i j))
    n y y'' i k
  have t3 := (continuous_re.tendsto _).comp (t1.add t2)
  have e : (M2.cmul (A' θ).toC (B θ).toC n y y'' i k + M2.cmul (A θ).toC (B' θ).toC n y y'' i k).re =
      ((A' θ).mul (B θ) + (A θ).mul (B' θ)) n y y'' i k := by
    calc _ = ((M2.cmul (A' θ).toC (B θ).toC + M2.cmul (A θ).toC (B' θ).toC) n y y'' i k).re := rfl
      _ = ((((A' θ).mul (B θ) + (A θ).mul (B' θ)).toC) n y y'' i k).re := by
        rw [toC_add, toC_mul (hb0.2.1.kbt hc hC) (hb0.2.2.1.kbt hc hC),
          toC_mul (hb0.1.kbt hc hC) (hb0.2.2.2.kbt hc hC)]
      _ = _ := by rw [toC_apply', ofReal_re]
  rw [e] at t3
  refine t3.congr' ?_
  filter_upwards [hev] with t ht
  have h1 := hb' t ht.1
  rw [Function.comp_apply, slope_def_field, div_eq_inv_mul]
  have e2 := congrFun (congrFun (congrFun (congrFun (congrFun (dqR_mul (A := A) (B := B)
    (h1.1.kbt hc hC) (hb0.1.kbt hc hC) (h1.2.2.1.kbt hc hC) (hb0.2.2.1.kbt hc hC)) n) y) y'') i) k
  rw [dqR_apply] at e2
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Matrix.add_apply] at e2
  rw [← e2, ofReal_re]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
variable {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ} {S : Set ℝ}
  {A A' : ℝ → TKernel ι ι'} {B B' : ℝ → TKernel ι' ι''}
  {Az Az' : ℝ → Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {Bz Bz' : ℝ → Pt ℤ → Fin 3 → Matrix ι' ι'' ℝ}

/-- **Products of families.** -/
theorem family_mul (hS : Convex ℝ S) (hA : M2.IsCovDiffFamilyLoc adE adE' A A' S)
    (hB : M2.IsCovDiffFamilyLoc adE' adE'' B B' S) :
    M2.IsCovDiffFamilyLoc adE adE'' (fun θ => (A θ).mul (B θ))
      (fun θ => (A' θ).mul (B θ) + (A θ).mul (B' θ)) S := by
  obtain ⟨Az, Az', hAc, hAb, hAd⟩ := hA
  obtain ⟨Bz, Bz', hBc, hBb, hBd⟩ := hB
  refine ⟨fun θ z n => cre (kz0 (cC adE) ((A θ).mul (B θ)).toC z n),
    fun θ z n => cre (kz0 (cC adE) ((A' θ).mul (B θ) + (A θ).mul (B' θ)).toC z n),
    fun θ hθ => ⟨cov_kz0 (cov_mul_real (hAc θ hθ).1 (hBc θ hθ).1),
      cov_kz0 (cov_add (cov_mul_real (hAc θ hθ).2 (hBc θ hθ).1) (cov_mul_real (hAc θ hθ).1 (hBc θ hθ).2))⟩,
    fun θ0 hθ0 => ?_, fun θ hθ n y y' i j => ?_⟩
  · obtain ⟨ρ, c, K, hρ, hc, hK, hb⟩ := loc_bounds hAc hBc (hAb θ0 hθ0) (hBb θ0 hθ0)
    set D := 3 * compC (Fintype.card ι') c K K 2
    have hD : 0 ≤ D := by have := compC_nonneg (Fintype.card ι') c 2 hK hK; positivity
    have hDD : 0 ≤ D + D := by positivity
    refine ⟨ρ, c / 2 / 2, (1 + mb (cC adE)) ^ 2 * (D + D) * YMFlow.Lib.Series.powA 4 (c / 2), hρ, by positivity,
      fun θ hθ h z n i j => ⟨?_, ?_⟩⟩
    · have h1 := hb θ hθ h
      have k : KBqt (c / 2) (D + D) (2 + 2) ((A θ).mul (B θ)).toC := by
        rw [toC_mul (h1.1.kbt hc hK) (h1.2.2.1.kbt hc hK)]
        exact (KBqt.cmul hc hK hK h1.1 h1.2.2.1).mono hD le_rfl (by linarith) le_rfl
      exact (abs_cre_le _ _ _).trans (kz0_bound (half_pos hc) hDD k z n i j)
    · have h1 := hb θ hθ h
      have k : KBqt (c / 2) (D + D) (2 + 2) ((A' θ).mul (B θ) + (A θ).mul (B' θ)).toC := by
        rw [toC_add, toC_mul (h1.2.1.kbt hc hK) (h1.2.2.1.kbt hc hK),
          toC_mul (h1.1.kbt hc hK) (h1.2.2.2.kbt hc hK)]
        exact fun m => ((KBqt.cmul hc hK hK h1.2.1 h1.2.2.1) m).add ((KBqt.cmul hc hK hK h1.1 h1.2.2.2) m)
      exact (abs_cre_le _ _ _).trans (kz0_bound (half_pos hc) hDD k z n i j)
  · obtain ⟨ρ, c, K, hρ, hc, hK, hb⟩ := loc_bounds hAc hBc (hAb θ hθ) (hBb θ hθ)
    exact mul_hasDeriv hS hθ hρ hc hK hb hAd hBd n y y' i j

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric
open scoped ComplexOrder
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ} {adE'' : Matrix ι'' ι'' ℝ}

theorem isCov_mul {X : TKernel ι ι'} {Y : TKernel ι' ι''} (hX : M2.IsCov adE adE' X)
    (hY : M2.IsCov adE' adE'' Y) : M2.IsCov adE adE'' (X.mul Y) :=
  ⟨_, cov_mul_real hX.choose_spec hY.choose_spec⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder
variable {ι κ : Type}
variable [Fintype ι] [Fintype κ]
variable {ι' κ' ι'' κ'' : Type}

omit [Fintype ι] in
theorem summable_real [Fintype ι'] {K : KernelM ι ι'} {L : KernelM ι' ι''} (hK : KB K.toC)
    (hL : KB L.toC) (y y'' : Pt ℤ) : Summable fun u => K y u * L u y'' := by
  refine summable_of_cC ?_
  have := comp_summable_mat hK hL y y''
  simpa [cC_mul, KernelM.toC] using this

omit [Fintype ι] [Fintype κ] in
theorem comp_blk [Fintype ι'] [Fintype κ'] {X : TKernel ι ι'} {X' : TKernel ι' ι''} {Y : TKernel κ κ'}
    {Y' : TKernel κ' κ''} (h1 : KBt X.toC) (h2 : KBt X'.toC) (h3 : KBt Y.toC) (h4 : KBt Y'.toC)
    (a b : Fin 3) (y y'' : Pt ℤ) :
    KernelM.comp (fun y y' => fromBlocks (X a y y') 0 0 (Y a y y'))
        (fun y y' => fromBlocks (X' b y y') 0 0 (Y' b y y')) y y'' =
      fromBlocks ((X a).comp (X' b) y y'') 0 0 ((Y a).comp (Y' b) y y'') := by
  simp only [KernelM.comp, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact tsum_blk (summable_real (h1 a) (h2 b) y y'') (summable_real (h3 a) (h4 b) y y'')

omit [Fintype ι] [Fintype κ] in
theorem mul_blk [Fintype ι'] [Fintype κ'] {X : TKernel ι ι'} {X' : TKernel ι' ι''} {Y : TKernel κ κ'}
    {Y' : TKernel κ' κ''} (h1 : KBt X.toC) (h2 : KBt X'.toC) (h3 : KBt Y.toC) (h4 : KBt Y'.toC) :
    (M2.tkSum X Y).mul (M2.tkSum X' Y') = M2.tkSum (X.mul X') (Y.mul Y') := by
  funext n y y''
  simp only [TKernel.mul]
  unfold M2.tkSum
  simp only [comp_blk h1 h2 h3 h4, blk_ite0, sum_blk]
  rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

theorem KB_of_isKernelC {K : KernelC ι ι'} (h : M2.IsKernelC K) : KB K := by
  obtain ⟨c, C, hc, hb⟩ := h
  by_cases hC : C ≤ 0
  · refine ⟨1, 0, 0, one_pos, le_rfl, fun y y' i j => ?_⟩
    have h1 := hb y y' i j
    have : C * (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ C * Real.exp (-(c * pdist y y')) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC (by positivity)) (by positivity)
    simpa using h1.trans this
  · push Not at hC
    set p : ℕ := ⌈C⌉₊
    refine ⟨c / 2, C * 2 ^ p * YMFlow.Lib.Series.powA p c, p, by positivity,
      by have := YMFlow.Lib.Series.powA_nonneg p hc; positivity, fun y y' i j => ?_⟩
    have hd : (0 : ℝ) ≤ pdist y y' := YMFlow.Lib.Series.pdist_nonneg' _ _
    have hB : (1 : ℝ) ≤ 1 + pdist y 0 + pdist y' 0 := by
      have := YMFlow.Lib.Series.pdist_nonneg' y 0; have := YMFlow.Lib.Series.pdist_nonneg' y' 0; linarith
    have e1 : (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ C ≤ (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ p := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hB (Nat.le_ceil C)
    have e2 : (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ p ≤ 2 ^ p * (1 + pdist y 0) ^ p * (1 + pdist y y') ^ p := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ p
      have := YMFlow.Lib.Series.one_add_le_mul' y y'
      linarith
    have e3 := YMFlow.Lib.Series.pow_exp_le p hc hd
    calc ‖K y y' i j‖ ≤ C * (1 + (pdist y 0 : ℝ) + pdist y' 0) ^ C * Real.exp (-(c * pdist y y')) :=
          hb y y' i j
      _ ≤ C * (2 ^ p * (1 + pdist y 0) ^ p * (1 + pdist y y') ^ p) * Real.exp (-(c * pdist y y')) := by
          gcongr; exact e1.trans e2
      _ = C * 2 ^ p * (1 + (pdist y 0 : ℝ)) ^ p * ((1 + pdist y y') ^ p * Real.exp (-(c * pdist y y'))) := by
          ring
      _ ≤ C * 2 ^ p * (1 + (pdist y 0 : ℝ)) ^ p * (YMFlow.Lib.Series.powA p c * Real.exp (-(c / 2 * pdist y y'))) := by
          gcongr
      _ = _ := by ring

theorem KB_toC_iff (K : KernelM ι ι') : K.IsKernel ↔ KB K.toC :=
  (isKernel_iff K).trans ⟨KB_of_isKernelC, isKernelC_of_KB⟩

end YMFlow.Lib.Misc
