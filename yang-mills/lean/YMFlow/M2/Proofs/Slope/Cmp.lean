module

public import Mathlib.Tactic.NoncommRing
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Torus.PJ2

/-!
# l.slope, helper: the comparison of the recursion with the model (11:429-441)

`mS = ⟨k⟩²`, `gS = ⟨k⟩⁻²` (times the identity). For `P_0 = mS + D`, `D` of order three, `P_1 - P°` of order one with a constant
`P°`, `P_2` bounded, the solution `R_0, R_1, R_2` of the recursion (e.recursion) satisfies
`R_2 = gS P° gS P° gS - gS {mS, gS}_2 + O(⟨k⟩⁻⁵)` (`RecData.main`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M2.Proofs.Slope

open YMFlow

variable {ι κ κ' : Type}

/-! ## Bilinearity of the brackets -/

section Bilin
variable [Fintype ι] [Fintype κ]

end Bilin

/-! ## Inverses -/

variable {Λ : Type} {e : Λ → ℝ}

/-! ## The model symbols -/

/-- `⟨k⟩² 1`. -/
def mS (ι : Type) [DecidableEq ι] (η : ℝ) : Lib.Torus.MF ι ι := fun k => ((Lib.Torus.jw η k ^ 2 : ℝ) : ℂ) • 1

/-- `⟨k⟩⁻² 1`. -/
def gS (ι : Type) [DecidableEq ι] (η : ℝ) : Lib.Torus.MF ι ι := fun k => (((Lib.Torus.jw η k ^ 2)⁻¹ : ℝ) : ℂ) • 1

section Model
variable [DecidableEq ι]

theorem contDiff_jwsq (η : ℝ) : ContDiff ℝ ∞ fun k : Dir → ℝ => Lib.Torus.jw η k ^ 2 := by
  simp only [Lib.Torus.jw_sq]
  fun_prop

theorem sm_mS (η : ℝ) : Lib.Torus.Sm (mS ι η) := Lib.Torus.sm_smul_one (contDiff_jwsq η)

theorem sm_gS {η : ℝ} (h : 0 < η) : Lib.Torus.Sm (gS ι η) :=
  Lib.Torus.sm_smul_one ((contDiff_jwsq η).inv fun k => (pow_pos (Lib.Torus.jw_pos h k) 2).ne')

theorem hasDerivAt_coord (j i : Dir) (k : Dir → ℝ) :
    HasDerivAt (fun s : ℝ => (k + s • (Pi.single j 1 : Dir → ℝ)) i) (if i = j then 1 else 0) 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (k i)

theorem hasDerivAt_jwsq (η : ℝ) (j : Dir) (k : Dir → ℝ) :
    HasDerivAt (fun s : ℝ => Lib.Torus.jw η (k + s • Pi.single j 1) ^ 2) (2 * k j) 0 := by
  simp only [Lib.Torus.jw_sq]
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_coord j i k).pow 2).add_const (η ^ 2)
  refine h.congr_deriv ?_
  simp

theorem momDeriv_mS (η : ℝ) (j : Dir) : momDeriv (mS ι η) j = fun k => ((2 * k j : ℝ) : ℂ) • 1 :=
  funext fun k => Lib.Torus.momDeriv_smul_one (hasDerivAt_jwsq η j k)

theorem momDeriv2_mS (η : ℝ) (j i : Dir) :
    momDeriv (momDeriv (mS ι η) j) i = fun _ => ((if j = i then 2 else 0 : ℝ) : ℂ) • 1 := by
  rw [momDeriv_mS]
  funext k
  refine Lib.Torus.momDeriv_smul_one (((hasDerivAt_coord i j k).const_mul 2).congr_deriv ?_)
  split_ifs <;> simp

theorem momDeriv_gS {η : ℝ} (h : 0 < η) (j : Dir) :
    momDeriv (gS ι η) j = fun k => ((-(2 * k j) * ((Lib.Torus.jw η k ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) • 1 := by
  funext k
  have hk : Lib.Torus.jw η (k + (0 : ℝ) • (Pi.single j 1 : Dir → ℝ)) ^ 2 ≠ 0 := (pow_pos (Lib.Torus.jw_pos h _) 2).ne'
  refine Lib.Torus.momDeriv_smul_one (((hasDerivAt_jwsq η j k).fun_inv hk).congr_deriv ?_)
  rw [zero_smul, add_zero, div_eq_mul_inv, inv_pow]

theorem mS_mul_gS [Fintype ι] {η : ℝ} (h : 0 < η) (k : Dir → ℝ) : mS ι η k * gS ι η k = 1 := by
  have hk : ((Lib.Torus.jw η k ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (Lib.Torus.jw_pos h k) 2).ne'
  simp only [mS, gS, Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.ofReal_inv]
  rw [mul_inv_cancel₀ hk, one_smul]

theorem mN_smul_one [Fintype ι] (c : ℝ) : Lib.Misc.mb ((c : ℂ) • (1 : Matrix ι ι ℂ)) = |c| * Lib.Misc.mb (1 : Matrix ι ι ℂ) := by
  rw [Lib.Torus.mN_smul, Complex.norm_real, Real.norm_eq_abs]

theorem os_mS [Fintype ι] : Lib.Torus.OS e 2 2 fun l => mS ι (e l) := by
  refine Lib.Torus.OS.mk' ⟨fun l => sm_mS _, Lib.Misc.mb (1 : Matrix ι ι ℂ), fun l k _ => ?_⟩ fun j =>
    Lib.Torus.OS.mk' ⟨fun l => (sm_mS _).deriv j, 2 * Lib.Misc.mb (1 : Matrix ι ι ℂ), fun l k _ => ?_⟩ fun i =>
      ⟨fun l => ((sm_mS _).deriv j).deriv i, 2 * Lib.Misc.mb (1 : Matrix ι ι ℂ), fun l k _ => ?_⟩
  · simp only [mS]
    rw [mN_smul_one, abs_of_nonneg (sq_nonneg _), mul_comm]
    rfl
  · beta_reduce
    rw [momDeriv_mS, mN_smul_one, abs_mul, abs_two]
    have h1 := (Lib.Misc.abs_le_kEuc k j).trans (Lib.Torus.kEuc_le_jw (e l) k)
    have h2 := Lib.Misc.mb_nonneg (1 : Matrix ι ι ℂ)
    rw [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  · beta_reduce
    rw [momDeriv2_mS, mN_smul_one]
    have h2 := Lib.Misc.mb_nonneg (1 : Matrix ι ι ℂ)
    rw [show (2 : ℤ) - 1 - 1 = 0 by norm_num, zpow_zero, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ h2
    split_ifs <;> simp

theorem ord0_gS [Fintype ι] (he : Lib.Torus.EOk e) : Lib.Torus.Ord0 e (-2) fun l => gS ι (e l) :=
  ⟨Lib.Misc.mb (1 : Matrix ι ι ℂ), fun l k _ => by
    have := pow_pos (Lib.Torus.jw_pos (he l).1 k) 2
    simp only [gS]
    rw [mN_smul_one, abs_of_pos (inv_pos.2 this), mul_comm, zpow_neg]
    rfl⟩

theorem os_gS [Fintype ι] (he : Lib.Torus.EOk e) : Lib.Torus.OS e 2 (-2) fun l => gS ι (e l) :=
  (os_mS).inv he (fun l => sm_gS (he l).1) (ord0_gS he) fun l k => mS_mul_gS (he l).1 k

/-- `{⟨k⟩², ⟨k⟩⁻²}_1 = 0` (11:429). -/
theorem moyal1_mg [Fintype ι] (A : Matrix ι ι ℝ) {η : ℝ} (h : 0 < η) (k : Dir → ℝ) :
    moyal1 A (mS ι η) (gS ι η) k = 0 := by
  simp only [moyal1, momDeriv_mS, momDeriv_gS h, adLeftC, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  rw [← sub_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  rw [show -(2 * k 1) * ((Lib.Torus.jw η k ^ 2)⁻¹) ^ 2 * (2 * k 0) - -(2 * k 0) * ((Lib.Torus.jw η k ^ 2)⁻¹) ^ 2 * (2 * k 1) = 0 by ring]
  simp

theorem momDeriv_gPg [Fintype ι] (P : Matrix ι ι ℂ) {η : ℝ} (h : 0 < η) (j : Dir) (k : Dir → ℝ) :
    momDeriv (fun k => -(gS ι η k * (P * gS ι η k))) j k =
      ((4 * k j * ((Lib.Torus.jw η k ^ 2)⁻¹) ^ 3 : ℝ) : ℂ) • P := by
  have hg := sm_gS (ι := ι) h
  have e0 : (fun k => -(gS ι η k * (P * gS ι η k))) = fun k => (-1 : ℂ) • (gS ι η k * (P * gS ι η k)) := by
    funext k; rw [neg_one_smul]
  rw [e0, Lib.Torus.momDeriv_smul _ (hg.mul ((Lib.Torus.sm_const P).mul hg)), Lib.Torus.momDeriv_mul hg ((Lib.Torus.sm_const P).mul hg),
    Lib.Torus.momDeriv_mul (Lib.Torus.sm_const P) hg, Lib.Torus.momDeriv_const, momDeriv_gS h]
  simp only [gS, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    smul_zero, zero_add, ← add_smul]
  congr 1
  push_cast
  ring

/-- `{⟨k⟩², 𝒪°_1}_1 = 0` (11:429). -/
theorem moyal1_mgPg [Fintype ι] (A : Matrix ι ι ℝ) (P : Matrix ι ι ℂ) {η : ℝ} (h : 0 < η) (k : Dir → ℝ) :
    moyal1 A (mS ι η) (fun k => -(gS ι η k * (P * gS ι η k))) k = 0 := by
  simp only [moyal1, momDeriv_mS, momDeriv_gPg P h, adLeftC, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  rw [← sub_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  rw [show 2 * k 0 * (4 * k 1 * ((Lib.Torus.jw η k ^ 2)⁻¹) ^ 3) - 2 * k 1 * (4 * k 0 * ((Lib.Torus.jw η k ^ 2)⁻¹) ^ 3) = 0 by ring]
  simp

end Model

/-! ## The recursion -/

/-- The data of the recursion (e.recursion) and the orders of 11:437. -/
structure RecData [Fintype ι] [DecidableEq ι] (e : Λ → ℝ) (A : Λ → Matrix ι ι ℝ) (Po : Λ → Matrix ι ι ℂ)
    (D P1 P2 R0 R1 R2 : Λ → Lib.Torus.MF ι ι) : Prop where
  he : Lib.Torus.EOk e
  hA : ∃ B, ∀ l, Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B
  hPo : ∃ B, ∀ l, Lib.Misc.mb (Po l) ≤ B
  hD : Lib.Torus.OS e 2 3 D
  hP1 : Lib.Torus.OS e 1 0 P1
  hP1o : Lib.Torus.OS e 1 1 fun l k => P1 l k - Po l
  hP2 : Lib.Torus.OS e 0 0 P2
  s0 : ∀ l, Lib.Torus.Sm (R0 l)
  s1 : ∀ l, Lib.Torus.Sm (R1 l)
  s2 : ∀ l, Lib.Torus.Sm (R2 l)
  h0 : Lib.Torus.Ord0 e (-2) R0
  r0 : ∀ l k, (mS ι (e l) k + D l k) * R0 l k = 1
  r1 : ∀ l k, (mS ι (e l) k + D l k) * R1 l k + P1 l k * R0 l k +
    moyal1 (A l) (fun k => mS ι (e l) k + D l k) (R0 l) k = 0
  r2 : ∀ l k, (mS ι (e l) k + D l k) * R2 l k + P1 l k * R1 l k + P2 l k * R0 l k +
    moyal1 (A l) (fun k => mS ι (e l) k + D l k) (R1 l) k + moyal1 (A l) (P1 l) (R0 l) k +
    moyal2 (A l) (fun k => mS ι (e l) k + D l k) (R0 l) k = 0

namespace RecData
variable [Fintype ι] [DecidableEq ι] {A : Λ → Matrix ι ι ℝ} {Po : Λ → Matrix ι ι ℂ}
  {D P1 P2 R0 R1 R2 : Λ → Lib.Torus.MF ι ι}

theorem l0 (H : RecData e A Po D P1 P2 R0 R1 R2) (l : Λ) (k : Dir → ℝ) : R0 l k * (mS ι (e l) k + D l k) = 1 :=
  mul_eq_one_comm.1 (H.r0 l k)

theorem osR0 (H : RecData e A Po D P1 P2 R0 R1 R2) : Lib.Torus.OS e 2 (-2) R0 :=
  ((os_mS).add (H.hD.mono H.he (by norm_num))).inv H.he H.s0 H.h0 H.r0

/-- `𝒪̂_0 - 𝒪°_0` has order `-1` (11:439). -/
theorem osE0 (H : RecData e A Po D P1 P2 R0 R1 R2) : Lib.Torus.OS e 2 (-1) fun l k => R0 l k - gS ι (e l) k := by
  have h := (H.osR0.mul H.he (H.hD.mul H.he (os_gS H.he))).neg
  rw [show (-2 : ℤ) + (3 + -2) = -1 by norm_num] at h
  refine h.congr fun l k => ?_
  have e1 := H.l0 l k
  have e2 := mS_mul_gS (ι := ι) (H.he l).1 k
  have e3 : D l k = (mS ι (e l) k + D l k) - mS ι (e l) k := by abel
  rw [e3, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, e1, Matrix.one_mul, e2, Matrix.mul_one, neg_sub]

omit [Fintype ι] in
theorem r0_split (R : Lib.Torus.MF ι ι) (η : ℝ) : R = fun k => gS ι η k + (R k - gS ι η k) := by
  funext k; abel

/-- `{□̂_0, 𝒪̂_0}_1` has order `-1`. -/
theorem osM10 (H : RecData e A Po D P1 P2 R0 R1 R2) :
    Lib.Torus.OS e 1 (-1) fun l => moyal1 (A l) (fun k => mS ι (e l) k + D l k) (R0 l) := by
  obtain ⟨B, hB⟩ := H.hA
  have h1 := Lib.Torus.OS.moyal1 H.he hB (os_mS) H.osE0
  have h2 := Lib.Torus.OS.moyal1 H.he hB H.hD H.osR0
  refine (h1.add h2).congr fun l k => ?_
  rw [Lib.Torus.moyal1_add_left _ (sm_mS _) (H.hD.1 l)]
  congr 1
  conv_lhs => rw [r0_split (R0 l) (e l)]
  rw [Lib.Torus.moyal1_add_right _ _ (sm_gS (H.he l).1) (H.osE0.1 l), moyal1_mg _ (H.he l).1, zero_add]

theorem R1_eq (H : RecData e A Po D P1 P2 R0 R1 R2) (l : Λ) (k : Dir → ℝ) :
    R1 l k = -(R0 l k * (P1 l k * R0 l k)) -
      R0 l k * moyal1 (A l) (fun k => mS ι (e l) k + D l k) (R0 l) k := by
  have h := congrArg (fun M => R0 l k * M) (H.r1 l k)
  simp only [Matrix.mul_zero] at h
  rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc (R0 l k) (_ + _) (R1 l k), H.l0, Matrix.one_mul, add_assoc] at h
  rw [eq_neg_of_add_eq_zero_left h]
  abel

theorem osR1 (H : RecData e A Po D P1 P2 R0 R1 R2) : Lib.Torus.OS e 1 (-4) R1 := by
  have h1 := (H.osR0.pred.mul H.he (H.hP1.mul H.he H.osR0.pred)).neg
  have h2 := (H.osR0.pred.mul H.he H.osM10).mono H.he (show (-4 : ℤ) ≤ -2 + -1 by norm_num)
  exact (h1.sub h2).congr H.R1_eq

/-- `𝒪̂_1 - 𝒪°_1` has order `-3` (11:441). -/
theorem osE1 (H : RecData e A Po D P1 P2 R0 R1 R2) :
    Lib.Torus.OS e 1 (-3) fun l k => R1 l k - -(gS ι (e l) k * (Po l * gS ι (e l) k)) := by
  obtain ⟨B, hB⟩ := H.hPo
  have hg := (os_gS (ι := ι) H.he).pred
  have hc := Lib.Torus.OS.const (e := e) Po hB 1
  have h1 := H.osE0.pred.mul H.he (H.hP1.mul H.he H.osR0.pred)
  have h2 := hg.mul H.he (H.hP1o.mul H.he H.osR0.pred)
  have h3 := hg.mul H.he (hc.mul H.he H.osE0.pred)
  have h4 := H.osR0.pred.mul H.he H.osM10
  refine (((h1.add h2).add h3).add h4).neg.congr fun l k => ?_
  rw [H.R1_eq l k]
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- The model part of the bracket in the recursion for `𝒪̂_2`. -/
def Mn (A : Λ → Matrix ι ι ℝ) (Po : Λ → Matrix ι ι ℂ) (e : Λ → ℝ) (l : Λ) : Lib.Torus.MF ι ι := fun k =>
  Po l * -(gS ι (e l) k * (Po l * gS ι (e l) k)) + moyal2 (A l) (mS ι (e l)) (gS ι (e l)) k

theorem osMn (H : RecData e A Po D P1 P2 R0 R1 R2) : Lib.Torus.OS e 0 (-4) (Mn A Po e) := by
  obtain ⟨B, hB⟩ := H.hPo
  obtain ⟨B', hB'⟩ := H.hA
  have hg := (os_gS (ι := ι) H.he).toZero
  have hc := Lib.Torus.OS.const (e := e) Po hB 0
  have h1 := hc.mul H.he (hg.mul H.he (hc.mul H.he hg)).neg
  have h2 := Lib.Torus.OS.moyal2 H.he hB' (os_mS) (os_gS H.he)
  exact h1.add h2

/-- The bracket in the recursion for `𝒪̂_2`. -/
def Qn (A : Λ → Matrix ι ι ℝ) (e : Λ → ℝ) (D P1 P2 R0 R1 : Λ → Lib.Torus.MF ι ι) (l : Λ) : Lib.Torus.MF ι ι := fun k =>
  P1 l k * R1 l k + P2 l k * R0 l k +
    moyal1 (A l) (fun k => mS ι (e l) k + D l k) (R1 l) k + moyal1 (A l) (P1 l) (R0 l) k +
    moyal2 (A l) (fun k => mS ι (e l) k + D l k) (R0 l) k

theorem osErr (H : RecData e A Po D P1 P2 R0 R1 R2) :
    Lib.Torus.OS e 0 (-3) fun l k => Qn A e D P1 P2 R0 R1 l k - Mn A Po e l k := by
  obtain ⟨B, hB⟩ := H.hPo
  obtain ⟨B', hB'⟩ := H.hA
  have hc := Lib.Torus.OS.const (e := e) Po hB 0
  have t1 := H.hP1o.toZero.mul H.he H.osR1.toZero
  have t2 := hc.mul H.he H.osE1.toZero
  have t3 := (H.hP2.mul H.he H.osR0.toZero).mono H.he (show (-3 : ℤ) ≤ 0 + -2 by norm_num)
  have t4 := Lib.Torus.OS.moyal1 H.he hB' os_mS.pred H.osE1
  have t5 := Lib.Torus.OS.moyal1 H.he hB' H.hD.pred H.osR1
  have t6 := Lib.Torus.OS.moyal1 H.he hB' H.hP1o H.osR0.pred
  have t7 := Lib.Torus.OS.moyal2 H.he hB' (os_mS) H.osE0
  have t8 := Lib.Torus.OS.moyal2 H.he hB' H.hD H.osR0
  refine (((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8).congr fun l k => ?_
  have s1 : R1 l = fun k => -(gS ι (e l) k * (Po l * gS ι (e l) k)) +
      (R1 l k - -(gS ι (e l) k * (Po l * gS ι (e l) k))) := by funext k; abel
  have s1' : Lib.Torus.Sm fun k => -(gS ι (e l) k * (Po l * gS ι (e l) k)) := by
    have hg := sm_gS (ι := ι) (H.he l).1
    simpa only [neg_one_smul] using (hg.mul ((Lib.Torus.sm_const (Po l)).mul hg)).smul (-1)
  have q1 : moyal1 (A l) (fun k => mS ι (e l) k + D l k) (R1 l) k =
      moyal1 (A l) (mS ι (e l)) (fun k => R1 l k - -(gS ι (e l) k * (Po l * gS ι (e l) k))) k +
        moyal1 (A l) (D l) (R1 l) k := by
    rw [Lib.Torus.moyal1_add_left _ (sm_mS _) (H.hD.1 l)]
    congr 1
    conv_lhs => rw [s1]
    rw [Lib.Torus.moyal1_add_right _ _ s1' (H.osE1.1 l), moyal1_mgPg _ _ (H.he l).1, zero_add]
  have q2 : moyal1 (A l) (P1 l) (R0 l) k = moyal1 (A l) (fun k => P1 l k - Po l) (R0 l) k := by
    have s : P1 l = fun k => (P1 l k - Po l) + Po l := by funext k; abel
    conv_lhs => rw [s]
    rw [Lib.Torus.moyal1_add_left _ (H.hP1o.1 l) (Lib.Torus.sm_const _), Lib.Torus.moyal1_const_left, add_zero]
  have q3 : moyal2 (A l) (fun k => mS ι (e l) k + D l k) (R0 l) k =
      moyal2 (A l) (mS ι (e l)) (gS ι (e l)) k +
        moyal2 (A l) (mS ι (e l)) (fun k => R0 l k - gS ι (e l) k) k + moyal2 (A l) (D l) (R0 l) k := by
    rw [Lib.Torus.moyal2_add_left _ (sm_mS _) (H.hD.1 l)]
    congr 1
    conv_lhs => rw [r0_split (R0 l) (e l)]
    rw [Lib.Torus.moyal2_add_right _ _ (sm_gS (H.he l).1) (H.osE0.1 l)]
  simp only [Qn, Mn]
  rw [q1, q2, q3]
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

theorem R2_eq (H : RecData e A Po D P1 P2 R0 R1 R2) (l : Λ) (k : Dir → ℝ) :
    R2 l k = -(R0 l k * Qn A e D P1 P2 R0 R1 l k) := by
  have h := congrArg (fun M => R0 l k * M) (H.r2 l k)
  have e0 : (mS ι (e l) k + D l k) * R2 l k + P1 l k * R1 l k + P2 l k * R0 l k +
      moyal1 (A l) (fun k => mS ι (e l) k + D l k) (R1 l) k + moyal1 (A l) (P1 l) (R0 l) k +
      moyal2 (A l) (fun k => mS ι (e l) k + D l k) (R0 l) k =
      (mS ι (e l) k + D l k) * R2 l k + Qn A e D P1 P2 R0 R1 l k := by
    simp only [Qn]; abel
  simp only [e0, Matrix.mul_zero] at h
  rw [Matrix.mul_add, ← Matrix.mul_assoc, H.l0, Matrix.one_mul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The comparison** (11:441): `𝒪̂_2 - 𝒪°_2` has order `-5`. -/
theorem main (H : RecData e A Po D P1 P2 R0 R1 R2) :
    Lib.Torus.Ord0 e (-5) fun l k => R2 l k - -(gS ι (e l) k * Mn A Po e l k) := by
  have h1 := H.osE0.toZero.mul H.he H.osMn
  have h2 := H.osR0.toZero.mul H.he H.osErr
  refine ((h1.add h2).neg.congr (G := fun l k => R2 l k - -(gS ι (e l) k * Mn A Po e l k)) fun l k => ?_).zero
  rw [H.R2_eq l k]
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

end RecData

end YMFlow.M2.Proofs.Slope
