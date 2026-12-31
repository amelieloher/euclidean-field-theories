module

public import YMFlow.M2.Proofs.DetInterp.Assemble
public import YMFlow.Lib.Graphs.PD1

/-!
# x.detinterp, helper: blocking a kernel on `ℤ⁴` into cells of side `b` (Step 1, 11:346)

A kernel `𝒪` on `ℤ⁴` with coordinates `κ` at each point is a kernel on the coarse lattice with coordinates
`(Dir → Fin b) × κ` (an offset in the cell and a coordinate): `bk b 𝒪 (y,y') ((r,k),(r',k')) =
𝒪(by+r, by'+r') (k,k')`. Blocking is multiplicative, linear, preserves the bounds `KB`, commutes with
adjoints and maps `1` to `1`; on kernels with a constant diagonal the trace is multiplied by `b⁴`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Matrix

namespace YMFlow.M2.Proofs.DetInterp

/-- Coordinates on a cell of side `b`: an offset and a coordinate. -/
abbrev Fi (b : ℕ) (κ : Type) : Type := (Dir → Fin b) × κ

/-- The fine point `by + r`. -/
def fp (b : ℕ) (y : Pt ℤ) (r : Dir → Fin b) : Pt ℤ := fun α => (b : ℤ) * y α + (r α : ℤ)

theorem cellZ_fp {b : ℕ} (hb : 0 < b) (y : Pt ℤ) (r : Dir → Fin b) : M2.cellZ b (fp b y r) = y := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  funext l
  simp only [M2.cellZ, fp]
  rw [add_comm, Int.add_mul_ediv_left _ _ hb'.ne', Int.ediv_eq_zero_of_lt (by positivity)
    (by exact_mod_cast (r l).2), zero_add]

theorem cellOff_fp {b : ℕ} (hb : 0 < b) (y : Pt ℤ) (r : Dir → Fin b) :
    YMFlow.Lib.Graphs.cellOff b hb (fp b y r) = r := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  funext l
  refine Fin.ext ?_
  simp only [YMFlow.Lib.Graphs.cellOff, fp]
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (r l).2)]
  simp

theorem fp_cell {b : ℕ} (hb : 0 < b) (x : Pt ℤ) :
    fp b (M2.cellZ b x) (YMFlow.Lib.Graphs.cellOff b hb x) = x := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  funext l
  simp only [fp, YMFlow.Lib.Graphs.cellOff, M2.cellZ]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg (x l) hb'.ne')]
  exact Int.mul_ediv_add_emod (x l) b

theorem fp_inj {b : ℕ} (hb : 0 < b) {y y' : Pt ℤ} {r r' : Dir → Fin b} :
    fp b y r = fp b y' r' ↔ y = y' ∧ r = r' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← cellZ_fp hb y r, h, cellZ_fp hb]
    · rw [← cellOff_fp hb y r, h, cellOff_fp hb]
  · rintro ⟨rfl, rfl⟩; rfl

/-- `ℤ⁴ ≅ ℤ⁴ × {0,…,b-1}⁴`, `x = by + r`. -/
def fpEquiv (b : ℕ) (hb : 0 < b) : Pt ℤ × (Dir → Fin b) ≃ Pt ℤ where
  toFun x := fp b x.1 x.2
  invFun x := (M2.cellZ b x, YMFlow.Lib.Graphs.cellOff b hb x)
  left_inv x := Prod.ext (cellZ_fp hb x.1 x.2) (cellOff_fp hb x.1 x.2)
  right_inv x := fp_cell hb x

theorem tsum_fp {b : ℕ} (hb : 0 < b) {g : Pt ℤ → ℝ} (hg : Summable g) :
    ∑' x, g x = ∑' y, ∑ r : Dir → Fin b, g (fp b y r) := by
  rw [← (fpEquiv b hb).tsum_eq]
  have hs : Summable (fun x : Pt ℤ × (Dir → Fin b) => g (fp b x.1 x.2)) :=
    (fpEquiv b hb).summable_iff.2 hg
  change ∑' x : Pt ℤ × (Dir → Fin b), g (fp b x.1 x.2) = _
  rw [hs.tsum_prod' fun y => (hasSum_fintype _).summable]
  simp [tsum_fintype]

/-! ## Distances -/

theorem pdist_fp_zero {b : ℕ} (y : Pt ℤ) (r : Dir → Fin b) :
    (pdist (fp b y r) 0 : ℝ) ≤ b * pdist y 0 + b := by
  have h : pdist (fp b y r) 0 ≤ b * pdist y 0 + b := by
    rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
    intro k
    have h1 := YMFlow.Lib.LatticeSym.natAbs_le_pdist y 0 k
    have hr : ((r k : ℕ) : ℤ) < b := by exact_mod_cast (r k).2
    have hr0 : (0 : ℤ) ≤ ((r k : ℕ) : ℤ) := by positivity
    simp only [fp, Pi.zero_apply, sub_zero] at h1 ⊢
    zify at h1 ⊢
    have h2 := abs_add_le ((b : ℤ) * y k) ((r k : ℕ) : ℤ)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b), abs_of_nonneg hr0] at h2
    have h3 : (b : ℤ) * |y k| ≤ b * (pdist y 0 : ℤ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  exact_mod_cast h

theorem pdist_le_fp {b : ℕ} (hb : 0 < b) (y y' : Pt ℤ) (r r' : Dir → Fin b) :
    (pdist y y' : ℝ) ≤ pdist (fp b y r) (fp b y' r') + b := by
  have h : pdist y y' ≤ pdist (fp b y r) (fp b y' r') + b := by
    rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
    intro k
    have h1 := YMFlow.Lib.LatticeSym.natAbs_le_pdist (fp b y r) (fp b y' r') k
    have hr : ((r k : ℕ) : ℤ) < b := by exact_mod_cast (r k).2
    have hr' : ((r' k : ℕ) : ℤ) < b := by exact_mod_cast (r' k).2
    have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
    simp only [fp] at h1
    zify at h1 ⊢
    have e : (b : ℤ) * y k + ((r k : ℕ) : ℤ) - ((b : ℤ) * y' k + ((r' k : ℕ) : ℤ)) =
        b * (y k - y' k) + (((r k : ℕ) : ℤ) - ((r' k : ℕ) : ℤ)) := by ring
    rw [e] at h1
    have h2 := abs_sub_abs_le_abs_sub ((b : ℤ) * (y k - y' k)) (-(((r k : ℕ) : ℤ) - ((r' k : ℕ) : ℤ)))
    rw [sub_neg_eq_add, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b), abs_neg] at h2
    have h3 : |((r k : ℕ) : ℤ) - ((r' k : ℕ) : ℤ)| ≤ b := by
      rw [_root_.abs_le]; constructor <;> linarith [(by positivity : (0 : ℤ) ≤ ((r k : ℕ) : ℤ)),
        (by positivity : (0 : ℤ) ≤ ((r' k : ℕ) : ℤ))]
    have h4 : |y k - y' k| ≤ b * |y k - y' k| := le_mul_of_one_le_left (abs_nonneg _) hb'
    linarith
  exact_mod_cast h

/-! ## Blocked kernels -/

variable {κ κ' κ'' : Type}

/-- The blocked kernel `𝒪(by+r, by'+r')(k,k')`. -/
def blkM (b : ℕ) (K : KernelM (Fi 1 κ) (Fi 1 κ')) : KernelM (Fi b κ) (Fi b κ') :=
  fun y y' a a' => K (fp b y a.1) (fp b y' a'.1) (0, a.2) (0, a'.2)

/-- The blocked `t`-kernel. -/
def bk (b : ℕ) (O : TKernel (Fi 1 κ) (Fi 1 κ')) : TKernel (Fi b κ) (Fi b κ') :=
  fun n => blkM b (O n)

theorem blkM_KB {b : ℕ} (hb : 0 < b) {K : KernelM (Fi 1 κ) (Fi 1 κ')} (hK : KB K.toC) :
    KB (blkM b K).toC := by
  obtain ⟨c, C, p, hc, hC, hK⟩ := hK
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨c, C * ((b : ℝ) + 1) ^ p * Real.exp (c * b), p, hc, by positivity, fun y y' a a' => ?_⟩
  have h := hK (fp b y a.1) (fp b y' a'.1) (0, a.2) (0, a'.2)
  simp only [KernelM.toC, Matrix.map_apply, blkM] at h ⊢
  refine h.trans ?_
  have e1 : (1 + (pdist (fp b y a.1) 0 : ℝ)) ^ p ≤ ((b : ℝ) + 1) ^ p * (1 + pdist y 0) ^ p := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ p
    nlinarith [pdist_fp_zero y a.1, YMFlow.Lib.Series.pdist_nonneg' y 0]
  have e2 : Real.exp (-(c * pdist (fp b y a.1) (fp b y' a'.1))) ≤
      Real.exp (c * b) * Real.exp (-(c * pdist y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [pdist_le_fp hb y y' a.1 a'.1]
  calc C * (1 + (pdist (fp b y a.1) 0 : ℝ)) ^ p * Real.exp (-(c * pdist (fp b y a.1) (fp b y' a'.1)))
      ≤ C * (((b : ℝ) + 1) ^ p * (1 + pdist y 0) ^ p) * (Real.exp (c * b) * Real.exp (-(c * pdist y y'))) := by
        gcongr
    _ = _ := by ring

theorem bk_KBt {b : ℕ} (hb : 0 < b) {O : TKernel (Fi 1 κ) (Fi 1 κ')} (hO : KBt O.toC) :
    KBt (bk b O).toC := fun n => blkM_KB hb (hO n)

theorem sum_fi1 [Fintype κ] (g : Fi 1 κ → ℝ) : ∑ l, g l = ∑ k, g (0, k) := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

theorem blkM_comp [Fintype κ'] {b : ℕ} (hb : 0 < b) {K : KernelM (Fi 1 κ) (Fi 1 κ')}
    {L : KernelM (Fi 1 κ') (Fi 1 κ'')} (hK : KB K.toC) (hL : KB L.toC) :
    (blkM b K).comp (blkM b L) = blkM b (K.comp L) := by
  funext y y''
  ext a a''
  have hs := summable_real (blkM_KB hb hK) (blkM_KB hb hL) y y''
  have hs' := summable_real hK hL (fp b y a.1) (fp b y'' a''.1)
  show (∑' u, blkM b K y u * blkM b L u y'') a a'' =
    (∑' u, K (fp b y a.1) u * L u (fp b y'' a''.1)) (0, a.2) (0, a''.2)
  have hg : Summable fun u => (K (fp b y a.1) u * L u (fp b y'' a''.1)) (0, a.2) (0, a''.2) :=
    Pi.summable.1 (Pi.summable.1 hs' (0, a.2)) (0, a''.2)
  rw [mat_tsum_apply_real hs, mat_tsum_apply_real hs', tsum_fp hb hg]
  refine tsum_congr fun y' => ?_
  simp only [Matrix.mul_apply, blkM]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_fi1]

theorem bk_mul [Fintype κ'] {b : ℕ} (hb : 0 < b) {O : TKernel (Fi 1 κ) (Fi 1 κ')}
    {O' : TKernel (Fi 1 κ') (Fi 1 κ'')} (hO : KBt O.toC) (hO' : KBt O'.toC) :
    (bk b O).mul (bk b O') = bk b (O.mul O') := by
  funext n y y''
  have key : ∀ i j : Fin 3, (blkM b (O i)).comp (blkM b (O' j)) = blkM b ((O i).comp (O' j)) :=
    fun i j => blkM_comp hb (hO i) (hO' j)
  simp only [TKernel.mul, bk, key]
  ext a a''
  simp only [blkM, TKernel.mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

theorem bk_adj {b : ℕ} (O : TKernel (Fi 1 κ) (Fi 1 κ')) : (bk b O).adj = bk b O.adj := rfl

theorem bk_add {b : ℕ} (O O' : TKernel (Fi 1 κ) (Fi 1 κ')) : bk b (O + O') = bk b O + bk b O' := rfl

theorem bk_sub {b : ℕ} (O O' : TKernel (Fi 1 κ) (Fi 1 κ')) : bk b (O - O') = bk b O - bk b O' := rfl

theorem bk_smul {b : ℕ} (s : ℝ) (O : TKernel (Fi 1 κ) (Fi 1 κ')) : bk b (s • O) = s • bk b O := rfl

theorem bk_one [DecidableEq κ] {b : ℕ} (hb : 0 < b) :
    bk b (TKernel.one : TKernel (Fi 1 κ) (Fi 1 κ)) = TKernel.one := by
  funext n y y'
  ext a a'
  simp only [bk, blkM, TKernel.one, fp_inj hb]
  by_cases h : n = 0 ∧ y = y'
  · rw [if_pos h]
    by_cases h' : a.1 = a'.1
    · rw [if_pos ⟨h.1, h.2, h'⟩]
      simp only [Matrix.one_apply, true_and, h', Prod.ext_iff]
    · rw [if_neg (fun h'' => h' h''.2.2)]
      simp only [Matrix.zero_apply, Matrix.one_apply, Prod.ext_iff, h', false_and, if_false]
  · rw [if_neg h, if_neg (fun h'' => h ⟨h''.1, h''.2.1⟩)]
    rfl

/-- On a kernel with a constant diagonal the trace of the blocked kernel is `b⁴` times the trace. -/
theorem bk_Tr [Fintype κ] {b : ℕ} {O : TKernel (Fi 1 κ) (Fi 1 κ)} (n : Fin 3)
    (hd : ∀ x, O n x x = O n 0 0) : (bk b O).Tr n = (b : ℝ) ^ 4 * O.Tr n := by
  simp only [TKernel.Tr, Matrix.trace, Matrix.diag, bk, blkM]
  rw [Fintype.sum_prod_type, sum_fi1]
  simp only [hd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rfl

end YMFlow.M2.Proofs.DetInterp
