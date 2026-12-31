module

public import YMFlow.M2.Proofs.DetInterp.Conj

/-!
# x.detinterp, helper: the gauge rotation of the cells (Step 1, 11:32-35, 11:346)

`g_∘(x) = exp((t/b²)φ(x)X)` with `φ(x) = x₀(x₁ mod b)` (library `cellTreeGaugeZ_magField`) acts on the
coordinates of a fine field or function at `x` by `E(tw)`, `w = φ(x)/b²` (`gfun`); its Taylor coefficients
`gdat` are unitary modulo `t³` and grow polynomially.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Taylor Matrix

namespace YMFlow.M2.Proofs.DetInterp

variable {N : ℕ} {ι ρ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq ρ]

/-- The Taylor coefficients of `E(tw)`. -/
def exD (X : Lie N) (w : ℝ) : Fin 3 → LieEnd N := ![1, w • adMat X, (w ^ 2 / 2) • (adMat X * adMat X)]

/-- The Taylor coefficients of the rotation: `exD` on each fibre of `rest`. -/
def gdat (X : Lie N) (rest : ι → ρ) (lie : ι → LieIdx N) (wf : Pt ℤ → ρ → ℝ) :
    Fin 3 → Pt ℤ → Matrix ι ι ℝ :=
  fun n y i j => if rest i = rest j then exD X (wf y (rest i)) n (lie i) (lie j) else 0

/-- The rotation `E(t wf(y, rest))` on each fibre of `rest`. -/
def gfun (X : Lie N) (rest : ι → ρ) (lie : ι → LieIdx N) (wf : Pt ℤ → ρ → ℝ) (t : ℝ) (y : Pt ℤ) :
    Matrix ι ι ℝ :=
  fun i j => if rest i = rest j then Ead X (t * wf y (rest i)) (lie i) (lie j) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem TD_gfun (X : Lie N) (rest : ι → ρ) (lie : ι → LieIdx N) (wf : Pt ℤ → ρ → ℝ) (y : Pt ℤ) (i j : ι) :
    TD (fun t => gfun X rest lie wf t y i j) (fun n => gdat X rest lie wf n y i j) := by
  unfold gfun gdat
  by_cases h : rest i = rest j
  · simp only [if_pos h]
    convert TD_Ead X (wf y (rest i)) (lie i) (lie j) using 1
    funext n; fin_cases n <;> simp [exD, Matrix.smul_apply]
  · simp only [if_neg h]
    convert TD.const (0 : ℝ) using 1
    funext n; fin_cases n <;> rfl

theorem exD_unitL (X : Lie N) (w : ℝ) (n : Fin 3) :
    (∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then (exD X w a).transpose * exD X w c else 0) =
      if n = 0 then 1 else 0 := by
  have hT := YMFlow.Lib.SUChart.adMat_transpose X
  fin_cases n <;>
    simp [Fin.sum_univ_three, exD, Matrix.transpose_smul, Matrix.transpose_mul, hT, smul_smul]
  module

theorem exD_unitR (X : Lie N) (w : ℝ) (n : Fin 3) :
    (∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then exD X w a * (exD X w c).transpose else 0) =
      if n = 0 then 1 else 0 := by
  have hT := YMFlow.Lib.SUChart.adMat_transpose X
  fin_cases n <;>
    simp [Fin.sum_univ_three, exD, Matrix.transpose_smul, Matrix.transpose_mul, hT, smul_smul]
  module

/-- The matrix which is `F(ρ)` on the fibre of `ρ`. -/
def fibM (rest : ι → ρ) (lie : ι → LieIdx N) (F : ρ → LieEnd N) : Matrix ι ι ℝ :=
  fun i j => if rest i = rest j then F (rest i) (lie i) (lie j) else 0

omit [DecidableEq ι] in
theorem gdat_tmul {X : Lie N} {rest : ι → ρ} {lie : ι → LieIdx N} (hF : Fib rest lie) (wf : Pt ℤ → ρ → ℝ)
    (a c : Fin 3) (y : Pt ℤ) :
    (gdat X rest lie wf a y).transpose * gdat X rest lie wf c y =
      fibM rest lie (fun r => (exD X (wf y r) a).transpose * exD X (wf y r) c) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gdat, fibM]
  by_cases h : rest i = rest j
  · rw [if_pos h]
    rw [← fib_sum hF i (fun l => exD X (wf y (rest i)) a l (lie i) * exD X (wf y (rest i)) c l (lie j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : rest i = rest k
    · rw [if_pos hk, if_pos hk.symm, if_pos (hk.symm.trans h), hk]
    · rw [if_neg hk, if_neg (Ne.symm hk), zero_mul]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : rest k = rest i
    · rw [if_neg (show ¬ rest k = rest j from fun h' => h (hk.symm.trans h')), mul_zero]
    · rw [if_neg hk, zero_mul]

omit [DecidableEq ι] in
theorem gdat_mult {X : Lie N} {rest : ι → ρ} {lie : ι → LieIdx N} (hF : Fib rest lie) (wf : Pt ℤ → ρ → ℝ)
    (a c : Fin 3) (y : Pt ℤ) :
    gdat X rest lie wf a y * (gdat X rest lie wf c y).transpose =
      fibM rest lie (fun r => exD X (wf y r) a * (exD X (wf y r) c).transpose) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gdat, fibM]
  by_cases h : rest i = rest j
  · rw [if_pos h]
    rw [← fib_sum hF i (fun l => exD X (wf y (rest i)) a (lie i) l * exD X (wf y (rest i)) c (lie j) l)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : rest i = rest k
    · rw [if_pos hk, if_pos (show rest j = rest k from h.symm.trans hk), ← h, if_pos hk]
    · rw [if_neg hk, if_neg hk, zero_mul]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : rest i = rest k
    · rw [if_neg (show ¬ rest j = rest k from fun h' => h (hk.trans h'.symm)), mul_zero]
    · rw [if_neg hk, zero_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem fib_eq_iff {rest : ι → ρ} {lie : ι → LieIdx N} (hF : Fib rest lie) (i j : ι) :
    (rest i = rest j ∧ lie i = lie j) ↔ i = j := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ((hF i (lie i)).unique ⟨h1.symm, h2.symm⟩ ⟨rfl, rfl⟩).symm
  · rintro rfl; exact ⟨rfl, rfl⟩

omit [Fintype ι] in
theorem fibM_one {rest : ι → ρ} {lie : ι → LieIdx N} (hF : Fib rest lie) :
    fibM rest lie (fun _ => (1 : LieEnd N)) = 1 := by
  ext i j
  simp only [fibM]
  by_cases h1 : i = j
  · subst h1; simp
  · rw [Matrix.one_apply_ne h1]
    by_cases h : rest i = rest j
    · rw [if_pos h, Matrix.one_apply_ne]
      intro h2; exact h1 ((fib_eq_iff hF i j).1 ⟨h, h2⟩)
    · rw [if_neg h]

omit [Fintype ι] [DecidableEq ι] in
theorem fibM_zero (rest : ι → ρ) (lie : ι → LieIdx N) : fibM rest lie (fun _ => (0 : LieEnd N)) = 0 := by
  ext i j; simp [fibM]

omit [Fintype ι] [DecidableEq ι] in
theorem fibM_conv (rest : ι → ρ) (lie : ι → LieIdx N) (F : Fin 3 → Fin 3 → ρ → LieEnd N) (n : Fin 3) :
    (∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then fibM rest lie (F a c) else 0) =
      fibM rest lie (fun r => ∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then F a c r else 0) := by
  ext i j
  simp only [Matrix.sum_apply, fibM]
  by_cases h : rest i = rest j
  · simp only [if_pos h]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [fibM, h]
  · simp only [if_neg h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    split_ifs <;> simp [fibM, h]

theorem gdat_unitL {X : Lie N} {rest : ι → ρ} {lie : ι → LieIdx N} (hF : Fib rest lie) (wf : Pt ℤ → ρ → ℝ) :
    UnitL (gdat X rest lie wf) := by
  intro y n
  simp only [gdat_tmul hF wf]
  rw [fibM_conv, show (fun r => ∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then
      (exD X (wf y r) a).transpose * exD X (wf y r) c else 0) = fun _ => if n = 0 then 1 else 0 from
    funext fun r => exD_unitL X (wf y r) n]
  split_ifs
  · exact fibM_one hF
  · exact fibM_zero rest lie

theorem gdat_unitR {X : Lie N} {rest : ι → ρ} {lie : ι → LieIdx N} (hF : Fib rest lie) (wf : Pt ℤ → ρ → ℝ) :
    UnitR (gdat X rest lie wf) := by
  intro y n
  simp only [gdat_mult hF wf]
  rw [fibM_conv, show (fun r => ∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then
      exD X (wf y r) a * (exD X (wf y r) c).transpose else 0) = fun _ => if n = 0 then 1 else 0 from
    funext fun r => exD_unitR X (wf y r) n]
  split_ifs
  · exact fibM_one hF
  · exact fibM_zero rest lie

/-! ## Bounds -/

/-- A bound for the entries of `ad_X` and `ad_X²`. -/
def cX (X : Lie N) : ℝ := 1 + normA (adMat X) + normA (adMat X * adMat X)

theorem entry_le_normA {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Matrix κ κ' ℝ) (i : κ) (j : κ') :
    |A i j| ≤ normA A :=
  (Finset.single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (row_le_normA A i)

theorem abs_exD_le (X : Lie N) (w : ℝ) (n : Fin 3) (α β : LieIdx N) :
    |exD X w n α β| ≤ cX X * (1 + |w|) ^ 2 := by
  have h1 := entry_le_normA (adMat X) α β
  have h2 := entry_le_normA (adMat X * adMat X) α β
  have n1 := normA_nonneg (adMat X)
  have n2 := normA_nonneg (adMat X * adMat X)
  have hw := abs_nonneg w
  have hc : 1 ≤ cX X := by unfold cX; linarith
  have hs : 1 ≤ (1 + |w|) ^ 2 := by nlinarith
  fin_cases n
  · show |(1 : LieEnd N) α β| ≤ _
    rw [Matrix.one_apply]
    split_ifs <;> simp <;> nlinarith
  · show |(w • adMat X) α β| ≤ _
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    have : |adMat X α β| ≤ cX X := by unfold cX; linarith
    have h3 : |w| ≤ (1 + |w|) ^ 2 := by nlinarith
    calc |w| * |adMat X α β| ≤ (1 + |w|) ^ 2 * cX X := mul_le_mul h3 this (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · show |((w ^ 2 / 2) • (adMat X * adMat X)) α β| ≤ _
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    have : |(adMat X * adMat X) α β| ≤ cX X := by unfold cX; linarith
    have e : |w ^ 2 / 2| = |w| ^ 2 / 2 := by rw [abs_div, abs_pow]; norm_num
    rw [e]
    have h3 : |w| ^ 2 / 2 ≤ (1 + |w|) ^ 2 := by nlinarith
    calc |w| ^ 2 / 2 * |(adMat X * adMat X) α β| ≤ (1 + |w|) ^ 2 * cX X :=
          mul_le_mul h3 this (abs_nonneg _) (by positivity)
      _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
theorem gdat_poly (X : Lie N) (rest : ι → ρ) (lie : ι → LieIdx N) {wf : Pt ℤ → ρ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ y r, |wf y r| ≤ A * (1 + pdist y 0)) : PolyB (gdat X rest lie wf) := by
  have hc : 0 ≤ cX X := by unfold cX; linarith [normA_nonneg (adMat X), normA_nonneg (adMat X * adMat X)]
  refine ⟨cX X * (1 + A) ^ 2, 2, by positivity, fun n y i j => ?_⟩
  simp only [gdat]
  split_ifs
  · refine (abs_exD_le X _ n _ _).trans ?_
    have hP := YMFlow.Lib.Series.pdist_nonneg' y 0
    have h1 : 1 + |wf y (rest i)| ≤ (1 + A) * (1 + pdist y 0) := by nlinarith [hw y (rest i)]
    calc cX X * (1 + |wf y (rest i)|) ^ 2 ≤ cX X * ((1 + A) * (1 + pdist y 0)) ^ 2 := by
          gcongr
      _ = _ := by ring
  · simp only [abs_zero]; positivity

/-- The weight `φ(by + r)/b²` of the offset `r` at the coarse point `y`. -/
def wB (b : ℕ) (y : Pt ℤ) (r : Dir → Fin b) : ℝ := phB b (fp b y r) / (b : ℝ) ^ 2

theorem abs_wB_le {b : ℕ} (hb : 0 < b) (y : Pt ℤ) (r : Dir → Fin b) : |wB b y r| ≤ 1 * (1 + pdist y 0) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (0 : ℤ) < b := by exact_mod_cast hb
  have h0 : |((fp b y r) 0 : ℝ)| ≤ b * pdist y 0 + b := by
    have h := YMFlow.Lib.LatticeSym.natAbs_le_pdist (fp b y r) 0 0
    have h2 := pdist_fp_zero y r
    simp only [Pi.zero_apply, sub_zero] at h
    have h3 : |((fp b y r) 0 : ℝ)| = (((fp b y r) 0).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h3]
    exact (Nat.cast_le.2 h).trans h2
  have h1 : |(((fp b y r) 1 % (b : ℤ) : ℤ) : ℝ)| ≤ b := by
    have e1 := Int.emod_nonneg ((fp b y r) 1) hb1.ne'
    have e2 := Int.emod_lt_of_pos ((fp b y r) 1) hb1
    rw [abs_of_nonneg (by exact_mod_cast e1)]
    exact_mod_cast e2.le
  unfold wB phB
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ 2), div_le_iff₀ (by positivity)]
  have hP := YMFlow.Lib.Series.pdist_nonneg' y 0
  calc |((fp b y r) 0 : ℝ)| * |(((fp b y r) 1 % (b : ℤ) : ℤ) : ℝ)| ≤ (b * pdist y 0 + b) * b :=
        mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The rotation on fine fields. -/
def dG (X : Lie N) (b : ℕ) : Fin 3 → Pt ℤ → Matrix (CellIdx b N) (CellIdx b N) ℝ :=
  gdat X (fun a : CellIdx b N => (a.1, a.2.1)) (fun a => a.2.2) (fun y ρ => wB b y ρ.1)

/-- The rotation on fine functions. -/
def dV (X : Lie N) (b : ℕ) : Fin 3 → Pt ℤ → Matrix (FunIdx b N) (FunIdx b N) ℝ :=
  gdat X (fun a : FunIdx b N => a.1) (fun a => a.2) (fun y r => wB b y r)

theorem dG_props (X : Lie N) {b : ℕ} (hb : 0 < b) : PolyB (dG X b) ∧ UnitL (dG X b) ∧ UnitR (dG X b) :=
  ⟨gdat_poly X _ _ zero_le_one fun y ρ => abs_wB_le hb y ρ.1, gdat_unitL (fib_cell b) _,
    gdat_unitR (fib_cell b) _⟩

theorem dV_props (X : Lie N) {b : ℕ} (hb : 0 < b) : PolyB (dV X b) ∧ UnitL (dV X b) ∧ UnitR (dV X b) :=
  ⟨gdat_poly X _ _ zero_le_one fun y r => abs_wB_le hb y r, gdat_unitL (fib_fun b) _,
    gdat_unitR (fib_fun b) _⟩

end YMFlow.M2.Proofs.DetInterp
