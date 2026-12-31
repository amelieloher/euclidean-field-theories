module

public import YMFlow.M2.Proofs.DetInterp.Blk

/-!
# x.detinterp, helper: the blocking map `Φ(𝒪) = 𝒢 · blk(𝒪(λt)) · 𝒢'*` (Step 1, 11:346)

`Sc λ 𝒪` is the `t`-kernel of `𝒪` at `λt`; `diagK d` is the kernel which is `d(y)` on the diagonal, a gauge
rotation of the fine coordinates. With `d` unitary (`UnitL`, `UnitR`) the map `bconj` is multiplicative,
linear, maps `1` to `1`, and multiplies the traces of kernels with a constant diagonal by `λⁿb⁴`. Hence for
`λ = b⁻²` it preserves `[t²]Tr log` (`trLog_bconj`, as the library's `trLog_blk`, along the path).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Matrix Set

namespace YMFlow.M2.Proofs.DetInterp

variable {ι ι' ι'' : Type}

/-! ## The `t`-kernel at `λt` -/

/-- The coefficients `λⁿ𝒪^{[n]}`. -/
def Sc (s : ℝ) (O : TKernel ι ι') : TKernel ι ι' := fun n => s ^ (n : ℕ) • O n

theorem comp_smul [Fintype ι'] (c d : ℝ) (K : KernelM ι ι') (L : KernelM ι' ι'') :
    (c • K).comp (d • L) = (c * d) • K.comp L := by
  funext y y''
  simp only [KernelM.comp, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [tsum_const_smul'' (d * c), mul_comm d c]

theorem Sc_mul [Fintype ι'] (s : ℝ) (O : TKernel ι ι') (O' : TKernel ι' ι'') :
    (Sc s O).mul (Sc s O') = Sc s (O.mul O') := by
  funext n y y''
  simp only [TKernel.mul, Sc, comp_smul, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [← pow_add, h]
  · rw [smul_zero]

theorem Sc_one [DecidableEq ι] (s : ℝ) : Sc s (TKernel.one : TKernel ι ι) = TKernel.one := by
  funext n y y'
  simp only [Sc, TKernel.one, Pi.smul_apply]
  by_cases h : n = 0
  · subst h; simp
  · simp [h]

theorem Sc_adj (s : ℝ) (O : TKernel ι ι') : (Sc s O).adj = Sc s O.adj := by
  funext n y y'
  simp [Sc, TKernel.adj, Matrix.transpose_smul]

theorem Sc_add (s : ℝ) (O O' : TKernel ι ι') : Sc s (O + O') = Sc s O + Sc s O' := by
  funext n; simp [Sc, smul_add]

theorem Sc_sub (s : ℝ) (O O' : TKernel ι ι') : Sc s (O - O') = Sc s O - Sc s O' := by
  funext n; simp [Sc, smul_sub]

theorem Sc_smul (s r : ℝ) (O : TKernel ι ι') : Sc s (r • O) = r • Sc s O := by
  funext n; simp [Sc, smul_comm (s ^ (n : ℕ)) r]

theorem Sc_KBt (s : ℝ) {O : TKernel ι ι'} (hO : KBt O.toC) : KBt (Sc s O).toC := fun n => by
  have h := KB_smul ((s ^ (n : ℕ) : ℝ) : ℂ) (hO n)
  convert h using 1
  funext y y'
  ext i j
  simp [Sc, TKernel.toC, KernelM.toC]

theorem Tr_Sc [Fintype ι] (s : ℝ) (O : TKernel ι ι) (n : Fin 3) : (Sc s O).Tr n = s ^ (n : ℕ) * O.Tr n := by
  simp [TKernel.Tr, Sc, Matrix.trace_smul]

/-! ## Diagonal kernels -/

/-- The kernel `d(y)` on the diagonal. -/
def diagK (d : Fin 3 → Pt ℤ → Matrix ι ι ℝ) : TKernel ι ι := fun n y y' => if y = y' then d n y else 0

/-- Polynomial bounds of the diagonal. -/
def PolyB (d : Fin 3 → Pt ℤ → Matrix ι ι ℝ) : Prop :=
  ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧ ∀ n y i j, |d n y i j| ≤ C * (1 + (pdist y 0 : ℝ)) ^ p

/-- `d*d = 1` modulo `t³`. -/
def UnitL [Fintype ι] [DecidableEq ι] (d : Fin 3 → Pt ℤ → Matrix ι ι ℝ) : Prop :=
  ∀ y (n : Fin 3), (∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then (d a y).transpose * d c y else 0) =
    if n = 0 then 1 else 0

/-- `dd* = 1` modulo `t³`. -/
def UnitR [Fintype ι] [DecidableEq ι] (d : Fin 3 → Pt ℤ → Matrix ι ι ℝ) : Prop :=
  ∀ y (n : Fin 3), (∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then d a y * (d c y).transpose else 0) =
    if n = 0 then 1 else 0

theorem diag_comp [Fintype ι'] (A : Pt ℤ → Matrix ι ι' ℝ) (L : KernelM ι' ι'') (y y'' : Pt ℤ) :
    KernelM.comp (fun y y' => if y = y' then A y else 0) L y y'' = A y * L y y'' := by
  simp only [KernelM.comp]
  rw [tsum_eq_single y fun u hu => by rw [if_neg (Ne.symm hu), Matrix.zero_mul], if_pos rfl]

theorem comp_diag [Fintype ι'] (K : KernelM ι ι') (A : Pt ℤ → Matrix ι' ι'' ℝ) (y y'' : Pt ℤ) :
    K.comp (fun y y' => if y = y' then A y else 0) y y'' = K y y'' * A y'' := by
  simp only [KernelM.comp]
  rw [tsum_eq_single y'' fun u hu => by rw [if_neg hu, Matrix.mul_zero], if_pos rfl]

theorem diagK_mul [Fintype ι] (d : Fin 3 → Pt ℤ → Matrix ι ι ℝ) (O : TKernel ι ι') (n : Fin 3) (y y' : Pt ℤ) :
    (diagK d).mul O n y y' = ∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then d a y * O c y y' else 0 := by
  have e : ∀ a : Fin 3, diagK d a = fun y y' => if y = y' then d a y else 0 := fun a => rfl
  simp only [TKernel.mul, e, diag_comp]

theorem mul_diagK [Fintype ι'] (O : TKernel ι ι') (d : Fin 3 → Pt ℤ → Matrix ι' ι' ℝ) (n : Fin 3) (y y' : Pt ℤ) :
    O.mul (diagK d) n y y' = ∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then O a y y' * d c y' else 0 := by
  have e : ∀ a : Fin 3, diagK d a = fun y y' => if y = y' then d a y else 0 := fun a => rfl
  simp only [TKernel.mul, e, comp_diag]

theorem diagK_adj (d : Fin 3 → Pt ℤ → Matrix ι ι ℝ) :
    (diagK d).adj = diagK (fun n y => (d n y).transpose) := by
  funext n y y'
  simp only [TKernel.adj, diagK]
  by_cases h : y = y'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, Matrix.transpose_zero]

theorem diagK_KBt {d : Fin 3 → Pt ℤ → Matrix ι ι ℝ} (hd : PolyB d) : KBt (diagK d).toC := fun n => by
  obtain ⟨C, p, hC, h⟩ := hd
  refine ⟨1, C, p, one_pos, hC, fun y y' i j => ?_⟩
  simp only [TKernel.toC, KernelM.toC, Matrix.map_apply, diagK]
  by_cases hy : y = y'
  · subst hy
    rw [if_pos rfl, YMFlow.Lib.LatticeSym.pdist_self', Complex.norm_real, Real.norm_eq_abs]
    simpa using h n y i j
  · rw [if_neg hy, Matrix.zero_apply, Complex.ofReal_zero, norm_zero]
    positivity

theorem adj_mul_diagK [Fintype ι] [DecidableEq ι] {d : Fin 3 → Pt ℤ → Matrix ι ι ℝ} (hu : UnitL d) :
    (diagK d).adj.mul (diagK d) = TKernel.one := by
  rw [diagK_adj]
  funext n y y'
  rw [diagK_mul]
  simp only [diagK, TKernel.one]
  by_cases h : y = y'
  · subst h
    simp only [if_true, and_true]
    exact hu y n
  · simp [h]

theorem mul_adj_diagK [Fintype ι] [DecidableEq ι] {d : Fin 3 → Pt ℤ → Matrix ι ι ℝ} (hu : UnitR d) :
    (diagK d).mul (diagK d).adj = TKernel.one := by
  rw [diagK_adj]
  funext n y y'
  rw [diagK_mul]
  simp only [diagK, TKernel.one]
  by_cases h : y = y'
  · subst h
    simp only [if_true, and_true]
    exact hu y n
  · simp [h]

theorem Tr_diagK_mul [Fintype ι] (d : Fin 3 → Pt ℤ → Matrix ι ι ℝ) (Z : TKernel ι ι) (n : Fin 3) :
    ((diagK d).mul Z).Tr n = (Z.mul (diagK d)).Tr n := by
  have e : ∀ a c : Fin 3, (if (a : ℕ) + c = n then d a 0 * Z c 0 0 else 0).trace =
      (if (c : ℕ) + a = n then Z c 0 0 * d a 0 else 0).trace := by
    intro a c
    rw [add_comm]
    split_ifs
    · exact Matrix.trace_mul_comm _ _
    · rfl
  simp only [TKernel.Tr, diagK_mul, mul_diagK, Matrix.trace_sum, e]
  exact Finset.sum_comm

/-! ## The blocking map -/

variable {κ κ' κ'' : Type} [Fintype κ] [Fintype κ'] [Fintype κ''] {b : ℕ} {s : ℝ}

/-- `Φ(𝒪) = diagK d · blk(𝒪(st)) · (diagK d')*`. -/
def bconj (b : ℕ) (s : ℝ) (d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ)
    (d' : Fin 3 → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ) (O : TKernel (Fi 1 κ) (Fi 1 κ')) :
    TKernel (Fi b κ) (Fi b κ') :=
  (diagK d).mul ((bk b (Sc s O)).mul (diagK d').adj)

theorem kbt_mul' {ι ι' ι'' : Type} [Fintype ι'] {A : TKernel ι ι'} {B : TKernel ι' ι''} (hA : KBt A.toC)
    (hB : KBt B.toC) : KBt (A.mul B).toC := by
  rw [toC_mul hA hB]; exact KBt_cmul hA hB

theorem kbt_adj' {ι ι' : Type} {A : TKernel ι ι'} (hA : KBt A.toC) : KBt A.adj.toC := by
  rw [toC_adj]; exact kbt_adjC hA

theorem bconj_KBt (hb : 0 < b) {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    {d' : Fin 3 → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ} (hd : PolyB d) (hd' : PolyB d')
    {O : TKernel (Fi 1 κ) (Fi 1 κ')} (hO : KBt O.toC) : KBt (bconj b s d d' O).toC :=
  kbt_mul' (diagK_KBt hd) (kbt_mul' (bk_KBt hb (Sc_KBt s hO)) (kbt_adj' (diagK_KBt hd')))

theorem bconj_mul (hb : 0 < b) [DecidableEq κ'] {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    {d' : Fin 3 → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ} {d'' : Fin 3 → Pt ℤ → Matrix (Fi b κ'') (Fi b κ'') ℝ}
    (hd : PolyB d) (hd' : PolyB d') (hd'' : PolyB d'') (hu : UnitL d') {O : TKernel (Fi 1 κ) (Fi 1 κ')}
    {O' : TKernel (Fi 1 κ') (Fi 1 κ'')} (hO : KBt O.toC) (hO' : KBt O'.toC) :
    (bconj b s d d' O).mul (bconj b s d' d'' O') = bconj b s d d'' (O.mul O') := by
  have kD := diagK_KBt hd
  have kD' := diagK_KBt hd'
  have kD'a := kbt_adj' kD'
  have kD''a := kbt_adj' (diagK_KBt hd'')
  have kB := bk_KBt hb (Sc_KBt s hO)
  have kB' := bk_KBt hb (Sc_KBt s hO')
  unfold bconj
  rw [rmul_assoc kD (kbt_mul' kB kD'a) (kbt_mul' kD' (kbt_mul' kB' kD''a)),
    rmul_assoc kB kD'a (kbt_mul' kD' (kbt_mul' kB' kD''a)),
    ← rmul_assoc kD'a kD' (kbt_mul' kB' kD''a), adj_mul_diagK hu, rone_mul (kbt_mul' kB' kD''a),
    ← rmul_assoc kB kB' kD''a, bk_mul hb (Sc_KBt s hO) (Sc_KBt s hO'), Sc_mul]

theorem bconj_one (hb : 0 < b) [DecidableEq κ] {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    (hd : PolyB d) (hu : UnitR d) : bconj b s d d (TKernel.one : TKernel (Fi 1 κ) (Fi 1 κ)) = TKernel.one := by
  unfold bconj
  rw [Sc_one, bk_one hb, rone_mul (kbt_adj' (diagK_KBt hd)), mul_adj_diagK hu]

theorem bconj_add (hb : 0 < b) {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    {d' : Fin 3 → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ} (hd : PolyB d) (hd' : PolyB d')
    {O O' : TKernel (Fi 1 κ) (Fi 1 κ')} (hO : KBt O.toC) (hO' : KBt O'.toC) :
    bconj b s d d' (O + O') = bconj b s d d' O + bconj b s d d' O' := by
  have kB := bk_KBt hb (Sc_KBt s hO)
  have kB' := bk_KBt hb (Sc_KBt s hO')
  have kDa := kbt_adj' (diagK_KBt hd')
  unfold bconj
  rw [Sc_add, bk_add, radd_mul kB kB' kDa, rmul_add (diagK_KBt hd) (kbt_mul' kB kDa) (kbt_mul' kB' kDa)]

theorem bconj_sub (hb : 0 < b) {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    {d' : Fin 3 → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ} (hd : PolyB d) (hd' : PolyB d')
    {O O' : TKernel (Fi 1 κ) (Fi 1 κ')} (hO : KBt O.toC) (hO' : KBt O'.toC) :
    bconj b s d d' (O - O') = bconj b s d d' O - bconj b s d d' O' := by
  have kB := bk_KBt hb (Sc_KBt s hO)
  have kB' := bk_KBt hb (Sc_KBt s hO')
  have kDa := kbt_adj' (diagK_KBt hd')
  unfold bconj
  rw [Sc_sub, bk_sub, rsub_mul kB kB' kDa, rmul_sub (diagK_KBt hd) (kbt_mul' kB kDa) (kbt_mul' kB' kDa)]

theorem bconj_smul (hb : 0 < b) {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    {d' : Fin 3 → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ} (hd : PolyB d) (hd' : PolyB d') (r : ℝ)
    {O : TKernel (Fi 1 κ) (Fi 1 κ')} (hO : KBt O.toC) :
    bconj b s d d' (r • O) = r • bconj b s d d' O := by
  have kB := bk_KBt hb (Sc_KBt s hO)
  have kDa := kbt_adj' (diagK_KBt hd')
  unfold bconj
  rw [Sc_smul, bk_smul, rsmul_mul r kB kDa, rmul_smul r (diagK_KBt hd) (kbt_mul' kB kDa)]

theorem bconj_adj (hb : 0 < b) {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    {d' : Fin 3 → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ} (hd : PolyB d) (hd' : PolyB d')
    {O : TKernel (Fi 1 κ) (Fi 1 κ')} (hO : KBt O.toC) :
    (bconj b s d d' O).adj = bconj b s d' d O.adj := by
  unfold bconj
  rw [YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_mul, YMFlow.Lib.SUChart.adj_adj,
    rmul_assoc (diagK_KBt hd') (kbt_adj' (bk_KBt hb (Sc_KBt s hO))) (kbt_adj' (diagK_KBt hd)), bk_adj,
    Sc_adj]

theorem bconj_Tr (hb : 0 < b) [DecidableEq κ] {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ} (hd : PolyB d)
    (hu : UnitL d) {O : TKernel (Fi 1 κ) (Fi 1 κ)} (hO : KBt O.toC) (n : Fin 3) (hdg : ∀ x, O n x x = O n 0 0) :
    (bconj b s d d O).Tr n = s ^ (n : ℕ) * (b : ℝ) ^ 4 * O.Tr n := by
  have kD := diagK_KBt hd
  have kB := bk_KBt hb (Sc_KBt s hO)
  unfold bconj
  rw [Tr_diagK_mul, rmul_assoc kB (kbt_adj' kD) kD, adj_mul_diagK hu, rmul_one kB,
    bk_Tr n (fun x => by simp only [Sc, Pi.smul_apply, hdg x]), Tr_Sc]
  ring

/-- **`[t²]Tr log` is invariant under the blocking map with `λ = b⁻²`.** -/
theorem trLog_bconj (hb : 0 < b) [DecidableEq κ] {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    (hd : PolyB d) (hu : UnitL d) (hu' : UnitR d) {adE : Matrix (Fi 1 κ) (Fi 1 κ) ℝ}
    {adE' : Matrix (Fi b κ) (Fi b κ) ℝ} (hA : adE.transpose = -adE) (hA' : adE'.transpose = -adE')
    {M : TKernel (Fi 1 κ) (Fi 1 κ)} {M' : TKernel (Fi b κ) (Fi b κ)} (hM : M2.IsPosCov adE M)
    (hM' : M2.IsPosCov adE' M') (h : M' = bconj b ((b : ℝ) ^ 2)⁻¹ d d M) : M'.trLog 2 = M.trLog 2 := by
  have hMc : M2.IsCov adE adE M := ⟨_, hM.choose_spec.1⟩
  have hM'c : M2.IsCov adE' adE' M' := ⟨_, hM'.choose_spec.1⟩
  have k1 := isCov_kbt (isCov_one (adE := adE))
  have kM := isCov_kbt hMc
  have kM1 := isCov_kbt (isCov_sub hMc (isCov_one (adE := adE)))
  have eM1 : M' - TKernel.one = bconj b ((b : ℝ) ^ 2)⁻¹ d d (M - TKernel.one) := by
    rw [bconj_sub hb hd hd kM k1, bconj_one hb hd hu', h]
  have hz : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => (TKernel.one + s • (M' - TKernel.one)).trLog 2 - (TKernel.one + s • (M - TKernel.one)).trLog 2)
      0 (Icc 0 1) θ := by
    intro θ hθ
    refine ((path_deriv hA' hM' 2 hθ).sub (path_deriv hA hM 2 hθ)).congr_deriv ?_
    have pB := pos_path hM hθ
    have pB' := pos_path hM' hθ
    have cB := isCov_add (isCov_one (adE := adE)) (isCov_smul θ (isCov_sub hMc (isCov_one (adE := adE))))
    have cB' := isCov_add (isCov_one (adE := adE')) (isCov_smul θ (isCov_sub hM'c (isCov_one (adE := adE'))))
    obtain ⟨hBi, hB1, -⟩ := inv_props cB pB.2
    obtain ⟨hBi', -, hB2'⟩ := inv_props cB' pB'.2
    have ePath : TKernel.one + θ • (M' - TKernel.one) =
        bconj b ((b : ℝ) ^ 2)⁻¹ d d (TKernel.one + θ • (M - TKernel.one)) := by
      rw [bconj_add hb hd hd k1 (isCov_kbt (isCov_smul θ (isCov_sub hMc (isCov_one (adE := adE))))),
        bconj_smul hb hd hd θ kM1, bconj_one hb hd hu', eM1]
    have eInv : (TKernel.one + θ • (M' - TKernel.one)).inv =
        bconj b ((b : ℝ) ^ 2)⁻¹ d d (TKernel.one + θ • (M - TKernel.one)).inv := by
      refine rinv_unique (isCov_kbt cB') (isCov_kbt hBi') (bconj_KBt hb hd hd (isCov_kbt hBi)) hB2' ?_
      rw [ePath, bconj_mul hb hd hd hd hu (isCov_kbt cB) (isCov_kbt hBi), hB1, bconj_one hb hd hu']
    obtain ⟨Oz, hOz⟩ := isCov_mul hBi (isCov_sub hMc (isCov_one (adE := adE)))
    rw [eInv, eM1, bconj_mul hb hd hd hd hu (isCov_kbt hBi) kM1,
      bconj_Tr hb hd hu (kbt_mul' (isCov_kbt hBi) kM1) 2
        (fun x => by rw [diag_eq hOz 2 x, diag_eq hOz 2 0])]
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    simp only [Fin.isValue, Fin.val_two]
    field_simp
    ring
  have e := eq_of_hasDeriv_zero zero_le_one hz
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, trLog_one] at e
  linarith

end YMFlow.M2.Proofs.DetInterp
