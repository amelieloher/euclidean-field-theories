module

public import YMFlow.M3.Proofs.Kernels.AsyExp
public import YMFlow.M3.Proofs.Kernels.PadConv
public import YMFlow.M3.Proofs.Kernels.PolyU

/-!
# l.kernels, helper: the symbols of the continuum

For `r₀ = |k|²I`, `r₁ = BU = -2Ω⊗ad_X` (zero on the points), `r₂ = 0` the star inverse is `|k|^{-2}I`, `-BU|k|^{-4}`,
`BU²|k|^{-6} - ad_X²𝔮(k)|k|^{-8}`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {N : ℕ}

/-- The matrix `Ω` of the links, zero on the points. -/
def OmU : Option Dir → Option Dir → ℝ
  | some i, some j => OmegaM i j
  | _, _ => 0

/-- `-2Ω⊗ad_X`. -/
def BU (X : Lie N) : Matrix (Ui N) (Ui N) ℂ :=
  Matrix.of fun p p' => ((-2 * OmU p.1 p'.1 * adMat X p.2 p'.2 : ℝ) : ℂ)

/-- `|k|²` as a complex function. -/
def esqC (k : Dir → ℝ) : ℂ := (esq k : ℂ)

/-- `𝔮(k)` as a complex function. -/
def qfC (k : Dir → ℝ) : ℂ := 2 * ((k 0 : ℂ) * k 0) + 2 * ((k 1 : ℂ) * k 1) - esqC k

/-- `(|k|²I, BU, 0)`. -/
def rc (X : Lie N) : ℕ → (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ
  | 0 => fun k => esqC k • 1
  | 1 => fun _ => BU X
  | _ => fun _ => 0

/-- The inverse symbols of the continuum. -/
def gc (X : Lie N) : ℕ → (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ
  | 0 => fun k => rad 1 k • 1
  | 1 => fun k => rad 2 k • -BU X
  | 2 => fun k => rad 3 k • (BU X * BU X) + (qfC k * rad 4 k) • -(AmU X * AmU X)
  | _ => fun _ => 0

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma isSy_smulM {a : ℝ} {f : (Dir → ℝ) → ℂ} (hf : IsSy a f) (M : Matrix ι ι ℂ) : IsSy a fun k => f k • M :=
  isSy_of_entries fun i j => ((hf.mul (isSy_const (M i j))).cast (add_zero a)).congr fun _ _ => rfl

lemma pd_mul_const {f : (Dir → ℝ) → ℂ} {k : Dir → ℝ} (hf : DifferentiableAt ℝ f k) (c : ℂ) (b : Dir) :
    pd b (fun k => f k * c) k = pd b f k * c := by
  rw [pd_mul_at hf (differentiableAt_const c)]
  simp [pd]

lemma pdM_smulM {f : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Om) (M : Matrix ι ι ℂ) (b : Dir) :
    EqOn (pdM b fun k => f k • M) (fun k => pd b f k • M) Om := fun k hk => by
  have hS : Sm fun k => f k • M := hf.smul contDiffOn_const
  ext i j
  have h := pdM_apply_fun hS b i j hk
  beta_reduce at h
  rw [h]
  show pd b (fun k => f k * M i j) k = pd b f k * M i j
  exact pd_mul_const ((hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Om.mem_nhds hk)) _ b

lemma M1_smulM (Am : Matrix ι ι ℂ) {f g : (Dir → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f Om) (hg : ContDiffOn ℝ ∞ g Om)
    (M M' : Matrix ι ι ℂ) {k : Dir → ℝ} (hk : k ∈ Om) (h : pd 0 f k * pd 1 g k = pd 1 f k * pd 0 g k) :
    M1 Am (fun k => f k • M) (fun k => g k • M') k = 0 := by
  rw [M1, pdM_smulM hf M 0 hk, pdM_smulM hf M 1 hk, pdM_smulM hg M' 0 hk, pdM_smulM hg M' 1 hk]
  simp only [smul_mul_smul_comm, h, sub_self, mul_zero]

lemma M1_const_left (Am M : Matrix ι ι ℂ) (τ : (Dir → ℝ) → Matrix ι ι ℂ) (k : Dir → ℝ) :
    M1 Am (fun _ => M) τ k = 0 := by
  simp [M1, pdM]

omit [DecidableEq ι] in
lemma M1_congr (Am : Matrix ι ι ℂ) {σ σ' τ τ' : (Dir → ℝ) → Matrix ι ι ℂ} (h : EqOn σ σ' Om) (h' : EqOn τ τ' Om)
    {k : Dir → ℝ} (hk : k ∈ Om) : M1 Am σ τ k = M1 Am σ' τ' k := by
  rw [M1, M1, pdM_congr h 0 hk, pdM_congr h 1 hk, pdM_congr h' 0 hk, pdM_congr h' 1 hk]

omit [DecidableEq ι] in
lemma M2_congr (Am : Matrix ι ι ℂ) {σ σ' τ τ' : (Dir → ℝ) → Matrix ι ι ℂ} (h : EqOn σ σ' Om) (h' : EqOn τ τ' Om)
    {k : Dir → ℝ} (hk : k ∈ Om) : M2 Am σ τ k = M2 Am σ' τ' k := by
  rw [M2, M2, pdM_congr (pdM_congr h 0) 0 hk, pdM_congr (pdM_congr h 1) 1 hk, pdM_congr (pdM_congr h 1) 0 hk,
    pdM_congr (pdM_congr h' 0) 0 hk, pdM_congr (pdM_congr h' 1) 1 hk, pdM_congr (pdM_congr h' 1) 0 hk]

end Gen

lemma isSy_esqC : IsSy 2 esqC := isSy_esqR.clm ofRealCLM

lemma pd_esqC (b : Dir) (k : Dir → ℝ) : pd b esqC k = 2 * (k b : ℂ) := by
  have h := pd_comp_esq (φ := fun s => s) (k := k) (hasDerivAt_id (esq k)) b
  rw [show esqC = fun k => ((esq k : ℝ) : ℂ) from rfl, h]
  push_cast; ring

lemma pd2_esqC (b c : Dir) (k : Dir → ℝ) : pd c (pd b esqC) k = if b = c then 2 else 0 := by
  rw [show pd b esqC = fun k => 2 * (k b : ℂ) from funext (pd_esqC b), pd_const_mul ((differentiable_coordC b) k),
    pd_coord]
  split_ifs <;> simp

lemma pd2_rad1 (b : Dir) : EqOn (pd b (pd b (rad 1)))
    (fun k => -2 * rad 2 k + 8 * ((k b : ℂ) * (k b : ℂ) * rad 3 k)) Om := by
  intro k hk
  have h1 : EqOn (pd b (rad 1)) (fun k => -2 * ((k b : ℂ) * rad 2 k)) Om := fun k hk => by
    rw [pd_rad 1 hk]; push_cast; ring
  rw [pd_congr h1 b hk]
  have hd : DifferentiableAt ℝ (fun k : Dir → ℝ => (k b : ℂ) * rad 2 k) k :=
    ((differentiable_coordC b) k).mul (differentiableAt_rad 2 hk)
  rw [pd_const_mul hd, pd_mul_at ((differentiable_coordC b) k) (differentiableAt_rad 2 hk), pd_coord, if_pos rfl,
    pd_rad 2 hk]
  push_cast
  ring

lemma rad_succ_mul (j : ℕ) {k : Dir → ℝ} (hk : k ∈ Om) : esqC k * rad (j + 1) k = rad j k := by
  have he : esq k ≠ 0 := (Lib.Misc.esq_pos hk.1).ne'
  unfold esqC rad
  rw [← ofReal_mul]
  congr 1
  rw [pow_succ]
  field_simp

lemma rad_mul (i j : ℕ) (k : Dir → ℝ) : rad i k * rad j k = rad (i + j) k := by
  unfold rad; rw [← ofReal_mul, pow_add]

/-- `g₀(r₀) = |k|^{-2}I`. -/
lemma g0_rc (X : Lie N) : EqOn (g0 (rc X 0)) (gc X 0) Om := by
  intro k hk
  have h1 : rc X 0 k * gc X 0 k = 1 := by
    show (esqC k • (1 : Matrix (Ui N) (Ui N) ℂ)) * (rad 1 k • 1) = 1
    rw [smul_mul_smul_comm, one_mul, rad_succ_mul 0 hk]
    simp [rad]
  have h2 : gc X 0 k * rc X 0 k = 1 := by
    show (rad 1 k • (1 : Matrix (Ui N) (Ui N) ℂ)) * (esqC k • 1) = 1
    rw [smul_mul_smul_comm, one_mul, mul_comm, rad_succ_mul 0 hk]
    simp [rad]
  exact Ring.inverse_unit ⟨rc X 0 k, gc X 0 k, h1, h2⟩

lemma symData_rc (X : Lie N) : SymData (rc X 0) (rc X 1) (rc X 2) := by
  refine ⟨isSy_smulM isSy_esqC 1, isSy_const _, isSy_zero 0, fun k hk => ?_, ?_⟩
  · have : rc X 0 k = esqC k • (1 : Matrix (Ui N) (Ui N) ℂ) := rfl
    rw [this, ← Algebra.algebraMap_eq_smul_one]
    refine (IsUnit.mk0 _ ?_).map _
    exact ofReal_ne_zero.mpr (Lib.Misc.esq_pos hk.1).ne'
  · exact (isSy_smulM ((isSy_rad 1).cast (by norm_num)) 1).congr fun k hk => (g0_rc X hk).symm

lemma radial_comm {f : (Dir → ℝ) → ℂ} {φ ψ : ℂ} {k : Dir → ℝ} (h : ∀ b, pd b f k = φ * (k b : ℂ) * ψ) :
    pd 0 esqC k * pd 1 f k = pd 1 esqC k * pd 0 f k := by
  rw [pd_esqC, pd_esqC, h, h]; ring

lemma g1_rc (X : Lie N) : EqOn (g1 (AmU X) (rc X 0) (rc X 1)) (gc X 1) Om := by
  intro k hk
  rw [g1, g0_rc X hk, M1_congr (AmU X) (fun _ _ => rfl) (g0_rc X) hk]
  rw [show M1 (AmU X) (rc X 0) (gc X 0) k = 0 from
    M1_smulM _ isSy_esqC.1 (isSy_rad 1).1 _ _ hk (radial_comm fun b => pd_rad 1 hk b)]
  show -((rad 1 k • (1 : Matrix (Ui N) (Ui N) ℂ)) * (BU X * (rad 1 k • 1) + 0)) = rad 2 k • -BU X
  rw [add_zero, mul_smul_comm, mul_one, smul_mul_smul_comm, one_mul, rad_mul, smul_neg]

lemma M2_rc (X : Lie N) {k : Dir → ℝ} (hk : k ∈ Om) : M2 (AmU X) (rc X 0) (gc X 0) k =
    (-rad 2 k + 2 * ((k 0 : ℂ) * k 0 + (k 1 : ℂ) * k 1) * rad 3 k) • (AmU X * AmU X) := by
  have he := isSy_esqC.1
  have hr := (isSy_rad 1).1
  have he1 : ∀ b, ContDiffOn ℝ ∞ (pd b esqC) Om := fun b => contDiffOn_pd he b
  have hr1 : ∀ b, ContDiffOn ℝ ∞ (pd b (rad 1)) Om := fun b => contDiffOn_pd hr b
  have h1 : ∀ b c, pdM c (pdM b (rc X 0)) k = pd c (pd b esqC) k • (1 : Matrix (Ui N) (Ui N) ℂ) := fun b c =>
    (pdM_congr (pdM_smulM he 1 b) c hk).trans (pdM_smulM (he1 b) 1 c hk)
  have h2 : ∀ b c, pdM c (pdM b (gc X 0)) k = pd c (pd b (rad 1)) k • (1 : Matrix (Ui N) (Ui N) ℂ) := fun b c =>
    (pdM_congr (pdM_smulM hr 1 b) c hk).trans (pdM_smulM (hr1 b) 1 c hk)
  have e0 : pd 0 (pd 0 esqC) k = 2 := (pd2_esqC 0 0 k).trans (if_pos rfl)
  have e1 : pd 1 (pd 1 esqC) k = 2 := (pd2_esqC 1 1 k).trans (if_pos rfl)
  have e2 : pd 0 (pd 1 esqC) k = 0 := (pd2_esqC 1 0 k).trans (if_neg (by decide))
  have e3 := pd2_rad1 0 hk
  have e4 := pd2_rad1 1 hk
  beta_reduce at e3 e4
  rw [M2, h1, h1, h1, h2, h2, h2, e0, e1, e2, e3, e4]
  simp only [zero_smul, zero_mul, smul_zero, sub_zero, smul_mul_smul_comm, one_mul]
  rw [← add_smul, mul_smul_comm, mul_one, smul_smul]
  congr 1
  ring

lemma g2_rc (X : Lie N) : EqOn (g2 (AmU X) (rc X 0) (rc X 1) (rc X 2)) (gc X 2) Om := by
  intro k hk
  rw [g2, g0_rc X hk, g1_rc X hk, M2_congr (AmU X) (fun _ _ => rfl) (g0_rc X) hk, M2_rc X hk,
    M1_congr (AmU X) (fun _ _ => rfl) (g1_rc X) hk]
  rw [show M1 (AmU X) (rc X 0) (gc X 1) k = 0 from
    M1_smulM _ isSy_esqC.1 (isSy_rad 2).1 _ _ hk (radial_comm fun b => pd_rad 2 hk b)]
  rw [show M1 (AmU X) (rc X 1) (g0 (rc X 0)) k = 0 from M1_const_left _ _ _ _]
  show -((rad 1 k • (1 : Matrix (Ui N) (Ui N) ℂ)) * (0 * _ + BU X * (rad 2 k • -BU X) + 0 + 0 + _)) =
    rad 3 k • (BU X * BU X) + (qfC k * rad 4 k) • -(AmU X * AmU X)
  rw [zero_mul, zero_add, add_zero, add_zero, smul_mul_assoc, one_mul, mul_smul_comm, mul_neg, smul_add, smul_smul,
    smul_smul, rad_mul, neg_add, smul_neg, neg_neg]
  congr 1
  rw [smul_neg, ← neg_smul, ← neg_smul]
  congr 1
  have e1 := rad_succ_mul 3 hk
  have e2 := rad_mul 1 2 k
  have e3 := rad_mul 1 3 k
  norm_num at e1 e2 e3
  unfold qfC
  linear_combination e2 - 2 * ((k 0 : ℂ) * k 0 + (k 1 : ℂ) * k 1) * e3 - e1

/-- The star inverse of the continuum symbols. -/
lemma gF_rc (X : Lie N) {n : ℕ} (hn : n ≤ 2) : EqOn (gF (AmU X) (rc X) n) (gc X n) Om := by
  interval_cases n
  · exact g0_rc X
  · exact g1_rc X
  · exact g2_rc X

/-- **`ĝ_n - ĝ°_n ∈ S^{-2n}`.** -/
lemma ghat_sub_gc (X : Lie N) {p : ℕ → Us → Us → LieEnd N} (hd : SD p)
    (h0 : IsSy 4 fun k => symF p 0 k - rc X 0 k) (h1 : IsSy 2 fun k => symF p 1 k - rc X 1 k) {n : ℕ} (hn : n ≤ 2) :
    IsSy (-(2 * n : ℝ)) fun k => ghat X p n k - gc X n k := by
  have h := sym_diff (AmU X) hd (symData_rc X) (isSy_zero (-2)) h0 h1
    (hd.2.2.1.sub (isSy_zero 0))
  have key : IsSy (-(2 * n : ℝ)) fun k => ghat X p n k - gF (AmU X) (rc X) n k := by
    interval_cases n
    · exact h.1.cast (by norm_num)
    · exact h.2.1.cast (by norm_num)
    · exact h.2.2.cast (by norm_num)
  exact key.congr fun k hk => by
    show ghat X p n k - gF (AmU X) (rc X) n k = _
    rw [gF_rc X hn hk]

end YMFlow.M3.Proofs.Kernels
