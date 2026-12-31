module

public import YMFlow.M3.Proofs.Kernels.Corr
public import YMFlow.M3.Proofs.Kernels.RayT

/-!
# l.kernels, helper: the kernel of the continuum

`EX R n` is the coefficient of `tⁿ` of `G̊_R` on links and points together: the singular part `LG` plus a polynomial.
The two identities used for the decay: `-ΔEX₂ + BU·EX₁ = (ad_X²/4π²)(|x|^{-2}𝔮 + 1)/8` and the one for `G̊D = DS̊`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ}

/-- `ς = log(|x|/R)`. -/
def vs (R : ℝ) (d : Dir → ℝ) : ℂ := (1 / 2) * lgC d - (Real.log R : ℂ)

/-- `Ω²` on links and points. -/
def Om2 (o o' : Option Dir) : ℂ := ∑ o1, (OmU o o1 : ℂ) * (OmU o1 o' : ℂ)

/-- `x^⊥` on links and points. -/
def prp (o : Option Dir) (d : Dir → ℝ) : ℂ := ∑ a : Dir, (OmU o (some a) : ℂ) * (d a : ℂ)

/-- `δ_{oo'}`. -/
def dO (o o' : Option Dir) : ℂ := if o = o' then 1 else 0

/-- `(4π²)⁻¹`. -/
def c4 : ℂ := ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ)

/-- The scalar of `S̊₂`. -/
def Zf (R : ℝ) (d : Dir → ℝ) : ℂ := -(esqC d / 64 + qfC d * vs R d / 48)

/-- The scalar of `Ω²`. -/
def Qf (R : ℝ) (d : Dir → ℝ) : ℂ := esqC d * vs R d / 4 - esqC d / 6

/-- The scalar of `ad_X²`. -/
def W2 (R : ℝ) (o o' : Option Dir) (d : Dir → ℝ) : ℂ :=
  dO o o' * Zf R d + Om2 o o' * Qf R d + prp o d * prp o' d / 12

/-- `ad_X²` as complex entries. -/
def A2 (X : Lie N) (α β : LieIdx N) : ℂ := (((adMat X * adMat X) α β : ℝ) : ℂ)

/-- The kernel of the continuum on links and points. -/
def EX (X : Lie N) (R : ℝ) (n : ℕ) (p p' : Ui N) (d : Dir → ℝ) : ℂ :=
  match n with
  | 0 => c4 * rad 1 d * (1 : Matrix (Ui N) (Ui N) ℂ) p p'
  | 1 => -(c4 * vs R d * (OmU p.1 p'.1 : ℂ) * ((adMat X p.2 p'.2 : ℝ) : ℂ))
  | 2 => c4 * A2 X p.2 p'.2 * W2 R p.1 p'.1 d
  | _ => 0

/-- The polynomial part. -/
def PL (X : Lie N) (R : ℝ) (n : ℕ) (p p' : Ui N) (d : Dir → ℝ) : ℂ :=
  match n with
  | 1 => c4 * (Real.log R : ℂ) * (OmU p.1 p'.1 : ℂ) * ((adMat X p.2 p'.2 : ℝ) : ℂ)
  | 2 => c4 * A2 X p.2 p'.2 * (dO p.1 p'.1 * (-(esqC d / 64) + qfC d * (Real.log R : ℂ) / 48) +
      Om2 p.1 p'.1 * (-(esqC d * (Real.log R : ℂ) / 4) - esqC d / 6) + prp p.1 d * prp p'.1 d / 12)
  | _ => 0

lemma BU_sq (X : Lie N) (p p' : Ui N) : (BU X * BU X) p p' = 4 * Om2 p.1 p'.1 * A2 X p.2 p'.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, A2, Matrix.mul_apply, Om2, ofReal_sum, mul_assoc, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [BU, Matrix.of_apply]
  push_cast; ring

lemma AmU_sq (X : Lie N) (p p' : Ui N) : (AmU X * AmU X) p p' = dO p.1 p'.1 * A2 X p.2 p'.2 := by
  obtain ⟨o, α⟩ := p
  rw [AmU_mul_apply, A2, Matrix.mul_apply, ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold AmU dO
  split_ifs with h1
  · simp
  · simp

/-- `EX = LG + PL`. -/
lemma EX_eq (X : Lie N) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (p p' : Ui N) (d : Dir → ℝ) :
    EX X R n p p' d = LG X n p p' d + PL X R n p p' d := by
  interval_cases n
  · simp [EX, LG, PL, c4]
  · show _ = ((1 / (16 * Real.pi ^ 2) : ℝ) : ℂ) * lgC d * ((-2 * OmU p.1 p'.1 * adMat X p.2 p'.2 : ℝ) : ℂ) + _
    simp only [EX, PL, vs, c4]
    have e : ((1 / (16 * Real.pi ^ 2) : ℝ) : ℂ) = ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * (1 / 4) := by
      rw [show (1 / (16 * Real.pi ^ 2) : ℝ) = 1 / (4 * Real.pi ^ 2) * (1 / 4) by ring, ofReal_mul]; norm_num
    rw [e]
    push_cast; ring
  · show _ = ((1 / (128 * Real.pi ^ 2) : ℝ) : ℂ) * (esqC d * lgC d) * (BU X * BU X) p p' -
      ((1 / (384 * Real.pi ^ 2) : ℝ) : ℂ) * (qfC d * lgC d) * (AmU X * AmU X) p p' + _
    rw [BU_sq, AmU_sq]
    have e : ((1 / (128 * Real.pi ^ 2) : ℝ) : ℂ) = c4 * (1 / 32) := by
      rw [c4, show (1 / (128 * Real.pi ^ 2) : ℝ) = 1 / (4 * Real.pi ^ 2) * (1 / 32) by ring, ofReal_mul]; norm_num
    have e' : ((1 / (384 * Real.pi ^ 2) : ℝ) : ℂ) = c4 * (1 / 96) := by
      rw [c4, show (1 / (384 * Real.pi ^ 2) : ℝ) = 1 / (4 * Real.pi ^ 2) * (1 / 96) by ring, ofReal_mul]; norm_num
    rw [e, e']
    simp only [EX, PL, vs, W2, Zf, Qf]
    ring

/-! ## Classes -/

lemma isPoly_qfC : IsPoly qfC :=
  (((isPoly_coord 0).mul (isPoly_coord 0)).const_mul 2).add (((isPoly_coord 1).mul (isPoly_coord 1)).const_mul 2)
    |>.sub isPoly_esqC

lemma isPoly_prp (o : Option Dir) : IsPoly (prp o) := isPoly_sum _ fun a _ => (isPoly_coord a).const_mul _

lemma isPoly_PL (X : Lie N) (R : ℝ) (n : ℕ) (p p' : Ui N) : IsPoly (PL X R n p p') := by
  rcases n with _ | _ | _ | n
  · exact isPoly_zero
  · exact isPoly_const _
  · refine IsPoly.const_mul (((IsPoly.const_mul ?_ _).add (IsPoly.const_mul ?_ _)).add ?_) _
    · have := (isPoly_esqC.const_mul (-(1 / 64))).add (isPoly_qfC.const_mul ((Real.log R : ℂ) / 48))
      convert this using 2; ring
    · have := isPoly_esqC.const_mul (-((Real.log R : ℂ) / 4) - 1 / 6)
      convert this using 2; ring
    · have := ((isPoly_prp p.1).mul (isPoly_prp p'.1)).const_mul (1 / 12)
      convert this using 2; ring
  · exact isPoly_zero

lemma isCl_esqC : IsCl 2 0 esqC := isCl_esq.clm ofRealCLM

lemma isCl_lgC : IsCl 0 1 lgC := isCl_log_esq.clm ofRealCLM

lemma isCl_rad1 : IsCl (-2) 0 (rad 1) := (isCl_inv_esq.clm ofRealCLM).congr fun d _ => by simp [rad]

lemma isCl_vs (R : ℝ) : IsCl 0 1 (vs R) :=
  (isCl_lgC.const_mulC _).sub ((isCl_const _).mono le_rfl (Nat.zero_le 1))

lemma isCl_qfC : IsCl 2 0 qfC := by
  have h : ∀ b : Dir, IsCl 2 0 fun d : Dir → ℝ => 2 * ((d b : ℂ) * d b) := fun b =>
    (((isCl_coordC b).mul (isCl_coordC b)).mono (by norm_num) le_rfl).const_mulC 2
  exact ((h 0).add (h 1)).sub isCl_esqC

lemma isCl_prp (o : Option Dir) : IsCl 1 0 (prp o) := IsCl.sum _ fun a _ => (isCl_coordC a).const_mulC _

lemma isCl_Zf (R : ℝ) : IsCl 2 1 (Zf R) := by
  have h1 := (isCl_esqC.mono le_rfl (Nat.zero_le 1)).const_mulC (1 / 64)
  have h2 := ((isCl_qfC.mul (isCl_vs R)).mono (s' := 2) (m' := 1) (by norm_num) (by norm_num)).const_mulC (1 / 48)
  exact ((h1.add h2).neg).congr fun d _ => by unfold Zf; ring

lemma isCl_Qf (R : ℝ) : IsCl 2 1 (Qf R) := by
  have h1 := (isCl_esqC.mono le_rfl (Nat.zero_le 1)).const_mulC (1 / 6)
  have h2 := ((isCl_esqC.mul (isCl_vs R)).mono (s' := 2) (m' := 1) (by norm_num) (by norm_num)).const_mulC (1 / 4)
  exact (h2.sub h1).congr fun d _ => by unfold Qf; ring

lemma isCl_prp2 (o o' : Option Dir) : IsCl 2 1 fun d => prp o d * prp o' d :=
  ((isCl_prp o).mul (isCl_prp o')).mono (by norm_num) (Nat.zero_le 1)

lemma isCl_W2 (R : ℝ) (o o' : Option Dir) : IsCl 2 1 (W2 R o o') :=
  ((((isCl_Zf R).const_mulC (dO o o')).add ((isCl_Qf R).const_mulC (Om2 o o'))).add
    ((isCl_prp2 o o').const_mulC (1 / 12))).congr fun d _ => by unfold W2; ring

lemma isCl_EX (X : Lie N) (R : ℝ) {n : ℕ} (hn : n ≤ 2) (p p' : Ui N) : IsCl (2 * n - 2) 1 (EX X R n p p') := by
  interval_cases n
  · refine ((isCl_rad1.mono (by norm_num) (Nat.zero_le 1)).const_mulC
      (c4 * (1 : Matrix (Ui N) (Ui N) ℂ) p p')).congr fun d _ => ?_
    simp only [EX]; ring
  · refine (((isCl_vs R).mono (by norm_num) le_rfl).const_mulC
      (-(c4 * (OmU p.1 p'.1 : ℂ) * ((adMat X p.2 p'.2 : ℝ) : ℂ)))).congr fun d _ => ?_
    simp only [EX]; ring
  · exact (((isCl_W2 R p.1 p'.1).mono (by norm_num) le_rfl).const_mulC (c4 * A2 X p.2 p'.2)).congr fun d _ => rfl

end YMFlow.M3.Proofs.Kernels
