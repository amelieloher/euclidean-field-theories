module

public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Laplace.Laplace08

/-!
# YMFlow.Lib.Resolvent.PK5

Library subject `Resolvent`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Slow.Base`
- `YMFlow.M3.Proofs.Slow.Calc`
- `YMFlow.M3.Proofs.Slow.Kf`
- `YMFlow.M3.Proofs.Slow.Mom`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Elementwise
open YMFlow
variable {N : ℕ} {S S' S'' : Type}

/-- The constant of `‖matAct M v‖ ≤ cN ‖M‖ ‖v‖`. -/
def cN (N : ℕ) : ℝ := (Fintype.card (LieIdx N) : ℝ) ^ 2

theorem norm_matAct_le (M : LieEnd N) (v : Lie N) : ‖matAct M v‖ ≤ cN N * ‖M‖ * ‖v‖ := by
  unfold matAct cN
  have hb : ∀ α, ‖lieBasis N α‖ = 1 := fun α => (lieBasis N).orthonormal.1 α
  calc ‖∑ α, (∑ β, M α β * inner ℝ (lieBasis N β) v) • lieBasis N α‖
      ≤ ∑ α, ‖(∑ β, M α β * inner ℝ (lieBasis N β) v) • lieBasis N α‖ := norm_sum_le _ _
    _ ≤ ∑ α : LieIdx N, ∑ β : LieIdx N, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [norm_smul, hb, mul_one, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [abs_mul]
        refine mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) ?_ (abs_nonneg _) (norm_nonneg _)
        exact (abs_real_inner_le_norm _ _).trans (by rw [hb, one_mul])
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- The action of a kernel on a field. -/
def app (F : S → S' → LieEnd N) (f : S' → Lie N) : S → Lie N := fun s => ∑' s', matAct (F s s') (f s')

/-- The weight `(1 + ‖v‖)^M`. -/
theorem one_add_norm_sub_le (a b c : Dir → ℝ) : 1 + ‖a - c‖ ≤ (1 + ‖a - b‖) * (1 + ‖b - c‖) := by
  have h := norm_sub_le_norm_sub_add_norm_sub a b c
  nlinarith [norm_nonneg (a - b), norm_nonneg (b - c)]

theorem one_add_norm_le (a b : Dir → ℝ) : 1 + ‖b‖ ≤ (1 + ‖a‖) * (1 + ‖a - b‖) := by
  have h := one_add_norm_sub_le 0 a b
  simpa [norm_neg, ← norm_neg (a - b)] using h

/-- The rows of `F` are summable with every polynomial weight, uniformly. -/
def RB (p : S → Dir → ℝ) (p' : S' → Dir → ℝ) (F : S → S' → LieEnd N) : Prop :=
  ∀ M : ℕ, ∃ B : ℝ, ∀ s, Summable (fun s' => ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M) ∧
    ∑' s', ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M ≤ B

/-- Linear growth. -/
def Lin (p : S → Dir → ℝ) (f : S → Lie N) : Prop := ∃ A : ℝ, 0 ≤ A ∧ ∀ s, ‖f s‖ ≤ A * (1 + ‖p s‖)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.RB

open scoped Matrix.Norms.Elementwise
open YMFlow
variable {N : ℕ} {S S' S'' : Type}

theorem le {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : RB p p' F) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, Summable (fun s' => ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M) ∧
      ∑' s', ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M ≤ B ∧ ∀ s', ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M ≤ B := by
  obtain ⟨B, hB⟩ := hF M
  refine ⟨max B 0, le_max_right _ _, fun s => ⟨(hB s).1, (hB s).2.trans (le_max_left _ _), fun s' => ?_⟩⟩
  exact ((hB s).1.le_tsum s' fun _ _ => by positivity).trans ((hB s).2.trans (le_max_left _ _))

end YMFlow.Lib.Resolvent.RB

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Elementwise
open YMFlow
variable {N : ℕ} {S S' S'' : Type}

/-- An `RB` kernel acts on a field of linear growth: the sum converges absolutely, the result has linear growth. -/
theorem app_bound {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : RB p p' F)
    {f : S' → Lie N} (hf : Lin p' f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Summable (fun s' => ‖F s s'‖ * ‖f s'‖) ∧
      ∑' s', ‖F s s'‖ * ‖f s'‖ ≤ C * (1 + ‖p s‖) := by
  obtain ⟨A, hA0, hA⟩ := hf
  obtain ⟨B, hB0, hB⟩ := hF.le 1
  refine ⟨A * B, mul_nonneg hA0 hB0, fun s => ?_⟩
  have hle : ∀ s', ‖F s s'‖ * ‖f s'‖ ≤ (A * (1 + ‖p s‖)) * (‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ 1) := by
    intro s'
    rw [pow_one]
    calc ‖F s s'‖ * ‖f s'‖ ≤ ‖F s s'‖ * (A * ((1 + ‖p s‖) * (1 + ‖p s - p' s'‖))) :=
          mul_le_mul_of_nonneg_left ((hA s').trans (mul_le_mul_of_nonneg_left (one_add_norm_le _ _) hA0))
            (norm_nonneg _)
      _ = _ := by ring
  have hs : Summable (fun s' => ‖F s s'‖ * ‖f s'‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle ((hB s).1.mul_left _)
  refine ⟨hs, ?_⟩
  calc ∑' s', ‖F s s'‖ * ‖f s'‖ ≤ ∑' s', (A * (1 + ‖p s‖)) * (‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ 1) :=
        hs.tsum_le_tsum hle ((hB s).1.mul_left _)
    _ = (A * (1 + ‖p s‖)) * ∑' s', ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ 1 := tsum_mul_left
    _ ≤ (A * (1 + ‖p s‖)) * B := mul_le_mul_of_nonneg_left (hB s).2.1 (by positivity)
    _ = A * B * (1 + ‖p s‖) := by ring

theorem app_summable {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} {F : S → S' → LieEnd N} (hF : RB p p' F)
    {f : S' → Lie N} (hf : Lin p' f) (s : S) : Summable (fun s' => matAct (F s s') (f s')) := by
  obtain ⟨C, -, hC⟩ := app_bound hF hf
  refine Summable.of_norm_bounded (((hC s).1).mul_left (cN N)) fun s' => ?_
  rw [← mul_assoc]; exact norm_matAct_le _ _

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Elementwise
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The kernel `c⁰`. -/
def Cf (W : LocalTerms N c Cj) (X : Lie N) : Link ℤ → Link ℤ → LieEnd N := fun e e' α β =>
  YMFlow.Lib.Laplace.cf W X 0 e e' α β

/-- The kernel `𝒟𝒟*` at `t = 0`. -/
def DD : Link ℤ → Link ℤ → LieEnd N := fun e e' => YMFlow.Lib.Laplace.DDs e e' • (1 : LieEnd N)

theorem Kker_zero_eq (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    Kker W X 0 = fun e e' => Cf W X e e' - DD e e' := by
  funext e e'
  ext α β
  rw [YMFlow.Lib.Taylor.Kker_eq W hX]
  simp only [Cf, DD, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [YMFlow.Lib.Laplace.cf_zero W hX, ← YMFlow.Lib.Laplace.HH_zero W X, add_sub_cancel_right]
  show taylorCoeff ((0 : Fin 3) : ℕ) (fun t => YMFlow.Lib.Taylor.Kt W X t e e' α β) = _
  rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, YMFlow.Lib.Taylor.taylorCoeff_zero_eq]
  simp [YMFlow.Lib.Taylor.Kt, YMFlow.Lib.Taylor.Th, YMFlow.Lib.Misc.Upsilon_zero]

theorem midpt_eq_eO (e : Link ℤ) : midpt e = ptR e.1 + midpt (YMFlow.Lib.Laplace.eO e.2) := by
  funext a
  simp [midpt, ptR, YMFlow.Lib.Laplace.eO]

theorem midpt_sub_tl (e e'' : Link ℤ) :
    midpt e - midpt (YMFlow.Lib.Misc.tl e.1 e'') = midpt (YMFlow.Lib.Laplace.eO e.2) - midpt e'' := by
  rw [YMFlow.Lib.Taylor.midpt_shL_Ward, midpt_eq_eO e]; abel

theorem Cf_shift (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e'' : Link ℤ) :
    Cf W X e (YMFlow.Lib.Misc.tl e.1 e'') = Cf W X (YMFlow.Lib.Laplace.eO e.2) e'' := by
  ext α β
  simp only [Cf, YMFlow.Lib.Laplace.cf_shift W hX]

theorem norm_Cf_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    ‖Cf W X e e'‖ ≤ YMFlow.Lib.Taylor.dom W e e' :=
  (Matrix.norm_le_iff (YMFlow.Lib.Taylor.dom_nonneg W e e')).2 fun α β =>
    YMFlow.Lib.Taylor.abs_tcM_Phi_le W hX e e' (j := 0) (by norm_num) α β

theorem Cf_RB (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : RB midpt midpt (Cf W X) := by
  intro M
  set g : Dir → Link ℤ → ℝ := fun i e'' => YMFlow.Lib.Taylor.dom W (YMFlow.Lib.Laplace.eO i) e'' *
    (1 + ‖midpt (YMFlow.Lib.Laplace.eO i) - midpt e''‖) ^ M
  have hg : ∀ i, Summable (g i) := fun i =>
    YMFlow.Lib.Taylor.summable_dom_weight W (YMFlow.Lib.Laplace.eO i) M
  have hg0 : ∀ i e'', 0 ≤ g i e'' := fun i e'' => by
    have := YMFlow.Lib.Taylor.dom_nonneg W (YMFlow.Lib.Laplace.eO i) e''
    positivity
  refine ⟨∑ i, ∑' e'', g i e'', fun e => ?_⟩
  set F : Link ℤ → ℝ := fun e' => ‖Cf W X e e'‖ * (1 + ‖midpt e - midpt e'‖) ^ M
  have hrow : ∀ e'', F (YMFlow.Lib.Torus.shE e.1 e'') ≤ g e.2 e'' := fun e'' => by
    show ‖Cf W X e (YMFlow.Lib.Misc.tl e.1 e'')‖ * (1 + ‖midpt e - midpt (YMFlow.Lib.Misc.tl e.1 e'')‖) ^ M ≤ _
    rw [Cf_shift W hX, midpt_sub_tl]
    exact mul_le_mul_of_nonneg_right (norm_Cf_le W hX _ _) (by positivity)
  have hs : Summable (F ∘ YMFlow.Lib.Torus.shE e.1) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (by positivity)) hrow (hg e.2)
  refine ⟨(YMFlow.Lib.Torus.shE e.1).summable_iff.mp hs, ?_⟩
  rw [← (YMFlow.Lib.Torus.shE e.1).tsum_eq]
  refine (hs.tsum_le_tsum hrow (hg e.2)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑' e'', g i e'') (fun i _ => tsum_nonneg (hg0 i)) (Finset.mem_univ e.2)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.RB

open scoped Matrix.Norms.Elementwise
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `RB` passes to positions with smaller differences. -/
theorem mono {S S' : Type} {p q : S → Dir → ℝ} {p' q' : S' → Dir → ℝ} {F : S → S' → LieEnd N}
    (hF : RB q q' F) (h : ∀ s s', ‖p s - p' s'‖ ≤ ‖q s - q' s'‖) : RB p p' F := by
  intro M
  obtain ⟨B, hB⟩ := hF M
  refine ⟨B, fun s => ?_⟩
  have hle : ∀ s', ‖F s s'‖ * (1 + ‖p s - p' s'‖) ^ M ≤ ‖F s s'‖ * (1 + ‖q s - q' s'‖) ^ M := fun s' =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [h s s']) M) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hle (hB s).1
  exact ⟨hs, (hs.tsum_le_tsum hle (hB s).1).trans (hB s).2⟩

end YMFlow.Lib.Resolvent.RB

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Elementwise
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- Vector form of `hasSum_sg`. -/
theorem hasSum_sg_vec (j : Dir) (x : Pt ℤ) (G : Link ℤ → Lie N) :
    HasSum (fun e' => (YMFlow.Lib.OneStep.wv j e' * YMFlow.Lib.Taylor.sg e' x) • G e') (G (x - unit j, j) - G (x, j)) := by
  have h : ∀ α, HasSum (fun e' => (YMFlow.Lib.OneStep.wv j e' * YMFlow.Lib.Taylor.sg e' x *
      inner ℝ (lieBasis N α) (G e')) • lieBasis N α)
      ((inner ℝ (lieBasis N α) (G (x - unit j, j)) - inner ℝ (lieBasis N α) (G (x, j))) • lieBasis N α) :=
    fun α => (YMFlow.Lib.Laplace.hasSum_sg j x fun e' => inner ℝ (lieBasis N α) (G e')).smul_const _
  have h2 := hasSum_sum (s := Finset.univ) fun α _ => h α
  convert h2 using 1
  · funext e'
    conv_lhs => rw [← (lieBasis N).sum_repr' (G e'), Finset.smul_sum]
    simp only [smul_smul]
  · rw [← (lieBasis N).sum_repr' (G (x - unit j, j)), ← (lieBasis N).sum_repr' (G (x, j)),
      ← Finset.sum_sub_distrib]
    simp only [sub_smul, OrthonormalBasis.sum_repr']

theorem affine_div (σ ℓ : ℝ) (c : Dir → Lie N) (d : Dir → Dir → Lie N) (x : Pt ℤ) (j : Dir) :
    affineField (fun e => σ • midpt e) (fun _ => ℓ) Prod.snd c d (x - unit j, j) -
      affineField (fun e => σ • midpt e) (fun _ => ℓ) Prod.snd c d (x, j) = -(ℓ * σ) • d j j := by
  simp only [affineField, ← smul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul]
  have : ∀ k, (σ • midpt (x - unit j, j)) k - (σ • midpt (x, j)) k = if k = j then -σ else 0 := fun k => by
    simp only [midpt, ptR, unit, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
      Int.cast_sub]
    split_ifs
    · simp; ring
    · simp
  simp only [this, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul, neg_smul,
    smul_neg]

theorem app_DD_affine (σ ℓ : ℝ) (c : Dir → Lie N) (d : Dir → Dir → Lie N) :
    app DD (affineField (fun e => σ • midpt e) (fun _ => ℓ) Prod.snd c d) = 0 := by
  funext e
  set A := affineField (fun e => σ • midpt e) (fun _ => ℓ) Prod.snd c d
  set D0 : Lie N := ∑ j, -(ℓ * σ) • d j j
  have hx : ∀ x : Pt ℤ, HasSum (fun e' => YMFlow.Lib.Taylor.sg e' x • A e') D0 := fun x => by
    have hdiv : ∀ j, A (x - unit j, j) - A (x, j) = -(ℓ * σ) • d j j := fun j => affine_div σ ℓ c d x j
    have h := hasSum_sum (s := Finset.univ) fun j _ => hasSum_sg_vec j x A
    simp only [hdiv] at h
    convert h using 1
    funext e'
    rw [← Finset.sum_smul, ← Finset.sum_mul]
    congr 1
    simp [YMFlow.Lib.OneStep.wv]
  have h := hasSum_sum (s := ({e.1, e.tgt} : Finset (Pt ℤ))) fun x _ => (hx x).const_smul
    (YMFlow.Lib.Taylor.sg e x)
  rw [Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne e).symm, YMFlow.Lib.Laplace.sg_fst, YMFlow.Lib.Laplace.sg_tgt,
    neg_smul, one_smul, neg_add_cancel] at h
  rw [Pi.zero_apply, app, ← h.tsum_eq]
  refine tsum_congr fun e' => ?_
  rw [DD, YMFlow.Lib.SUChart.matAct_smul_left, YMFlow.Lib.SUChart.matAct_one, YMFlow.Lib.Laplace.DDs, Finset.sum_smul]
  simp only [smul_smul]

theorem inner_affine_tl (σ ℓ : ℝ) (c : Dir → Lie N) (d : Dir → Dir → Lie N) (x : Pt ℤ) (r : Dir → ℝ) (α : LieIdx N)
    (e'' : Link ℤ) :
    inner ℝ (lieBasis N α) (affineField (fun e => σ • midpt e) (fun _ => ℓ) Prod.snd c d (YMFlow.Lib.Misc.tl x e'')) =
      ∑ j, YMFlow.Lib.OneStep.wv j e'' * (inner ℝ (lieBasis N α) (ℓ • (c j + ∑ k, (σ * (r k + x k)) • d k j)) -
        ∑ k, (r k - midpt e'' k) * (ℓ * σ * inner ℝ (lieBasis N α) (d k j))) := by
  simp only [YMFlow.Lib.OneStep.wv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [affineField, YMFlow.Lib.Taylor.midpt_shL_Ward, Pi.smul_apply, Pi.add_apply, ptR, smul_eq_mul, inner_smul_right, inner_add_right,
    inner_sum]
  simp only [YMFlow.Lib.Misc.tl, Fin.sum_univ_four]
  ring

/-- The entries of `c⁰` off the diagonal vanish. -/
theorem Cf_offdiag {ε : ℝ} {K : Construction N ε} {q : ℕ} (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1)
    (e e' : Link ℤ) {α β : LieIdx N} (h : α ≠ β) : Cf (Fd.Winf 0).toLocalTerms X e e' α β = 0 := by
  simp only [Cf, YMFlow.Lib.Laplace.cf_zero _ hX, YMFlow.Lib.Laplace.HS_offdiag Fd e e' h, Matrix.one_apply_ne h,
    mul_zero, add_zero]

theorem RB_scale {F : Link ℤ → Link ℤ → LieEnd N} (hF : RB midpt midpt F) {σ : ℝ} (hσ : |σ| ≤ 1) :
    RB (fun e => σ • midpt e) (fun e => σ • midpt e) F :=
  hF.mono fun s s' => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hσ

theorem eq_zero_of_inner {v : Lie N} (h : ∀ α, inner ℝ (lieBasis N α) v = 0) : v = 0 := by
  rw [← (lieBasis N).sum_repr' v]
  simp [h]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Elementwise
open YMFlow
variable {N : ℕ} {S S' : Type}

theorem lin_affineField (p : S → Dir → ℝ) (ℓ : ℝ) (dir : S → Dir) (c : Dir → Lie N) (d : Dir → Dir → Lie N) :
    Lin p (affineField p (fun _ => ℓ) dir c d) := by
  refine ⟨|ℓ| * ((∑ j, ‖c j‖) + ∑ k, ∑ j, ‖d k j‖), by positivity, fun s => ?_⟩
  have hc : ‖c (dir s)‖ ≤ ∑ j, ‖c j‖ :=
    Finset.single_le_sum (f := fun j => ‖c j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have hd : ‖∑ k, p s k • d k (dir s)‖ ≤ ‖p s‖ * ∑ k, ∑ j, ‖d k j‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul]
    refine mul_le_mul (norm_le_pi_norm (p s) k) ?_ (norm_nonneg _) (norm_nonneg _)
    exact Finset.single_le_sum (f := fun j => ‖d k j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have h0 : 0 ≤ ∑ k, ∑ j, ‖d k j‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : 0 ≤ ∑ j, ‖c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have H : ‖c (dir s) + ∑ k, p s k • d k (dir s)‖ ≤ ((∑ j, ‖c j‖) + ∑ k, ∑ j, ‖d k j‖) * (1 + ‖p s‖) :=
    (norm_add_le _ _).trans ((add_le_add hc hd).trans (by nlinarith [norm_nonneg (p s)]))
  simp only [affineField, norm_smul, Real.norm_eq_abs]
  calc |ℓ| * ‖c (dir s) + ∑ k, p s k • d k (dir s)‖ ≤
      |ℓ| * (((∑ j, ‖c j‖) + ∑ k, ∑ j, ‖d k j‖) * (1 + ‖p s‖)) := mul_le_mul_of_nonneg_left H (abs_nonneg _)
    _ = _ := by ring

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Elementwise
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **`c⁰` kills the affine fields** (from the flow: `mom_real`). -/
theorem app_Cf_affine {ε : ℝ} {K : Construction N ε} {q : ℕ} (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ ≤ 1)
    {σ : ℝ} (hσ : |σ| ≤ 1) (ℓ : ℝ) (c : Dir → Lie N) (d : Dir → Dir → Lie N) :
    app (Cf (Fd.Winf 0).toLocalTerms X) (affineField (fun e => σ • midpt e) (fun _ => ℓ) Prod.snd c d) = 0 := by
  funext e
  set W := (Fd.Winf 0).toLocalTerms
  set A := affineField (fun e => σ • midpt e) (fun _ => ℓ) Prod.snd c d
  have hv := app_summable (RB_scale (Cf_RB W hX) hσ) (lin_affineField _ ℓ Prod.snd c d) e
  refine eq_zero_of_inner fun α => ?_
  have h1 := hv.hasSum.mapL (innerSL ℝ (lieBasis N α))
  set i := e.2
  set r := midpt (YMFlow.Lib.Laplace.eO i)
  set a : Dir → ℝ := fun j => inner ℝ (lieBasis N α) (ℓ • (c j + ∑ k, (σ * (r k + e.1 k)) • d k j))
  set b : Dir → Dir → ℝ := fun k j => ℓ * σ * inner ℝ (lieBasis N α) (d k j)
  have m := fun j => YMFlow.Lib.Laplace.mom_real Fd hX α i j
  have h2 : HasSum (fun e' => inner ℝ (lieBasis N α) (matAct (Cf W X e e') (A e'))) 0 := by
    rw [← (YMFlow.Lib.Torus.shE e.1).hasSum_iff]
    have hs := hasSum_sum (s := Finset.univ) fun j _ => ((m j).1.mul_right (a j)).sub
      (hasSum_sum (s := Finset.univ) fun k _ => ((m j).2.1 k).mul_right (b k j))
    simp only [zero_mul, Finset.sum_const_zero, sub_zero] at hs
    refine hs.congr_fun fun e'' => ?_
    show inner ℝ (lieBasis N α) (matAct (Cf W X e (YMFlow.Lib.Misc.tl e.1 e''))
      (A (YMFlow.Lib.Misc.tl e.1 e''))) = _
    rw [Cf_shift W hX, YMFlow.Lib.Misc.inner_matAct, Finset.sum_eq_single α (fun β _ hβ => by
      rw [Cf_offdiag Fd hX _ _ (Ne.symm hβ), zero_mul]) (by simp), inner_affine_tl σ ℓ c d e.1 r α e'',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_sub, Finset.mul_sum, YMFlow.Lib.Misc.dv, Pi.sub_apply, Cf, a, b, r]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have := h1.unique h2
  rw [app]
  simpa using this

end YMFlow.Lib.Resolvent
