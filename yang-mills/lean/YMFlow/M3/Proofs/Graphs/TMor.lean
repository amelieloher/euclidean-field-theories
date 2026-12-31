module

public import YMFlow.M3.Proofs.Graphs.InsD
public import YMFlow.M3.Proofs.Graphs.Decay
public import YMFlow.M3.Proofs.Graphs.Cov2

/-!
# x.graphs, stage 6j: the rotations to the transport coordinates as local matrices

`mRt` (the matrix `Rt` at the links) and `mPt` (the matrix `Pt3` at the points) are orthogonal matrices of the category of the local
matrices; `𝒟` at `Ũ^{(t)}` is `mRtᵀ 𝒟 mPt` (`dHm_eq`), and a Laplace inverse rotates with the operator (`LapInv.rot`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open YMFlow.Lib.Taylor (phB)
open YMFlow.Lib.SUChart (Ex)
open scoped Classical

variable {N : ℕ}

/-! ## Diagonal rotations -/

section Diag

variable {S : Type} {dS : SiteData S} (X : Lie N) (k : S → ℝ)

/-- The rotation `exp(k t ad_X)` as a matrix of power series in `t`. -/
def qE (k : ℝ) : Matrix (LieIdx N) (LieIdx N) T3 := Matrix.of fun β α => tT fun t => Ex X (k * t) β α

theorem qE_orth (k : ℝ) : qE X k * (qE X k).transpose = 1 := by
  have cd : ∀ β α, ContDiff ℝ 2 fun t => Ex X (k * t) β α := fun β α => YMFlow.Lib.Taylor.contDiff_ex_entry (adMat X) k β α
  funext a a'
  have h1 : ∀ t, ∑ γ, Ex X (k * t) a γ * Ex X (k * t) a' γ = (1 : LieEnd N) a a' := fun t => by
    rw [← YMFlow.Lib.SUChart.Ex_mul_neg X (k * t), ← YMFlow.Lib.SUChart.Ex_transpose, Matrix.mul_apply]
    rfl
  rw [Matrix.mul_apply]
  show ∑ γ, (tT fun t => Ex X (k * t) a γ) * (tT fun t => Ex X (k * t) a' γ) = _
  rw [Finset.sum_congr rfl fun γ _ => (tT_mul (cd a γ).contDiffAt (cd a' γ).contDiffAt).symm,
    ← tT_sum _ _ fun γ => ((cd a γ).mul (cd a' γ)).contDiffAt]
  simp only [h1]
  rw [tT_const, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

theorem ort_E (hw : IsWt (wS (N := N) dS)) {M : ℝ} (hM : 0 ≤ M) (hk : ∀ s, |k s| ≤ M * (1 + enorm4 (dS.pos s))) :
    Ort (wS dS) (Um id fun s => qE X (k s)) (Us id) := by
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  refine Um_ort (C := 1 + 3 * (1 + M) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)) (m := 2) Function.bijective_id
    (fun s => mul_eq_one_comm.1 (qE_orth X (k s))) hw (by linarith [show 0 ≤ 3 * (1 + M) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) by positivity])
    (fun s a b => ?_) (fun s a b => ?_) fun s a b => ?_
  · exact le_mul_of_one_le_left (hw.pos (s, b)).le (by linarith [show 0 ≤ 3 * (1 + M) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) by positivity])
  · exact le_mul_of_one_le_left (hw.pos (s, a)).le (by linarith [show 0 ≤ 3 * (1 + M) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) by positivity])
  · have h1 : n3 (qE X (k s) a b) ≤ 3 * (1 + |k s|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := n3_tT_ex (adMat X) (k s) a b
    have h2 : 1 + |k s| ≤ (1 + M) * wS dS (s, b) := by
      have := hk s
      have h3 : wS dS (s, b) = 1 + enorm4 (dS.pos s) := rfl
      have h4 := Lib.Misc.enorm4_nonneg (dS.pos s)
      rw [h3]; linarith
    have h5 := pow_le_pow_left₀ (by linarith [abs_nonneg (k s)]) h2 2
    have h6 : 0 ≤ wS (N := N) dS (s, b) ^ 2 := (hw.pow_pos _ _).le
    calc n3 (qE X (k s) a b) ≤ 3 * ((1 + M) * wS dS (s, b)) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) :=
          h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num)) hc)
      _ = (3 * (1 + M) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)) * wS dS (s, b) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h6

end Diag

/-! ## The entries of a product with a rotation -/

section Entries

variable {S : Type} {w : S × LieIdx N → ℝ} (hw : IsWt w) {R : S → Matrix (LieIdx N) (LieIdx N) T3} {su}
  (h : Ort w (Um id R) su)

theorem comp_mO {A : WTy} (f : A ⟶ WTy.of w hw) (a : A.ι) (s : S) (α : LieIdx N) :
    (f ≫ mO hw h).m a (s, α) = ∑ β, f.m a (s, β) * R s β α := mm_Um id R f.m a (s, α)

theorem trO_comp {A : WTy} (f : WTy.of w hw ⟶ A) (a : A.ι) (s : S) (α : LieIdx N) :
    (tr' (mO hw h) ≫ f).m (s, α) a = ∑ β, R s β α * f.m (s, β) a := by
  have e : tr' (mO hw h) ≫ f = tr' (tr' f ≫ mO hw h) := by rw [tr'_comp, tr'_tr']
  rw [e]
  refine (comp_mO hw h (tr' f) a s α).trans (Finset.sum_congr rfl fun β _ => mul_comm _ _)

end Entries

/-! ## The rotated Laplace inverse -/

section Alg

variable {F P : WTy} {D : F ⟶ P} {J S : P ⟶ P} {U : F ⟶ F} {V : P ⟶ P}

theorem asc2 {A B C Z : WTy} {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C} (h : f ≫ g = k) (z : C ⟶ Z) : f ≫ g ≫ z = k ≫ z := by
  rw [← Category.assoc, h]

theorem LapInv.rot (h : LapInv D J S) (u1 : U ≫ tr' U = 𝟙 F) (v1 : V ≫ tr' V = 𝟙 P) (v2 : tr' V ≫ V = 𝟙 P) (hJ : J ≫ V = V ≫ J) :
    LapInv (tr' U ≫ D ≫ V) J (tr' V ≫ S ≫ V) := by
  have hJ' : tr' V ≫ J = J ≫ tr' V := by have := congrArg tr' hJ; rwa [tr'_comp, tr'_comp, h.Jsym] at this
  refine ⟨?_, ?_, ?_, ?_, h.Jsym⟩
  · rw [Category.assoc, Category.assoc, ← hJ, asc2 h.DJ]
  · rw [Category.assoc, Category.assoc, ← hJ, asc2 h.SJ]
  · rw [tr'_comp, tr'_comp, tr'_tr', h.sym, Category.assoc]
  · rw [tr'_comp, tr'_comp, tr'_tr']
    simp only [Category.assoc]
    rw [asc2 v1, Category.id_comp, asc2 u1, Category.id_comp]
    have e := asc2 (Category.assoc S (tr' D) D) V
    rw [show S ≫ tr' D ≫ D ≫ V = (S ≫ tr' D ≫ D) ≫ V by simp only [Category.assoc], h.inv, hJ, asc2 v2, Category.id_comp]

/-- A left inverse on the range of `J` is the Laplace inverse. -/
theorem LapInv.uniq (h : LapInv D J S) {S' : P ⟶ P} (h1 : S' ≫ J = S') (h2 : S' ≫ tr' D ≫ D = J) : S' = S := by
  calc S' = S' ≫ tr' D ≫ D ≫ S := by rw [LapInv.inv' h, h1]
    _ = (S' ≫ tr' D ≫ D) ≫ S := by simp only [Category.assoc]
    _ = S := by rw [h2, LapInv.JS h]

end Alg

/-! ## The rotations of the fine lattice -/

section Fine

variable (b : ℕ) (hb : 0 < b) (X : Lie N)

include hb in
theorem abs_phB (x : Pt ℤ) : |phB b x / (b : ℝ) ^ 2| ≤ enorm4 (ptR x) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.emod_nonneg (x 1) hbz.ne'
  have h2 := Int.emod_lt_of_pos (x 1) hbz
  have h3 : |((x 1 % (b : ℤ) : ℤ) : ℝ)| ≤ b := by
    rw [abs_of_nonneg (by exact_mod_cast h1)]
    exact_mod_cast h2.le
  have h4 : |(x 0 : ℝ)| ≤ enorm4 (ptR x) := YMFlow.Lib.Misc.abs_le_enorm4 (ptR x) 0
  have h0 := Lib.Misc.enorm4_nonneg (ptR x)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ 2), div_le_iff₀ (by positivity), phB, abs_mul]
  calc |(x 0 : ℝ)| * |((x 1 % (b : ℤ) : ℤ) : ℝ)| ≤ enorm4 (ptR x) * b := mul_le_mul h4 h3 (abs_nonneg _) h0
    _ ≤ enorm4 (ptR x) * (b : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) h0

include hb in
theorem abs_cLk (e : Link ℤ) : |cLk b e| ≤ 3 * (1 + enorm4 (linkSites.pos e)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1
  have h1 := abs_phB b hb e.1
  have h2 := ptR_le_midpt e
  have h3 : |midpt e 0| ≤ enorm4 (midpt e) := YMFlow.Lib.Misc.abs_le_enorm4 (midpt e) 0
  have h4 : |ptR e.1 0| ≤ enorm4 (ptR e.1) := YMFlow.Lib.Misc.abs_le_enorm4 (ptR e.1) 0
  have h5 : |ptR e.1 1 - midpt e 1| ≤ 1 := by
    have a1 := YMFlow.Lib.Misc.abs_le_enorm4 (linkSites.pos e - ptR e.1) 1
    have a2 := a1.trans (link_near e)
    rw [abs_sub_comm]; exact a2
  have h0 := Lib.Misc.enorm4_nonneg (midpt e)
  have h6 : |(1 / 2 : ℝ) * (midpt e 0 + ptR e.1 0) * (ptR e.1 1 - midpt e 1) / (b : ℝ) ^ 2| ≤ 1 + enorm4 (midpt e) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ 2)]
    refine (div_le_self (abs_nonneg _) hb2).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have a3 := abs_add_le (midpt e 0) (ptR e.1 0)
    calc 1 / 2 * |midpt e 0 + ptR e.1 0| * |ptR e.1 1 - midpt e 1| ≤ 1 / 2 * |midpt e 0 + ptR e.1 0| * 1 :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := by linarith
  have e1 : cLk b e = (1 / 2 : ℝ) * (midpt e 0 + ptR e.1 0) * (ptR e.1 1 - midpt e 1) / (b : ℝ) ^ 2 - phB b e.1 / (b : ℝ) ^ 2 := by
    rw [cLk, sub_div]
  rw [e1]
  show _ ≤ 3 * (1 + enorm4 (midpt e))
  have := abs_sub ((1 / 2 : ℝ) * (midpt e 0 + ptR e.1 0) * (ptR e.1 1 - midpt e 1) / (b : ℝ) ^ 2) (phB b e.1 / (b : ℝ) ^ 2)
  linarith

include hb in
theorem ort_R : Ort (wS linkSites) (Um id fun e : Link ℤ => qE X (cLk b e)) (Us id) :=
  ort_E X (cLk b) isWt_link (M := 3) (by norm_num) (abs_cLk b hb)

include hb in
theorem ort_P : Ort (wS ptSites) (Um id fun x : Pt ℤ => qE X (-(phB b x / (b : ℝ) ^ 2))) (Us id) :=
  ort_E X (fun x => -(phB b x / (b : ℝ) ^ 2)) isWt_pt (M := 1) (by norm_num) fun x => by
    rw [abs_neg, one_mul]
    have := abs_phB b hb x
    have h : enorm4 (ptR x) = enorm4 (ptSites.pos x) := rfl
    linarith

/-- The rotation at the links. -/
def mRt : Fw N ⟶ Fw N := mO isWt_link (ort_R b hb X)

/-- The rotation at the points. -/
def mPt : Gw N ⟶ Gw N := mO isWt_pt (ort_P b hb X)

theorem mRt_l : tr' (mRt b hb X) ≫ mRt b hb X = 𝟙 _ := mO_l isWt_link (ort_R b hb X)

theorem mRt_r : mRt b hb X ≫ tr' (mRt b hb X) = 𝟙 _ := mO_r isWt_link (ort_R b hb X)

theorem mPt_l : tr' (mPt b hb X) ≫ mPt b hb X = 𝟙 _ := mO_l isWt_pt (ort_P b hb X)

theorem mPt_r : mPt b hb X ≫ tr' (mPt b hb X) = 𝟙 _ := mO_r isWt_pt (ort_P b hb X)

theorem comp_mRt {A : WTy} (f : A ⟶ Fw N) (a : A.ι) (i : FLab N) :
    (f ≫ mRt b hb X).m a i = ∑ β, f.m a (i.1, β) * Rt b X i.1 β i.2 := comp_mO isWt_link (ort_R b hb X) f a i.1 i.2

theorem tr_mRt {A : WTy} (f : Fw N ⟶ A) (a : A.ι) (i : FLab N) :
    (tr' (mRt b hb X) ≫ f).m i a = ∑ β, Rt b X i.1 β i.2 * f.m (i.1, β) a := trO_comp isWt_link (ort_R b hb X) f a i.1 i.2

theorem comp_mPt {A : WTy} (f : A ⟶ Gw N) (a : A.ι) (φ : GLab N) :
    (f ≫ mPt b hb X).m a φ = ∑ β, f.m a (φ.1, β) * Pt3 b X φ.1 β φ.2 := comp_mO isWt_pt (ort_P b hb X) f a φ.1 φ.2

theorem tr_mPt {A : WTy} (f : Gw N ⟶ A) (a : A.ι) (φ : GLab N) :
    (tr' (mPt b hb X) ≫ f).m φ a = ∑ β, Pt3 b X φ.1 β φ.2 * f.m (φ.1, β) a := trO_comp isWt_pt (ort_P b hb X) f a φ.1 φ.2

theorem mJ_mPt : mJ N b ≫ mPt b hb X = mPt b hb X ≫ mJ N b :=
  J_Um (sh := id) (R := fun x : Pt ℤ => qE X (-(phB b x / (b : ℝ) ^ 2))) rfl fun _ => Iff.rfl

/-- `𝒟` at `Ũ^{(t)}` on the internal functions. -/
def dHm : Fw N ⟶ Gw N := tr' (mRt b hb X) ≫ mD b X ≫ mPt b hb X

theorem mD_dM (i : FLab N) (φ : GLab N) : (mD b X).m i φ = if InCoarseZ b φ.1 then 0 else dM b X ![] i φ := by
  refine T3.ext fun n => ?_
  show (fineD b X) n i.1 φ.1 i.2 φ.2 = _
  rw [fineD]
  split_ifs <;> rfl

include hb in
theorem dH_zero (H : HaarChart N) (i : FLab N) (φ : GLab N) :
    dH b X ![] i φ = ∑ γ, Rt b X i.1 γ i.2 * ∑ β, Pt3 b X φ.1 β φ.2 * dM b X ![] (i.1, γ) (φ.1, β) := by
  have e : ∀ δ : Fin 0 → LieIdx N, (fun r : Fin 0 => (((![] : Fin 0 → FLab N) r).1, δ r)) = ![] := fun δ => funext fun r => r.elim0
  rw [dH_eq X hb H, Fintype.sum_unique (ι := Fin 0 → LieIdx N), e, Finset.univ_eq_empty, Finset.prod_empty, one_mul]

theorem dHm_eq (H : HaarChart N) (i : FLab N) (φ : GLab N) : (dHm b hb X).m i φ = if InCoarseZ b φ.1 then 0 else dH b X ![] i φ := by
  unfold dHm
  rw [tr_mRt, dH_zero b hb X H]
  simp only [comp_mPt, mD_dM]
  split_ifs with h
  · simp
  · exact Finset.sum_congr rfl fun γ _ => congrArg _ (Finset.sum_congr rfl fun β _ => mul_comm _ _)

end Fine

end YMFlow.M3.Proofs.Graphs
