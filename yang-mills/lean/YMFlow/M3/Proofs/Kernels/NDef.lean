module

public import YMFlow.M3.Proofs.Kernels.PartI

/-!
# l.kernels, helper: the coefficients of `𝒩 = 𝒮𝒟*` in transport frames

`𝒩 = (𝒟𝒮)*`, and the convolution `v ⊛ g` is a sum over the two ends of the link.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ}

/-- One end of the link. -/
def nE (X : Lie N) (g : ℕ → Us → Us → LieEnd N) (j : ℕ) (e : Link ℤ) (y x : Pt ℤ) : LieEnd N :=
  ∑ a ∈ Finset.range (j + 1), (Lib.Resolvent.wA (midpt e) (ptR y) (ptR x) ^ a / a.factorial) • adMat X ^ a * g (j - a) (eP y) (eP x)

/-- The coefficients of `𝒟𝒮`. -/
def nT (X : Lie N) (g : ℕ → Us → Us → LieEnd N) (j : ℕ) (e : Link ℤ) (x : Pt ℤ) : LieEnd N :=
  nE X g j e e.tgt x - nE X g j e e.1 x

lemma vU_LPe (N n : ℕ) (e : Link ℤ) (y : Pt ℤ) :
    vU N n (eL e) (eP y) = if n = 0 then Lib.Taylor.sg e y • (1 : LieEnd N) else 0 := rfl

lemma convTerm_DS (X : Lie N) (g : ℕ → Us → Us → LieEnd N) (j : ℕ) (e : Link ℤ) (y x : Pt ℤ) :
    Lib.Resolvent.convTerm X linkSites ptSites ptSites (fun n e x => vU N n (eL e) (eP x)) (fun n x x' => g n (eP x) (eP x')) j e y x =
      Lib.Taylor.sg e y • nE X g j e y x := by
  unfold Lib.Resolvent.convTerm nE
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single 0]
  · beta_reduce
    rw [vU_LPe, if_pos rfl, Matrix.smul_mul (Lib.Taylor.sg e y), Matrix.one_mul, Matrix.mul_smul _ (Lib.Taylor.sg e y), Nat.sub_zero]; rfl
  · intro b _ hb
    beta_reduce
    rw [vU_LPe, if_neg hb, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

lemma conv_DS (X : Lie N) (g : ℕ → Us → Us → LieEnd N) (j : ℕ) (e : Link ℤ) (x : Pt ℤ) :
    Lib.Resolvent.conv X linkSites ptSites ptSites (fun n e x => vU N n (eL e) (eP x)) (fun n x x' => g n (eP x) (eP x')) j e x =
      nT X g j e x := by
  unfold Lib.Resolvent.conv
  simp only [convTerm_DS]
  rw [tsum_eq_sum (s := {e.1, e.tgt}) fun y hy => by rw [sg_notMem hy, zero_smul], Finset.sum_pair (Lib.Misc.tgt_ne e)]
  have h1 : Lib.Taylor.sg e e.1 = -1 := by simp [Lib.Taylor.sg, Lib.Misc.tgt_ne e]
  have h2 : Lib.Taylor.sg e e.tgt = 1 := by simp [Lib.Taylor.sg, (Lib.Misc.tgt_ne e).symm]
  rw [h1, h2, one_smul, neg_one_smul, nT]; abel

variable {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} {X : Lie N} {g : ℕ → Us → Us → LieEnd N}

/-- **`𝒩` in transport frames.** -/
theorem GData.N_frame (H : GData W X g) : (SK X g).mul (Dker0 X).adj =
    Lib.Resolvent.frameK X ptSites linkSites fun n x e => (nT X g n e x).transpose := by
  have h4 := (Lib.Resolvent.frameK_mul linkSites ptSites ptSites (f := fun n e x => vU N n (eL e) (eP x))
    (g := fun n e e' => g n (eP e) (eP e')) (fun k s s' => vU_com X k _ _)
    ((FSum.res (h := (fsum_row rowM_vU H.gro))) pos_P eP_inj)).2
  rw [← D_frame] at h4
  have h5 : (Dker0 X).mul (SK X g) = Lib.Resolvent.frameK X linkSites ptSites (nT X g) := by
    rw [SK, h4]
    congr 1; funext n e x; exact conv_DS X g n e x
  have h6 := congrArg TKer.adj h5
  rw [Lib.SUChart.adj_mul_Kernels, H.S_adj] at h6
  rw [h6, adj_frame]
  intro k e x
  have hE : ∀ y, Commute (nE X g k e y x) (adMat X) := fun y =>
    Commute.sum_left _ _ _ fun a _ => (((Commute.refl (adMat X)).pow_left a).smul_left _).mul_left (H.com _ _ _)
  exact (hE _).sub_left (hE _)

/-- The entries of one end with the arguments exchanged. -/
lemma GData.nE_tr (H : GData W X g) (j : ℕ) (e : Link ℤ) (y x : Pt ℤ) (α β : LieIdx N) :
    nE X g j e y x β α = ∑ a ∈ Finset.range (j + 1), (-Lib.Resolvent.wA (midpt e) (ptR y) (ptR x)) ^ a / a.factorial *
      ∑ γ, (adMat X ^ a) α γ * g (j - a) (eP x) (eP y) γ β := by
  unfold nE
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : adMat X ^ a * g (j - a) (eP y) (eP x) = (-1 : ℝ) ^ a • (adMat X ^ a * g (j - a) (eP x) (eP y)).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_pow, Lib.SUChart.adMat_transpose, ← H.tr (j - a) (eP x) (eP y),
      ((H.com (j - a) (eP y) (eP x)).neg_right.pow_right a).eq, neg_pow (adMat X) a]
    have h2 : (-1 : LieEnd N) ^ a = ((-1 : ℝ) ^ a) • 1 := by
      rw [← neg_one_smul ℝ (1 : LieEnd N), smul_pow, one_pow]
    rw [h2, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [Matrix.smul_mul, h1, smul_smul, Matrix.smul_apply, Matrix.transpose_apply, Matrix.mul_apply, smul_eq_mul,
    neg_pow (Lib.Resolvent.wA _ _ _)]
  congr 1; ring

/-- The area of the midpoint, an end and a point. -/
lemma wA_mid (e : Link ℤ) (x : Pt ℤ) : Lib.Resolvent.wA (midpt e) (ptR e.tgt) (ptR x) = perpV (ptR x - midpt e) e.2 / 4 ∧
    Lib.Resolvent.wA (midpt e) (ptR e.1) (ptR x) = -(perpV (ptR x - midpt e) e.2 / 4) := by
  have hp : ∀ d : Dir → ℝ, perpV d e.2 = if e.2 = 0 then d 1 else if e.2 = 1 then -d 0 else 0 := fun d => by
    unfold perpV Matrix.mulVec dotProduct
    rw [Fin.sum_univ_four]
    obtain ⟨_, i⟩ := e
    fin_cases i <;> simp [OmegaM]
  have hm : ∀ a, midpt e a = (e.1 a : ℝ) + if a = e.2 then 1 / 2 else 0 := fun a => by
    show (e.1 a : ℝ) + ((1 / 2 : ℝ) • Pi.single e.2 1 : Dir → ℝ) a = _
    by_cases h : a = e.2
    · rw [h]; simp
    · simp [h]
  have ht : ∀ a, ptR e.tgt a = (e.1 a : ℝ) + if a = e.2 then 1 else 0 := fun a => by
    show ((e.tgt a : ℤ) : ℝ) = _
    rw [Link.tgt, Pi.add_apply, Int.cast_add, Lib.Torus.unit_apply']
  have h1 : ∀ a, ptR e.1 a = (e.1 a : ℝ) := fun _ => rfl
  have hne : (1 : Dir) ≠ 0 := by decide
  constructor
  · rw [wA_eq, hp, hm, hm, ht, ht, Pi.sub_apply, Pi.sub_apply, hm, hm]
    by_cases h0 : e.2 = 0
    · simp only [h0, if_true, hne, if_false]; ring
    · by_cases h2 : e.2 = 1
      · simp only [h2, if_true, hne, if_false, hne.symm]; ring
      · simp only [h0, h2, if_false, Ne.symm h0, Ne.symm h2]; ring
  · rw [wA_eq, hp, hm, hm, h1, h1, Pi.sub_apply, Pi.sub_apply, hm, hm]
    by_cases h0 : e.2 = 0
    · simp only [h0, if_true, hne, if_false]; ring
    · by_cases h2 : e.2 = 1
      · simp only [h2, if_true, hne, if_false, hne.symm]; ring
      · simp only [h0, h2, if_false, Ne.symm h0, Ne.symm h2]; ring

/-- **The entries of `𝒩`.** -/
theorem GData.nT_entry (H : GData W X g) (j : ℕ) (e : Link ℤ) (x : Pt ℤ) (α β : LieIdx N) :
    nT X g j e x β α = ∑ a ∈ Finset.range (j + 1), (-(perpV (ptR x - midpt e) e.2 / 4)) ^ a / a.factorial *
      ∑ γ, (adMat X ^ a) α γ * (g (j - a) (eP x) (eP e.tgt) γ β - (-1) ^ a * g (j - a) (eP x) (eP e.1) γ β) := by
  rw [nT, Matrix.sub_apply, H.nE_tr, H.nE_tr, (wA_mid e x).1, (wA_mid e x).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [neg_pow (-(perpV (ptR x - midpt e) e.2 / 4)) a, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun γ _ => by ring

end YMFlow.M3.Proofs.Kernels
