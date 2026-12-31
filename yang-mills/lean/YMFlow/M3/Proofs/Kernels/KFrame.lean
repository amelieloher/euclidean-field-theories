module

public import YMFlow.M3.Proofs.Kernels.AlgK
public import YMFlow.M3.Proofs.Kernels.HypS

/-!
# l.kernels, helper: the kernels `𝒟`, `𝒫`, `𝒟*𝒟` as `frameK`

The coefficients in transport frames are the blocks of `vU` and `pU`; the convolutions over the links (the points) are
those over `Us`; the adjoint of `frameK`; the summability from moments and polynomial growth.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {S S' S'' : Type}

lemma frameFun_congr {f f' : ℕ → S → S' → LieEnd N} (h : ∀ n ≤ 2, f n = f' n) : Lib.Resolvent.frameFun f = Lib.Resolvent.frameFun f' := by
  funext t s s'
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [h n (by have := Finset.mem_range.1 hn; omega)]

lemma frameK_congr (X : Lie N) (dS : SiteData S) (dS' : SiteData S') {f f' : ℕ → S → S' → LieEnd N}
    (h : ∀ n ≤ 2, f n = f' n) : Lib.Resolvent.frameK X dS dS' f = Lib.Resolvent.frameK X dS dS' f' := by
  rw [Lib.Resolvent.frameK, frameFun_congr h]; rfl

/-- Families with only the order zero. -/
lemma frameFun_zero {f : ℕ → S → S' → LieEnd N} (h : ∀ n, 1 ≤ n → ∀ s s', f n s s' = 0) (t : ℝ) (s : S) (s' : S') :
    Lib.Resolvent.frameFun f t s s' = f 0 s s' := by
  rw [Lib.Resolvent.frameFun, Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by rw [h (n + 1) (by omega), smul_zero], zero_add,
    pow_zero, one_smul]

/-- **`𝒟` in transport frames.** -/
theorem D_frame (X : Lie N) : Dker0 X = Lib.Resolvent.frameK X linkSites ptSites fun n e x => vU N n (eL e) (eP x) := by
  funext n e x
  rw [Lib.Resolvent.frameK, Lib.Taylor.ofFrame_apply, Lib.Taylor.Dker0_eq]
  show Lib.Taylor.tcM_Scaling n _ = _
  congr 1; funext t
  rw [frameFun_zero (fun n hn s s' => by
    show (if n = 0 then _ else (0 : LieEnd N)) = 0
    rw [if_neg (by omega)]), Dm_kU, Lib.SUChart.Upsilon_eq]
  show _ = _ * (if 0 = 0 then Lib.Taylor.sg (e.1, e.2) x • (1 : LieEnd N) else 0)
  rw [if_pos rfl, Matrix.mul_smul, Matrix.mul_one]; rfl

/-- **`𝒫` in transport frames.** -/
theorem P_frame (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : Kker W X + (Dker0 X).mul (Dker0 X).adj =
    Lib.Resolvent.frameK X linkSites linkSites fun n e e' => pU W X n (eL e) (eL e') := by
  rw [Lib.Resolvent.eq_frameK X linkSites linkSites (Kker W X + (Dker0 X).mul (Dker0 X).adj)]
  refine frameK_congr X _ _ fun n hn => ?_
  funext e e'
  refine Matrix.ext fun α β => ?_
  rw [eL, eL, pU_LL W X hn]
  exact Lib.Laplace.cf_eq_tc W hX ⟨n, by omega⟩ e e' α β

lemma lap_fun (X : Lie N) (t : ℝ) (x y : Pt ℤ) : ∑ e ∈ Lib.Misc.sL y, (Lib.Taylor.Dm X t e x).transpose * Lib.Taylor.Dm X t e y =
    Upsilon X t (ptR x) (ptR y) * (lapS x y • (1 : LieEnd N)) := by
  rw [← sum_Sx x y, Finset.sum_smul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Dm_kU, Dm_kU, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_smul, Matrix.mul_one]
  by_cases hx : Lib.Taylor.sg e x = 0
  · rw [hx, zero_mul, zero_smul, zero_smul]
  by_cases hy : Lib.Taylor.sg e y = 0
  · rw [hy, mul_zero, zero_smul, zero_smul]
  congr 1
  have hT : (Lib.SUChart.ex (adMat X) (Lib.Misc.kU (midpt e) (ptR x) * t)).transpose = Lib.SUChart.ex (adMat X) (Lib.Misc.kU (ptR x) (midpt e) * t) := by
    rw [kU_antisymm (midpt e) (ptR x), neg_mul]; exact Lib.SUChart.Ex_transpose X _
  rw [hT, ← Lib.SUChart.ex_add, Lib.SUChart.Upsilon_eq]
  have hw := wA_ends hy hx
  rw [Lib.Resolvent.wA] at hw
  congr 1
  linear_combination t * hw

/-- **`𝒟*𝒟` in transport frames.** -/
theorem L_frame (W : LocalTerms N c Cj) (X : Lie N) : (Dker0 X).adj.mul (Dker0 X) =
    Lib.Resolvent.frameK X ptSites ptSites fun n x x' => pU W X n (eP x) (eP x') := by
  funext n x y
  rw [Lib.Taylor.mul_eq_tcM (Dker0 X).adj (Dker0 X) x y (fun t e => (Lib.Taylor.Dm X t e x).transpose) (fun t e => Lib.Taylor.Dm X t e y)
    (Lib.Misc.sL y) (fun n e => by
      show (Dker0 X n e x).transpose = _
      rw [Lib.Taylor.Dker0_eq]; rfl) (fun n e => Lib.Taylor.Dker0_eq X n e y)
    (fun e => (Lib.Taylor.smoothM_Dm X e x).transpose) (fun e => Lib.Taylor.smoothM_Dm X e y)
    (fun e he => Or.inr fun t => Lib.Taylor.Dm_eq_zero X t he) n, Lib.Resolvent.frameK, Lib.Taylor.ofFrame_apply]
  show Lib.Taylor.tcM_Scaling n _ = _
  congr 1; funext t
  rw [lap_fun, frameFun_zero (fun n hn s s' => by
    rw [eP, eP, pU_PP, if_neg (by omega)]), eP, eP, pU_PP, if_pos rfl]; rfl

/-- The identity. -/
theorem one_frame [DecidableEq S] (X : Lie N) (dS : SiteData S) :
    Lib.Resolvent.frameK X dS dS (fun n s s' => if n = 0 ∧ s = s' then 1 else 0) = (TKer.one : TKer N S S) := by
  funext n s s'
  rw [Lib.Resolvent.frameK_apply]
  show _ = if n = 0 ∧ s = s' then (1 : LieEnd N) else 0
  by_cases h : s = s'
  · subst h
    have hk : Lib.Misc.kU (dS.pos s) (dS.pos s) = 0 := by unfold Lib.Misc.kU; ring
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_zero, Matrix.one_mul, Nat.sub_zero]
      simp only [Fin.ext_iff]; rfl
    · intro k _ hk0
      rw [hk, zero_pow hk0, zero_div, zero_smul, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h
  · rw [if_neg fun h' => h h'.2]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg fun h' => h h'.2, Matrix.mul_zero]

/-- The adjoint of `frameK`. -/
theorem adj_frame {X : Lie N} (dS : SiteData S) (dS' : SiteData S') {f : ℕ → S → S' → LieEnd N}
    (hf : ∀ k s s', Commute (f k s s') (adMat X)) :
    (Lib.Resolvent.frameK X dS dS' f).adj = Lib.Resolvent.frameK X dS' dS fun n s' s => (f n s s').transpose := by
  funext n s' s
  show (Lib.Resolvent.frameK X dS dS' f n s s').transpose = _
  rw [Lib.Resolvent.frameK_apply, Lib.Resolvent.frameK_apply, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_pow, Lib.SUChart.adMat_transpose,
    kU_antisymm (dS.pos s) (dS'.pos s'), neg_pow, neg_pow (Lib.Misc.kU _ _)]
  have h1 : Commute ((f (n - k) s s').transpose) (adMat X) := by
    have := congrArg Matrix.transpose (hf (n - k) s s').eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Lib.SUChart.adMat_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_inj] at this
    exact this.symm
  have h2 : (-1 : LieEnd N) ^ k = ((-1 : ℝ) ^ k) • 1 := by
    rw [← neg_one_smul ℝ (1 : LieEnd N), smul_pow, one_pow]
  rw [h2, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.mul_smul, (h1.pow_right k).eq, Matrix.smul_mul]
  congr 1; ring

/-! ## Restriction of the convolutions -/

/-- Convolutions over embedded sites. -/
lemma conv_res (X : Lie N) {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''} {j : S → Us} {j' : S' → Us}
    {j'' : S'' → Us} (hj : ∀ s, dS.pos s = padS.pos (j s)) (hj' : ∀ s, dS'.pos s = padS.pos (j' s))
    (hj'' : ∀ s, dS''.pos s = padS.pos (j'' s)) (hi : Function.Injective j') {f g : ℕ → Us → Us → LieEnd N}
    (h0 : ∀ s s'' a b u, u ∉ Set.range j' → f a (j s) u * g b u (j'' s'') = 0) (m : ℕ) (s : S) (s'' : S'') :
    Lib.Resolvent.conv X dS dS' dS'' (fun n s s' => f n (j s) (j' s')) (fun n s' s'' => g n (j' s') (j'' s'')) m s s'' =
      Lib.Resolvent.conv X padS padS padS f g m (j s) (j'' s'') := by
  unfold Lib.Resolvent.conv
  rw [← hi.tsum_eq (f := fun u => Lib.Resolvent.convTerm X padS padS padS f g m (j s) u (j'' s''))]
  · refine tsum_congr fun s' => ?_
    unfold Lib.Resolvent.convTerm
    rw [hj, hj', hj'']
  · intro u hu
    by_contra hc
    exact hu (convTerm_eq_zero X padS padS padS m fun a b => h0 s s'' a b u hc)

lemma FSum.res {dS' : SiteData S'} {j : S → Us} {j' : S' → Us} {j'' : S'' → Us}
    (hj' : ∀ s, dS'.pos s = padS.pos (j' s)) (hi : Function.Injective j') {f g : ℕ → Us → Us → LieEnd N}
    (h : Lib.Resolvent.FSum padS f g) : Lib.Resolvent.FSum dS' (fun n s s' => f n (j s) (j' s')) (fun n s' s'' => g n (j' s') (j'' s'')) :=
  fun a b s s'' ha hb => by
    simp only [hj']
    exact (h a b (j s) (j'' s'') ha hb).comp_injective hi

lemma range_eL {u : Us} (hu : u ∉ Set.range eL) : ∃ x, u = (x, none) := by
  obtain ⟨x, _ | i⟩ := u
  · exact ⟨x, rfl⟩
  · exact absurd ⟨(x, i), rfl⟩ hu

lemma range_eP {u : Us} (hu : u ∉ Set.range eP) : ∃ x i, u = (x, some i) := by
  obtain ⟨x, _ | i⟩ := u
  · exact absurd ⟨x, rfl⟩ hu
  · exact ⟨x, i, rfl⟩

/-! ## Summability -/

/-- Row moments. -/
def RowM (f : ℕ → Us → Us → LieEnd N) : Prop := ∀ a ≤ 2, ∀ s, ∀ M : ℕ, Summable fun s' => ‖f a s s'‖ * (1 + ‖padS.pos s'‖) ^ M

/-- Column moments. -/
def ColM (f : ℕ → Us → Us → LieEnd N) : Prop :=
  ∀ a ≤ 2, ∀ s', ∀ M : ℕ, Summable fun s => ‖f a s s'‖ * (1 + ‖padS.pos s‖) ^ M

/-- Polynomial growth. -/
def Gro (f : ℕ → Us → Us → LieEnd N) : Prop :=
  ∀ a ≤ 2, ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ s s', ‖f a s s'‖ ≤ C * ((1 + ‖padS.pos s‖) * (1 + ‖padS.pos s'‖)) ^ M

lemma fsum_row {f g : ℕ → Us → Us → LieEnd N} (hf : RowM f) (hg : Gro g) : Lib.Resolvent.FSum padS f g := fun a b s s'' ha hb => by
  obtain ⟨C, M, hC, h⟩ := hg b hb
  refine Summable.of_nonneg_of_le (fun s' => by positivity) (fun s' => ?_)
    ((hf a ha s (M + 8)).mul_left (C * (1 + ‖padS.pos s''‖) ^ M))
  calc ‖f a s s'‖ * ‖g b s' s''‖ * (1 + ‖padS.pos s'‖) ^ 8
      ≤ ‖f a s s'‖ * (C * ((1 + ‖padS.pos s'‖) * (1 + ‖padS.pos s''‖)) ^ M) * (1 + ‖padS.pos s'‖) ^ 8 := by
        gcongr; exact h s' s''
    _ = _ := by rw [mul_pow, pow_add]; ring

lemma fsum_col {f g : ℕ → Us → Us → LieEnd N} (hf : Gro f) (hg : ColM g) : Lib.Resolvent.FSum padS f g := fun a b s s'' ha hb => by
  obtain ⟨C, M, hC, h⟩ := hf a ha
  refine Summable.of_nonneg_of_le (fun s' => by positivity) (fun s' => ?_)
    ((hg b hb s'' (M + 8)).mul_left (C * (1 + ‖padS.pos s‖) ^ M))
  calc ‖f a s s'‖ * ‖g b s' s''‖ * (1 + ‖padS.pos s'‖) ^ 8
      ≤ (C * ((1 + ‖padS.pos s‖) * (1 + ‖padS.pos s'‖)) ^ M) * ‖g b s' s''‖ * (1 + ‖padS.pos s'‖) ^ 8 := by
        gcongr; exact h s s'
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- Row moments from the moments of the coefficients. -/
lemma rowM_of_momK {f : ℕ → Us → Us → LieEnd N} (ht : ∀ n, TIK padL padL (f n)) (hm : ∀ n, MomK padL padL (f n)) :
    RowM f := fun a _ s M => by
  refine summable_site padL _ fun τ => ?_
  rw [← (Equiv.subLeft (padL.cell s)).summable_iff]
  have h1 : Summable fun y => (∑ γ, ∑ δ, ‖cKer padL padL (f a) (padL.ty s) τ γ δ y‖ * (1 + ‖uU (padL.ty s) τ y‖) ^ M) *
      (1 + ‖padL.pos s‖) ^ M :=
    (summable_sum fun γ _ => summable_sum fun δ _ => hm a (padL.ty s) τ γ δ M).mul_right _
  refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_) h1
  · show 0 ≤ ‖f a s (padL.site (padL.cell s - y) τ)‖ * (1 + ‖padL.pos (padL.site (padL.cell s - y) τ)‖) ^ M
    positivity
  show ‖f a s (padL.site (padL.cell s - y) τ)‖ * (1 + ‖padL.pos (padL.site (padL.cell s - y) τ)‖) ^ M ≤ _
  have h2 : 1 + ‖padL.pos (padL.site (padL.cell s - y) τ)‖ ≤ (1 + ‖uU (padL.ty s) τ y‖) * (1 + ‖padL.pos s‖) := by
    have e := pos_sub_site padL padL s y τ
    have e2 : padL.pos (padL.site (padL.cell s - y) τ) = padL.pos s - uU (padL.ty s) τ y := by
      have e' : padL.pos s - padL.pos (padL.site (padL.cell s - y) τ) = uU (padL.ty s) τ y := e
      rw [← e', sub_sub_cancel]
    rw [e2]
    have := norm_sub_le (padL.pos s) (uU (padL.ty s) τ y)
    nlinarith [norm_nonneg (padL.pos s), norm_nonneg (uU (padL.ty s) τ y)]
  have h3 : ‖f a s (padL.site (padL.cell s - y) τ)‖ ≤ ∑ γ, ∑ δ, ‖cKer padL padL (f a) (padL.ty s) τ γ δ y‖ := by
    refine (Lib.Resolvent.norm_le_entries _).trans (Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun δ _ => ?_)
    rw [← (ht a).apply_site s y τ γ δ, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ (∑ γ, ∑ δ, ‖cKer padL padL (f a) (padL.ty s) τ γ δ y‖) *
        ((1 + ‖uU (padL.ty s) τ y‖) * (1 + ‖padL.pos s‖)) ^ M := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc, Finset.sum_mul]; simp only [Finset.sum_mul]

end YMFlow.M3.Proofs.Kernels
