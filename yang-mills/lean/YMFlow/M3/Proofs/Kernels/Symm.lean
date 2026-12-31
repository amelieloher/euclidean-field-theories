module

public import YMFlow.M3.Proofs.Kernels.RayPG
public import YMFlow.M3.Proofs.Kernels.PStr

/-!
# l.kernels, helper: the symmetries of the corrected kernels

Transposition, evenness and the commutation with constant colour matrices pass from `p` to `ĝ` (helper PadInv), to
`Kf` (`Corr.sym`) and, with the explicit polynomials `PL`, to `Gs`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {χ : ℝ → ℝ}

/-- The identity. -/
def idP : SgPerm := ⟨fun _ => 1, 1, fun _ => Or.inl rfl⟩

/-- The inversion. -/
def negP : SgPerm := ⟨fun _ => -1, 1, fun _ => Or.inr rfl⟩

lemma lin_idP (d : Dir → ℝ) : idP.lin d = d := by funext a; rw [SgPerm.lin_apply]; simp [idP]

lemma lin_negP (d : Dir → ℝ) : negP.lin d = -d := by funext a; rw [SgPerm.lin_apply]; simp [negP]

lemma neg_mem_cosU {o o' : Option Dir} {d : Dir → ℝ} (hd : d ∈ cosU o o') : -d ∈ cosU o' o := by
  obtain ⟨z, rfl⟩ := hd
  refine ⟨-z, ?_⟩
  unfold uY; rw [Lib.Misc.ptR_neg]; abel

lemma neg_mem_cosU' {o o' : Option Dir} {d : Dir → ℝ} (hd : d ∈ cosU o o') : -d ∈ cosU o o' := by
  obtain ⟨z, rfl⟩ := hd
  refine ⟨-z - unO o + unO o', ?_⟩
  unfold uY
  rw [Lib.Misc.ptR_add, ptR_sub, Lib.Misc.ptR_neg, ptR_unO, ptR_unO, two_smul, two_smul]
  show -(ptR z + offU o - offU o') = _ + offU o - offU o'
  abel

/-! ## The scalar functions -/

lemma rad_neg (j : ℕ) (d : Dir → ℝ) : rad j (-d) = rad j d := by simp [rad, Lib.Ward.esq_neg]

lemma lgC_neg (d : Dir → ℝ) : lgC (-d) = lgC d := by simp [lgC, Lib.Ward.esq_neg]

lemma esqC_neg (d : Dir → ℝ) : esqC (-d) = esqC d := by simp [esqC, Lib.Ward.esq_neg]

lemma qfC_neg (d : Dir → ℝ) : qfC (-d) = qfC d := by simp [qfC, esqC_neg]

lemma prp_neg (o : Option Dir) (d : Dir → ℝ) : prp o (-d) = -prp o d := by
  simp [prp, Finset.sum_neg_distrib]

lemma OmU_anti (o o' : Option Dir) : OmU o' o = -OmU o o' := by
  cases o <;> cases o' <;> simp only [OmU, neg_zero]
  rename_i i j
  unfold OmegaM
  split_ifs <;> simp_all

lemma Om2_symm (o o' : Option Dir) : Om2 o' o = Om2 o o' := by
  unfold Om2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [OmU_anti a o', OmU_anti o a]; push_cast; ring

lemma dO_symm (o o' : Option Dir) : dO o' o = dO o o' := by unfold dO; simp only [eq_comm]

lemma adMat_anti (X : Lie N) (α β : LieIdx N) : adMat X β α = -adMat X α β :=
  congrFun (congrFun (Lib.SUChart.adMat_transpose X) α) β

lemma A2_symm (X : Lie N) (α β : LieIdx N) : A2 X β α = A2 X α β := by
  unfold A2
  rw [Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [adMat_anti X a β, adMat_anti X α a]; ring

lemma one_symm (p p' : Ui N) : (1 : Matrix (Ui N) (Ui N) ℂ) p' p = (1 : Matrix (Ui N) (Ui N) ℂ) p p' := by
  simp only [Matrix.one_apply, eq_comm]

lemma LG_neg (X : Lie N) (n : ℕ) (p p' : Ui N) (d : Dir → ℝ) : LG X n p p' (-d) = LG X n p p' d := by
  rcases n with _ | _ | _ | n <;> simp only [LG, rad_neg, lgC_neg, esqC_neg, qfC_neg]

lemma PL_neg (X : Lie N) (R : ℝ) (n : ℕ) (p p' : Ui N) (d : Dir → ℝ) : PL X R n p p' (-d) = PL X R n p p' d := by
  rcases n with _ | _ | _ | n <;> simp only [PL, esqC_neg, qfC_neg, prp_neg, neg_mul_neg]

lemma LG_symm (X : Lie N) (n : ℕ) (p p' : Ui N) (d : Dir → ℝ) : LG X n p' p d = LG X n p p' d := by
  rcases n with _ | _ | _ | n
  · simp only [LG, one_symm p p']
  · simp only [LG, BU, Matrix.of_apply, OmU_anti p.1 p'.1, adMat_anti X p.2 p'.2]
    congr 2; ring
  · simp only [LG, BU_sq, AmU_sq, Om2_symm p.1 p'.1, dO_symm p.1 p'.1, A2_symm X p.2 p'.2]
  · simp only [LG]

lemma PL_symm (X : Lie N) (R : ℝ) (n : ℕ) (p p' : Ui N) (d : Dir → ℝ) : PL X R n p' p d = PL X R n p p' d := by
  rcases n with _ | _ | _ | n
  · simp only [PL]
  · simp only [PL, OmU_anti p.1 p'.1, adMat_anti X p.2 p'.2]
    push_cast; ring
  · simp only [PL, Om2_symm p.1 p'.1, dO_symm p.1 p'.1, A2_symm X p.2 p'.2]
    ring
  · simp only [PL]

/-- `LG` and `PL` are combinations of `1`, `ad_X`, `ad_X²` in the colours. -/
lemma LG_colour (X : Lie N) (n : ℕ) (o o' : Option Dir) (d : Dir → ℝ) : ∃ a b e : ℂ, ∀ α β : LieIdx N,
    LG X n (o, α) (o', β) d = a * ((1 : LieEnd N) α β : ℝ) + b * (adMat X α β : ℝ) +
      e * ((adMat X * adMat X) α β : ℝ) := by
  rcases n with _ | _ | _ | n
  · refine ⟨((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * rad 1 d * if o = o' then 1 else 0, 0, 0, fun α β => ?_⟩
    simp only [LG, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : o = o' <;> by_cases h2 : α = β <;> simp [h1, h2]
  · refine ⟨0, ((1 / (16 * Real.pi ^ 2) : ℝ) : ℂ) * lgC d * ((-2 * OmU o o' : ℝ) : ℂ), 0, fun α β => ?_⟩
    simp only [LG, BU, Matrix.of_apply]; push_cast; ring
  · refine ⟨0, 0, ((1 / (128 * Real.pi ^ 2) : ℝ) : ℂ) * (esqC d * lgC d) * (4 * Om2 o o') -
      ((1 / (384 * Real.pi ^ 2) : ℝ) : ℂ) * (qfC d * lgC d) * dO o o', fun α β => ?_⟩
    simp only [LG, BU_sq, AmU_sq, A2]; ring
  · exact ⟨0, 0, 0, fun α β => by simp [LG]⟩

lemma PL_colour (X : Lie N) (R : ℝ) (n : ℕ) (o o' : Option Dir) (d : Dir → ℝ) : ∃ a b e : ℂ, ∀ α β : LieIdx N,
    PL X R n (o, α) (o', β) d = a * ((1 : LieEnd N) α β : ℝ) + b * (adMat X α β : ℝ) +
      e * ((adMat X * adMat X) α β : ℝ) := by
  rcases n with _ | _ | _ | n
  · exact ⟨0, 0, 0, fun α β => by simp [PL]⟩
  · refine ⟨0, c4 * (Real.log R : ℂ) * (OmU o o' : ℂ), 0, fun α β => ?_⟩
    simp only [PL]; ring
  · refine ⟨0, 0, c4 * (dO o o' * (-(esqC d / 64) + qfC d * (Real.log R : ℂ) / 48) +
      Om2 o o' * (-(esqC d * (Real.log R : ℂ) / 4) - esqC d / 6) + prp o d * prp o' d / 12), fun α β => ?_⟩
    simp only [PL, A2]; ring
  · exact ⟨0, 0, 0, fun α β => by simp [PL]⟩

/-- Commutation of such combinations with a matrix commuting with `ad_X`. -/
lemma colour_comm {X : Lie N} {M : LieEnd N} (hM : Commute M (adMat X)) {a b e : ℂ} {L : LieIdx N → LieIdx N → ℂ}
    (hL : ∀ α β : LieIdx N, L α β = a * ((1 : LieEnd N) α β : ℝ) + b * (adMat X α β : ℝ) +
      e * ((adMat X * adMat X) α β : ℝ)) (α β : LieIdx N) :
    ∑ γ, (M α γ : ℂ) * L γ β = ∑ γ, (M γ β : ℂ) * L α γ := by
  have h : ∀ Y : LieEnd N, Commute M Y → ∑ γ, (M α γ : ℂ) * (Y γ β : ℝ) = ∑ γ, (M γ β : ℂ) * (Y α γ : ℝ) :=
    fun Y hY => by
      have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun (congrFun hY.eq α) β)
      simp only [Matrix.mul_apply, ofReal_sum, ofReal_mul] at this
      rw [this]
      exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  have e1 : ∀ γ, (M α γ : ℂ) * L γ β = a * ((M α γ : ℂ) * ((1 : LieEnd N) γ β : ℝ)) +
      b * ((M α γ : ℂ) * (adMat X γ β : ℝ)) + e * ((M α γ : ℂ) * ((adMat X * adMat X) γ β : ℝ)) := fun γ => by
    rw [hL]; ring
  have e2 : ∀ γ, (M γ β : ℂ) * L α γ = a * ((M γ β : ℂ) * ((1 : LieEnd N) α γ : ℝ)) +
      b * ((M γ β : ℂ) * (adMat X α γ : ℝ)) + e * ((M γ β : ℂ) * ((adMat X * adMat X) α γ : ℝ)) := fun γ => by
    rw [hL]; ring
  simp only [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h _ (Commute.one_right M), h _ hM, h _ (hM.mul_right hM)]

end YMFlow.M3.Proofs.Kernels
