module

public import YMFlow.M1.Proofs.Fluctuation.TorH
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.Torus.Torus15

/-!
# The torus step: `T̄^Λ`, `M^Λ` and its inverse as periodic kernels (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace YMFlow.M1.Fluctuation

open YMFlow

variable {p : BlockParams} {Lc Lf : ℕ+} (h : (Lf : ℕ) = p.b * Lc)

include h in
theorem coarse_smul (q : Pt ℤ) : coarseZ p.b ((Lc : ℤ) • q) = (Lf : ℤ) • q := by
  funext i
  simp only [coarseZ, Pi.smul_apply, smul_eq_mul]
  rw [show ((Lf : ℕ) : ℤ) = (p.b : ℤ) * (Lc : ℕ) by exact_mod_cast h]
  ring

include h in
theorem per_T : PerInv Lc Lf p.TbKern := fun q f e => by
  rw [← coarse_smul h]; exact Lib.Resolvent.TbKern_shift p f e _

theorem per_K {K : Kern} (hK : K.TransInv) (L : ℕ+) : PerInv L L K := fun q e f => hK ((L : ℤ) • q) e f

include h in
theorem per_gamma {K : Kern} (hK : K.TransInv) : PerInv Lf Lf (K.gamma p) := fun q e f => by
  rw [← coarse_smul h]; exact Lib.Torus.gamma_shift hK p _ e f

include h in
theorem per_jmap {K : Kern} (hK : K.TransInv) : PerInv Lf Lc (K.jmap p) := fun q e f => by
  rw [← coarse_smul h]; exact Lib.Torus.jmap_shift hK p _ e f

theorem TbT_eq (f : Link (Torus Lc)) (e : Link (Torus Lf)) :
    TbT p Lc Lf f e = perKern Lc Lf p.TbKern f e := by
  rw [perKern_eq_kact (TbKern_row p), TbT, Lib.Resolvent.Tb_eq_tsum]
  rfl

include h in
theorem TT_eq (hb : 1 ≤ p.b) (e e' : FreeT p.b Lf) :
    ((TbMat p Lc Lf)ᵀ * TbMat p Lc Lf) e e' = perKern Lf Lf (ttk p) e.1 e'.1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, TbMat, TbT_eq]
  rw [show ttk p = kmul (Lib.Misc.ktr p.TbKern) p.TbKern from rfl,
    ← perKern_mul (TbKern_col p hb) (TbKern_row p) (per_T h)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [perKern_ktr (per_T h)]

theorem tree_zero_of {b : ℕ} {L : ℕ+} (hd : b ∣ (L : ℕ)) {X : Kern}
    (hX : ∀ e e', inTree b e ∨ inTree b e' → X e e' = 0) (e e' : Link (Torus L))
    (h' : inTreeT b e ∨ inTreeT b e') : perKern L L X e e' = 0 := by
  unfold perKern
  refine (tsum_congr fun f => hX _ _ ?_).trans tsum_zero
  rcases h' with h' | h'
  · exact Or.inl h'
  · right
    have hf : projLink L f.1 = e' := f.2
    rw [← inTreeT_proj hd, hf]; exact h'

variable {K : Kern} (D : Setup p K)

include h in
theorem dvd_Lf : p.b ∣ (Lf : ℕ) := ⟨Lc, h⟩

include h D in
theorem stepMat_eq (e e' : FreeT p.b Lf) :
    stepMatT p Lc Lf K e e' = perKern Lf Lf (Mker p K) e.1 e'.1 := by
  rw [stepMatT, Matrix.add_apply, TT_eq h D.hb, Mker_eq, perKern_add D.Krow (ttk_row p D.hb)]
  rfl

/-- The periodic kernel of `Γ` on the free links. -/
def Pmat (D : Setup p K) (Lf : ℕ+) : Matrix (FreeT p.b Lf) (FreeT p.b Lf) ℝ :=
  fun e e' => perKern Lf Lf D.Γ e.1 e'.1

theorem perKern_MΓ (hd : p.b ∣ (Lf : ℕ)) (e e'' : FreeT p.b Lf) :
    perKern Lf Lf (kmul (Mker p K) D.Γ) e.1 e''.1 = if e = e'' then 1 else 0 := by
  rw [perKern_eq_kact ((YMFlow.M1.Fluctuation.RowB.mul D.Mrow) D.Γrow D.SΓ_nonneg)]
  have h1 : Lib.Misc.kact (kmul (Mker p K) D.Γ) (chi Lf e''.1) (liftLink e.1) =
      Lib.Misc.kact Kern.idK (chi Lf e''.1) (liftLink e.1) := by
    unfold Lib.Misc.kact
    refine tsum_congr fun g => ?_
    by_cases hg : projLink Lf g = e''.1
    · have hgf : ¬ inTree p.b g := by rw [← inTreeT_proj hd, hg]; exact e''.2
      rw [kmul, D.MΓ _ _ e.2 hgf]; rfl
    · simp [chi, periodic, hg]
  rw [h1]
  show Lib.Misc.kact (fun i j : Link ℤ => if i = j then (1 : ℝ) else 0) _ _ = _
  rw [kact_delta]
  simp only [chi, periodic, projLink_liftLink, Pi.single_apply, Subtype.ext_iff]

include h in
theorem per_Γ (hK : K.TransInv) : PerInv Lf Lf D.Γ := D.gamma_eq ▸ per_gamma h hK

include h in
theorem stepMat_mul_P (hK : K.TransInv) : stepMatT p Lc Lf K * Pmat D Lf = 1 := by
  have hd := dvd_Lf h
  ext e e''
  rw [Matrix.mul_apply, Matrix.one_apply, ← perKern_MΓ D hd,
    ← perKern_mul D.Mrow D.Γrow (per_Γ h D hK)]
  simp only [stepMat_eq h D, Pmat]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u : Link (Torus Lf) => ¬ inTreeT p.b u)]
  have h0 : ∑ u : {u : Link (Torus Lf) // ¬¬ inTreeT p.b u},
      perKern Lf Lf (Mker p K) e.1 u.1 * perKern Lf Lf D.Γ u.1 e''.1 = 0 :=
    Finset.sum_eq_zero fun u _ => by
      rw [tree_zero_of hd D.Γtree u.1 e''.1 (Or.inl (not_not.1 u.2)), mul_zero]
  rw [h0, add_zero]

end YMFlow.M1.Fluctuation
