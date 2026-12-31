module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus10
public import YMFlow.Lib.Torus.Torus11

/-!
# YMFlow.Lib.Torus.Torus12

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Vertices.Cover`
- `YMFlow.M2.Proofs.Vertices.Torus`
- `YMFlow.M2.Proofs.Vertices.Domain`
- `YMFlow.M2.Proofs.Vertices.HessW`
- `YMFlow.M2.Proofs.Vertices.Y0`
- `YMFlow.M2.Proofs.Vertices.PerR3`
- `YMFlow.M2.Proofs.Vertices.PerLu`
- `YMFlow.M2.Proofs.Vertices.PerForm`
- `YMFlow.M2.Proofs.CovOps.QDer`
- `YMFlow.M2.Proofs.LaplaceAsymp.Reg`
- `YMFlow.M2.Proofs.Vertices.Per`
- `YMFlow.M2.Proofs.Vertices.NormLu`
- `YMFlow.M2.Proofs.Vertices.HaarUniq`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open scoped ENNReal
open YMFlow
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

theorem perT_coverForm_apply (W : LocalTerms N c Cj) {j : ℕ} (es : Fin (j + 1) → Link (Torus L))
    (v : Fin (j + 1) → Lie N) :
    Form.perT L (coverForm W.a (j + 1) (Nat.le_add_left 1 j)) es v =
      ∑' fs : FibreLifts es, ∑' t : Pt ℤ × Finset (Link ℤ),
        derivForm (W.a t.2) t.2 (j + 1) (chl (liftLink (es 0)) fs t.1) v := by
  rw [perT_eq_fibre, YMFlow.Lib.Laplace.tsum_apply_eq _ (summable_coverForm_fibre W es _) v]
  refine tsum_congr fun fs => ?_
  unfold coverForm
  rw [YMFlow.Lib.Laplace.tsum_apply_eq _ (part_iii W _ fs) v]
  simp only [cover_form]

/-- **The derivative at the flat field of a torus sum along a ray is the periodic cover form**:
`Σ_x Σ_X D^{j+1}a_X(1)[A|_X, …] = Σ_e (D^{j+1}W(1))^Λ(e)[A_{e_1}, …]`. -/
theorem sum_derivX_eq_perT (W : LocalTerms N c Cj) (A : Field (Torus L) (Lie N)) (j : ℕ) :
    ∑ x, ∑' X, derivX (W.a X) X 1 (j + 1) (fun _ => AX x X A) =
      ∑ es : Fin (j + 1) → Link (Torus L),
        Form.perT L (coverForm W.a (j + 1) (Nat.le_add_left 1 j)) es (fun i => A (es i)) := by
  classical
  simp only [derivX_AX_expand]
  rw [Finset.sum_congr rfl fun x _ =>
    Summable.tsum_finsetSum fun es _ => summable_sum_liftsIn W x es (fun i => A (es i))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [reindex (projLink_liftLink (es 0)) (fun _ f X => derivForm (W.a X) X (j + 1) f (fun i => A (es i)))
    (fun x f X h => by simp only [YMFlow.Lib.Laplace.derivForm_vanish _ X f h]; rfl) (summable_valForm W _ _),
    perT_coverForm_apply]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {Lc Lf : ℕ+}

/-- The Taylor coefficient of order `d ≥ 1` of a torus sum along a ray is the value of the form kernel. -/
theorem taylorCoeff_onTorus (b : ℕ) (W : LocalAction N c Cj)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT b e → A e = 0)
    {d : ℕ} (hd : 1 ≤ d) :
    taylorCoeff d (fun s => W.onTorus (expField (s • A))) =
      (d.factorial : ℝ)⁻¹ * YMFlow.M2.kernEvalT (fineSlots (Co := Link (Torus Lc))
        (fun s : Fin d → FreeT b Lf × LieIdx N =>
          Form.perT Lf (coverForm W.a d hd) (fun i => (s i).1.1) (fun i => lieBasis N (s i).2)))
        (Sum.elim (fun x => A x.1) B) := by
  have hE := kernEvalT_fineSlots_cmm (Co := Link (Torus Lc))
    (fun xs : Fin d → FreeT b Lf => Form.perT Lf (coverForm W.a d hd) (fun i => (xs i).1))
    (Sum.elim (fun x => A x.1) B)
  beta_reduce at hE
  rw [hE]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  unfold taylorCoeff
  rw [iteratedDeriv_onTorus, sum_derivX_eq_perT,
    sum_links_eq_sum_free b (fun es => Form.perT Lf (coverForm W.a (k + 1) hd) es) A hA, div_eq_inv_mul]
  rfl

/-- The Taylor coefficient of order `1` of a torus sum along a ray vanishes. -/
theorem taylorCoeff_one_onTorus (hD : DerivNorm.Stmt N) (W : LocalAction N c Cj)
    (A : Field (Torus Lf) (Lie N)) :
    taylorCoeff 1 (fun s => W.onTorus (expField (s • A))) = 0 := by
  have h0 : coverForm W.a 1 le_rfl = 0 :=
    (hD.2 W.a W.dep (fun X U => (W.smooth X U).of_le (by exact_mod_cast YMFlow.Lib.Taylor.le_smooth 1)) W.gauge).1
  unfold taylorCoeff
  rw [iteratedDeriv_onTorus]
  erw [sum_derivX_eq_perT W.toLocalTerms A 0]
  have : ∀ es : Fin (0 + 1) → Link (Torus Lf), Form.perT Lf (coverForm W.a (0 + 1) (Nat.le_add_left 1 0)) es = 0 := by
    intro es
    unfold Form.perT
    rw [show coverForm W.a (0 + 1) (Nat.le_add_left 1 0) = 0 from h0]
    simp
  simp [this]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {Lc Lf : ℕ+}
variable {ε : ℝ}

/-- The form part: the torus sums of `W_h`, `1 ≤ h`, and `W_0` against the input forms of the seeds. -/
theorem form_part (hD : DerivNorm.Stmt N) (b : ℕ) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT b e → A e = 0) (j : ℕ) :
    taylorCoeff (j + 2) (fun s => (W 0).onTorus (expField (s • A))) +
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2),
        taylorCoeff (j + 2 - 2 * h) (fun s => (W h).onTorus (expField (s • A))) =
    ∑ d ∈ Finset.range (j + 2 + 1),
      (if 2 ≤ d ∧ d ≤ j + 2 ∧ (j + 2 - d) % 2 = 0 ∧ (j + 2 - d) / 2 ≤ q then
        (d.factorial : ℝ)⁻¹ * YMFlow.M2.kernEvalT (fineSlots (Co := Link (Torus Lc))
          (fun s : Fin d → FreeT b Lf × LieIdx N =>
            Form.perT Lf (actionForms W ((j + 2 - d) / 2) d) (fun i => (s i).1.1)
              (fun i => lieBasis N (s i).2))) (Sum.elim (fun x => A x.1) B) else 0) := by
  classical
  set T : Fin (q + 1) → ℝ := fun h => taylorCoeff (j + 2 - 2 * h) (fun s => (W h).onTorus (expField (s • A)))
    with hT
  have hT0 : taylorCoeff (j + 2) (fun s => (W 0).onTorus (expField (s • A))) = T 0 := by
    simp [hT]
  have hvan : ∀ h : Fin (q + 1), j + 2 - 2 * (h : ℕ) ≤ 1 → T h = 0 := by
    intro h hh
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hh with h0 | h1
    · simp only [hT, h0]
      exact taylorCoeff_zero_onTorus (W h) A
    · simp only [hT, h1]
      exact taylorCoeff_one_onTorus hD (W h) A
  rw [hT0]
  show T 0 + ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ j + 2), T h = _
  rw [YMFlow.Lib.Torus.VT.level_split T hvan, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun h => j + 2 - 2 * (h : ℕ))
    (fun d => ⟨min ((j + 2 - d) / 2) q, Nat.lt_succ_of_le (min_le_right _ _)⟩) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hh ⊢
    have := h.isLt
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hd ⊢
    rw [min_eq_left hd.2.2.2.2]
    omega
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have := h.isLt
    refine Fin.ext ?_
    simp only
    rw [min_eq_left (by omega)]
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    simp only
    rw [min_eq_left hd.2.2.2.2]
    omega
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    generalize hd : j + 2 - 2 * (h : ℕ) = d
    have hd1 : 1 ≤ d := by omega
    have hhd : (j + 2 - d) / 2 = h := by omega
    simp only [hT, hd, hhd]
    rw [actionForms_eq W h d hd1, taylorCoeff_onTorus b (W h) A B hA hd1]

theorem partTorus (hD : DerivNorm.Stmt N) (K : Construction N ε) : M2.Vertices.PartTorus K := by
  intro c Cj q W H Lc Lf _ j _ A B hA
  classical
  have hΦ := torusPhi_ray K (W 0) A B hA
  have hW0 : ContDiffAt ℝ ((j + 2 : ℕ) : WithTop ℕ∞) (fun s : ℝ => (W 0).onTorus (expField (s • A))) 0 :=
    ((contDiff_onTorus (W 0).toLocalTerms A).contDiffAt).of_le (YMFlow.Lib.Taylor.le_smooth _)
  have hg : ∀ f : Link (Torus Lc), ContDiffAt ℝ ((j + 2 : ℕ) : WithTop ℕ∞)
      (fun s : ℝ => gT K f (s • Sum.elim (fun x : FreeT K.b Lf => A x.1) B)) 0 := fun f =>
    (contDiffAt_ray _ (contDiffAt_gT K f) _).of_le (YMFlow.Lib.Taylor.le_smooth _)
  have hlog : ∀ x : FreeT K.b Lf,
      YMFlow.M2.kernEvalT (taylorKernel (fun X : FreeT K.b Lf ⊕ Link (Torus Lc) → Lie N =>
        logUpsilonNeg H (X (Sum.inl x))) j) (Sum.elim (fun x => A x.1) B) =
      -taylorCoeff j (fun s => Real.log (H.J (s • A x.1) / H.J 0)) := by
    intro x
    rw [← taylorCoeff_eq_kernEvalT _ ((contDiffAt_lu_slot H x).of_le (YMFlow.Lib.Taylor.le_smooth _)), ← taylorCoeff_fun_neg]
    rfl
  have hrho : ∀ f : Link (Torus Lc),
      YMFlow.M2.kernEvalT (taylorKernel (gT K f) (j + 2)) (Sum.elim (fun x => A x.1) B) =
      taylorCoeff (j + 2) (fun s : ℝ => gT K f (s • Sum.elim (fun x : FreeT K.b Lf => A x.1) B)) := by
    intro f
    rw [taylorCoeff_eq_kernEvalT _ ((contDiffAt_gT K f).of_le (YMFlow.Lib.Taylor.le_smooth _))]
  unfold torusYj
  rw [hΦ, taylorCoeff_fun_add hW0 (ContDiffAt.sum fun f _ => hg f),
    taylorCoeff_fun_sum Finset.univ (f := fun f s => gT K f (s • Sum.elim (fun x : FreeT K.b Lf => A x.1) B))
      (fun f _ => hg f)]
  simp only [YMFlow.M2.polyEvalT, seedT, kernEvalT_heatSeed, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)),
    if_pos (Finset.mem_range.2 (by omega))]
  simp only [hlog, hrho, Finset.sum_neg_distrib]
  rw [← form_part hD K.b W A B hA j]
  ring

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem perTDomain_coverForm {L : ℕ+} (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) :
    Form.PerTDomain L (coverForm W.a l hl) := by
  refine ⟨fun w es => coverForm_shift W l hl _ es, fun es => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  exact summable_perTerm_coverForm W es

theorem heatTorusDomain_actionForms (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) (n : ℕ) : HeatTorusDomain K q n (actionForms W) Lc Lf := by
  refine ⟨hL, fun h hh l hl _ _ => ?_⟩
  rw [actionForms_eq W ⟨h, by omega⟩ l (by omega)]
  exact perTDomain_coverForm _ l _

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {L : ℕ+}

theorem perT_coverForm_two (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (A : Field (Torus L) (Lie N)) (es : Fin 2 → Link (Torus L)) :
    Form.perT L (coverForm W.a (1 + 1) (Nat.le_add_left 1 1)) es (fun i => A (es i)) =
      perKern L L W.kernel (es 0) (es 1) * inner ℝ (A (es 0)) (A (es 1)) := by
  rw [perT_eq_fibre, YMFlow.Lib.Laplace.tsum_apply_eq _ (summable_coverForm_fibre W es _)]
  have e2 : ∀ fs : FibreLifts es,
      coverForm W.a (1 + 1) (Nat.le_add_left 1 1) (fs.links (liftLink (es 0))) (fun i => A (es i)) =
        W.kernel (liftLink (es 0)) (fs 0).1 * inner ℝ (A (es 0)) (A (es 1)) := by
    intro fs
    have h1 : fs.links (liftLink (es 0)) = ![liftLink (es 0), (fs 0).1] := by
      funext i; fin_cases i <;> rfl
    have h2 : (fun i => A (es i)) = ![A (es 0), A (es 1)] := by
      funext i; fin_cases i <;> rfl
    rw [h1, h2]
    exact coverForm_two_eq hD W _ _ _ _
  rw [tsum_congr e2, tsum_mul_right]
  congr 1
  unfold perKern
  let eqv : FibreLifts es ≃ {x : Link ℤ // projLink L x = es 1} :=
    { toFun := fun fs => fs 0
      invFun := fun x i => ⟨x.1, by
        have : i = 0 := Subsingleton.elim _ _
        subst this; exact x.2⟩
      left_inv := fun fs => funext fun i => by fin_cases i; rfl
      right_inv := fun x => rfl }
  exact eqv.tsum_eq (fun x => W.kernel (liftLink (es 0)) x.1)

theorem taylorCoeff_two_onTorus (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (A : Field (Torus L) (Lie N)) :
    taylorCoeff 2 (fun s => W.onTorus (expField (s • A))) =
      (∑ e, ∑ e', perKern L L W.kernel e e' * inner ℝ (A e) (A e')) / 2 := by
  unfold taylorCoeff
  rw [iteratedDeriv_onTorus]
  erw [sum_derivX_eq_perT W A 1]
  simp only [perT_coverForm_two hD W A]
  rw [← Fintype.sum_prod_type' (f := fun e e' => perKern L L W.kernel e e' * inner ℝ (A e) (A e')),
    ← (finTwoArrowEquiv (Link (Torus L))).symm.sum_comp]
  norm_num

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2 Matrix
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc Lf : ℕ+}

theorem torusYj_zero (hD : DerivNorm.Stmt N) (K : Construction N ε) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    torusYj K W H 0 A B = ∑ α : LieIdx N, stepEnergyT K.params Lc Lf (W 0).kernel
      (fun f => inner ℝ (lieBasis N α) (B f)) (fun e => inner ℝ (lieBasis N α) (A e.1)) := by
  unfold torusYj stepEnergyT
  have hJ0 : 0 < H.J 0 := H.J_pos 0 (Metric.mem_ball_self H.r_pos)
  have hlog : ∀ e : FreeT K.b Lf, taylorCoeff 0 (fun s => Real.log (H.J (s • A e.1) / H.J 0)) = 0 := by
    intro e
    unfold taylorCoeff
    simp [div_self hJ0.ne']
  have hW : ∀ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ) ∧ 2 * (h : ℕ) ≤ 0 + 2),
      taylorCoeff (0 + 2 - 2 * h) (fun s => (W h).onTorus (expField (s • A))) = 0 := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rw [show 0 + 2 - 2 * (h : ℕ) = 0 by omega]
    exact taylorCoeff_zero_onTorus (W h) A
  rw [Finset.sum_eq_zero hW, Finset.sum_eq_zero fun e _ => hlog e, torusPhi_ray K (W 0) A B hA,
    taylorCoeff_fun_add ((contDiff_onTorus (W 0).toLocalTerms A).contDiffAt.of_le (YMFlow.Lib.Taylor.le_smooth _))
      (ContDiffAt.sum fun f _ => (contDiffAt_ray _ (contDiffAt_gT K f) _).of_le (YMFlow.Lib.Taylor.le_smooth _)),
    taylorCoeff_fun_sum Finset.univ
      (f := fun f s => gT K f (s • Sum.elim (fun x : FreeT K.b Lf => A x.1) B))
      (fun f _ => (contDiffAt_ray _ (contDiffAt_gT K f) _).of_le (YMFlow.Lib.Taylor.le_smooth _))]
  simp only [zero_add]
  rw [taylorCoeff_two_onTorus hD (W 0).toLocalTerms A]
  simp only [taylorCoeff_gT_ray K _ A B hA]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.sum_div]
  rw [energy_K K _ A hA, energy_T K A B hA]
  simp

theorem partTorus0 (hD : DerivNorm.Stmt N) (K : Construction N ε) : M2.Vertices.PartTorus0 K := by
  intro c Cj q W H Lc Lf hL
  exact ⟨heatTorusDomain_actionForms K W hL, fun A B hA =>
    ⟨contDiffAt_torusPhi_ray K (W 0) A B hA, fun h => (contDiff_onTorus (W h).toLocalTerms A).contDiffAt,
      fun e => contDiffAt_log_ray H (A e), torusYj_zero hD K W H A B hA⟩⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {Lc Lf : ℕ+}

theorem gZ_psi (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) (q : YMFlow.M2.liftsT K.b Lc Lf s × Link ℤ) :
    taylorKernel (gZ K q.2) d q.1.1 =
      taylorKernel (gZ K (liftLink (psiMap K hL s q).1)) d (psiMap K hL s q).2.1 := by
  have hq : q.2 = coarseShift Lc (perVec Lc q.2) (liftLink (projLink Lc q.2)) := (perVec_spec Lc q.2).symm
  have h := taylorKernel_comp (slotShift K.b Lc Lf ⟨Lc, hL⟩ (perVec Lc q.2))
    (slotShift_injective K.b Lc Lf ⟨Lc, hL⟩ (perVec Lc q.2))
    (gZ K (liftLink (projLink Lc q.2))) (gZ K (coarseShift Lc (perVec Lc q.2) (liftLink (projLink Lc q.2))))
    (gZ_shift K hL (perVec Lc q.2) _) (psiMap K hL s q).2.1
  simp only [psiMap, slotShift_neg'] at h
  rw [← hq] at h
  exact h

theorem perR (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (hd : 1 ≤ d)
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) :
    (Summable fun s' : YMFlow.M2.liftsT K.b Lc Lf s => |∑' f : Link ℤ, taylorKernel (gZ K f) d s'.1|) ∧
      ∑' s' : YMFlow.M2.liftsT K.b Lc Lf s, ∑' f : Link ℤ, taylorKernel (gZ K f) d s'.1 =
        ∑' fb : Link (Torus Lc), taylorKernel (gT K fb) d s := by
  classical
  let e := Equiv.ofBijective (psiMap K hL s) ⟨psiMap_injective K hL hd s, psiMap_surjective K hL hd s⟩
  let G : Link (Torus Lc) × FullLifts K.b Lc Lf s → ℝ := fun y => taylorKernel (gZ K (liftLink y.1)) d y.2.1
  have hGfin : (Function.support G).Finite := by
    refine (Set.finite_iUnion fun fb : Link (Torus Lc) => (Set.finite_singleton fb).prod
      ((Fintype.piFinset (liftSet K fb s)).finite_toSet.preimage
        (Subtype.val_injective (p := fun p : Fin d → MSlot (FineZ K.b) (Link ℤ) N =>
          ∀ k, LiftOf K.b Lc Lf (p k).1 (s k).1 ∧ (p k).2 = (s k).2)).injOn)).subset ?_
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_preimage, Finset.mem_coe]
    refine ⟨y.1, rfl, ?_⟩
    by_contra hn
    exact hy (taylorKernel_gZ_eq_zero_of_notMem K y.1 s y.2.1 y.2.2 hn)
  have hG : Summable G := summable_of_hasFiniteSupport hGfin
  have hGe : (G ∘ e) = fun q => taylorKernel (gZ K q.2) d q.1.1 := by
    funext q
    exact (gZ_psi K hL s q).symm
  have hF : Summable fun q : YMFlow.M2.liftsT K.b Lc Lf s × Link ℤ => taylorKernel (gZ K q.2) d q.1.1 := by
    rw [← hGe]; exact e.summable_iff.2 hG
  have hFfin : (Function.support fun q : YMFlow.M2.liftsT K.b Lc Lf s × Link ℤ => taylorKernel (gZ K q.2) d q.1.1).Finite := by
    rw [← hGe, Function.support_comp_eq_preimage]
    exact hGfin.preimage e.injective.injOn
  refine ⟨summable_of_hasFiniteSupport ((hFfin.image Prod.fst).subset ?_), ?_⟩
  · intro s' hs'
    simp only [Function.mem_support, ne_eq, abs_eq_zero] at hs'
    by_contra hn
    apply hs'
    refine (tsum_congr fun f => ?_).trans tsum_zero
    by_contra hf
    exact hn ⟨(s', f), hf, rfl⟩
  · rw [← hF.tsum_prod' fun s' => hF.prod_factor s']
    rw [← hGe]
    rw [show (∑' q, (G ∘ e) q) = ∑' y, G y from e.tsum_eq G]
    rw [hG.tsum_prod' fun fb => hG.prod_factor fb]
    exact tsum_congr fun fb => tsum_fullLifts_gZ K hL fb s

/-- The Taylor coefficient of `lu` in the directions `u_{α_1}, …, u_{α_d}`. -/
def luK (lu : Lie N → ℝ) (d : ℕ) (α : Fin d → LieIdx N) : ℝ :=
  (d.factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ d (fun t : Fin d → ℝ => lu (∑ i, t i • lieBasis N (α i))) 0 (fun i => Pi.single i 1)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {Lc Lf : ℕ+}
variable {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]

theorem taylorKernel_lu_all (lu : Lie N → ℝ) (x : Fi) {d : ℕ} (s : Fin d → MSlot Fi Co N)
    (hs : ∀ i, (s i).1 = Sum.inl x) :
    taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl x))) d s = luK lu d (fun i => (s i).2) := by
  unfold taylorKernel luK
  congr 3
  funext t
  show lu _ = lu _
  congr 1
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, hs i, Pi.single_eq_same]

open Classical in
theorem tsum_lu (lu : Lie N → ℝ) {d : ℕ} (hd : 1 ≤ d) (s : Fin d → MSlot Fi Co N) :
    ∑' x : Fi, taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl x))) d s =
      if ∃ x : Fi, ∀ i, (s i).1 = Sum.inl x then luK lu d (fun i => (s i).2) else 0 := by
  let i0 : Fin d := ⟨0, hd⟩
  split_ifs with h
  · obtain ⟨x0, hx0⟩ := h
    rw [tsum_eq_single x0 fun x hx => ?_]
    · exact taylorKernel_lu_all lu x0 s hx0
    · by_contra hne
      exact hx (Sum.inl_injective ((YMFlow.Lib.Taylor.taylorKernel_lu_ne lu x s hne i0).symm.trans (hx0 i0)))
  · refine (tsum_congr fun x => ?_).trans tsum_zero
    by_contra hne
    exact h ⟨x, YMFlow.Lib.Taylor.taylorKernel_lu_ne lu x s hne⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {Lc Lf : ℕ+}

theorem liftsT_snd {b : ℕ} {d : ℕ} {s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N}
    (s' : YMFlow.M2.liftsT b Lc Lf s) (k : Fin d) : (s'.1 k).2 = (s k).2 :=
  congrArg Prod.snd (s'.2.1 k)

theorem liftsT_fst {b : ℕ} {d : ℕ} {s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N}
    (s' : YMFlow.M2.liftsT b Lc Lf s) (k : Fin d) :
    Sum.map (fun x : FineZ b => projLink Lf x.1) (projLink Lc) (s'.1 k).1 = Sum.map Subtype.val id (s k).1 :=
  congrArg Prod.fst (s'.2.1 k)

open Classical in
theorem perLu (b : ℕ) (lu : Lie N → ℝ) {d : ℕ} (hd : 1 ≤ d) (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    (Summable fun s' : YMFlow.M2.liftsT b Lc Lf s =>
      |∑' x : FineZ b, taylorKernel (fun X : FineZ b ⊕ Link ℤ → Lie N => lu (X (Sum.inl x))) d s'.1|) ∧
    ∑' s' : YMFlow.M2.liftsT b Lc Lf s,
      ∑' x : FineZ b, taylorKernel (fun X : FineZ b ⊕ Link ℤ → Lie N => lu (X (Sum.inl x))) d s'.1 =
      ∑' x : FreeT b Lf, taylorKernel (fun X : FreeT b Lf ⊕ Link (Torus Lc) → Lie N => lu (X (Sum.inl x))) d s := by
  let i0 : Fin d := ⟨0, hd⟩
  have hφ : ∀ s' : YMFlow.M2.liftsT b Lc Lf s,
      ∑' x : FineZ b, taylorKernel (fun X : FineZ b ⊕ Link ℤ → Lie N => lu (X (Sum.inl x))) d s'.1 =
        if ∃ x : FineZ b, ∀ i, (s'.1 i).1 = Sum.inl x then luK lu d (fun i => (s i).2) else 0 := by
    intro s'
    rw [tsum_lu lu hd s'.1]
    simp only [liftsT_snd s']
  simp only [hφ]
  rw [tsum_lu lu hd s]
  by_cases hT : ∃ x : FreeT b Lf, ∀ i, (s i).1 = Sum.inl x
  · obtain ⟨x0, hx0⟩ := hT
    let y0 : FineZ b := ⟨liftLink x0.1, x0.2⟩
    let sstar : YMFlow.M2.liftsT b Lc Lf s := ⟨fun k => (Sum.inl y0, (s k).2), fun k => by
      rw [hx0 k]; simp [y0, projLink_liftLink], fun k _ => by rw [hx0 k]; rfl⟩
    have hother : ∀ s' : YMFlow.M2.liftsT b Lc Lf s, s' ≠ sstar →
        (if ∃ x : FineZ b, ∀ i, (s'.1 i).1 = Sum.inl x then luK lu d (fun i => (s i).2) else 0) = 0 := by
      intro s' hne
      rw [if_neg]
      rintro ⟨x', hx'⟩
      apply hne
      have h2 := s'.2.2 i0 rfl
      rw [hx' i0, hx0 i0] at h2
      simp only [Sum.map_inl, Sum.inl.injEq] at h2
      have hx'y : x' = y0 := Subtype.ext h2
      apply Subtype.ext
      funext k
      exact Prod.ext (by rw [hx' k, hx'y]) (liftsT_snd s' k)
    refine ⟨summable_of_ne_finset_zero (s := {sstar}) fun s' hs' => ?_, ?_⟩
    · rw [hother s' (by simpa using hs'), abs_zero]
    · rw [tsum_eq_single sstar hother, if_pos ⟨y0, fun i => rfl⟩, if_pos ⟨x0, hx0⟩]
  · have hz : ∀ s' : YMFlow.M2.liftsT b Lc Lf s,
        (if ∃ x : FineZ b, ∀ i, (s'.1 i).1 = Sum.inl x then luK lu d (fun i => (s i).2) else 0) = 0 := by
      intro s'
      rw [if_neg]
      rintro ⟨x', hx'⟩
      apply hT
      have hall : ∀ i, Sum.map Subtype.val id (s i).1 = Sum.inl (projLink Lf x'.1) := by
        intro i
        rw [← liftsT_fst s' i, hx' i]
        rfl
      have h0 := hall i0
      rcases hs0 : (s i0).1 with y | c
      · refine ⟨y, fun i => ?_⟩
        have hi := hall i
        rw [← h0, hs0] at hi
        exact Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ hi
      · rw [hs0] at h0
        simp at h0
    simp only [hz, abs_zero, tsum_zero, if_neg hT]
    exact ⟨summable_zero, trivial⟩

/-- The period vectors with the first one zero. -/
def W0set (d : ℕ) : Set (Fin d → Pt ℤ) := {w | ∀ i : Fin d, (i : ℕ) = 0 → w i = 0}

theorem liftOf_stdLift (b : ℕ) (P : FreeT b Lf ⊕ Link (Torus Lc)) : LiftOf b Lc Lf (stdLift b P) P := by
  rcases P with x | c <;> simp [LiftOf, stdLift, projLink_liftLink]

theorem slotShift_zero (b : ℕ) (hb : b ∣ (Lf : ℕ)) (Q : FineZ b ⊕ Link ℤ) : slotShift b Lc Lf hb 0 Q = Q := by
  rcases Q with x | c
  · simp only [slotShift, smul_zero, add_zero]
  · simp only [slotShift, smul_zero, add_zero]

/-- The lift `s̄ + L w`. -/
def muMap (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) : W0set d → YMFlow.M2.liftsT K.b Lc Lf s := fun w =>
  ⟨fun i => (slotShift K.b Lc Lf ⟨Lc, hL⟩ (w.1 i) (stdLift K.b (s i).1), (s i).2),
    fun i => Prod.ext ((liftOf_slotShift K hL _ _ _).2 (liftOf_stdLift K.b (s i).1)) rfl,
    fun i hi => by
      show Sum.map Subtype.val id (slotShift K.b Lc Lf ⟨Lc, hL⟩ (w.1 i) (stdLift K.b (s i).1)) = _
      rw [w.2 i hi, slotShift_zero]
      rcases (s i).1 with x | c <;> rfl⟩

theorem muMap_bijective (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) : Function.Bijective (muMap K hL s) := by
  constructor
  · intro w w' h
    apply Subtype.ext
    funext i
    have := congrArg (fun s' : YMFlow.M2.liftsT K.b Lc Lf s => (s'.1 i).1) h
    exact slotShift_left_inj K.b Lc Lf ⟨Lc, hL⟩ _ this
  · intro s'
    have hl : ∀ i, LiftOf K.b Lc Lf (s'.1 i).1 (s i).1 := fun i => liftsT_fst s' i
    choose u hu using fun i => exists_shift_of_liftOf K hL _ _ (hl i)
    classical
    refine ⟨⟨fun i => if (i : ℕ) = 0 then 0 else u i, fun i hi => if_pos hi⟩, ?_⟩
    apply Subtype.ext
    funext i
    refine Prod.ext ?_ (liftsT_snd s' i).symm
    show slotShift K.b Lc Lf ⟨Lc, hL⟩ (if (i : ℕ) = 0 then 0 else u i) (stdLift K.b (s i).1) = (s'.1 i).1
    by_cases hi : (i : ℕ) = 0
    · rw [if_pos hi, slotShift_zero]
      have h2 := s'.2.2 i hi
      refine Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ ?_
      rw [h2]
      rcases (s i).1 with x | c <;> rfl
    · rw [if_neg hi, ← hu i]

/-- The summand of `Form.perT`. -/
def pTerm (L : ℕ+) {d : ℕ} (F : Form N d) (es : Fin d → Link (Torus L)) (w : Fin d → Pt ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin d => Lie N) ℝ :=
  if ∀ i : Fin d, (i : ℕ) = 0 → w i = 0 then F (fun i => (liftPt (es i).1 + ((L : ℕ) : ℤ) • w i, (es i).2)) else 0

theorem perT_eq_pTerm (L : ℕ+) {d : ℕ} (F : Form N d) (es : Fin d → Link (Torus L)) :
    Form.perT L F es = ∑' w, pTerm L F es w := rfl

theorem pTerm_of_mem (L : ℕ+) {d : ℕ} (F : Form N d) (es : Fin d → Link (Torus L)) (w : Fin d → Pt ℤ)
    (hw : w ∈ W0set d) : pTerm L F es w = F (fun i => (liftPt (es i).1 + ((L : ℕ) : ℤ) • w i, (es i).2)) :=
  if_pos hw

theorem pTerm_of_notMem (L : ℕ+) {d : ℕ} (F : Form N d) (es : Fin d → Link (Torus L)) (w : Fin d → Pt ℤ)
    (hw : w ∉ W0set d) : pTerm L F es w = 0 :=
  if_neg hw

/-- The lift of a fine link of the torus by a period. -/
def liftFine (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (x : FreeT K.b Lf) (v : Pt ℤ) : FineZ K.b :=
  ⟨(liftPt x.1.1 + ((Lf : ℕ) : ℤ) • v, x.1.2), fun h => x.2 ((inTree_add_dvd K.b (liftLink x.1) _ fun k => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (Int.natCast_dvd_natCast.2 ⟨Lc, hL⟩).mul_right _).1 h)⟩

theorem perForm_fine (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (F : Form N d)
    (hF : Form.PerTDomain Lf F) (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N)
    (xs : Fin d → FreeT K.b Lf) (hxs : ∀ i, (s i).1 = Sum.inl (xs i)) :
    (Summable fun s' : YMFlow.M2.liftsT K.b Lc Lf s => |fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) s'.1|) ∧
      ∑' s' : YMFlow.M2.liftsT K.b Lc Lf s, fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) s'.1 =
        Form.perT Lf F (fun i => (xs i).1) (fun i => lieBasis N (s i).2) := by
  have hpT : Summable fun w => ‖pTerm Lf F (fun i => (xs i).1) w‖ := hF.2 _
  let e := Equiv.ofBijective (muMap K hL s) (muMap_bijective K hL s)
  have hval : ∀ w : W0set d, fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) (e w).1 =
      pTerm Lf F (fun i => (xs i).1) w.1 (fun i => lieBasis N (s i).2) := by
    intro w
    rw [pTerm_of_mem _ _ _ _ w.2]
    refine (YMFlow.Lib.Resolvent.fineSlots_of_eq_inl _ _ (fun i => liftFine K hL (xs i) (w.1 i)) fun i => ?_).trans rfl
    show slotShift K.b Lc Lf ⟨Lc, hL⟩ (w.1 i) (stdLift K.b (s i).1) = _
    rw [hxs i]
    rfl
  have hsub : Summable fun w : W0set d => ‖pTerm Lf F (fun i => (xs i).1) w.1‖ := hpT.subtype _
  refine ⟨?_, ?_⟩
  · rw [← e.summable_iff]
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => ?_)
      (hsub.mul_right (∏ i, ‖lieBasis N (s i).2‖))
    simp only [Function.comp_apply, hval w]
    exact (pTerm Lf F (fun i => (xs i).1) w.1).le_opNorm _
  · have hsum : ∑' s' : YMFlow.M2.liftsT K.b Lc Lf s, fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) s'.1 =
        ∑' w : W0set d, fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) (e w).1 :=
      (e.tsum_eq (fun s' : YMFlow.M2.liftsT K.b Lc Lf s => fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) s'.1)).symm
    have hev := YMFlow.Lib.Laplace.tsum_apply_eq _ hpT (fun i => lieBasis N (s i).2)
    rw [perT_eq_pTerm, hev, hsum]
    simp only [hval]
    rw [tsum_subtype (W0set d) (fun w => pTerm Lf F (fun i => (xs i).1) w (fun i => lieBasis N (s i).2))]
    refine tsum_congr fun w => ?_
    by_cases hw : w ∈ W0set d
    · rw [Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem hw, pTerm_of_notMem _ _ _ _ hw]
      rfl

theorem perForm (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (F : Form N d)
    (hF : Form.PerTDomain Lf F) (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) :
    (Summable fun s' : YMFlow.M2.liftsT K.b Lc Lf s => |fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) s'.1|) ∧
      ∑' s' : YMFlow.M2.liftsT K.b Lc Lf s, fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) s'.1 =
        fineSlots (Co := Link (Torus Lc)) (fun t : Fin d → FreeT K.b Lf × LieIdx N =>
          Form.perT Lf F (fun i => (t i).1.1) (fun i => lieBasis N (t i).2)) s := by
  by_cases hall : ∀ i, (s i).1.isLeft = true
  · have hxs : ∀ i, (s i).1 = Sum.inl ((s i).1.getLeft (hall i)) :=
      fun i => ((Sum.getLeft_eq_iff (hall i)).1 rfl)
    rw [YMFlow.Lib.Resolvent.fineSlots_of_eq_inl _ _ _ hxs]
    exact perForm_fine K hL F hF s _ hxs
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨c, hc⟩ := Sum.isRight_iff.1 (Sum.isLeft_eq_false.1 (by simpa using hi))
    have hz : ∀ s' : YMFlow.M2.liftsT K.b Lc Lf s, fineSlots (Co := Link ℤ) (F.fineCoordZ K.b) s'.1 = 0 := by
      intro s'
      have h1 := liftsT_fst s' i
      rw [hc] at h1
      rcases hs' : (s'.1 i).1 with y | c'
      · rw [hs'] at h1; simp at h1
      · exact YMFlow.Lib.Resolvent.fineSlots_of_eq_inr _ _ i c' hs'
    simp only [hz, abs_zero, tsum_zero, YMFlow.Lib.Resolvent.fineSlots_of_eq_inr _ s i c hc]
    exact ⟨summable_zero, trivial⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem tgt_ne (e : Link ℤ) : e.tgt ≠ e.1 := by
  intro h
  have := congrFun h e.2
  simp [Link.tgt, unit] at this

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

variable {N : ℕ} {ε : ℝ}

theorem exists_rF (K : Construction N ε) : ∃ rF : ℝ, 0 < rF ∧
    (∀ {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+) (A : Field (Torus L) (Lie N)),
      ‖A‖ < rF → ContinuousAt (fun A => W.onTorus (expField A)) A) ∧
    (∀ {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (Lc : ℕ+)
      (w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N)),
      ‖w‖ < rF → ContinuousAt (YMFlow.Lib.Taylor.Fphi K W0 Lc) w) := by
  obtain ⟨rW, hrW, C, hC, hch⟩ := YMFlow.Lib.OneStep.exists_chartBound N
  obtain ⟨rQ, hrQ, M, -, hq⟩ := exists_Hq_bounds K
  have hpsi : ∀ {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+) (A : Field (Torus L) (Lie N)),
      ‖A‖ < min rW rQ → ContinuousAt (fun A => W.onTorus (expField A)) A := fun W L A hA =>
    (YMFlow.Lib.OneStep.psi_contDiffAt hch hC W L (lt_of_lt_of_le hA (min_le_left _ _))).continuousAt
  refine ⟨min rW rQ, lt_min hrW hrQ, hpsi, fun W0 Lc w hw => ?_⟩
  unfold YMFlow.Lib.Taylor.Fphi
  refine ContinuousAt.add ?_ ?_
  · exact ContinuousAt.comp (g := fun A : Field (Torus (K.fineSide Lc)) (Lie N) =>
      W0.onTorus (expField A)) (f := Prod.fst)
      (hpsi W0.toLocalTerms _ w.1 (lt_of_le_of_lt (norm_fst_le w) hw)) continuousAt_fst
  · refine tendsto_finsetSum _ fun f _ => ?_
    have hmem : YMFlow.Lib.Taylor.pairL K Lc f w ∈ Metric.ball (0 : YMFlow.Lib.Taylor.Cc K × Lie N) rQ := by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hw (min_le_right _ _))
      rw [YMFlow.Lib.Taylor.pairL_apply]
      exact norm_prod_le_iff.2 ⟨(norm_piQ_apply_le K f w.1).trans (norm_fst_le w),
        (norm_le_pi_norm w.2 f).trans (norm_snd_le w)⟩
    exact ((hq f.2 _ hmem).1.continuousAt).comp (YMFlow.Lib.Taylor.pairL K Lc f).continuous.continuousAt

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem sum_three {ι : Type} (a b c : ι → ℝ) (ha : Summable fun i => |a i|) (hb : Summable fun i => |b i|)
    (hc : Summable fun i => |c i|) :
    (Summable fun i => |a i + b i + c i|) ∧ ∑' i, (a i + b i + c i) = ∑' i, a i + ∑' i, b i + ∑' i, c i := by
  refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => abs_add_three _ _ _) ((ha.add hb).add hc), ?_⟩
  rw [(ha.of_abs.add hb.of_abs).tsum_add hc.of_abs, ha.of_abs.tsum_add hb.of_abs]

theorem ite_piece {ι : Type} (p : Prop) [Decidable p] (f : ι → ℝ) (y : ℝ)
    (h : p → (Summable fun i => |f i|) ∧ ∑' i, f i = y) :
    (Summable fun i => |if p then f i else 0|) ∧ ∑' i, (if p then f i else 0) = if p then y else 0 := by
  by_cases hp : p
  · simp only [if_pos hp]; exact h hp
  · simp only [if_neg hp, abs_zero, tsum_zero]; exact ⟨summable_zero, trivial⟩

theorem partPer (K : Construction N ε) : M2.Vertices.PartPer K := by
  intro H q n G Lc Lf hD j d hj hjn hd
  have hL := hD.1
  have key : ∀ s, (Summable fun s' : YMFlow.M2.liftsT K.b Lc Lf s => |seedZ K H q G j d s'.1|) ∧
      ∑' s' : YMFlow.M2.liftsT K.b Lc Lf s, seedZ K H q G j d s'.1 = seedT K H q G Lc Lf j d s := by
    intro s
    have h1 := ite_piece (d = j + 2) (fun s' : YMFlow.M2.liftsT K.b Lc Lf s => ∑' f : Link ℤ, taylorKernel (gZ K f) d s'.1)
      _ fun _ => perR K hL hd s
    have h2 := ite_piece (d = j) (fun s' : YMFlow.M2.liftsT K.b Lc Lf s =>
      ∑' x : FineZ K.b, taylorKernel (fun X : FineZ K.b ⊕ Link ℤ → Lie N => logUpsilonNeg H (X (Sum.inl x))) d s'.1)
      _ fun _ => perLu K.b (logUpsilonNeg H) hd s
    have h3 := ite_piece (2 ≤ d ∧ d ≤ j + 2 ∧ (j + 2 - d) % 2 = 0 ∧ (j + 2 - d) / 2 ≤ q)
      (fun s' : YMFlow.M2.liftsT K.b Lc Lf s =>
        (d.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ) ((G ((j + 2 - d) / 2) d).fineCoordZ K.b) s'.1)
      ((d.factorial : ℝ)⁻¹ * fineSlots (Co := Link (Torus Lc)) (fun t : Fin d → FreeT K.b Lf × LieIdx N =>
          Form.perT Lf (G ((j + 2 - d) / 2) d) (fun i => (t i).1.1) (fun i => lieBasis N (t i).2)) s)
      fun hc => by
        have hF : Form.PerTDomain Lf (G ((j + 2 - d) / 2) d) :=
          hD.2 _ hc.2.2.2 d hc.1 (by omega) (by omega)
        obtain ⟨hs, he⟩ := perForm K hL _ hF s
        refine ⟨?_, by rw [tsum_mul_left, he]⟩
        simp only [abs_mul]
        exact hs.mul_left _
    have h := sum_three _ _ _ h1.1 h2.1 h3.1
    exact ⟨h.1, h.2.trans (by rw [h1.2, h2.2, h3.2]; rfl)⟩
  refine ⟨perInv_seedZ K H q n G hD j d hj hjn, fun s => (key s).1, ?_⟩
  funext s
  exact ((key s).2).symm

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
open scoped ENNReal NNReal
variable {N : ℕ}

theorem posDiam_const {X : Type} (pos : X → Pt ℤ) {d : ℕ} (x : X) : YMFlow.M2.posDiam pos (fun _ : Fin d => x) = 0 := by
  unfold YMFlow.M2.posDiam pdist
  simp [CoordAbs.cabs]

theorem kernANorm_zero_deg {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ)
    (F : (Fin 0 → X × LieIdx N) → ℝ) : YMFlow.M2.kernANorm pos r F = 0 := by
  unfold YMFlow.M2.kernANorm
  simp

theorem kernANorm_lu {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co] (pos : Fi ⊕ Co → Pt ℤ) (r : ℝ)
    (lu : Lie N → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    YMFlow.M2.kernANorm pos r (fun s : Fin d → MSlot Fi Co N =>
        ∑' x : Fi, taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl x))) d s) ≤
      ((∑ α : Fin d → LieIdx N, ‖luK lu d α‖₊ : ℝ≥0) : ℝ≥0∞) := by
  classical
  unfold YMFlow.M2.kernANorm
  refine iSup₂_le fun x i => ?_
  let T : {es : Fin d → Fi ⊕ Co // es i = x} → ℝ≥0∞ := fun es =>
    ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos es.1)) * ∑ α : Fin d → LieIdx N,
      (‖∑' y : Fi, taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl y))) d (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)
  change ∑' es, T es ≤ _
  have hval : ∀ (es : Fin d → Fi ⊕ Co) (α : Fin d → LieIdx N),
      ∑' y : Fi, taylorKernel (fun X : Fi ⊕ Co → Lie N => lu (X (Sum.inl y))) d (fun k => (es k, α k)) =
        if ∃ y : Fi, ∀ k, es k = Sum.inl y then luK lu d α else 0 := fun es α => tsum_lu lu hd _
  let es0 : {es : Fin d → Fi ⊕ Co // es i = x} := ⟨fun _ => x, rfl⟩
  have hz : ∀ es, es ≠ es0 → T es = 0 := by
    intro es hne
    simp only [T]
    rw [Finset.sum_eq_zero fun α _ => ?_, mul_zero]
    rw [hval, if_neg]
    · simp
    rintro ⟨y, hy⟩
    apply hne
    apply Subtype.ext
    funext k
    show es.1 k = x
    rw [hy k, ← hy i, es.2]
  rw [tsum_eq_single es0 hz]
  simp only [T, es0, posDiam_const, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  push_cast
  refine Finset.sum_le_sum fun α _ => ?_
  rw [hval]
  split_ifs
  · exact le_rfl
  · simp

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow MeasureTheory Set Filter Topology
variable {N : ℕ}

open Classical in
/-- `g ∘ exp⁻¹` on the image of the ball of the chart, `0` elsewhere. -/
def pullG (H : HaarChart N) (g : Lie N → ℝ) (V : SU N) : ℝ :=
  if V ∈ expSU '' Metric.ball (0 : Lie N) H.r then g (H.inv (V : Matrix (Fin N) (Fin N) ℂ)) else 0

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow MeasureTheory Set Filter Topology
variable {N : ℕ}
variable (H H₁ : HaarChart N) (g : Lie N → ℝ)
  (hsub : tsupport g ⊆ Metric.ball (0 : Lie N) (min H.r H₁.r))
include hsub

theorem g_eq_zero_of_notMem {X : Lie N} (h : X ∉ Metric.ball (0 : Lie N) (min H.r H₁.r)) : g X = 0 :=
  image_eq_zero_of_notMem_tsupport fun hX => h (hsub hX)

theorem pullG_exp (X : Lie N) (hX : X ∈ Metric.ball (0 : Lie N) H₁.r) : pullG H g (expSU X) = g X := by
  have hmin : ∀ Y, Y ∈ Metric.ball (0 : Lie N) (min H.r H₁.r) → Y ∈ Metric.ball (0 : Lie N) H.r ∧
      Y ∈ Metric.ball (0 : Lie N) H₁.r := fun Y hY => by
    simp only [Metric.mem_ball] at hY ⊢
    exact ⟨lt_of_lt_of_le hY (min_le_left _ _), lt_of_lt_of_le hY (min_le_right _ _)⟩
  unfold pullG
  split_ifs with h
  · obtain ⟨Y, hY, hYX⟩ := h
    rw [← hYX, H.inv_left Y hY]
    by_cases hXr : X ∈ Metric.ball (0 : Lie N) H.r
    · have := H.inv_left X hXr
      rw [← hYX, H.inv_left Y hY] at this
      rw [this]
    · rw [g_eq_zero_of_notMem H H₁ g hsub fun h' => hXr (hmin X h').1]
      by_contra hne
      have hYU : Y ∈ Metric.ball (0 : Lie N) (min H.r H₁.r) := by
        by_contra hn; exact hne (g_eq_zero_of_notMem H H₁ g hsub hn)
      have h1 := H₁.inv_left Y (hmin Y hYU).2
      have h2 := H₁.inv_left X hX
      rw [hYX] at h1
      rw [h1] at h2
      exact hXr (h2 ▸ (hmin Y hYU).1)
  · by_contra hne
    have hXU : X ∈ Metric.ball (0 : Lie N) (min H.r H₁.r) := by
      by_contra hn; exact hne (g_eq_zero_of_notMem H H₁ g hsub hn).symm
    exact h ⟨X, (hmin X hXU).1, rfl⟩

theorem pullG_vanish (V : SU N) (hV : V ∉ expSU '' Metric.ball (0 : Lie N) H₁.r) : pullG H g V = 0 := by
  unfold pullG
  split_ifs with h
  · obtain ⟨Y, hY, rfl⟩ := h
    rw [H.inv_left Y hY]
    by_contra hne
    have hYU : Y ∈ Metric.ball (0 : Lie N) (min H.r H₁.r) := by
      by_contra hn; exact hne (g_eq_zero_of_notMem H H₁ g hsub hn)
    refine hV ⟨Y, ?_, rfl⟩
    simp only [Metric.mem_ball] at hYU ⊢
    exact lt_of_lt_of_le hYU (min_le_right _ _)
  · rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow MeasureTheory Set Filter Topology
variable {N : ℕ}

open scoped Matrix.Norms.Frobenius in
theorem continuous_pullG (H : HaarChart N) (g : Lie N → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g)
    (hsub : tsupport g ⊆ Metric.ball (0 : Lie N) H.r) : Continuous (pullG H g) := by
  have hO := H.image_open
  refine ContinuousOn.continuous_of_tsupport_subset ?_ hO ?_
  · intro V hV
    refine ContinuousAt.continuousWithinAt ?_
    have hev : (fun W => g (H.inv (W : Matrix (Fin N) (Fin N) ℂ))) =ᶠ[𝓝 V] pullG H g := by
      filter_upwards [hO.mem_nhds hV] with W hW
      unfold pullG
      rw [if_pos hW]
    refine ContinuousAt.congr ?_ hev
    obtain ⟨X, hX, rfl⟩ := hV
    have h1 := (H.inv_smooth X hX).continuousAt
    exact hg.continuousAt.comp (h1.comp continuous_subtype_val.continuousAt)
  · have hK : IsCompact (expSU '' tsupport g) := hgs.isCompact.image YMFlow.Lib.SUChart.continuous_expSU
    refine (closure_minimal ?_ hK.isClosed).trans (image_mono hsub)
    intro V hV
    rw [Function.mem_support] at hV
    unfold pullG at hV
    split_ifs at hV with h
    · obtain ⟨Y, hY, rfl⟩ := h
      rw [H.inv_left Y hY] at hV
      exact ⟨Y, subset_tsupport _ hV, rfl⟩
    · exact absurd rfl hV

theorem integral_pullG (H H₁ : HaarChart N) (g : Lie N → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g)
    (hsub : tsupport g ⊆ Metric.ball (0 : Lie N) (min H.r H₁.r)) :
    ∫ V, pullG H g V ∂haarSU N = ∫ X, g X * H₁.J X := by
  haveI := isProbabilityMeasure_haarSU N
  have hsubH : tsupport g ⊆ Metric.ball (0 : Lie N) H.r :=
    hsub.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hc := continuous_pullG H g hg hgs hsubH
  have hint : Integrable (pullG H g) (haarSU N) :=
    hc.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  rw [H₁.changeVariables _ hint (pullG_vanish H H₁ g hsub)]
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun X hX => by
    rw [pullG_exp H H₁ g hsub X hX]]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => ?_
  rw [g_eq_zero_of_notMem H H₁ g hsub fun h => hX (Metric.ball_subset_ball (min_le_right _ _) h), zero_mul]

theorem continuous_mul_J (H : HaarChart N) (ρ : ℝ) (hρ : ρ ≤ H.r) (g : Lie N → ℝ) (hg : Continuous g)
    (hsub : tsupport g ⊆ Metric.ball (0 : Lie N) ρ) : Continuous fun X => g X * H.J X := by
  refine ContinuousOn.continuous_of_tsupport_subset ?_ Metric.isOpen_ball ((tsupport_mul_subset_left).trans hsub)
  exact hg.continuousOn.mul (H.J_smooth.continuousOn.mono (Metric.ball_subset_ball hρ))

theorem J_eqOn (H H' : HaarChart N) : EqOn H.J H'.J (Metric.ball (0 : Lie N) (min H.r H'.r)) := by
  set U := Metric.ball (0 : Lie N) (min H.r H'.r)
  have hU : IsOpen U := Metric.isOpen_ball
  have hJ : ContinuousOn H.J U := H.J_smooth.continuousOn.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hJ' : ContinuousOn H'.J U := H'.J_smooth.continuousOn.mono (Metric.ball_subset_ball (min_le_right _ _))
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := fun X => H.J X - H'.J X)
    ((hJ.sub hJ').locallyIntegrableOn hU.measurableSet) fun g hg hgs hsub => by
      have hgc := hg.continuous
      have i1 := (continuous_mul_J H _ (min_le_left _ _) g hgc hsub).integrable_of_hasCompactSupport
        (μ := volume) hgs.mul_right
      have i2 := (continuous_mul_J H' _ (min_le_right _ _) g hgc hsub).integrable_of_hasCompactSupport
        (μ := volume) hgs.mul_right
      simp only [smul_eq_mul, mul_sub]
      have hHH : tsupport g ⊆ Metric.ball (0 : Lie N) (min H.r H.r) := by
        rw [min_self]; exact hsub.trans (Metric.ball_subset_ball (min_le_left _ _))
      rw [integral_sub i1 i2, ← integral_pullG H H g hgc hgs hHH, sub_eq_zero]
      exact integral_pullG H H' g hgc hgs hsub
  have hae' : H.J =ᵐ[volume.restrict U] H'.J := by
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    exact hae.mono fun X hX hXU => sub_eq_zero.1 (hX hXU)
  exact Measure.eqOn_open_of_ae_eq hae' hU hJ hJ'

theorem lu_eqOn (H H' : HaarChart N) :
    EqOn (logUpsilonNeg H) (logUpsilonNeg H') (Metric.ball (0 : Lie N) (min H.r H'.r)) := by
  intro X hX
  have h0 : (0 : Lie N) ∈ Metric.ball (0 : Lie N) (min H.r H'.r) := Metric.mem_ball_self (lt_min H.r_pos H'.r_pos)
  unfold logUpsilonNeg
  rw [J_eqOn H H' hX, J_eqOn H H' h0]

end YMFlow.Lib.Torus
