module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Resolvent.PK3
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Ward.XQ1
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.ends, helper: the energy does not change under `W_{∞,1} ↦ W_{∞,1} + αW_{∞,0}` (Step 5, B:616)

For a pair `(𝒢,𝒩)` on one lattice, `𝒢𝒦 = I - 𝒟𝒩`, and the trace of `𝒟𝒩` per cell is that of `𝒩𝒟 = I`. So the trace of
`𝒦𝒢` per cell does not depend on `t`, and the term `½αTr(𝒦𝒢)` has no coefficient of `t²`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

private theorem sm_fin_supp {ι : Type} {f : ι → T3} (s : Finset ι) (h : ∀ i ∉ s, f i = 0) : Sm f :=
  summable_of_ne_finset_zero (s := s) fun i hi => by rw [h i hi]; simp [n3]

private theorem d_zero (X : Lie N) {p : FLab N} {q : GLab N} (h : p.1 ∉ YMFlow.Lib.Misc.sL q.1) :
    tl (Dker0 X).lab p q = 0 := by
  rw [YMFlow.Lib.Misc.mem_Sx_iff, not_or] at h
  refine T3.ext fun n => ?_
  show Dker0 X n p.1 q.1 p.2 q.2 = 0
  rw [YMFlow.Lib.SUChart.Dker0_eq_zero X n p.1 h.1 h.2]
  rfl

private theorem d_row (X : Lie N) (p : FLab N) : ∃ s : Finset (GLab N), ∀ q ∉ s, tl (Dker0 X).lab p q = 0 := by
  classical
  refine ⟨({p.1.1, p.1.tgt} : Finset (Pt ℤ)) ×ˢ Finset.univ, fun q hq => d_zero X fun h => hq ?_⟩
  rw [YMFlow.Lib.Misc.mem_Sx_iff] at h
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
  exact h.imp Eq.symm Eq.symm

private theorem d_col (X : Lie N) (q : GLab N) : ∃ s : Finset (FLab N), ∀ p ∉ s, tl (Dker0 X).lab p q = 0 := by
  classical
  exact ⟨YMFlow.Lib.Misc.sL q.1 ×ˢ Finset.univ, fun p hp => d_zero X fun h =>
    hp (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)⟩

theorem k_symm (W : LocalTerms N c₀ Cj₀) (X : Lie N) (p q : FLab N) :
    tl (Kker W X).lab p q = tl (Kker W X).lab q p := by
  refine T3.ext fun n => ?_
  have h1 := YMFlow.Lib.Taylor.Kker_eq_Ward W X p q n
  have h2 := YMFlow.Lib.Taylor.Kker_eq_Ward W X q p n
  rw [show YMFlow.Lib.Taylor.kF W X p q = YMFlow.Lib.Taylor.kF W X q p from funext (kF_symm W X p q), ← h2] at h1
  exact h1

/-- A row of `𝒦` decays faster than every power. -/
private theorem k_vd (W : LocalTerms N c₀ Cj₀) (X : Lie N) (q : FLab N) :
    Vd (wS linkSites) fun r => tl (Kker W X).lab r q := fun K => by
  obtain ⟨E, hE⟩ := actDc_one W X q 1 K
  have hw : 0 ≤ wS linkSites q := zero_le_one.trans (wS_one_le _ q)
  have hE0 : 0 ≤ E := (mul_nonneg (n3_nonneg _) (pow_nonneg (by
    simpa using zero_le_one.trans (one_le_dd (linkSites.pos q.1) (linkSites.pos q.1))) K)).trans (hE [q] rfl)
  refine ⟨E * wS linkSites q ^ K, by positivity, fun r => ?_⟩
  have h := hE [r] rfl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  have e : tl (Kker W X).lab r q = tT (PhL W X [q, r]) := by
    rw [k_symm, YMFlow.Lib.Ward.kker_lab, phiV_one]
    rfl
  have hr : wS linkSites r ≤ wS linkSites q * dd (linkSites.pos q.1) (linkSites.pos r.1) := w_le_dd _ _
  show n3 (tl (Kker W X).lab r q) * _ ≤ _
  rw [e]
  calc _ ≤ n3 (tT (PhL W X [q, r])) * (wS linkSites q * dd (linkSites.pos q.1) (linkSites.pos r.1)) ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (wS_one_le _ r)) hr K) (n3_nonneg _)
    _ = n3 (tT (PhL W X [q, r])) * dd (linkSites.pos q.1) (linkSites.pos r.1) ^ K * wS linkSites q ^ K := by
        rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

private theorem sOk_link : SOk linkSites :=
  ⟨fun u s => Prod.ext (by show s.1 + u + -u = s.1; abel) rfl, YMFlow.Lib.Torus.shiftPos_link⟩

private theorem sOk_pt : SOk ptSites :=
  ⟨fun u s => by show s + u + -u = s; abel, YMFlow.Lib.Torus.shiftPos_pt⟩

variable {W0 : LocalTerms N c₀ Cj₀} {X : Lie N} {G : TKer N (Link ℤ) (Link ℤ)} {Nk : TKer N (Pt ℤ) (Link ℤ)}

private theorem nn_GK (hP : IsPair W0 X G Nk) : NN G (Kker W0 X) := fun p q =>
  nn_vg_vd isWt_link ((gg_of_poly hP.2.2.2.2.1).row isWt_link p) (k_vd W0 X q)

private theorem nn_DN (X : Lie N) (Nk : TKer N (Pt ℤ) (Link ℤ)) : NN (Dker0 X) Nk := fun p q => by
  obtain ⟨s, hs⟩ := d_row X p
  exact summable_of_ne_finset_zero (s := s) fun r hr => by rw [hs r hr]; simp [n3]

private theorem nn_ND (X : Lie N) (Nk : TKer N (Pt ℤ) (Link ℤ)) : NN Nk (Dker0 X) := fun p q => by
  obtain ⟨s, hs⟩ := d_col X q
  exact summable_of_ne_finset_zero (s := s) fun r hr => by rw [hs r hr]; simp [n3]

private theorem sm_GK (hP : IsPair W0 X G Nk) (p q : FLab N) :
    Sm fun r => tl G.lab p r * tl (Kker W0 X).lab r q := Sm.of_le (nn_GK hP p q) fun _ => n3_mul_le _ _

/-- `𝒢𝒦 + 𝒟𝒩 = I` on the diagonal. -/
private theorem diag_one (hP : IsPair W0 X G Nk) (p : FLab N) :
    mm (tl G.lab) (tl (Kker W0 X).lab) p p + mm (tl (Dker0 X).lab) (tl Nk.lab) p p = 1 := by
  classical
  have h := congrArg (fun F : TKer N (Link ℤ) (Link ℤ) => tl F.lab p p) hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 : tl (G.mul (Kker W0 X)).lab p p + tl ((Dker0 X).mul Nk).lab p p = tl (TKer.one).lab p p := h
  rw [(nn_GK hP).mul_lab, (nn_DN X Nk).mul_lab] at h2
  exact h2.trans ((congrFun (congrFun (@one_lab N _ _ (Classical.decEq _)) p) p).trans (if_pos rfl))

private theorem diag_one' (hP : IsPair W0 X G Nk) (q : GLab N) : mm (tl Nk.lab) (tl (Dker0 X).lab) q q = 1 := by
  classical
  have h := congrArg (fun F : TKer N (Pt ℤ) (Pt ℤ) => tl F.lab q q) hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 : tl (Nk.mul (Dker0 X)).lab q q = tl (TKer.one).lab q q := h
  rw [(nn_ND X Nk).mul_lab] at h2
  exact h2.trans ((congrFun (congrFun (@one_lab N _ _ (Classical.decEq _)) q) q).trans (if_pos rfl))

/-- The trace of `𝒟𝒩` per cell is that of `𝒩𝒟`. -/
private theorem trace_DN (hP : IsPair W0 X G Nk) :
    ∑ a : Dir × LieIdx N, mm (tl (Dker0 X).lab) (tl Nk.lab) ((0, a.1), a.2) ((0, a.1), a.2) =
      ∑ α : LieIdx N, mm (tl Nk.lab) (tl (Dker0 X).lab) (0, α) (0, α) := by
  classical
  have h := lab_swap (cell_one (N := N)) (gcell_one (N := N)) sOk_link.neg sOk_pt.neg
    (f := fun p q => tl (Dker0 X).lab p q * tl Nk.lab q p)
    (fun u s s' => dens_inv (sOk_link.bij u).1 (sOk_pt.bij u).1 (Rm_l X linkSites u) (Rm_l X ptSites u)
      (mag_itw X (YMFlow.Lib.Resolvent.D_mag X) trivial (sOk_link.bij u)) (mag_itw X hP.2.2.2.2.2.1 trivial (sOk_pt.bij u)) s s')
    (fun p => by
      obtain ⟨s, hs⟩ := d_row X p
      exact sm_fin_supp s fun q hq => by rw [hs q hq, zero_mul])
    (fun q => by
      obtain ⟨s, hs⟩ := d_col X q
      exact sm_fin_supp s fun p hp => by rw [hs p hp, zero_mul])
  refine h.trans (Finset.sum_congr rfl fun α _ => tsum_congr fun p => mul_comm _ _)

private theorem sum_one_two {ι : Type} (s : Finset ι) : (∑ _i ∈ s, (1 : T3)) 2 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, T3.add_apply, ih]; simp

private theorem trace_GK (hP : IsPair W0 X G Nk) :
    (∑ a : Dir × LieIdx N, mm (tl G.lab) (tl (Kker W0 X).lab) ((0, a.1), a.2) ((0, a.1), a.2)) 2 = 0 := by
  have e : ∑ a : Dir × LieIdx N, mm (tl G.lab) (tl (Kker W0 X).lab) ((0, a.1), a.2) ((0, a.1), a.2) =
      ∑ _a : Dir × LieIdx N, (1 : T3) - ∑ _α : LieIdx N, (1 : T3) := by
    rw [← Finset.sum_congr rfl fun α _ => diag_one' hP (0, α), ← trace_DN hP, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => eq_sub_of_add_eq (diag_one hP _)
  rw [e, T3.sub_apply, sum_one_two, sum_one_two, sub_zero]

/-- The term of `Tr(𝒦𝒢)` as a coefficient in `T3`. -/
private theorem term_KG (hP : IsPair W0 X G Nk) (c r : FLab N) :
    coefProd ![phiVert W0 X ![c, r], fun m => G.labFF m r c] 2 =
      (tl G.lab c r * tl (Kker W0 X).lab r c) 2 := by
  have e1 : T3.mk (fun m => G.labFF m r c) = tl G.lab c r := T3.ext fun n =>
    congrFun (congrFun (hP.1 n c.1 r.1) r.2) c.2
  have e2 : T3.mk (phiVert W0 X ![c, r]) = tl (Kker W0 X).lab r c := by rw [← YMFlow.Lib.Ward.kker_lab, k_symm]
  have h := T3.coefProd_two (phiVert W0 X ![c, r]) (fun m => G.labFF m r c) 2
  rw [e1, e2, mul_comm] at h
  exact h

private theorem tsum_cell {ι κ : Type} [Fintype ι] {f : ι → κ → T3} (h : ∀ i, Sm (f i)) (n : Fin 3) :
    (Summable fun p : ι × κ => f p.1 p.2 n) ∧ ∑' p : ι × κ, f p.1 p.2 n = (∑ i, ∑' k, f i k) n := by
  have hs : Sm fun p : ι × κ => f p.1 p.2 := sm_fin_prod h
  exact ⟨T3.summable_iff.1 hs.summable n, (hs.coef n).trans (congrArg (fun a : T3 => a n) (tsum_fin_prod h))⟩

/-- **`[t²]Tr(𝒦𝒢) = 0` per cell**, with the absolute convergence of the sum. -/
theorem trace_KG_two (hP : IsPair W0 X G Nk) :
    Summable (fun p : (Dir × LieIdx N) × FLab N =>
      coefProd ![phiVert W0 X ![cellF p.1, p.2], fun m => G.labFF m p.2 (cellF p.1)] 2) ∧
    ∑' p : (Dir × LieIdx N) × FLab N,
      coefProd ![phiVert W0 X ![cellF p.1, p.2], fun m => G.labFF m p.2 (cellF p.1)] 2 = 0 := by
  have h := tsum_cell (f := fun (a : Dir × LieIdx N) r => tl G.lab (cellF a) r * tl (Kker W0 X).lab r (cellF a))
    (fun a => sm_GK hP _ _) 2
  have e := fun p : (Dir × LieIdx N) × FLab N => term_KG hP (cellF p.1) p.2
  exact ⟨h.1.congr fun p => (e p).symm, (tsum_congr e).trans (h.2.trans (trace_GK hP))⟩

end YMFlow.M3.Proofs.Ends
