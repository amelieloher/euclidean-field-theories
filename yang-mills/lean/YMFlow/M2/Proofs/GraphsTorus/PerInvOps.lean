module

public import YMFlow.M2.Proofs.GraphsTorus.Shift
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Misc.XU1

/-!
# GraphsTorus: invariance under the periods is kept by the operations of the recursion

`PerInv F` is `F ∘ (shift by the period v) = F`; it is kept by the trace with a period invariant covariance (`Γ`
and the trace error kernel `perErr`), by the join, by `Sym` and by linear combinations; `S_J` maps it to the
invariance of the coarse kernel under the coarse periods.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem not_inTree_shift (hL : (Lf : ℕ) = b * Lc) (v : Pt ℤ) (x : FineZ b) :
    ¬ inTree b (x.1.1 + (Lf : ℤ) • v, x.1.2) := by
  rw [← Lib.Misc.coarseZ_smul b hL, Lib.Graphs.inTree_shift]; exact x.2

/-- The shift of a fine free link by the period `L_f v`. -/
def fsh (hL : (Lf : ℕ) = b * Lc) (v : Pt ℤ) (x : FineZ b) : FineZ b :=
  ⟨(x.1.1 + (Lf : ℤ) • v, x.1.2), not_inTree_shift hL v x⟩

theorem fsh_fsh (hL : (Lf : ℕ) = b * Lc) (v w : Pt ℤ) (x : FineZ b) : fsh hL v (fsh hL w x) = fsh hL (w + v) x := by
  apply Subtype.ext
  simp only [fsh, smul_add, add_assoc]

theorem fsh_zero (hL : (Lf : ℕ) = b * Lc) (x : FineZ b) : fsh hL 0 x = x := by
  apply Subtype.ext; simp [fsh]

/-- The shift by `L_f v` as a bijection of the fine free links. -/
def fshE (hL : (Lf : ℕ) = b * Lc) (v : Pt ℤ) : FineZ b ≃ FineZ b where
  toFun := fsh hL v
  invFun := fsh hL (-v)
  left_inv x := by rw [fsh_fsh, add_neg_cancel, fsh_zero]
  right_inv x := by rw [fsh_fsh, neg_add_cancel, fsh_zero]

/-- The shift of a coarse link by the period `L_c v`. -/
def csh (Lc : ℕ+) (v : Pt ℤ) (c : Link ℤ) : Link ℤ := (c.1 + (Lc : ℤ) • v, c.2)

/-- The shift of a slot. -/
def ush (hL : (Lf : ℕ) = b * Lc) (v : Pt ℤ) (u : FineZ b ⊕ Link ℤ) : FineZ b ⊕ Link ℤ :=
  Sum.map (fsh hL v) (csh Lc v) u

/-- The shift of a slot with its colour. -/
def slsh (hL : (Lf : ℕ) = b * Lc) (v : Pt ℤ) (u : MSlot (FineZ b) (Link ℤ) N) : MSlot (FineZ b) (Link ℤ) N :=
  (ush hL v u.1, u.2)

theorem perInv_iff (hL : (Lf : ℕ) = b * Lc) {d : ℕ} (F : MKern (FineZ b) (Link ℤ) N d) :
    PerInv b Lc Lf F ↔ ∀ v s, F (slsh hL v ∘ s) = F s := by
  constructor
  · intro hF v s
    refine hF v s _ fun k => ⟨rfl, ?_⟩
    simp only [Function.comp, slsh]
    generalize (s k).1 = u
    rcases u with x | c <;> rfl
  · intro hF v s s' hs
    have : s' = slsh hL v ∘ s := by
      funext k
      obtain ⟨h2, h1⟩ := hs k
      refine Prod.ext ?_ h2
      rcases h' : (s k).1 with x | c <;> rcases h'' : (s' k).1 with y | c' <;>
        simp only [h', h'', Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          id] at h1 ⊢ <;> simp only [Function.comp, slsh, ush, h', Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
          Sum.inr.injEq]
      · exact Subtype.ext h1
      · exact h1
    rw [this, hF]

/-- A covariance invariant under the periods. -/
def CovInv (hL : (Lf : ℕ) = b * Lc) (Γ : FineZ b → FineZ b → ℝ) : Prop :=
  ∀ v x y, Γ (fsh hL v x) (fsh hL v y) = Γ x y

theorem traceArg_sh (hL : (Lf : ℕ) = b * Lc) (v : Pt ℤ) {d : ℕ} (t : FineZ b × FineZ b × LieIdx N)
    (s : Fin d → MSlot (FineZ b) (Link ℤ) N) :
    traceArg (fsh hL v t.1, fsh hL v t.2.1, t.2.2) (slsh hL v ∘ s) = slsh hL v ∘ traceArg t s := by
  funext k
  refine Fin.cases rfl (fun k => Fin.cases rfl (fun k => rfl) k) k

theorem perInv_trace (hL : (Lf : ℕ) = b * Lc) {Γ : FineZ b → FineZ b → ℝ} (hΓ : CovInv hL Γ) {d : ℕ}
    {F : MKern (FineZ b) (Link ℤ) N (d + 2)} (hF : PerInv b Lc Lf F) : PerInv b Lc Lf (MKern.trace Γ F) := by
  rw [perInv_iff hL] at hF ⊢
  intro v s
  simp only [MKern.trace]
  rw [← ((fshE hL v).prodCongr ((fshE hL v).prodCongr (Equiv.refl (LieIdx N)))).tsum_eq]
  refine tsum_congr fun t => ?_
  simp only [Equiv.prodCongr_apply, Prod.map, fshE, Equiv.coe_fn_mk, Equiv.refl_apply]
  rw [hΓ, ← hF v (traceArg t s), ← traceArg_sh hL v t s]

theorem perInv_join (hL : (Lf : ℕ) = b * Lc) {Γ : FineZ b → FineZ b → ℝ} (hΓ : CovInv hL Γ) {p p' d : ℕ}
    (h : p + p' = d) {F : MKern (FineZ b) (Link ℤ) N (p + 1)} {G : MKern (FineZ b) (Link ℤ) N (p' + 1)}
    (hF : PerInv b Lc Lf F) (hG : PerInv b Lc Lf G) : PerInv b Lc Lf (MKern.join Γ h F G) := by
  rw [perInv_iff hL] at hF hG ⊢
  intro v s
  simp only [MKern.join]
  rw [← ((fshE hL v).prodCongr ((fshE hL v).prodCongr (Equiv.refl (LieIdx N)))).tsum_eq]
  refine tsum_congr fun t => ?_
  simp only [Equiv.prodCongr_apply, Prod.map, fshE, Equiv.coe_fn_mk, Equiv.refl_apply, joinTerm]
  rw [hΓ]
  have e1 : (Fin.cons (Sum.inl (fsh hL v t.1), t.2.2) (splitL h (slsh hL v ∘ s)) : Fin (p + 1) → _) =
      slsh hL v ∘ Fin.cons (Sum.inl t.1, t.2.2) (splitL h s) := by
    funext k; exact Fin.cases rfl (fun k => rfl) k
  have e2 : (Fin.cons (Sum.inl (fsh hL v t.2.1), t.2.2) (splitR h (slsh hL v ∘ s)) : Fin (p' + 1) → _) =
      slsh hL v ∘ Fin.cons (Sum.inl t.2.1, t.2.2) (splitR h s) := by
    funext k; exact Fin.cases rfl (fun k => rfl) k
  rw [e1, e2, hF, hG]

theorem perInv_sym (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {F : MKern (FineZ b) (Link ℤ) N d}
    (hF : PerInv b Lc Lf F) : PerInv b Lc Lf (MKern.sym F) := by
  rw [perInv_iff hL] at hF ⊢
  intro v s
  simp only [MKern.sym]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact hF v (s ∘ σ)

theorem perInv_comb (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {F G : MKern (FineZ b) (Link ℤ) N d}
    (hF : PerInv b Lc Lf F) (hG : PerInv b Lc Lf G) (Φ : ℝ → ℝ → ℝ) :
    PerInv b Lc Lf (fun s => Φ (F s) (G s)) := by
  rw [perInv_iff hL] at hF hG ⊢
  intro v s
  simp only [hF, hG]

theorem perInv_fsum (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {ι : Type} (S : Finset ι)
    {F : ι → MKern (FineZ b) (Link ℤ) N d} (hF : ∀ i ∈ S, PerInv b Lc Lf (F i)) :
    PerInv b Lc Lf (fun s => ∑ i ∈ S, F i s) := by
  have hF' : ∀ i ∈ S, ∀ v s, F i (slsh hL v ∘ s) = F i s := fun i hi => (perInv_iff hL _).1 (hF i hi)
  rw [perInv_iff hL]
  intro v s
  exact Finset.sum_congr rfl fun i hi => hF' i hi v s

theorem perInv_zero (hL : (Lf : ℕ) = b * Lc) {d : ℕ} : PerInv b Lc Lf (0 : MKern (FineZ b) (Link ℤ) N d) := by
  rw [perInv_iff hL]; intro v s; rfl

theorem covInv_gam (hL : (Lf : ℕ) = b * Lc) {Γ : Link ℤ → Link ℤ → ℝ}
    (hΓ : ∀ (v : Pt ℤ) (e e' : Link ℤ), Γ (e.1 + (Lf : ℤ) • v, e.2) (e'.1 + (Lf : ℤ) • v, e'.2) = Γ e e') :
    CovInv hL (fun x y : FineZ b => Γ x.1 y.1) := fun v x y => hΓ v x.1 y.1

theorem covInv_perErr (hL : (Lf : ℕ) = b * Lc) {Γ : Link ℤ → Link ℤ → ℝ}
    (hΓ : ∀ (v : Pt ℤ) (e e' : Link ℤ), Γ (e.1 + (Lf : ℤ) • v, e.2) (e'.1 + (Lf : ℤ) • v, e'.2) = Γ e e') :
    CovInv hL (perErr b Lf Γ) := fun v x y => by
  simp only [perErr]
  refine tsum_congr fun w => ?_
  have := hΓ v x.1 (y.1.1 + (Lf : ℤ) • w.1, y.1.2)
  show Γ (x.1.1 + (Lf : ℤ) • v, x.1.2) ((y.1.1 + (Lf : ℤ) • v) + (Lf : ℤ) • w.1, y.1.2) = _
  rw [← this, show (y.1.1 + (Lf : ℤ) • v) + (Lf : ℤ) • w.1 = (y.1.1 + (Lf : ℤ) • w.1) + (Lf : ℤ) • v by abel]

/-- The invariance of a coarse kernel under the coarse periods. -/
def CPerInv (Lc : ℕ+) {d : ℕ} (V : CKern (Link ℤ) N d) : Prop :=
  ∀ (v : Pt ℤ) (s : Fin d → Link ℤ × LieIdx N), V (fun k => (csh Lc v (s k).1, (s k).2)) = V s

/-- The shift of the coarse links as a bijection. -/
def cshE (Lc : ℕ+) (v : Pt ℤ) : Link ℤ ≃ Link ℤ where
  toFun := csh Lc v
  invFun := csh Lc (-v)
  left_inv c := by simp [csh]
  right_inv c := by simp [csh]

/-- The shift of the slots as a bijection. -/
def ushE (hL : (Lf : ℕ) = b * Lc) (v : Pt ℤ) : FineZ b ⊕ Link ℤ ≃ FineZ b ⊕ Link ℤ :=
  Equiv.sumCongr (fshE hL v) (cshE Lc v)

theorem cPerInv_subst (hL : (Lf : ℕ) = b * Lc) {J : Link ℤ → Link ℤ → ℝ}
    (hJ : ∀ (v : Pt ℤ) (e f : Link ℤ), J (e.1 + (Lf : ℤ) • v, e.2) (f.1 + (Lc : ℤ) • v, f.2) = J e f) {d : ℕ}
    {F : MKern (FineZ b) (Link ℤ) N d} (hF : PerInv b Lc Lf F) :
    CPerInv Lc (MKern.substJ (fun x c => J x.1 c) F) := by
  rw [perInv_iff hL] at hF
  intro v s
  simp only [MKern.substJ]
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin d)) (ushE hL v)).tsum_eq]
  refine tsum_congr fun e => ?_
  simp only [substTerm, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rcases h : e i with x | c'
    · simp only [Function.comp, h, ushE, Equiv.sumCongr_apply, Sum.map_inl, slotS, fshE, Equiv.coe_fn_mk, fsh]
      exact hJ v x.1 (s i).1
    · simp only [Function.comp, h, ushE, Equiv.sumCongr_apply, Sum.map_inr, cshE, Equiv.coe_fn_mk, slotS, csh]
      congr 1
      simp only [Prod.mk.injEq, add_left_inj]
      exact propext Prod.ext_iff.symm
  · exact hF v (fun i => (e i, (s i).2))

end YMFlow.M2.Proofs.GraphsTorus
