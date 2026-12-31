module

public import YMFlow.M2.Proofs.HeatOps.PerTrace
public import YMFlow.M2.Proofs.HeatOps.PerNorm
public import YMFlow.M2.Proofs.HeatOps.Join
import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Torus.Torus03

/-!
# x.heatops: periodisation of the join, `join_{P_LΓ}(P_LF, P_LG) = P_L join_Γ(F, G)`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The period vectors of a join summand: `(V, a, a') ↦ (A, C)`, `A = (a, V_L)` (so `A 1 = 0`), `C = (a', V_R)`. -/
def jEquiv {p p' d : ℕ} (h : p + p' = d) (hp : 0 < p) :
    AnchV d × Pt ℤ × Pt ℤ ≃ {A : Fin (p + 1) → Pt ℤ // A (Fin.succ ⟨0, hp⟩) = 0} × (Fin (p' + 1) → Pt ℤ) where
  toFun w := (⟨Fin.cons w.2.1 (fun i => w.1.1 (Fin.cast h (Fin.castAdd p' i))), by
      simp only [Fin.cons_succ]; exact w.1.2 _ rfl⟩,
    Fin.cons w.2.2 (fun i => w.1.1 (Fin.cast h (Fin.natAdd p i))))
  invFun q := (⟨fun k => Fin.append (Fin.tail q.1.1) (Fin.tail q.2) (Fin.cast h.symm k), fun k hk => by
      have : Fin.cast h.symm k = Fin.castAdd p' ⟨0, hp⟩ := Fin.ext (by simpa using hk)
      show Fin.append (Fin.tail q.1.1) (Fin.tail q.2) (Fin.cast h.symm k) = 0
      rw [this, Fin.append_left]; exact q.1.2⟩, q.1.1 0, q.2 0)
  left_inv w := by
    obtain ⟨⟨V, hV⟩, a, a'⟩ := w
    refine Prod.ext (Subtype.ext (funext fun k => ?_)) (Prod.ext rfl rfl)
    rcases Lib.Misc.fin_split h k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp
    · simp
  right_inv q := by
    obtain ⟨⟨A, hA⟩, C⟩ := q
    refine Prod.ext (Subtype.ext (funext fun k => ?_)) (funext fun k => ?_)
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp
      · simp [Fin.tail]
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp
      · simp [Fin.tail]

theorem joinTerm_lift {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (Γ : Link ℤ → Link ℤ → ℝ) {p p' d : ℕ}
    (h : p + p' = d) (F : MKern (FineZ b) (Link ℤ) N (p + 1)) (G : MKern (FineZ b) (Link ℤ) N (p' + 1))
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) (V : Fin d → Pt ℤ) (x y : FreeT b Lf) (α : LieIdx N)
    (a a' : Pt ℤ) :
    joinTerm (fun x y => Γ x.1 y.1) h F G (liftT hL s V) (fz hL x a, fz hL y a', α) =
      Γ (Lib.Torus.lk x.1 a) (Lib.Torus.lk y.1 a') *
        F (liftT hL (Fin.cons (Sum.inl x, α) (splitL h s)) (Fin.cons a fun i => V (Fin.cast h (Fin.castAdd p' i)))) *
        G (liftT hL (Fin.cons (Sum.inl y, α) (splitR h s)) (Fin.cons a' fun i => V (Fin.cast h (Fin.natAdd p i)))) := by
  have e1 : (Fin.cons (Sum.inl (fz hL x a), α) (splitL h (liftT hL s V)) : Fin (p + 1) → _) =
      liftT hL (Fin.cons (Sum.inl x, α) (splitL h s)) (Fin.cons a fun i => V (Fin.cast h (Fin.castAdd p' i))) := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [liftT, slZ, splitL]
  have e2 : (Fin.cons (Sum.inl (fz hL y a'), α) (splitR h (liftT hL s V)) : Fin (p' + 1) → _) =
      liftT hL (Fin.cons (Sum.inl y, α) (splitR h s)) (Fin.cons a' fun i => V (Fin.cast h (Fin.natAdd p i))) := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [liftT, slZ, splitR]
  simp only [joinTerm]
  rw [e1, e2]
  rfl

/-- `(C, v) ↦ C + v` for `C` with `C 0 = 0`. -/
def cvEquiv (n : ℕ) : AnchV (n + 1) × Pt ℤ ≃ (Fin (n + 1) → Pt ℤ) where
  toFun q := fun k => q.1.1 k + q.2
  invFun C := (⟨fun k => C k - C 0, fun k hk => by
    show C k - C 0 = 0
    rw [show k = 0 from Fin.ext hk, sub_self]⟩, C 0)
  left_inv q := by
    obtain ⟨⟨C, hC⟩, v⟩ := q
    have h0 : C 0 = 0 := hC 0 rfl
    refine Prod.ext (Subtype.ext (funext fun k => ?_)) ?_
    · simp [h0]
    · simp [h0]
  right_inv C := funext fun k => by
    show C k - C 0 + C 0 = C k
    ring

theorem summable_norm_of_summable {ι : Type} {f : ι → ℝ} (hf : Summable f) : Summable fun i => ‖f i‖ := by
  simpa [Real.norm_eq_abs] using hf.abs

/-- The fibre identity of the join at the torus contraction `(x, y, α)`. -/
theorem join_fiber {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {Γ : Link ℤ → Link ℤ → ℝ}
    {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    (hΓT : ∀ e e', ΓT (projLink Lf e) (projLink Lf e') = ∑' v : Pt ℤ, Γ e (e'.1 + (Lf : ℤ) • v, e'.2))
    {p p' : ℕ} (hp : 0 < p) {F : MKern (FineZ b) (Link ℤ) N (p + 1)}
    {G : MKern (FineZ b) (Link ℤ) N (p' + 1)} (hG : PerInv b Lc Lf G) (hF : PerInv b Lc Lf F)
    (hnF : kernANorm (posZ b) r F ≠ ⊤) (hnG : kernANorm (posZ b) r G ≠ ⊤)
    (σF : Fin (p + 1) → MSlot (FreeT b Lf) (Link (Torus Lc)) N)
    (σG : Fin (p' + 1) → MSlot (FreeT b Lf) (Link (Torus Lc)) N) (x y : FreeT b Lf)
    (hw : Summable fun q : {A : Fin (p + 1) → Pt ℤ // A (Fin.succ ⟨0, hp⟩) = 0} × (Fin (p' + 1) → Pt ℤ) =>
      Γ (Lib.Torus.lk x.1 (q.1.1 0)) (Lib.Torus.lk y.1 (q.2 0)) * F (liftT hL σF q.1.1) * G (liftT hL σG q.2)) :
    ΓT x.1 y.1 * perMK b Lc Lf F σF * perMK b Lc Lf G σG =
      ∑' q : {A : Fin (p + 1) → Pt ℤ // A (Fin.succ ⟨0, hp⟩) = 0} × (Fin (p' + 1) → Pt ℤ),
        Γ (Lib.Torus.lk x.1 (q.1.1 0)) (Lib.Torus.lk y.1 (q.2 0)) * F (liftT hL σF q.1.1) * G (liftT hL σG q.2) := by
  set j1 : Fin (p + 1) := Fin.succ ⟨0, hp⟩
  have hf : Summable fun A : {A : Fin (p + 1) → Pt ℤ // A j1 = 0} => F (liftT hL σF A.1) := by
    refine summable_comp_of_kernANorm (posZ b) hr hnF (slZ hL (σF j1) 0).1 j1
      (fun A : {A : Fin (p + 1) → Pt ℤ // A j1 = 0} => liftT hL σF A.1)
      (fun A A' e => Subtype.ext (liftT_inj hL e).2) fun A => ?_
    simp only [liftT, A.2]
  have hg : Summable fun C : AnchV (p' + 1) => G (liftT hL σG C.1) := by
    refine summable_comp_of_kernANorm (posZ b) hr hnG (slZ hL (σG 0) 0).1 0
      (fun C : AnchV (p' + 1) => liftT hL σG C.1) (fun C C' e => Subtype.ext (liftT_inj hL e).2) fun C => ?_
    simp only [liftT, C.2 0 rfl]
  have hΓA : ∀ a : Pt ℤ, ΓT x.1 y.1 = ∑' v : Pt ℤ, Γ (Lib.Torus.lk x.1 a) (Lib.Torus.lk y.1 v) := fun a => by
    have := hΓT (Lib.Torus.lk x.1 a) (Lib.Torus.lk y.1 0)
    rw [projLink_lk, projLink_lk] at this
    rw [this]
    refine tsum_congr fun v => ?_
    rw [← zero_add v, lk_add, zero_add]
  -- the family with `C` anchored and the period `v` of the second covariance argument
  let E : ({A : Fin (p + 1) → Pt ℤ // A j1 = 0} × AnchV (p' + 1)) × Pt ℤ ≃
      {A : Fin (p + 1) → Pt ℤ // A j1 = 0} × (Fin (p' + 1) → Pt ℤ) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (cvEquiv p'))
  have hE : ∀ q : ({A : Fin (p + 1) → Pt ℤ // A j1 = 0} × AnchV (p' + 1)) × Pt ℤ,
      Γ (Lib.Torus.lk x.1 ((E q).1.1 0)) (Lib.Torus.lk y.1 ((E q).2 0)) * F (liftT hL σF (E q).1.1) * G (liftT hL σG (E q).2) =
        Γ (Lib.Torus.lk x.1 (q.1.1.1 0)) (Lib.Torus.lk y.1 q.2) * F (liftT hL σF q.1.1.1) * G (liftT hL σG q.1.2.1) := by
    rintro ⟨⟨A, C⟩, v⟩
    have h0 : C.1 0 = 0 := C.2 0 rfl
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
      id, cvEquiv, Equiv.coe_fn_mk, h0, zero_add]
    rw [perInv_shift hL hG σG C.1 v]
  have hE' : Summable fun q : ({A : Fin (p + 1) → Pt ℤ // A j1 = 0} × AnchV (p' + 1)) × Pt ℤ =>
      Γ (Lib.Torus.lk x.1 (q.1.1.1 0)) (Lib.Torus.lk y.1 q.2) * F (liftT hL σF q.1.1.1) * G (liftT hL σG q.1.2.1) := by
    have := E.summable_iff.2 hw
    exact this.congr hE
  rw [← E.tsum_eq]
  simp only [hE]
  rw [hE'.tsum_prod, perMK_anchor hL hF σF j1, perMK_eq hL, mul_assoc,
    tsum_mul_tsum_of_summable_norm (summable_norm_of_summable hf) (summable_norm_of_summable hg),
    ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [hΓA (q.1.1 0), ← tsum_mul_right]
  refine tsum_congr fun v => ?_
  dsimp only
  ring

/-- **The join identity** when the first output slot belongs to the first factor (`p ≥ 1`). -/
theorem perMK_join_core {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {c₀ C₀ : ℝ}
    (hc : 0 < c₀) {Γ : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e')))
    (hΓT : ∀ e e', ΓT (projLink Lf e) (projLink Lf e') = ∑' v : Pt ℤ, Γ e (e'.1 + (Lf : ℤ) • v, e'.2))
    {p p' d : ℕ} (h : p + p' = d) (hp : 0 < p) {F : MKern (FineZ b) (Link ℤ) N (p + 1)}
    {G : MKern (FineZ b) (Link ℤ) N (p' + 1)} (hF : PerInv b Lc Lf F) (hG : PerInv b Lc Lf G)
    (hnF : kernANorm (posZ b) r F ≠ ⊤) (hnG : kernANorm (posZ b) r G ≠ ⊤)
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    MKern.join (fun x y => ΓT x.1 y.1) h (perMK b Lc Lf F) (perMK b Lc Lf G) s =
      perMK b Lc Lf (MKern.join (fun x y => Γ x.1 y.1) h F G) s := by
  let Γ' : FineZ b → FineZ b → ℝ := fun x y => Γ x.1 y.1
  let j0 : Fin d := ⟨0, by omega⟩
  have hq : Summable fun q : AnchV d × (FineZ b × FineZ b × LieIdx N) =>
      joinTerm Γ' h F G (liftT hL s q.1.1) q.2 := by
    refine Lib.Series.summable_of_enorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (lineNorm_gam_ne_top (b := b) hc hΓ) (ne_top_of_le_ne_top hnF (Lib.Series.kernANorm_mono_rate _ le_rfl hr F)))
      (ne_top_of_le_ne_top hnG (Lib.Series.kernANorm_mono_rate _ le_rfl hr G))) ?_)
    rw [ENNReal.tsum_prod']
    refine (Lib.Series.tsum_le_anch (posZ b) le_rfl (jAbs Γ' h F G) (slZ hL (s j0) 0).1 j0
      (fun V : AnchV d => liftT hL s V.1) (fun V V' e => Subtype.ext (liftT_inj hL e).2) ?_).trans
      (anch_jAbs_le (posZ b) le_rfl Γ' h F G _ j0)
    intro V
    simp only [liftT, V.2 j0 rfl]
  rw [perMK_eq hL]
  simp only [MKern.join]
  rw [← hq.tsum_prod, ← (trIdx (N := N) hL d).tsum_eq]
  have hS : Summable fun c : (FreeT b Lf × FreeT b Lf × LieIdx N) × (AnchV d × Pt ℤ × Pt ℤ) =>
      joinTerm Γ' h F G (liftT hL s ((trIdx hL d) c).1.1) ((trIdx hL d) c).2 :=
    (trIdx (N := N) hL d).summable_iff.2 hq
  rw [hS.tsum_prod]
  refine tsum_congr fun t => ?_
  obtain ⟨x, y, α⟩ := t
  have hw := hS.prod_factor (x, y, α)
  simp only [trIdx, Equiv.ofBijective_apply] at hw ⊢
  have key : ∀ c : {A : Fin (p + 1) → Pt ℤ // A (Fin.succ ⟨0, hp⟩) = 0} × (Fin (p' + 1) → Pt ℤ),
      joinTerm Γ' h F G (liftT hL s ((jEquiv h hp).symm c).1.1)
        (fz hL x ((jEquiv h hp).symm c).2.1, fz hL y ((jEquiv h hp).symm c).2.2, α) =
      Γ (Lib.Torus.lk x.1 (c.1.1 0)) (Lib.Torus.lk y.1 (c.2 0)) * F (liftT hL (Fin.cons (Sum.inl x, α) (splitL h s)) c.1.1) *
        G (liftT hL (Fin.cons (Sum.inl y, α) (splitR h s)) c.2) := by
    intro c
    have e := (jEquiv h hp).apply_symm_apply c
    set w := (jEquiv h hp).symm c
    have e1 : (Fin.cons w.2.1 fun i => w.1.1 (Fin.cast h (Fin.castAdd p' i)) : Fin (p + 1) → Pt ℤ) = c.1.1 :=
      congrArg (fun q => q.1.1) e
    have e2 : (Fin.cons w.2.2 fun i => w.1.1 (Fin.cast h (Fin.natAdd p i)) : Fin (p' + 1) → Pt ℤ) = c.2 :=
      congrArg Prod.snd e
    have e3 : w.2.1 = c.1.1 0 := by rw [← e1]; rfl
    have e4 : w.2.2 = c.2 0 := by rw [← e2]; rfl
    rw [joinTerm_lift hL Γ h F G s w.1.1 x y α w.2.1 w.2.2, e1, e2, e3, e4]
  have hw' := (jEquiv h hp).symm.summable_iff.2 hw
  rw [← (jEquiv h hp).symm.tsum_eq]
  simp only [Function.comp_def, key] at hw' ⊢
  exact join_fiber hL hr hΓT hp hG hF hnF hnG _ _ x y hw'

/-- With an arity-one first factor the join is the join of the swapped factors with the transposed covariance. -/
theorem join_swap0 {Fi Co : Type} (Γ : Fi → Fi → ℝ) {p' d : ℕ} (h : 0 + p' = d) (h' : p' + 0 = d)
    (F : MKern Fi Co N (0 + 1)) (G : MKern Fi Co N (p' + 1)) :
    MKern.join Γ h F G = MKern.join (fun x y => Γ y x) h' G F := by
  funext s
  let e : Fi × Fi × LieIdx N ≃ Fi × Fi × LieIdx N :=
    ⟨fun t => (t.2.1, t.1, t.2.2), fun t => (t.2.1, t.1, t.2.2), fun _ => rfl, fun _ => rfl⟩
  simp only [MKern.join]
  rw [← e.tsum_eq]
  refine tsum_congr fun t => ?_
  have h1 : splitL h s = splitR h' s := funext fun i => i.elim0
  have h2 : splitR h s = splitL h' s := funext fun i => by
    simp only [splitL, splitR]
    congr 1
    exact Fin.ext (by simp)
  simp only [joinTerm, e, Equiv.coe_fn_mk, h1, h2]
  ring

theorem perMK_join {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {c₀ C₀ : ℝ}
    (hc : 0 < c₀) {Γ : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e')))
    (hper : ∀ (v : Pt ℤ) (e e' : Link ℤ), Γ (e.1 + (Lf : ℤ) • v, e.2) (e'.1 + (Lf : ℤ) • v, e'.2) = Γ e e')
    (hΓT : ∀ e e', ΓT (projLink Lf e) (projLink Lf e') = ∑' v : Pt ℤ, Γ e (e'.1 + (Lf : ℤ) • v, e'.2))
    {p p' d : ℕ} (h : p + p' = d) (hd : 1 ≤ d) {F : MKern (FineZ b) (Link ℤ) N (p + 1)}
    {G : MKern (FineZ b) (Link ℤ) N (p' + 1)} (hF : PerInv b Lc Lf F) (hG : PerInv b Lc Lf G)
    (hnF : kernANorm (posZ b) r F ≠ ⊤) (hnG : kernANorm (posZ b) r G ≠ ⊤) :
    MKern.join (fun x y => ΓT x.1 y.1) h (perMK b Lc Lf F) (perMK b Lc Lf G) =
      perMK b Lc Lf (MKern.join (fun x y => Γ x.1 y.1) h F G) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h' : p' + 0 = d := by omega
    have hp' : 0 < p' := by omega
    have hΓ' : ∀ e e', |(fun a c => Γ c a) e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e')) := fun e e' => by
      simp only
      rw [show ldist e e' = ldist e' e from Lib.LatticeSym.pdist_comm'_HeatOps _ _]
      exact hΓ e' e
    have hΓT' : ∀ e e', (fun a c => ΓT c a) (projLink Lf e) (projLink Lf e') =
        ∑' v : Pt ℤ, (fun a c => Γ c a) e (e'.1 + (Lf : ℤ) • v, e'.2) := fun e e' => by
      simp only
      rw [hΓT e' e, ← (Equiv.neg (Pt ℤ)).tsum_eq]
      refine tsum_congr fun v => ?_
      have := hper v e' (e.1 + (Lf : ℤ) • (-v), e.2)
      simp only [smul_neg, neg_add_cancel_right] at this
      simp only [Equiv.neg_apply, smul_neg]
      rw [← this]
    funext s
    rw [join_swap0 _ h h', join_swap0 _ h h']
    exact perMK_join_core (Γ := fun a c => Γ c a) (ΓT := fun a c => ΓT c a) hL hr hc hΓ' hΓT' h' hp' hG hF
      hnG hnF s
  · funext s
    exact perMK_join_core hL hr hc hΓ hΓT h hp hF hG hnF hnG s

end YMFlow.M2.Proofs.HeatOps
