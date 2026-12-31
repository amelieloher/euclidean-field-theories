module

public import YMFlow.M2.Proofs.HeatOps.PerBase
public import YMFlow.M2.Proofs.HeatOps.PerNorm
public import YMFlow.M2.Proofs.HeatOps.PiProd
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Torus.Torus03
import YMFlow.Lib.Torus.Torus04

/-!
# x.heatops: periodisation commutes with the substitution, `S_{P_L J} P_L F = P_L S_J F`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The lift of an uncoloured torus slot, translated by the period vector `v`. -/
def uZ {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (u : FreeT b Lf ⊕ Link (Torus Lc)) (v : Pt ℤ) :
    FineZ b ⊕ Link ℤ :=
  Sum.map (fun x => fz hL x v) (fun c => Lib.Torus.lk c v) u

/-- `(FreeT ⊕ Link (Torus L_c)) × ℤ⁴ ≃ FineZ ⊕ Link ℤ`. -/
def uEquiv {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) :
    (FreeT b Lf ⊕ Link (Torus Lc)) × Pt ℤ ≃ FineZ b ⊕ Link ℤ :=
  Equiv.ofBijective (fun p => uZ hL p.1 p.2) (by
    refine ⟨fun p q h => ?_, fun y => ?_⟩
    · obtain ⟨u, v⟩ := p
      obtain ⟨u', v'⟩ := q
      rcases u with x | c <;> rcases u' with x' | c' <;> simp only [uZ, Sum.map_inl, Sum.map_inr,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · have h' := (fzEquiv hL).injective (a₁ := (x, v)) (a₂ := (x', v')) h
        simp only [Prod.mk.injEq] at h'
        rw [h'.1, h'.2]
      · obtain ⟨rfl, rfl⟩ := lk_inj h
        rfl
    · rcases y with y | c
      · obtain ⟨⟨x, v⟩, hx⟩ := (fzEquiv hL).surjective y
        exact ⟨(Sum.inl x, v), by simp only [uZ, Sum.map_inl]; exact congrArg Sum.inl hx⟩
      · obtain ⟨v, hv⟩ := Lib.Torus.exists_lk (L := Lc) c
        exact ⟨(Sum.inr (projLink Lc c), v), by simp only [uZ, Sum.map_inr]; rw [← hv]⟩)

/-- Tuples of slots of `ℤ⁴` as tuples of torus slots with period vectors. -/
def uPiEquiv {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (d : ℕ) :
    (Fin d → FreeT b Lf ⊕ Link (Torus Lc)) × (Fin d → Pt ℤ) ≃ (Fin d → FineZ b ⊕ Link ℤ) where
  toFun p := fun i => uZ hL (p.1 i) (p.2 i)
  invFun y := (fun i => ((uEquiv hL).symm (y i)).1, fun i => ((uEquiv hL).symm (y i)).2)
  left_inv p := by
    have h : ∀ i, (uEquiv hL).symm (uZ hL (p.1 i) (p.2 i)) = (p.1 i, p.2 i) := fun i =>
      (uEquiv hL).symm_apply_apply (p.1 i, p.2 i)
    simp only [h]
  right_inv y := funext fun i => (uEquiv hL).apply_symm_apply (y i)

theorem lk_eq_iff {L : ℕ+} (c' c : Link (Torus L)) (v w : Pt ℤ) : Lib.Torus.lk c' v = Lib.Torus.lk c w ↔ c' = c ∧ v = w :=
  ⟨lk_inj, fun h => by rw [h.1, h.2]⟩

/-- The torus slot kernel as the sum of the slot kernel of `ℤ⁴` over the periods. -/
theorem slotS_per {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {J : Link ℤ → Link ℤ → ℝ}
    {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    (hJT : ∀ e f, JT (projLink Lf e) (projLink Lc f) = ∑' v : Pt ℤ, J e (f.1 + (Lc : ℤ) • v, f.2))
    (u : FreeT b Lf ⊕ Link (Torus Lc)) (c : Link (Torus Lc)) (w : Pt ℤ) :
    slotS (fun (x : FreeT b Lf) c => JT x.1 c) u c =
      ∑' z : Pt ℤ, slotS (fun (x : FineZ b) c => J x.1 c) (uZ hL u w) (Lib.Torus.lk c z) := by
  rcases u with x | c'
  · simp only [slotS, uZ, Sum.map_inl, fz]
    have := hJT (Lib.Torus.lk x.1 w) (Lib.Torus.lk c 0)
    rw [projLink_lk, projLink_lk] at this
    rw [this]
    refine tsum_congr fun z => ?_
    rw [← zero_add z, lk_add, zero_add]
  · simp only [slotS, uZ, Sum.map_inr, lk_eq_iff]
    by_cases h : c' = c
    · subst h
      simp only [true_and, if_true]
      rw [tsum_congr fun z => (show (if w = z then (1 : ℝ) else 0) = if z = w then 1 else 0 by
        simp only [eq_comm])]
      rw [tsum_ite_eq]
    · simp [h]

theorem J_per_tsum_le {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {J : Link ℤ → Link ℤ → ℝ} {c₀ C₀ : ℝ}
    (hc : 0 < c₀) (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * pdist e.1 (coarseZ b f.1)))) (e f : Link ℤ) :
    ∑' v : Pt ℤ, ‖J e (f.1 + (Lc : ℤ) • v, f.2)‖ₑ ≤ ENNReal.ofReal (C₀ * Lib.Misc.Sp c₀) := by
  have hC : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hJ e e)) (Real.exp_pos _)
  have hco : ∀ v : Pt ℤ, coarseZ b (f.1 + (Lc : ℤ) • v) = coarseZ b f.1 + (Lf : ℤ) • v := fun v => by
    funext k
    have hL' : (Lf : ℤ) = (b : ℤ) * Lc := by exact_mod_cast hL
    simp only [coarseZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL']
    ring
  calc ∑' v : Pt ℤ, ‖J e (f.1 + (Lc : ℤ) • v, f.2)‖ₑ
      ≤ ∑' v : Pt ℤ, ENNReal.ofReal C₀ *
          ENNReal.ofReal (Real.exp (-(c₀ * (pdist e.1 (coarseZ b f.1 + (Lf : ℤ) • v) : ℝ)))) :=
        ENNReal.tsum_le_tsum fun v => by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC, ← hco]
          exact ENNReal.ofReal_le_ofReal (hJ _ _)
    _ = ENNReal.ofReal C₀ * ∑' v : Pt ℤ, (fun q : Pt ℤ => ENNReal.ofReal (Real.exp (-(c₀ * (pdist e.1 q : ℝ)))))
          (coarseZ b f.1 + (Lf : ℤ) • v) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C₀ * ∑' q : Pt ℤ, ENNReal.ofReal (Real.exp (-(c₀ * (pdist e.1 q : ℝ)))) :=
        mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (Lib.Torus.smul_add_injective _ Lf) _) _
    _ = ENNReal.ofReal (C₀ * Lib.Misc.Sp c₀) := by rw [Lib.Series.tsum_ofReal_exp_pt hc, ← ENNReal.ofReal_mul hC]

/-- The sum over the periods of the coarse argument of the slot kernel is bounded. -/
theorem slotS_tsum_le {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {J : Link ℤ → Link ℤ → ℝ} {c₀ C₀ : ℝ}
    (hc : 0 < c₀) (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * pdist e.1 (coarseZ b f.1))))
    (u : FreeT b Lf ⊕ Link (Torus Lc)) (w : Pt ℤ) (c : Link (Torus Lc)) :
    ∑' z : Pt ℤ, ‖slotS (fun (x : FineZ b) c => J x.1 c) (uZ hL u w) (Lib.Torus.lk c z)‖ₑ ≤
      ENNReal.ofReal (C₀ * Lib.Misc.Sp c₀) + 1 := by
  rcases u with x | c'
  · simp only [slotS, uZ, Sum.map_inl, fz]
    refine le_trans ?_ le_self_add
    have := J_per_tsum_le hL hc hJ (Lib.Torus.lk x.1 w) (Lib.Torus.lk c 0)
    refine le_of_eq_of_le (tsum_congr fun z => ?_) this
    rw [← zero_add z, lk_add, zero_add]
  · simp only [slotS, uZ, Sum.map_inr, lk_eq_iff]
    refine le_trans ?_ le_add_self
    calc ∑' z : Pt ℤ, ‖if c' = c ∧ w = z then (1 : ℝ) else 0‖ₑ
        ≤ ∑' z : Pt ℤ, if z = w then (1 : ℝ≥0∞) else 0 := ENNReal.tsum_le_tsum fun z => by
          by_cases h : c' = c ∧ w = z
          · rw [if_pos h, if_pos h.2.symm]
            simp
          · rw [if_neg h]
            simp
      _ = 1 := tsum_ite_eq w 1

theorem enorm_tsum_ne_top {ι : Type} {f : ι → ℝ} (hf : Summable fun i => |f i|) : ∑' i, ‖f i‖ₑ ≠ ⊤ := by
  simp only [Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hf]
  exact ENNReal.ofReal_ne_top

/-- The lift of a coarse torus tuple with the period vectors `V`. -/
def cLift {Lc : ℕ+} {d : ℕ} (s : Fin d → Link (Torus Lc) × LieIdx N) (V : Fin d → Pt ℤ) :
    Fin d → Link ℤ × LieIdx N := fun k => (Lib.Torus.lk (s k).1 (V k), (s k).2)

/-- The anchored lifts of a coarse torus tuple are the anchored period vectors. -/
def cliftsEquiv (Lc : ℕ+) {d : ℕ} (s : Fin d → Link (Torus Lc) × LieIdx N) :
    AnchV d ≃ {s' : Fin d → Link ℤ × LieIdx N // (∀ k, (projLink Lc (s' k).1, (s' k).2) = s k) ∧
      ∀ k : Fin d, (k : ℕ) = 0 → (s' k).1 = liftLink (s k).1} :=
  Equiv.ofBijective (fun V => ⟨cLift s V.1, fun k => by simp only [cLift, projLink_lk],
      fun k hk => by simp only [cLift, V.2 k hk, lk_zero]⟩) (by
    refine ⟨fun V V' h => ?_, fun s' => ?_⟩
    · apply Subtype.ext
      funext k
      have := congrArg (fun t => (t.1 k).1) h
      exact (lk_inj this).2
    · have hv : ∀ k, ∃ v, (s'.1 k).1 = Lib.Torus.lk (s k).1 v := fun k => by
        obtain ⟨v, hv⟩ := Lib.Torus.exists_lk (L := Lc) (s'.1 k).1
        refine ⟨v, ?_⟩
        rw [hv, show projLink Lc (s'.1 k).1 = (s k).1 from congrArg (fun q => q.1) (s'.2.1 k)]
      choose V hV using hv
      refine ⟨⟨V, fun k hk => ?_⟩, Subtype.ext (funext fun k => ?_)⟩
      · have := s'.2.2 k hk
        rw [hV k, ← lk_zero] at this
        exact (lk_inj this).2
      · show (Lib.Torus.lk (s k).1 (V k), (s k).2) = s'.1 k
        rw [← hV k, show (s k).2 = (s'.1 k).2 from (congrArg (fun q => q.2) (s'.2.1 k)).symm])

theorem perCK_eq (Lc : ℕ+) {d : ℕ} (F : CKern (Link ℤ) N d) (s : Fin d → Link (Torus Lc) × LieIdx N) :
    perCK Lc F s = ∑' V : AnchV d, F (cLift s V.1) := by
  rw [perCK, ← (cliftsEquiv Lc s).tsum_eq]
  rfl

/-- The period vector of the slot `0` (`0` for `d = 0`). -/
def u0 {d : ℕ} (U : Fin d → Pt ℤ) : Pt ℤ := if h : 0 < d then U ⟨0, h⟩ else 0

theorem u0_eq {d : ℕ} (U : Fin d → Pt ℤ) (k : Fin d) (hk : (k : ℕ) = 0) : u0 U = U k := by
  rw [u0, dif_pos k.pos]
  exact congrArg U (Fin.ext hk.symm)

theorem u0_anch {d : ℕ} (U : Fin d → Pt ℤ) : ∀ k : Fin d, (k : ℕ) = 0 → U k - u0 U = 0 := fun k hk => by
  rw [u0_eq U k hk, sub_self]

/-- The map `(V, U) ↦ (U - U₀, V - U₀)`. -/
def shiftF {d : ℕ} (p : AnchV d × (Fin d → Pt ℤ)) : AnchV d × (Fin d → Pt ℤ) :=
  (⟨fun k => p.2 k - u0 p.2, u0_anch p.2⟩, fun k => p.1.1 k - u0 p.2)

theorem shiftF_shiftF {d : ℕ} (p : AnchV d × (Fin d → Pt ℤ)) : shiftF (shiftF p) = p := by
  obtain ⟨⟨A, hA⟩, B⟩ := p
  have key : ∀ k : Fin d, u0 (fun k => A k - u0 B) = -u0 B := fun k => by
    have h0 : (⟨0, k.pos⟩ : Fin d).val = 0 := rfl
    rw [u0_eq _ ⟨0, k.pos⟩ h0, hA _ h0, zero_sub]
  refine Prod.ext (Subtype.ext (funext fun k => ?_)) (funext fun k => ?_)
  · show A k - u0 B - u0 (fun k => A k - u0 B) = A k
    rw [key k, sub_neg_eq_add, sub_add_cancel]
  · show B k - u0 B - u0 (fun k => A k - u0 B) = B k
    rw [key k, sub_neg_eq_add, sub_add_cancel]

/-- The anchor change, an involution. -/
def shiftE (d : ℕ) : AnchV d × (Fin d → Pt ℤ) ≃ AnchV d × (Fin d → Pt ℤ) where
  toFun := shiftF
  invFun := shiftF
  left_inv := shiftF_shiftF
  right_inv := shiftF_shiftF

/-- Reordering of the index. -/
def swapE (A T X : Type) : A × (T × X) ≃ T × (A × X) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem slotS_shift {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {J : Link ℤ → Link ℤ → ℝ}
    (hperJ : ∀ (v : Pt ℤ) (e e' : Link ℤ), J (e.1 + (Lf : ℤ) • v, e.2) (e'.1 + (Lc : ℤ) • v, e'.2) = J e e')
    (u : FreeT b Lf ⊕ Link (Torus Lc)) (c : Link (Torus Lc)) (a z w : Pt ℤ) :
    slotS (fun (x : FineZ b) c => J x.1 c) (uZ hL u (a - w)) (Lib.Torus.lk c (z - w)) =
      slotS (fun (x : FineZ b) c => J x.1 c) (uZ hL u a) (Lib.Torus.lk c z) := by
  rcases u with x | c'
  · simp only [slotS, uZ, Sum.map_inl, fz, sub_eq_add_neg, lk_add]
    exact hperJ _ _ _
  · simp only [slotS, uZ, Sum.map_inr, lk_eq_iff, sub_left_inj]

/-- **The substitution identity** `S_{P_L J} P_L F = P_L S_J F`. -/
theorem perMK_subst {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {r : ℝ} (hr : 0 ≤ r) {c₀ C₀ : ℝ}
    (hc : 0 < c₀) {J : Link ℤ → Link ℤ → ℝ} {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * pdist e.1 (coarseZ b f.1))))
    (hperJ : ∀ (v : Pt ℤ) (e e' : Link ℤ), J (e.1 + (Lf : ℤ) • v, e.2) (e'.1 + (Lc : ℤ) • v, e'.2) = J e e')
    (hJT : ∀ e f, JT (projLink Lf e) (projLink Lc f) = ∑' v : Pt ℤ, J e (f.1 + (Lc : ℤ) • v, f.2))
    {d : ℕ} {F : MKern (FineZ b) (Link ℤ) N d} (hF : PerInv b Lc Lf F) (hn : kernANorm (posZ b) r F ≠ ⊤) :
    MKern.substJ (fun x c => JT x.1 c) (perMK b Lc Lf F) = perCK Lc (MKern.substJ (fun x c => J x.1 c) F) := by
  funext s
  let σ : (Fin d → FreeT b Lf ⊕ Link (Torus Lc)) → Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N :=
    fun e i => (e i, (s i).2)
  let g : (Fin d → FreeT b Lf ⊕ Link (Torus Lc)) → (Fin d → Pt ℤ) → Fin d → Pt ℤ → ℝ :=
    fun e U i z => slotS (fun (x : FineZ b) c => J x.1 c) (uZ hL (e i) (U i)) (Lib.Torus.lk (s i).1 z)
  let H : (Fin d → FreeT b Lf ⊕ Link (Torus Lc)) → (Fin d → Pt ℤ) → (Fin d → Pt ℤ) → ℝ :=
    fun e U V => (∏ i, g e U i (V i)) * F (liftT hL (σ e) U)
  have hH : ∀ e U V w, H e (fun k => U k - w) (fun k => V k - w) = H e U V := fun e U V w => by
    simp only [H, g]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => slotS_shift hL hperJ _ _ _ _ _
    · simp only [sub_eq_add_neg]
      exact perInv_shift hL hF (σ e) U (-w)
  have hinv : ∀ e (p : AnchV d × (Fin d → Pt ℤ)), H e (shiftE d p).1.1 (shiftE d p).2 = H e p.2 p.1.1 :=
    fun e p => hH e p.2 p.1.1 (u0 p.2)
  set M : ℝ≥0∞ := ENNReal.ofReal (C₀ * Lib.Misc.Sp c₀) + 1 with hM
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hgM : ∀ e U i, ∑' z, ‖g e U i z‖ₑ ≤ M := fun e U i => slotS_tsum_le hL hc hJ (e i) (U i) (s i).1
  have hFs : ∀ e, ∑' U : AnchV d, ‖F (liftT hL (σ e) U.1)‖ₑ ≠ ⊤ := fun e => by
    have h1 := (perNorm_clause N b Lc Lf r d F hL hr hF).2 hn (σ e)
    have h2 := (liftsEquiv hL (σ e)).summable_iff.2 h1
    exact enorm_tsum_ne_top h2
  -- the absolute sum with `U` anchored
  have hfin : ∀ e, ∑' q : AnchV d × (Fin d → Pt ℤ), ‖H e q.1.1 q.2‖ₑ ≠ ⊤ := fun e => by
    rw [ENNReal.tsum_prod']
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := d) hMt) (hFs e)) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun U => ?_
    simp only [H, enorm_mul]
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul_left ?_ _
    have hp : ∀ V : Fin d → Pt ℤ, ‖∏ i, g e U.1 i (V i)‖ₑ = ∏ i, ‖g e U.1 i (V i)‖ₑ := fun V => by
      simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    simp only [hp]
    rw [Lib.Series.tsum_pi_prod d (fun i z => ‖g e U.1 i z‖ₑ)]
    calc ∏ i, ∑' z, ‖g e U.1 i z‖ₑ ≤ ∏ _i : Fin d, M := Finset.prod_le_prod' fun i _ => hgM e U.1 i
      _ = M ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let Φ : (Fin d → FreeT b Lf ⊕ Link (Torus Lc)) × (AnchV d × (Fin d → Pt ℤ)) → ℝ :=
    fun q => H q.1 q.2.2 q.2.1.1
  have hΦ : Summable Φ := by
    refine Lib.Series.summable_of_enorm ?_
    rw [ENNReal.tsum_prod']
    have : ∀ e, ∑' p : AnchV d × (Fin d → Pt ℤ), ‖Φ (e, p)‖ₑ = ∑' q : AnchV d × (Fin d → Pt ℤ), ‖H e q.1.1 q.2‖ₑ :=
      fun e => by
        rw [← (shiftE d).tsum_eq (fun q => ‖H e q.1.1 q.2‖ₑ)]
        exact tsum_congr fun p => by rw [hinv]
    simp only [this]
    haveI := Fintype.ofFinite (Fin d → FreeT b Lf ⊕ Link (Torus Lc))
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun e _ => hfin e
  have hG : ∀ e, Summable fun q : AnchV d × (Fin d → Pt ℤ) => H e q.1.1 q.2 := fun e =>
    (shiftE d).summable_iff.1 ((hΦ.prod_factor e).congr fun p => (hinv e p).symm)
  have hgs : ∀ e U i, Summable fun z => |g e U i z| := fun e U i =>
    (Lib.Series.summable_of_enorm (ne_top_of_le_ne_top hMt (hgM e U i))).abs
  have key : ∀ e, ∑' p : AnchV d × (Fin d → Pt ℤ), H e p.2 p.1.1 =
      (∏ i, slotS (fun (x : FreeT b Lf) c => JT x.1 c) (e i) (s i).1) * perMK b Lc Lf F (σ e) := fun e => by
    calc ∑' p : AnchV d × (Fin d → Pt ℤ), H e p.2 p.1.1
        = ∑' p : AnchV d × (Fin d → Pt ℤ), H e (shiftE d p).1.1 (shiftE d p).2 :=
          tsum_congr fun p => (hinv e p).symm
      _ = ∑' q : AnchV d × (Fin d → Pt ℤ), H e q.1.1 q.2 := (shiftE d).tsum_eq (fun q => H e q.1.1 q.2)
      _ = ∑' U : AnchV d, ∑' V, H e U.1 V := (hG e).tsum_prod
      _ = ∑' U : AnchV d, (∏ i, slotS (fun (x : FreeT b Lf) c => JT x.1 c) (e i) (s i).1) *
            F (liftT hL (σ e) U.1) := tsum_congr fun U => by
          simp only [H]
          rw [tsum_mul_right, tsum_pi_prod_real d (g e U.1) (hgs e U.1)]
          congr 1
          exact Finset.prod_congr rfl fun i _ => (slotS_per hL hJT (e i) (s i).1 (U.1 i)).symm
      _ = _ := by rw [tsum_mul_left, perMK_eq hL]
  have hS1 : Summable fun x : AnchV d × ((Fin d → FreeT b Lf ⊕ Link (Torus Lc)) × (Fin d → Pt ℤ)) =>
      H x.2.1 x.2.2 x.1.1 := (swapE _ _ _).summable_iff.2 hΦ
  calc MKern.substJ (fun x c => JT x.1 c) (perMK b Lc Lf F) s
      = ∑' e : Fin d → FreeT b Lf ⊕ Link (Torus Lc),
          (∏ i, slotS (fun (x : FreeT b Lf) c => JT x.1 c) (e i) (s i).1) * perMK b Lc Lf F (σ e) := rfl
    _ = ∑' e, ∑' p : AnchV d × (Fin d → Pt ℤ), Φ (e, p) := tsum_congr fun e => (key e).symm
    _ = ∑' q, Φ q := hΦ.tsum_prod.symm
    _ = ∑' x : AnchV d × ((Fin d → FreeT b Lf ⊕ Link (Torus Lc)) × (Fin d → Pt ℤ)),
          H x.2.1 x.2.2 x.1.1 := ((swapE _ _ _).tsum_eq Φ).symm
    _ = ∑' V : AnchV d, ∑' p : (Fin d → FreeT b Lf ⊕ Link (Torus Lc)) × (Fin d → Pt ℤ), H p.1 p.2 V.1 :=
          hS1.tsum_prod
    _ = ∑' V : AnchV d, MKern.substJ (fun x c => J x.1 c) F (cLift s V.1) := tsum_congr fun V => by
          rw [MKern.substJ, ← (uPiEquiv hL d).tsum_eq]
          rfl
    _ = _ := (perCK_eq Lc _ s).symm

end YMFlow.M2.Proofs.HeatOps
