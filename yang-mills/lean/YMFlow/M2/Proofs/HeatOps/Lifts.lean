module

public import YMFlow.M2.Proofs.HeatOps.Basic
import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Torus.Torus03

/-!
# x.heatops: lifts of torus slots to `ℤ⁴`

A slot of `ℤ⁴` is a torus slot and a period vector `v ∈ ℤ⁴`: `(f, v) ↦ (liftPt f + L v, f.2)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem projLink_lk {L : ℕ+} (f : Link (Torus L)) (v : Pt ℤ) : projLink L (Lib.Torus.lk f v) = f := by
  obtain ⟨x, i⟩ := f
  show (proj L (liftPt x + (L : ℤ) • v), i) = (x, i)
  rw [Lib.OneStep.proj_liftPt_add_smul]

theorem lk_zero {L : ℕ+} (f : Link (Torus L)) : Lib.Torus.lk f 0 = liftLink f := by
  simp [Lib.Torus.lk, liftLink]

theorem lk_add {L : ℕ+} (f : Link (Torus L)) (v w : Pt ℤ) :
    Lib.Torus.lk f (v + w) = ((Lib.Torus.lk f v).1 + (L : ℤ) • w, (Lib.Torus.lk f v).2) := by
  simp [Lib.Torus.lk, smul_add, add_assoc]

theorem lk_inj {L : ℕ+} {f f' : Link (Torus L)} {v v' : Pt ℤ} (h : Lib.Torus.lk f v = Lib.Torus.lk f' v') : f = f' ∧ v = v' := by
  have hf : f = f' := by rw [← projLink_lk f v, h, projLink_lk]
  subst hf
  refine ⟨rfl, ?_⟩
  have h1 := congrArg Prod.fst h
  simp only [Lib.Torus.lk, add_right_inj] at h1
  funext k
  have h2 := congrFun h1 k
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 (PNat.ne_zero L)) h2

theorem inTree_shift {b : ℕ} {M : ℤ} (hb : (b : ℤ) ∣ M) (e : Link ℤ) (v : Pt ℤ) :
    inTree b (e.1 + M • v, e.2) ↔ inTree b e := by
  obtain ⟨c, rfl⟩ := hb
  have hm : ∀ k, (e.1 k + (b : ℤ) * c * v k) % b = e.1 k % b := fun k => by
    rw [mul_assoc, Int.add_mul_emod_self_left]
  simp only [inTree, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm]

theorem inTree_lk {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (x : Link (Torus Lf)) (v : Pt ℤ) :
    inTree b (Lib.Torus.lk x v) ↔ inTreeT b x := by
  have hb : (b : ℤ) ∣ (Lf : ℤ) := ⟨Lc, by exact_mod_cast hL⟩
  have := inTree_shift hb (liftLink x) v
  exact this

/-- The fine link of `ℤ⁴` above a free torus link, translated by `L_f v`. -/
def fz {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (x : FreeT b Lf) (v : Pt ℤ) : FineZ b :=
  ⟨Lib.Torus.lk x.1 v, fun h => x.2 ((inTree_lk hL x.1 v).1 h)⟩

/-- The slot of `ℤ⁴` above a torus slot, translated by the period vector `v`. -/
def slZ {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (σ : MSlot (FreeT b Lf) (Link (Torus Lc)) N) (v : Pt ℤ) :
    MSlot (FineZ b) (Link ℤ) N :=
  (Sum.map (fun x => fz hL x v) (fun c => Lib.Torus.lk c v) σ.1, σ.2)

theorem slZ_inj {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {σ σ' : MSlot (FreeT b Lf) (Link (Torus Lc)) N}
    {v v' : Pt ℤ} (h : slZ hL σ v = slZ hL σ' v') : σ = σ' ∧ v = v' := by
  obtain ⟨u, α⟩ := σ
  obtain ⟨u', α'⟩ := σ'
  simp only [slZ, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  rcases u with x | c <;> rcases u' with x' | c'
  · simp only [Sum.map_inl, Sum.inl.injEq, fz, Subtype.mk.injEq] at h1
    obtain ⟨h2, rfl⟩ := lk_inj h1
    exact ⟨by rw [Subtype.ext h2], rfl⟩
  · simp at h1
  · simp at h1
  · simp only [Sum.map_inr, Sum.inr.injEq] at h1
    obtain ⟨rfl, rfl⟩ := lk_inj h1
    exact ⟨rfl, rfl⟩

/-- The projection of a slot of `ℤ⁴` to the torus (as links of the full tori). -/
def projS {b : ℕ} {Lc Lf : ℕ+} (u : MSlot (FineZ b) (Link ℤ) N) : (Link (Torus Lf) ⊕ Link (Torus Lc)) × LieIdx N :=
  (Sum.map (fun x : FineZ b => projLink Lf x.1) (projLink Lc) u.1, u.2)

/-- A torus slot as a slot of the full tori. -/
def incS {b : ℕ} {Lc Lf : ℕ+} (σ : MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    (Link (Torus Lf) ⊕ Link (Torus Lc)) × LieIdx N :=
  (Sum.map Subtype.val id σ.1, σ.2)

theorem projS_slZ {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (σ : MSlot (FreeT b Lf) (Link (Torus Lc)) N)
    (v : Pt ℤ) : projS (Lc := Lc) (Lf := Lf) (slZ hL σ v) = incS σ := by
  obtain ⟨u, α⟩ := σ
  rcases u with x | c <;> simp [projS, incS, slZ, fz, projLink_lk]

theorem exists_slZ {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (u : MSlot (FineZ b) (Link ℤ) N)
    (σ : MSlot (FreeT b Lf) (Link (Torus Lc)) N) (h : projS (Lc := Lc) (Lf := Lf) u = incS σ) :
    ∃ v, u = slZ hL σ v := by
  obtain ⟨u, α⟩ := u
  obtain ⟨w, β⟩ := σ
  simp only [projS, incS, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  rcases u with y | c <;> rcases w with x | c'
  · simp only [Sum.map_inl, Sum.inl.injEq] at h1
    obtain ⟨v, hv⟩ := Lib.Torus.exists_lk (L := Lf) y.1
    refine ⟨v, ?_⟩
    simp only [slZ, Sum.map_inl, Prod.mk.injEq, and_true, Sum.inl.injEq]
    apply Subtype.ext
    simp only [fz]
    rw [hv, ← h1]
  · simp at h1
  · simp at h1
  · simp only [Sum.map_inr, Sum.inr.injEq, id] at h1
    obtain ⟨v, hv⟩ := Lib.Torus.exists_lk (L := Lc) c
    refine ⟨v, ?_⟩
    simp only [slZ, Sum.map_inr, Prod.mk.injEq, and_true, Sum.inr.injEq]
    rw [hv, ← h1]

/-- The lift of a torus tuple with the period vectors `V`. -/
def liftT {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) (V : Fin d → Pt ℤ) : Fin d → MSlot (FineZ b) (Link ℤ) N :=
  fun k => slZ hL (s k) (V k)

theorem liftT_inj {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ}
    {s s' : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N} {V V' : Fin d → Pt ℤ}
    (h : liftT hL s V = liftT hL s' V') : s = s' ∧ V = V' :=
  ⟨funext fun k => (slZ_inj hL (congrFun h k)).1, funext fun k => (slZ_inj hL (congrFun h k)).2⟩

/-- The period vectors with the first one `0`. -/
abbrev AnchV (d : ℕ) : Type := {V : Fin d → Pt ℤ // ∀ k : Fin d, (k : ℕ) = 0 → V k = 0}

theorem liftT_mem {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) (V : AnchV d) :
    (∀ k, (Sum.map (fun x : FineZ b => projLink Lf x.1) (projLink Lc) (liftT hL s V.1 k).1,
        (liftT hL s V.1 k).2) = (Sum.map Subtype.val id (s k).1, (s k).2)) ∧
      ∀ k : Fin d, (k : ℕ) = 0 → Sum.map Subtype.val id (liftT hL s V.1 k).1 =
        Sum.map (fun x : FreeT b Lf => liftLink x.1) liftLink (s k).1 := by
  refine ⟨fun k => projS_slZ hL (s k) (V.1 k), fun k hk => ?_⟩
  rw [show liftT hL s V.1 k = slZ hL (s k) 0 by rw [liftT, V.2 k hk]]
  obtain ⟨u, α⟩ := s k
  rcases u with x | c <;> simp [slZ, fz, lk_zero]

theorem slZ_eq_zero {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (σ : MSlot (FreeT b Lf) (Link (Torus Lc)) N)
    (v : Pt ℤ) (h : Sum.map Subtype.val id (slZ hL σ v).1 = Sum.map (fun x : FreeT b Lf => liftLink x.1) liftLink σ.1) :
    v = 0 := by
  obtain ⟨u, α⟩ := σ
  rcases u with x | c
  · simp only [slZ, Sum.map_inl, Sum.inl.injEq, fz] at h
    exact (lk_inj (h.trans (lk_zero x.1).symm)).2
  · simp only [slZ, Sum.map_inr, id, Sum.inr.injEq] at h
    exact (lk_inj (h.trans (lk_zero c).symm)).2

theorem slZ_shift {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (σ : MSlot (FreeT b Lf) (Link (Torus Lc)) N)
    (v w : Pt ℤ) : Sum.map Subtype.val id (slZ hL σ (v + w)).1 =
      Sum.map (fun x : FineZ b => (x.1.1 + (Lf : ℤ) • w, x.1.2)) (fun c : Link ℤ => (c.1 + (Lc : ℤ) • w, c.2))
        (slZ hL σ v).1 := by
  obtain ⟨u, α⟩ := σ
  rcases u with x | c
  · simp only [slZ, Sum.map_inl, fz, lk_add]
  · simp only [slZ, Sum.map_inr, id, lk_add]

/-- `liftsT s ≃ {V : V 0 = 0}`. -/
def liftsEquiv {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) : AnchV d ≃ liftsT b Lc Lf s :=
  Equiv.ofBijective (fun V => ⟨liftT hL s V.1, liftT_mem hL s V⟩) (by
    refine ⟨fun V V' h => Subtype.ext (liftT_inj hL (congrArg Subtype.val h)).2, fun s' => ?_⟩
    have hv : ∀ k, ∃ v, s'.1 k = slZ hL (s k) v := fun k => exists_slZ hL _ _ (s'.2.1 k)
    choose V hV using hv
    have h0 : ∀ k : Fin d, (k : ℕ) = 0 → V k = 0 := by
      intro k hk
      have h1 := s'.2.2 k hk
      rw [hV k] at h1
      exact slZ_eq_zero hL (s k) (V k) h1
    exact ⟨⟨V, h0⟩, Subtype.ext (funext fun k => (hV k).symm)⟩)

theorem perMK_eq {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} (F : MKern (FineZ b) (Link ℤ) N d)
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    perMK b Lc Lf F s = ∑' V : AnchV d, F (liftT hL s V.1) := by
  rw [perMK, ← (liftsEquiv hL s).tsum_eq]
  rfl

theorem perInv_shift {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ} {F : MKern (FineZ b) (Link ℤ) N d}
    (hF : PerInv b Lc Lf F) (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) (V : Fin d → Pt ℤ) (w : Pt ℤ) :
    F (liftT hL s (fun k => V k + w)) = F (liftT hL s V) := by
  exact hF w _ _ fun k => ⟨rfl, slZ_shift hL (s k) (V k) w⟩

/-- The anchor change: a function invariant under the common translations has the same sum over the period vectors
with any slot fixed at `0`. -/
def anchorEquiv {d : ℕ} (j j' : Fin d) : {V : Fin d → Pt ℤ // V j = 0} ≃ {V : Fin d → Pt ℤ // V j' = 0} where
  toFun V := ⟨fun k => V.1 k - V.1 j', by simp⟩
  invFun V := ⟨fun k => V.1 k - V.1 j, by simp⟩
  left_inv V := Subtype.ext (funext fun k => by simp [V.2])
  right_inv V := Subtype.ext (funext fun k => by simp [V.2])

theorem tsum_anchor {α : Type} [AddCommMonoid α] [TopologicalSpace α] {d : ℕ} (g : (Fin d → Pt ℤ) → α)
    (hg : ∀ V w, g (fun k => V k + w) = g V) (j j' : Fin d) :
    ∑' V : {V : Fin d → Pt ℤ // V j = 0}, g V.1 = ∑' V : {V : Fin d → Pt ℤ // V j' = 0}, g V.1 := by
  rw [← (anchorEquiv j j').tsum_eq]
  refine tsum_congr fun V => ?_
  have := hg (fun k => V.1 k - V.1 j') (V.1 j')
  simp only [sub_add_cancel] at this
  exact this

/-- `AnchV d` is the set with the slot `0` fixed. -/
def anchVEquiv {d : ℕ} (j : Fin d) : AnchV d ≃ {V : Fin d → Pt ℤ // V ⟨0, j.pos⟩ = 0} :=
  Equiv.subtypeEquivRight fun V => ⟨fun h => h _ rfl, fun h k hk => by rwa [show k = ⟨0, j.pos⟩ from Fin.ext hk]⟩

theorem tsum_anchV {α : Type} [AddCommMonoid α] [TopologicalSpace α] {d : ℕ} (g : (Fin d → Pt ℤ) → α)
    (hg : ∀ V w, g (fun k => V k + w) = g V) (j : Fin d) :
    ∑' V : AnchV d, g V.1 = ∑' V : {V : Fin d → Pt ℤ // V j = 0}, g V.1 := by
  have h1 : ∑' V : AnchV d, g V.1 = ∑' V : {V : Fin d → Pt ℤ // V ⟨0, j.pos⟩ = 0}, g V.1 :=
    (anchVEquiv j).tsum_eq (fun V => g V.1)
  rw [h1, tsum_anchor g hg ⟨0, j.pos⟩ j]

end YMFlow.M2.Proofs.HeatOps
