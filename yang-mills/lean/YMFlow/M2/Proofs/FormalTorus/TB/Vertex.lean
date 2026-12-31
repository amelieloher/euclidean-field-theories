module

public import YMFlow.M2.Proofs.FormalTorus.TB.Per
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M2.Statements.Heat
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Lib.Torus.Torus10
import YMFlow.Lib.Torus.Torus11
import YMFlow.Lib.Torus.Torus12
import YMFlow.Lib.Torus.Torus14

/-!
# x.formaltorus, helper: the vertex polynomials of the torus on all fine links are push-forwards

`extT` extends a kernel on the free fine links of the torus by `0` to the links of the tree. For a kernel `G` of `ℤ⁴`
invariant under the periods, `(P_L G)(q r, t) = Σ_{s over t} G(r, s)` for every lift `r` of the first slot.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalTorus.TB

open YMFlow YMFlow.M2 FZ PU

variable {N : ℕ} {ε : ℝ}

/-- The slots of the torus with a free fine link, among all slots. -/
def inc (b : ℕ) (Lc Lf : ℕ+) (p : MSlot (FreeT b Lf) (Link (Torus Lc)) N) : MSlot (Link (Torus Lf)) (Link (Torus Lc)) N :=
  (Sum.map Subtype.val id p.1, p.2)

theorem inc_injective (b : ℕ) (Lc Lf : ℕ+) : Injective (inc (N := N) b Lc Lf) := by
  rintro ⟨p, α⟩ ⟨p', α'⟩ h
  simp only [inc, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.val_injective.sumMap injective_id h.1) h.2

open Classical in
/-- The extension by `0` to the links of the tree. -/
def extT (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (F : MKern (FreeT b Lf) (Link (Torus Lc)) N d) :
    MKern (Link (Torus Lf)) (Link (Torus Lc)) N d := fun t =>
  if h : ∃ t0 : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N, (fun k => inc b Lc Lf (t0 k)) = t then F h.choose else 0

theorem extT_inc (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (F : MKern (FreeT b Lf) (Link (Torus Lc)) N d)
    (t0 : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) : extT b Lc Lf F (fun k => inc b Lc Lf (t0 k)) = F t0 := by
  have h : ∃ t1 : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N, (fun k => inc (N := N) b Lc Lf (t1 k)) = fun k => inc b Lc Lf (t0 k) := ⟨t0, rfl⟩
  unfold extT
  rw [dif_pos h]
  exact congrArg F (funext fun k => inc_injective b Lc Lf (congrFun h.choose_spec k))

theorem extT_neg (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (F : MKern (FreeT b Lf) (Link (Torus Lc)) N d)
    {t : Fin d → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N}
    (h : ¬ ∃ t0 : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N, (fun k => inc (N := N) b Lc Lf (t0 k)) = t) : extT b Lc Lf F t = 0 := dif_neg h

theorem extT_sym (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (F : MKern (FreeT b Lf) (Link (Torus Lc)) N d) :
    (extT b Lc Lf F).sym = extT b Lc Lf F.sym := by
  funext t
  by_cases h : ∃ t0 : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N, (fun k => inc (N := N) b Lc Lf (t0 k)) = t
  · obtain ⟨t0, rfl⟩ := h
    rw [extT_inc]
    unfold MKern.sym
    exact congrArg _ (Finset.sum_congr rfl fun σ _ => extT_inc b Lc Lf F (t0 ∘ σ))
  · rw [extT_neg _ _ _ _ h]
    unfold MKern.sym
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => extT_neg _ _ _ _ fun ⟨t1, h1⟩ => h ?_)
    refine ⟨t1 ∘ σ.symm, funext fun k => ?_⟩
    simpa using congrFun h1 (σ.symm k)

/-- The shift of the slots by the period `v`. -/
def shS (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) (p : MSlot (FineZ b) (Link ℤ) N) :
    MSlot (FineZ b) (Link ℤ) N := (Lib.Torus.slotShift b Lc Lf hb v p.1, p.2)

theorem shS_neg (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) (p : MSlot (FineZ b) (Link ℤ) N) :
    shS b Lc Lf hb (-v) (shS b Lc Lf hb v p) = p := Prod.ext (Lib.Torus.slotShift_neg b Lc Lf hb v p.1) rfl

theorem shS_neg' (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) (p : MSlot (FineZ b) (Link ℤ) N) :
    shS b Lc Lf hb v (shS b Lc Lf hb (-v) p) = p := by
  have h := shS_neg b Lc Lf hb (-v) p
  rwa [neg_neg] at h

theorem qm_shS (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) (p : MSlot (FineZ b) (Link ℤ) N) :
    qm (qFi b Lf) (projLink Lc) (shS b Lc Lf hb v p) = qm (qFi b Lf) (projLink Lc) p := by
  rcases p with ⟨x | c, α⟩
  · exact Prod.ext (congrArg Sum.inl (Lib.Torus.TB.projLink_add Lf x.1 v)) rfl
  · exact Prod.ext (congrArg Sum.inr (Lib.Torus.TB.projLink_add Lc c v)) rfl

theorem perInv_apply {b : ℕ} {Lc Lf : ℕ+} (hb : b ∣ (Lf : ℕ)) {d : ℕ} {G : MKern (FineZ b) (Link ℤ) N d}
    (hG : PerInv b Lc Lf G) (v : Pt ℤ) (s : Fin d → MSlot (FineZ b) (Link ℤ) N) :
    G (fun k => shS b Lc Lf hb v (s k)) = G s :=
  hG v s _ fun k => ⟨rfl, by rcases hs : (s k).1 with x | c <;> simp [shS, Lib.Torus.slotShift, hs]⟩

theorem perInv_sym {b : ℕ} {Lc Lf : ℕ+} {d : ℕ} {G : MKern (FineZ b) (Link ℤ) N d} (hG : PerInv b Lc Lf G) :
    PerInv b Lc Lf G.sym := fun v s s' h => by
  unfold MKern.sym
  exact congrArg _ (Finset.sum_congr rfl fun σ _ => hG v (s ∘ σ) (s' ∘ σ) fun k => h (σ k))

/-- `(P_L G)(q(y,α), t) = Σ_{s over t} G((y,α), s)` for every lift `y` of the first link. -/
theorem perMK_cons {b : ℕ} {Lc Lf : ℕ+} (hb : b ∣ (Lf : ℕ)) {d : ℕ} {G : MKern (FineZ b) (Link ℤ) N (d + 1)}
    (hG : PerInv b Lc Lf G) (y : FineZ b) (α : LieIdx N) (x0 : FreeT b Lf) (hx0 : x0.1 = qFi b Lf y)
    (t0 : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    perMK b Lc Lf G (Fin.cons (Sum.inl x0, α) t0) = ∑' s : Fin d → MSlot (FineZ b) (Link ℤ) N,
      pk (qt (qFi b Lf) (projLink Lc) s = fun k => inc b Lc Lf (t0 k)) (G (Fin.cons (Sum.inl y, α) s)) := by
  obtain ⟨v, hv⟩ : ∃ v : Pt ℤ, liftLink x0.1 = (y.1.1 + (Lf : ℤ) • v, y.1.2) := exists_shift Lf (by
    rw [show projLink Lf (liftLink x0.1) = x0.1 from Prod.ext (Lib.Torus.proj_liftPt x0.1.1) rfl, hx0]
    rfl)
  have hy : ∀ p : MSlot (FineZ b) (Link ℤ) N, p.2 = α → Sum.map Subtype.val id p.1 = Sum.inl (liftLink x0.1) →
      p = shS b Lc Lf hb v (Sum.inl y, α) := by
    rintro ⟨x | c, β⟩ h1 h2
    · simp only [Sum.map_inl, Sum.inl.injEq] at h2
      refine Prod.ext (congrArg Sum.inl (Subtype.ext ?_)) h1
      exact h2.trans hv
    · simp at h2
  rw [tsum_pk]
  unfold perMK
  let E : {s : Fin d → MSlot (FineZ b) (Link ℤ) N //
      qt (qFi b Lf) (projLink Lc) s = fun k => inc b Lc Lf (t0 k)} → liftsT b Lc Lf (Fin.cons (Sum.inl x0, α) t0) :=
    fun s => ⟨fun k => shS b Lc Lf hb v ((Fin.cons (Sum.inl y, α) s.1 : Fin (d + 1) → _) k), by
      refine ⟨fun k => ?_, fun k hk => ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) k
        · refine (qm_shS b Lc Lf hb v (Sum.inl y, α)).trans ?_
          simp [qm, hx0]
        · refine (qm_shS b Lc Lf hb v (s.1 k)).trans ?_
          exact congrFun s.2 k
      · obtain rfl : k = 0 := Fin.ext hk
        exact congrArg Sum.inl hv.symm⟩
  have hE : Bijective E := by
    refine ⟨fun s s' h => Subtype.ext (funext fun k => ?_), fun s' => ?_⟩
    · have h1 := congrFun (congrArg Subtype.val h) k.succ
      have h2 := congrArg (shS b Lc Lf hb (-v)) h1
      simpa only [E, Fin.cons_succ, shS_neg] using h2
    · have h0 : s'.1 0 = shS b Lc Lf hb v (Sum.inl y, α) :=
        hy _ (congrArg Prod.snd (s'.2.1 0)) (s'.2.2 0 rfl)
      refine ⟨⟨fun k => shS b Lc Lf hb (-v) (s'.1 k.succ), funext fun k => ?_⟩, Subtype.ext (funext fun k => ?_)⟩
      · refine (qm_shS b Lc Lf hb (-v) _).trans ?_
        exact s'.2.1 k.succ
      · refine Fin.cases ?_ (fun k => ?_) k
        · exact h0.symm
        · exact shS_neg' b Lc Lf hb v _
  rw [← (Equiv.ofBijective E hE).tsum_eq]
  exact tsum_congr fun s => perInv_apply hb hG v _

/-- The symmetrisation commutes with `P_L` (the first clause of `HeatOps.PerOps`, with zero covariances). -/
theorem perMK_sym (hH : HeatOps.Stmt N) {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) {d : ℕ}
    {G : MKern (FineZ b) (Link ℤ) N d} (hG : PerInv b Lc Lf G) (hn : kernANorm (posZ b) 0 G ≠ ⊤) :
    perMK b Lc Lf G.sym = (perMK b Lc Lf G).sym := by
  have hP := hH.2.2.2.2.2.2.1 b Lc Lf 1 0 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    ⟨hL, one_pos, by simp, by simp, by simp, by simp, by simp⟩ le_rfl
  exact (hP.1 d G hG hn).1

/-- The vertex polynomial of weight `j` of the torus, on all fine links. -/
def YT (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) (Lc Lf : ℕ+) (j : ℕ) :
    MFam (Link (Torus Lf)) (Link (Torus Lc)) N := fun d => if j = 0 then 0 else extT K.b Lc Lf (seedT K H q G Lc Lf j d)

/-- **The vertex polynomials of the torus are push-forwards** of those of `ℤ⁴` in the sense of `VProj`. -/
theorem vproj_seed (hH : HeatOps.Stmt N) (K : Construction N ε) (H : HaarChart N) (q : ℕ)
    (G : ℕ → (l : ℕ) → Form N l) {Lc Lf : ℕ+} (hD : ∀ n, HeatTorusDomain K q n G Lc Lf) (i : ℕ)
    (hn : ∀ d, kernANorm (posZ K.b) 0 (seedZ K H q G (i + 1) d) ≠ ⊤) :
    VProj (qFi K.b Lf) (projLink Lc) (seedZ K H q G (i + 1)) (YT K H q G Lc Lf (i + 1)) := by
  have hL := (hD 0).1
  have hb : K.b ∣ (Lf : ℕ) := ⟨Lc, hL⟩
  intro y α d t
  obtain ⟨hI, -, hS⟩ := Lib.Torus.partPer K H q (i + 1) G Lc Lf (hD (i + 1)) (i + 1) (d + 1) (by omega) le_rfl (by omega)
  have hfree : ¬ inTreeT K.b (qFi K.b Lf y) := fun h => y.2 ((Lib.Torus.inTree_iff_inTreeT hb y.1).2 h)
  have e1 : (YT K H q G Lc Lf (i + 1) (d + 1)).sym =
      extT K.b Lc Lf (perMK K.b Lc Lf (seedZ K H q G (i + 1) (d + 1)).sym) := by
    unfold YT
    rw [if_neg (by omega), extT_sym, hS, perMK_sym hH hL hI (hn (d + 1))]
  unfold MFam.dfine
  simp only [pk_mul]
  rw [e1, tsum_mul_left]
  refine congrArg _ ?_
  by_cases ht : ∃ t0 : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N, (fun k => inc (N := N) K.b Lc Lf (t0 k)) = t
  · obtain ⟨t0, rfl⟩ := ht
    have e2 : (Fin.cons (Sum.inl (qFi K.b Lf y), α) fun k => inc K.b Lc Lf (t0 k) :
        Fin (d + 1) → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N) =
        fun k => inc K.b Lc Lf ((Fin.cons (Sum.inl ⟨qFi K.b Lf y, hfree⟩, α) t0 : Fin (d + 1) → _) k) :=
      funext fun k => Fin.cases rfl (fun k => rfl) k
    rw [e2, extT_inc]
    exact perMK_cons hb (perInv_sym hI) y α ⟨qFi K.b Lf y, hfree⟩ rfl t0
  · rw [extT_neg _ _ _ _ fun ⟨t1, h1⟩ => ht ⟨fun k => t1 k.succ, funext fun k => by
      simpa using congrFun h1 k.succ⟩]
    refine Eq.symm ((tsum_congr fun s => pk_neg (fun h => ht ?_) _).trans tsum_zero)
    refine ⟨fun k => (Sum.map (fun x : FineZ K.b => (⟨qFi K.b Lf x, fun hh =>
      x.2 ((Lib.Torus.inTree_iff_inTreeT hb x.1).2 hh)⟩ : FreeT K.b Lf)) (projLink Lc) (s k).1, (s k).2), ?_⟩
    rw [← h]
    funext k
    rcases hs : s k with ⟨x | c, β⟩ <;> simp [inc, qt, qm, hs]

end YMFlow.M2.Proofs.FormalTorus.TB
