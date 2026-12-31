module

public import YMFlow.M2.Proofs.Polynomials.Gauss
public import YMFlow.Lib.Resolvent.Resolvent09
public import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# Polynomials, helper: the vertices `Y_j` as polynomials with uniform locality norms

`vtx … j` is the kernel family of the seeds `Y_{j,d}` of x.vertices on the free fine links, extended by zero to all
fine links (`extK`), and `0` for `j = 0`. It has degree at most `j + 2` (`PartDeg`), it is `Y_j` at the fields which
vanish on `𝒯` (`PartTorus`), and its locality norm at a rate `r ≤ c/2` is bounded uniformly in the data
(`PartTorusNorm`, `PartTorus0` for the domain, and `‖D^lW_h(1)‖_{c/2} ≤ C(c,l) C_l` from M1 (e.derivnorm) (1) in the
library, `Resolvent.part1`, with the bound `C_l` of the local terms).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem extK_slot {d : ℕ} (F : MKern (FreeT b Lf) (Link (Torus Lc)) N d)
    (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) :
    extK F (slotMap b Lf (Link (Torus Lc)) N ∘ s) = F s :=
  (slotMap_injective (b := b) (Lf := Lf) (Co := Link (Torus Lc)) (N := N)).comp_left.extend_apply F 0 s

theorem extK_zero {d : ℕ} : extK (b := b) (Lf := Lf) (Co := Link (Torus Lc)) (N := N) (d := d) 0 = 0 := by
  funext t
  unfold extK
  by_cases h : ∃ s, (fun s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N => slotMap b Lf _ N ∘ s) s = t
  · obtain ⟨s, rfl⟩ := h
    rw [(slotMap_injective (b := b) (Lf := Lf) (Co := Link (Torus Lc)) (N := N)).comp_left.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ h]

theorem posAllT_map (y : FreeT b Lf ⊕ Link (Torus Lc)) :
    posAllT b Lc Lf (Sum.map Subtype.val id y) = posT b Lc Lf y := by
  rcases y with y | y <;> rfl

/-- The locality norm of the extension by zero is at most that of the kernel. -/
theorem kernANorm_extK_le {d : ℕ} (r : ℝ) (F : MKern (FreeT b Lf) (Link (Torus Lc)) N d) :
    kernANorm (posAllT b Lc Lf) r (extK F) ≤ kernANorm (posT b Lc Lf) r F := by
  classical
  set φ : FreeT b Lf ⊕ Link (Torus Lc) → Link (Torus Lf) ⊕ Link (Torus Lc) := Sum.map Subtype.val id with hφ
  have hφi : Function.Injective φ := Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
  set g : (Fin d → Link (Torus Lf) ⊕ Link (Torus Lc)) → ℝ≥0∞ := fun es =>
    ENNReal.ofReal (Real.exp (r * posDiam (posAllT b Lc Lf) es)) *
      ∑ α : Fin d → LieIdx N, (‖extK F (fun k => (es k, α k))‖₊ : ℝ≥0∞) with hg
  have hzero : ∀ es, (¬ ∃ es' : Fin d → FreeT b Lf ⊕ Link (Torus Lc), φ ∘ es' = es) → g es = 0 := by
    intro es hes
    simp only [hg]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ => ?_)
    have : extK F (fun k => (es k, α k)) = 0 := by
      unfold extK
      refine Function.extend_apply' _ _ _ fun ⟨s, hs⟩ => hes ⟨fun k => (s k).1, ?_⟩
      funext k
      have := congrFun hs k
      simp only [Function.comp_apply, slotMap] at this
      exact congrArg Prod.fst this
    rw [this, nnnorm_zero, ENNReal.coe_zero]
  have hval : ∀ es' : Fin d → FreeT b Lf ⊕ Link (Torus Lc), g (φ ∘ es') =
      ENNReal.ofReal (Real.exp (r * posDiam (posT b Lc Lf) es')) *
        ∑ α : Fin d → LieIdx N, (‖F (fun k => (es' k, α k))‖₊ : ℝ≥0∞) := by
    intro es'
    simp only [hg]
    congr 1
    · congr 3
      unfold posDiam
      simp only [Function.comp_apply, hφ, posAllT_map]
    · refine Finset.sum_congr rfl fun α _ => ?_
      have := extK_slot F (fun k => (es' k, α k))
      exact congrArg (fun t : ℝ => (‖t‖₊ : ℝ≥0∞)) this
  unfold kernANorm
  refine iSup₂_le fun x i => ?_
  by_cases hx : ∃ x', φ x' = x
  · obtain ⟨x', rfl⟩ := hx
    let ψ : {es' : Fin d → FreeT b Lf ⊕ Link (Torus Lc) // es' i = x'} →
        {es : Fin d → Link (Torus Lf) ⊕ Link (Torus Lc) // es i = φ x'} :=
      fun es' => ⟨φ ∘ es'.1, by simp [es'.2]⟩
    have hψ : Function.Injective ψ := fun a a' h => by
      have h1 : φ ∘ a.1 = φ ∘ a'.1 := congrArg Subtype.val h
      exact Subtype.ext (hφi.comp_left h1)
    have hsupp : Function.support (fun es : {es : Fin d → Link (Torus Lf) ⊕ Link (Torus Lc) // es i = φ x'} =>
        g es.1) ⊆ Set.range ψ := by
      intro es hes
      by_contra hn
      refine hes (hzero es.1 fun ⟨es', hes'⟩ => hn ⟨⟨es', ?_⟩, Subtype.ext hes'⟩)
      have := congrFun hes' i
      simp only [Function.comp_apply] at this
      exact hφi (this.trans es.2)
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun x i => ∑' es : {es : Fin d → FreeT b Lf ⊕ Link (Torus Lc) //
      es i = x}, ENNReal.ofReal (Real.exp (r * posDiam (posT b Lc Lf) es.1)) *
        ∑ α : Fin d → LieIdx N, (‖F (fun k => (es.1 k, α k))‖₊ : ℝ≥0∞)) x' i)
    rw [← hψ.tsum_eq hsupp]
    exact tsum_congr fun es' => hval es'.1
  · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun es => hzero es.1 fun ⟨es', hes'⟩ => hx ⟨es' i, ?_⟩) zero_le
    have := congrFun hes' i
    simp only [Function.comp_apply] at this
    exact this.trans es.2

/-! ## The vertex kernels of the data -/

variable {ε : ℝ} {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- The vertex kernels `Y_j` on all fine links (`0` for `j = 0`). -/
def vtx (K : Construction N ε) (H : HaarChart N) (q : ℕ) (W : Fin (q + 1) → LocalAction N c Cj) (Lc Lf : ℕ+) :
    ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N :=
  fun i d => if i = 0 then 0 else extK (seedT K H q (actionForms W) Lc Lf i d)

theorem vtx_degLE (hV : M2.Vertices.Stmt N ε K) (H : HaarChart N) (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc Lf : ℕ+) (i : ℕ) : (vtx K H q W Lc Lf i).DegLE (i + 2) := by
  intro d hd
  unfold vtx
  split_ifs with hi
  · rfl
  · rw [(hV.1 H q (actionForms W)).2 Lc Lf i (Nat.one_le_iff_ne_zero.2 hi) d (Or.inl hd)]
    exact extK_zero

theorem torusYj_eq_vtx (hV : M2.Vertices.Stmt N ε K) (H : HaarChart N) (W : Fin (q + 1) → LocalAction N c Cj)
    {Lc Lf : ℕ+} (h : (Lf : ℕ) = K.b * Lc) {j : ℕ} (hj : 1 ≤ j) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    torusYj K W H j A B = PolyBridge.polyFn (vtx K H q W Lc Lf j) (j + 2) A B := by
  rw [hV.2.2.2.1 c Cj q W H Lc Lf h j hj A B hA, ← polyEvalT_extK]
  have : vtx K H q W Lc Lf j = fun d => extK (seedT K H q (actionForms W) Lc Lf j d) := by
    funext d
    unfold vtx
    rw [if_neg (by omega)]
  rw [this]

theorem wnorm_actionForms_le (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj) (h d : ℕ) {r : ℝ}
    (hr : r ≤ c / 2) :
    (actionForms W h d).wnorm r ≤ ENNReal.ofReal (YMFlow.Lib.Resolvent.const c d * max (Cj d) 0) := by
  unfold actionForms
  split_ifs with hl hh
  · have hw := YMFlow.Lib.OneStep.weight_le_Output (W ⟨h, hh⟩).toLocalTerms d
    have h1 := (YMFlow.Lib.Resolvent.part1 hl hc (W ⟨h, hh⟩).a
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)).2
    refine (YMFlow.Lib.OneStep.wnorm_mono_Actions _ hr).trans (h1.trans ?_)
    rw [ENNReal.ofReal_mul (YMFlow.Lib.Resolvent.const_pos hc d).le]
    exact mul_le_mul' le_rfl (hw.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  · rw [YMFlow.Lib.OneStep.wnorm_zero]; exact zero_le
  · rw [YMFlow.Lib.OneStep.wnorm_zero]; exact zero_le

/-- **The locality norms of the vertex kernels are bounded uniformly in the data**, at a rate `r ≤ c/2`. -/
theorem vtx_norm (hV : M2.Vertices.Stmt N ε K) (hc : 0 < c) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ c / 2) (j : ℕ) :
    ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (H : HaarChart N) (W : Fin (q + 1) → LocalAction N c Cj) (Lc Lf : ℕ+),
      (Lf : ℕ) = K.b * Lc → ∀ d', kernANorm (posAllT K.b Lc Lf) r (vtx K H q W Lc Lf j d') ≤ ENNReal.ofReal CY := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨0, le_rfl, fun H W Lc Lf _ d' => ?_⟩
    have : vtx K H q W Lc Lf 0 d' = 0 := by unfold vtx; rw [if_pos rfl]
    rw [this, Lib.Resolvent.kernANorm_zero]
    exact zero_le
  have hTN := fun d => hV.2.2.2.2.1 r j d hr0 hj
  choose Cd hCd using hTN
  set dim : ℝ := (Fintype.card (LieIdx N) : ℝ)
  set CY : ℝ := ∑ d ∈ Finset.range (j + 3),
    (max (Cd d) 0 + dim ^ d * (YMFlow.Lib.Resolvent.const c d * max (Cj d) 0)) with hCY
  have hterm : ∀ d, 0 ≤ max (Cd d) 0 + dim ^ d * (YMFlow.Lib.Resolvent.const c d * max (Cj d) 0) := fun d => by
    have := (YMFlow.Lib.Resolvent.const_pos hc d).le
    positivity
  refine ⟨CY, Finset.sum_nonneg fun d _ => hterm d, fun H W Lc Lf h d' => ?_⟩
  have hv : vtx K H q W Lc Lf j d' = extK (seedT K H q (actionForms W) Lc Lf j d') := by
    unfold vtx; rw [if_neg (by omega)]
  rw [hv]
  by_cases hd : d' ≤ j + 2
  · refine (kernANorm_extK_le r _).trans ?_
    have hD := (hV.2.2.2.2.2.2 c Cj q W H Lc Lf h).1 j
    refine (hCd d' H q (actionForms W) Lc Lf hD).trans ?_
    have hw := wnorm_actionForms_le hc W ((j + 2 - d') / 2) d' hr
    calc ENNReal.ofReal (Cd d') + (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d' *
          (actionForms W ((j + 2 - d') / 2) d').wnorm r
        ≤ ENNReal.ofReal (max (Cd d') 0) + ENNReal.ofReal (dim ^ d') *
            ENNReal.ofReal (YMFlow.Lib.Resolvent.const c d' * max (Cj d') 0) := by
          refine add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (mul_le_mul' (le_of_eq ?_) hw)
          rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (max (Cd d') 0 + dim ^ d' * (YMFlow.Lib.Resolvent.const c d' * max (Cj d') 0)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (le_max_right _ _)]
          have := (YMFlow.Lib.Resolvent.const_pos hc d').le
          positivity
      _ ≤ ENNReal.ofReal CY := ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun d _ => hterm d)
          (Finset.mem_range.2 (by omega)))
  · rw [(hV.1 H q (actionForms W)).2 Lc Lf j hj d' (Or.inl (by omega)), extK_zero, Lib.Resolvent.kernANorm_zero]
    exact zero_le

end YMFlow.M2.Proofs.Polynomials
