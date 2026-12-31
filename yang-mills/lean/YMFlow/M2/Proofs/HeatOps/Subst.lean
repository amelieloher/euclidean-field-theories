module

public import YMFlow.M2.Proofs.HeatOps.Basic
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Poly.Poly02
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02

/-!
# x.heatops: the substitution estimate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.HeatOps

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The weight `e^{r|e - c|}|S(e,c)|` of a substitution line. -/
def wS {Fi Co R : Type} [DecidableEq Co] [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ)
    (J : Fi → Co → ℝ) (u : Fi ⊕ Co) (c : Co) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (r * pdist (pos u) (pos (Sum.inr c)))) * ‖slotS J u c‖ₑ

/-- The absolute sum of a substitution at a coarse tuple. -/
def sAbs {Fi Co : Type} [DecidableEq Co] (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d)
    (cs : Fin d → Co × LieIdx N) : ℝ≥0∞ :=
  ∑' e : Fin d → Fi ⊕ Co, ‖substTerm J F cs e‖ₑ

theorem subst_summand_le {Fi Co R : Type} [DecidableEq Co] [CommRing R] [CoordAbs R] [CoordAbsLaws R]
    (pos : Fi ⊕ Co → Pt R) {r : ℝ} (hr : 0 ≤ r) (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d)
    (cs : Fin d → Co) (α : Fin d → LieIdx N) (e : Fin d → Fi ⊕ Co) :
    ENNReal.ofReal (Real.exp (r * posDiam (pos ∘ Sum.inr) cs)) *
        ‖substTerm J F (fun k => (cs k, α k)) e‖ₑ ≤
      ENNReal.ofReal (Real.exp (r * posDiam pos e)) * ‖F (fun k => (e k, α k))‖ₑ *
        ∏ k, wS pos r J (e k) (cs k) := by
  have hd := Lib.Poly.posDiam_subst_le pos e cs
  have he : ENNReal.ofReal (Real.exp (r * posDiam (pos ∘ Sum.inr) cs)) ≤
      ENNReal.ofReal (Real.exp (r * posDiam pos e)) *
        ∏ k, ENNReal.ofReal (Real.exp (r * pdist (pos (e k)) (pos (Sum.inr (cs k))))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le), ← Real.exp_sum,
      ← Lib.Misc.ofReal_exp_add, ← Finset.mul_sum, ← mul_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr))
    exact_mod_cast hd
  simp only [substTerm, enorm_mul, wS, Finset.prod_mul_distrib]
  rw [show ‖∏ i, slotS J (e i) (cs i)‖ₑ = ∏ i, ‖slotS J (e i) (cs i)‖ₑ by
    simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]]
  calc ENNReal.ofReal (Real.exp (r * posDiam (pos ∘ Sum.inr) cs)) *
        ((∏ i, ‖slotS J (e i) (cs i)‖ₑ) * ‖F fun i => (e i, α i)‖ₑ)
      ≤ ENNReal.ofReal (Real.exp (r * posDiam pos e)) *
          (∏ k, ENNReal.ofReal (Real.exp (r * pdist (pos (e k)) (pos (Sum.inr (cs k)))))) *
          ((∏ i, ‖slotS J (e i) (cs i)‖ₑ) * ‖F fun i => (e i, α i)‖ₑ) := mul_le_mul_left he _
    _ = _ := by ring

/-- The sum over the coarse tuples with the slot `i` fixed. -/
theorem tsum_fixed_prod {X Y : Type} {d : ℕ} (w : X → Y → ℝ≥0∞) (e : Fin d → X) (i : Fin d) (c : Y)
    {m : ℝ≥0∞} (hm : ∀ x, ∑' y, w x y ≤ m) :
    ∑' cs : {cs : Fin d → Y // cs i = c}, ∏ k, w (e k) (cs.1 k) ≤ w (e i) c * m ^ (d - 1) := by
  classical
  let w' : Fin d → Y → ℝ≥0∞ := fun k y => if k = i then (if y = c then w (e k) y else 0) else w (e k) y
  have h1 : ∑' cs : {cs : Fin d → Y // cs i = c}, ∏ k, w (e k) (cs.1 k) = ∑' cs : Fin d → Y, ∏ k, w' k (cs k) := by
    refine (tsum_subtype ({cs : Fin d → Y | cs i = c}) (fun cs => ∏ k, w (e k) (cs k))).trans ?_
    refine tsum_congr fun cs => ?_
    by_cases hc : cs i = c
    · rw [Set.indicator_of_mem (show cs ∈ {cs : Fin d → Y | cs i = c} from hc)]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp [w', hc]
      · simp [w', hk]
    · rw [Set.indicator_of_notMem (show cs ∉ {cs : Fin d → Y | cs i = c} from hc)]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w', hc])).symm
  rw [h1, Lib.Series.tsum_pi_prod, Fintype.prod_eq_mul_prod_compl i]
  have h2 : ∑' y, w' i y = w (e i) c := by simp [w']
  rw [h2]
  refine mul_le_mul_right ?_ _
  have h3 : ({i}ᶜ : Finset (Fin d)).card = d - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [← h3]
  refine Finset.prod_le_pow_card _ _ _ fun k hk => ?_
  have hk' : k ≠ i := by simpa using hk
  simp only [w', hk', if_false]
  exact hm _

theorem wS_row_le {Fi Co R : Type} [DecidableEq Co] [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ)
    (J : Fi → Co → ℝ) (u : Fi ⊕ Co) : ∑' c, wS pos r J u c ≤ lineNorm pos (pos ∘ Sum.inr) r (slotS J) :=
  (le_iSup (fun u => ∑' c, ENNReal.ofReal (Real.exp (r * pdist (pos u) ((pos ∘ Sum.inr) c))) *
    (‖slotS J u c‖₊ : ℝ≥0∞)) u).trans (le_max_left _ _)

theorem wS_col_le {Fi Co R : Type} [DecidableEq Co] [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ)
    (J : Fi → Co → ℝ) (c : Co) : ∑' u, wS pos r J u c ≤ lineNorm pos (pos ∘ Sum.inr) r (slotS J) :=
  (le_iSup (fun c => ∑' u, ENNReal.ofReal (Real.exp (r * pdist (pos u) ((pos ∘ Sum.inr) c))) *
    (‖slotS J u c‖₊ : ℝ≥0∞)) c).trans (le_max_right _ _)

/-- **The substitution estimate** in absolute form. -/
theorem anch_sAbs_le {Fi Co R : Type} [DecidableEq Co] [CommRing R] [CoordAbs R] [CoordAbsLaws R]
    (pos : Fi ⊕ Co → Pt R) {r : ℝ} (hr : 0 ≤ r) (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) (c : Co)
    (i : Fin d) :
    Lib.Series.anch (pos ∘ Sum.inr) r (sAbs J F) c i ≤
      lineNorm pos (pos ∘ Sum.inr) r (slotS J) ^ d * kernANorm pos r F := by
  set m := lineNorm pos (pos ∘ Sum.inr) r (slotS J)
  let T : (Fin d → Fi ⊕ Co) → (Fin d → LieIdx N) → ℝ≥0∞ := fun e α =>
    ENNReal.ofReal (Real.exp (r * posDiam pos e)) * ‖F (fun k => (e k, α k))‖ₑ
  have s1 : Lib.Series.anch (pos ∘ Sum.inr) r (sAbs J F) c i ≤ ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co,
      T e α * ∑' cs : {cs : Fin d → Co // cs i = c}, ∏ k, wS pos r J (e k) (cs.1 k) := by
    calc Lib.Series.anch (pos ∘ Sum.inr) r (sAbs J F) c i
        = ∑' cs : {cs : Fin d → Co // cs i = c}, ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co,
            ENNReal.ofReal (Real.exp (r * posDiam (pos ∘ Sum.inr) cs.1)) *
                         ‖substTerm J F (fun k => (cs.1 k, α k)) e‖ₑ := by
          unfold Lib.Series.anch
          refine tsum_congr fun cs => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [sAbs, ← ENNReal.tsum_mul_left]
      _ ≤ ∑' cs : {cs : Fin d → Co // cs i = c}, ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co,
            T e α * ∏ k, wS pos r J (e k) (cs.1 k) :=
          ENNReal.tsum_le_tsum fun cs => Finset.sum_le_sum fun α _ =>
            ENNReal.tsum_le_tsum fun e => subst_summand_le pos hr J F cs.1 α e
      _ = _ := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun e => ?_
          rw [ENNReal.tsum_mul_left]
  have s2 : ∀ α, ∑' e : Fin d → Fi ⊕ Co,
      T e α * ∑' cs : {cs : Fin d → Co // cs i = c}, ∏ k, wS pos r J (e k) (cs.1 k) ≤
      ∑' e : Fin d → Fi ⊕ Co, T e α * (wS pos r J (e i) c * m ^ (d - 1)) := fun α =>
    ENNReal.tsum_le_tsum fun e => mul_le_mul_right (tsum_fixed_prod _ e i c (wS_row_le pos r J)) _
  have s3 : ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co, T e α * (wS pos r J (e i) c * m ^ (d - 1)) =
      m ^ (d - 1) * ∑' y : Fi ⊕ Co, wS pos r J y c * Lib.Series.anch pos r (fun u => ‖F u‖ₑ) y i := by
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    rw [← (Equiv.sigmaFiberEquiv fun e : Fin d → Fi ⊕ Co => e i).tsum_eq, ENNReal.tsum_sigma',
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    unfold Lib.Series.anch
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => ?_
    simp only [Equiv.sigmaFiberEquiv_apply]
    rw [e.2]
    simp only [T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  calc Lib.Series.anch (pos ∘ Sum.inr) r (sAbs J F) c i
      ≤ ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co, T e α * (wS pos r J (e i) c * m ^ (d - 1)) :=
        s1.trans (Finset.sum_le_sum fun α _ => s2 α)
    _ = m ^ (d - 1) * ∑' y : Fi ⊕ Co, wS pos r J y c * Lib.Series.anch pos r (fun u => ‖F u‖ₑ) y i := s3
    _ ≤ m ^ (d - 1) * ∑' y : Fi ⊕ Co, wS pos r J y c * kernANorm pos r F :=
        mul_le_mul_right (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (Lib.Series.anch_le_kernANorm pos r F y i) _) _
    _ ≤ m ^ (d - 1) * (m * kernANorm pos r F) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_right (mul_le_mul_left (wS_col_le pos r J c) _) _
    _ = m ^ d * kernANorm pos r F := by
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := i.2; omega⟩
        rw [Nat.add_sub_cancel, pow_succ]
        ring

theorem subst_clause (N : ℕ) : HeatOps.Subst N := by
  intro Fi Co R _ _ _ _ pos r J d F hr
  refine ⟨?_, fun hm hF s => ?_⟩
  · rw [Lib.Series.kernANorm_eq]
    refine iSup₂_le fun x i => ?_
    refine (Lib.Series.anch_mono (pos ∘ Sum.inr) r (fun s => ?_) x i).trans (anch_sAbs_le pos hr J F x i)
    exact enorm_tsum_le_tsum_enorm
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Summable.of_finite
    · have h1 : sAbs J F s ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ ((Lib.Series.le_anch (pos ∘ Sum.inr) hr (sAbs J F) s ⟨0, hd⟩).trans
          (anch_sAbs_le pos hr J F _ _))
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hm) hF
      exact (Lib.Series.summable_of_enorm h1).abs

end YMFlow.M2.Proofs.HeatOps
