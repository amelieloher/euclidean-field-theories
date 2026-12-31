module
public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Poly.Poly02
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02

/-!
# GraphsBound: the substitution with two different maps `J`, `J'` (part (ii))

`S_J F - S_{J'} F` is bounded by a substitution estimate with a different slot weight in each slot (`anch_gAbs_le`,
adapted from x.heatops `anch_sAbs_le`, `YMFlow/M2/Proofs/HeatOps/Subst.lean`, whose tools
`posDiam_subst_le`, `tsum_fixed_prod`, `tsum_pi_prod`, the laws of `pdist` are copied here) and the telescoping bound
`|Π a - Π b| ≤ Σ_i |a_i - b_i| Π_{k ≠ i} (|a_k| + |b_k|)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.GraphsBound

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## The substitution with a slot weight in each slot -/

/-- The weight `e^{r|u - c|}` of a substitution line. -/
def eW {Fi Co R : Type} [CommRing R] [CoordAbs R] (pos : Fi ⊕ Co → Pt R) (r : ℝ) (u : Fi ⊕ Co) (c : Co) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (r * pdist (pos u) (pos (Sum.inr c))))

/-- The absolute substitution with the slot weight `w k` in the slot `k`. -/
def gAbs {Fi Co : Type} {d : ℕ} (w : Fin d → Fi ⊕ Co → Co → ℝ≥0∞) (F : MKern Fi Co N d)
    (s : Fin d → Co × LieIdx N) : ℝ≥0∞ :=
  ∑' e : Fin d → Fi ⊕ Co, (∏ k, w k (e k) (s k).1) * ‖F (fun k => (e k, (s k).2))‖ₑ

theorem gsummand_le {Fi Co R : Type} [CommRing R] [CoordAbs R] [CoordAbsLaws R] (pos : Fi ⊕ Co → Pt R) {r : ℝ}
    (hr : 0 ≤ r) {d : ℕ} (w : Fin d → Fi ⊕ Co → Co → ℝ≥0∞) (F : MKern Fi Co N d) (cs : Fin d → Co)
    (α : Fin d → LieIdx N) (e : Fin d → Fi ⊕ Co) :
    ENNReal.ofReal (Real.exp (r * posDiam (pos ∘ Sum.inr) cs)) *
        ((∏ k, w k (e k) (cs k)) * ‖F (fun k => (e k, α k))‖ₑ) ≤
      ENNReal.ofReal (Real.exp (r * posDiam pos e)) * ‖F (fun k => (e k, α k))‖ₑ *
        ∏ k, (eW pos r (e k) (cs k) * w k (e k) (cs k)) := by
  have hd := Lib.Poly.posDiam_subst_le pos e cs
  have he : ENNReal.ofReal (Real.exp (r * posDiam (pos ∘ Sum.inr) cs)) ≤
      ENNReal.ofReal (Real.exp (r * posDiam pos e)) * ∏ k, eW pos r (e k) (cs k) := by
    unfold eW
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le), ← Real.exp_sum,
      ← Lib.Misc.ofReal_exp_add, ← Finset.mul_sum, ← mul_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr))
    exact_mod_cast hd
  rw [Finset.prod_mul_distrib]
  calc ENNReal.ofReal (Real.exp (r * posDiam (pos ∘ Sum.inr) cs)) *
        ((∏ k, w k (e k) (cs k)) * ‖F (fun k => (e k, α k))‖ₑ)
      ≤ (ENNReal.ofReal (Real.exp (r * posDiam pos e)) * ∏ k, eW pos r (e k) (cs k)) *
        ((∏ k, w k (e k) (cs k)) * ‖F (fun k => (e k, α k))‖ₑ) := mul_le_mul_left he _
    _ = _ := by ring

/-- The sum over the coarse tuples with the slot `i` fixed, with a weight in each slot. -/
theorem tsum_fixed_prod_g {X Y : Type} {d : ℕ} (W : Fin d → X → Y → ℝ≥0∞) (e : Fin d → X) (i : Fin d) (c : Y)
    (M : Fin d → ℝ≥0∞) (hM : ∀ k x, ∑' y, W k x y ≤ M k) :
    ∑' cs : {cs : Fin d → Y // cs i = c}, ∏ k, W k (e k) (cs.1 k) ≤ W i (e i) c * ∏ k ∈ {i}ᶜ, M k := by
  classical
  let w' : Fin d → Y → ℝ≥0∞ := fun k y => if k = i then (if y = c then W k (e k) y else 0) else W k (e k) y
  have h1 : ∑' cs : {cs : Fin d → Y // cs i = c}, ∏ k, W k (e k) (cs.1 k) =
      ∑' cs : Fin d → Y, ∏ k, w' k (cs k) := by
    refine (tsum_subtype ({cs : Fin d → Y | cs i = c}) (fun cs => ∏ k, W k (e k) (cs k))).trans ?_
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
  have h2 : ∑' y, w' i y = W i (e i) c := by simp [w']
  rw [h2]
  refine mul_le_mul_right (Finset.prod_le_prod' fun k hk => ?_) _
  have hk' : k ≠ i := by simpa using hk
  simp only [w', hk', if_false]
  exact hM _ _

/-- **The substitution estimate with a slot weight in each slot**, in absolute form. -/
theorem anch_gAbs_le {Fi Co R : Type} [CommRing R] [CoordAbs R] [CoordAbsLaws R] (pos : Fi ⊕ Co → Pt R) {r : ℝ}
    (hr : 0 ≤ r) {d : ℕ} (w : Fin d → Fi ⊕ Co → Co → ℝ≥0∞) (M : Fin d → ℝ≥0∞)
    (hrow : ∀ k u, ∑' c, eW pos r u c * w k u c ≤ M k) (hcol : ∀ k c, ∑' u, eW pos r u c * w k u c ≤ M k)
    (F : MKern Fi Co N d) (c : Co) (i : Fin d) :
    Lib.Series.anch (pos ∘ Sum.inr) r (gAbs w F) c i ≤ (∏ k, M k) * kernANorm pos r F := by
  set P := ∏ k ∈ {i}ᶜ, M k
  let T : (Fin d → Fi ⊕ Co) → (Fin d → LieIdx N) → ℝ≥0∞ := fun e α =>
    ENNReal.ofReal (Real.exp (r * posDiam pos e)) * ‖F (fun k => (e k, α k))‖ₑ
  have s1 : Lib.Series.anch (pos ∘ Sum.inr) r (gAbs w F) c i ≤ ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co,
      T e α * ∑' cs : {cs : Fin d → Co // cs i = c}, ∏ k, (eW pos r (e k) (cs.1 k) * w k (e k) (cs.1 k)) := by
    calc Lib.Series.anch (pos ∘ Sum.inr) r (gAbs w F) c i
        = ∑' cs : {cs : Fin d → Co // cs i = c}, ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co,
            ENNReal.ofReal (Real.exp (r * posDiam (pos ∘ Sum.inr) cs.1)) *
                         ((∏ k, w k (e k) (cs.1 k)) * ‖F (fun k => (e k, α k))‖ₑ) := by
          unfold Lib.Series.anch
          refine tsum_congr fun cs => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [gAbs, ← ENNReal.tsum_mul_left]
      _ ≤ ∑' cs : {cs : Fin d → Co // cs i = c}, ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co,
            T e α * ∏ k, (eW pos r (e k) (cs.1 k) * w k (e k) (cs.1 k)) :=
          ENNReal.tsum_le_tsum fun cs => Finset.sum_le_sum fun α _ =>
            ENNReal.tsum_le_tsum fun e => gsummand_le pos hr w F cs.1 α e
      _ = _ := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun e => ?_
          rw [ENNReal.tsum_mul_left]
  have s2 : ∀ α, ∑' e : Fin d → Fi ⊕ Co,
      T e α * ∑' cs : {cs : Fin d → Co // cs i = c}, ∏ k, (eW pos r (e k) (cs.1 k) * w k (e k) (cs.1 k)) ≤
      ∑' e : Fin d → Fi ⊕ Co, T e α * (eW pos r (e i) c * w i (e i) c * P) := fun α =>
    ENNReal.tsum_le_tsum fun e => mul_le_mul_right
      (tsum_fixed_prod_g (fun k u c => eW pos r u c * w k u c) e i c M hrow) _
  have s3 : ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co, T e α * (eW pos r (e i) c * w i (e i) c * P) =
      P * ∑' y : Fi ⊕ Co, eW pos r y c * w i y c * Lib.Series.anch pos r (fun u => ‖F u‖ₑ) y i := by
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
  calc Lib.Series.anch (pos ∘ Sum.inr) r (gAbs w F) c i
      ≤ ∑ α : Fin d → LieIdx N, ∑' e : Fin d → Fi ⊕ Co, T e α * (eW pos r (e i) c * w i (e i) c * P) :=
        s1.trans (Finset.sum_le_sum fun α _ => s2 α)
    _ = P * ∑' y : Fi ⊕ Co, eW pos r y c * w i y c * Lib.Series.anch pos r (fun u => ‖F u‖ₑ) y i := s3
    _ ≤ P * ∑' y : Fi ⊕ Co, eW pos r y c * w i y c * kernANorm pos r F :=
        mul_le_mul_right (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (Lib.Series.anch_le_kernANorm pos r F y i) _) _
    _ ≤ P * (M i * kernANorm pos r F) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_right (mul_le_mul_left (hcol i c) _) _
    _ = (∏ k, M k) * kernANorm pos r F := by
        rw [Fintype.prod_eq_mul_prod_compl i]
        ring

/-! ## The telescoping bound -/

/-- The factors of the `i`-th term of the telescoping bound. -/
def tw {d : ℕ} (a b : Fin d → ℝ) (i k : Fin d) : ℝ := if k = i then |a k - b k| else |a k| + |b k|

theorem tw_nonneg {d : ℕ} (a b : Fin d → ℝ) (i k : Fin d) : 0 ≤ tw a b i k := by
  unfold tw; split_ifs <;> positivity

theorem abs_prod_sub_prod_le : ∀ (d : ℕ) (a b : Fin d → ℝ), |∏ k, a k - ∏ k, b k| ≤ ∑ i, ∏ k, tw a b i k
  | 0, a, b => by simp
  | d + 1, a, b => by
    have ih := abs_prod_sub_prod_le d (fun k => a k.succ) (fun k => b k.succ)
    have e1 : ∏ k, tw a b 0 k = |a 0 - b 0| * ∏ k : Fin d, (|a k.succ| + |b k.succ|) := by
      rw [Fin.prod_univ_succ, tw, if_pos rfl]
      exact congrArg _ (Finset.prod_congr rfl fun k _ => by rw [tw, if_neg (Fin.succ_ne_zero k)])
    have e2 : ∀ i : Fin d, ∏ k, tw a b i.succ k =
        (|a 0| + |b 0|) * ∏ k, tw (fun k => a k.succ) (fun k => b k.succ) i k := fun i => by
      rw [Fin.prod_univ_succ, tw, if_neg (Fin.succ_ne_zero i).symm]
      exact congrArg _ (Finset.prod_congr rfl fun k _ => by simp only [tw, Fin.succ_inj])
    rw [Fin.sum_univ_succ, e1, Finset.sum_congr rfl fun i _ => e2 i, ← Finset.mul_sum,
      Fin.prod_univ_succ, Fin.prod_univ_succ]
    set A := ∏ k : Fin d, a k.succ
    set B := ∏ k : Fin d, b k.succ
    have hA : |A| ≤ ∏ k : Fin d, (|a k.succ| + |b k.succ|) := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => le_add_of_nonneg_right (abs_nonneg _)
    have hS : 0 ≤ ∑ i, ∏ k, tw (fun k => a k.succ) (fun k => b k.succ) i k :=
      Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun k _ => tw_nonneg _ _ _ _
    calc |a 0 * A - b 0 * B| = |(a 0 - b 0) * A + b 0 * (A - B)| := by congr 1; ring
      _ ≤ |a 0 - b 0| * |A| + |b 0| * |A - B| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
          (mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) ih (abs_nonneg _) (by positivity))

/-! ## The substitution with two maps -/

variable {Fi Co : Type} [DecidableEq Co]

/-- The slot weights of the `i`-th term: the difference in the slot `i`, the sum elsewhere. -/
def wD (J J' : Fi → Co → ℝ) {d : ℕ} (i k : Fin d) (u : Fi ⊕ Co) (c : Co) : ℝ≥0∞ :=
  if k = i then ‖slotS J u c - slotS J' u c‖ₑ else ‖slotS J u c‖ₑ + ‖slotS J' u c‖ₑ

theorem prod_wD_eq (J J' : Fi → Co → ℝ) {d : ℕ} (i : Fin d) (e : Fin d → Fi ⊕ Co) (cs : Fin d → Co) :
    ∏ k, wD J J' i k (e k) (cs k) =
      ENNReal.ofReal (∏ k, tw (fun k => slotS J (e k) (cs k)) (fun k => slotS J' (e k) (cs k)) i k) := by
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => tw_nonneg _ _ _ _)]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [wD, tw]
  split_ifs
  · exact Real.enorm_eq_ofReal_abs _
  · rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]

theorem substJ_dsub_pt (J J' : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) (s : Fin d → Co × LieIdx N)
    (hS : MKern.SubstSummable J F s) (hS' : MKern.SubstSummable J' F s) :
    ‖MKern.substJ J F s - MKern.substJ J' F s‖ₑ ≤ ∑ i, gAbs (wD J J' i) F s := by
  rw [MKern.substJ, MKern.substJ, ← hS.of_abs.tsum_sub hS'.of_abs]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  simp only [gAbs]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun e => ?_
  simp only [substTerm]
  rw [← sub_mul, enorm_mul, ← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  simp only [prod_wD_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.prod_nonneg fun k _ => tw_nonneg _ _ _ _,
    Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_prod_sub_prod_le d _ _)

theorem anch_sum {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ} {ι : Type}
    (S : Finset ι) (Φ : ι → (Fin d → X × LieIdx N) → ℝ≥0∞) (x : X) (j : Fin d) :
    Lib.Series.anch pos r (fun s => ∑ i ∈ S, Φ i s) x j = ∑ i ∈ S, Lib.Series.anch pos r (Φ i) x j := by
  unfold Lib.Series.anch
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun es => ?_
  rw [Finset.sum_comm, Finset.mul_sum]

variable {R : Type} [CommRing R] [CoordAbs R] [CoordAbsLaws R]

/-- **The substitution with two maps**: `‖S_J F - S_{J'} F‖ ≤ d m_D (2 m_S)^{d-1} ‖F‖`. -/
theorem substJ_dsub (hO : HeatOps.Stmt N) (pos : Fi ⊕ Co → Pt R) {r : ℝ} (hr : 0 ≤ r) (J J' : Fi → Co → ℝ)
    {d : ℕ} (F : MKern Fi Co N d) {mD mS : ℝ≥0∞}
    (hrowD : ∀ u, ∑' c, eW pos r u c * ‖slotS J u c - slotS J' u c‖ₑ ≤ mD)
    (hcolD : ∀ c, ∑' u, eW pos r u c * ‖slotS J u c - slotS J' u c‖ₑ ≤ mD)
    (hm : lineNorm pos (pos ∘ Sum.inr) r (slotS J) ≤ mS) (hm' : lineNorm pos (pos ∘ Sum.inr) r (slotS J') ≤ mS)
    (hmS : mS ≠ ⊤) (hF : kernANorm pos r F ≠ ⊤) :
    kernANorm (pos ∘ Sum.inr) r (fun s => MKern.substJ J F s - MKern.substJ J' F s) ≤
      d * (mD * (2 * mS) ^ (d - 1)) * kernANorm pos r F := by
  have hS := fun s => (hO.2.2.1 Fi Co R pos r J d F hr).2 (ne_top_of_le_ne_top hmS hm) hF s
  have hS' := fun s => (hO.2.2.1 Fi Co R pos r J' d F hr).2 (ne_top_of_le_ne_top hmS hm') hF s
  have hrow1 : ∀ (J₀ : Fi → Co → ℝ), lineNorm pos (pos ∘ Sum.inr) r (slotS J₀) ≤ mS →
      ∀ u, ∑' c, eW pos r u c * ‖slotS J₀ u c‖ₑ ≤ mS := fun J₀ h u =>
    (le_iSup (fun u => ∑' c, ENNReal.ofReal (Real.exp (r * pdist (pos u) ((pos ∘ Sum.inr) c))) *
      (‖slotS J₀ u c‖₊ : ℝ≥0∞)) u).trans ((le_max_left _ _).trans h)
  have hcol1 : ∀ (J₀ : Fi → Co → ℝ), lineNorm pos (pos ∘ Sum.inr) r (slotS J₀) ≤ mS →
      ∀ c, ∑' u, eW pos r u c * ‖slotS J₀ u c‖ₑ ≤ mS := fun J₀ h c =>
    (le_iSup (fun c => ∑' u, ENNReal.ofReal (Real.exp (r * pdist (pos u) ((pos ∘ Sum.inr) c))) *
      (‖slotS J₀ u c‖₊ : ℝ≥0∞)) c).trans ((le_max_right _ _).trans h)
  have hrow : ∀ i k : Fin d, ∀ u, ∑' c, eW pos r u c * wD J J' i k u c ≤ if k = i then mD else 2 * mS := by
    intro i k u
    unfold wD
    split_ifs
    · exact hrowD u
    · simp only [mul_add]
      rw [ENNReal.tsum_add, two_mul]
      exact add_le_add (hrow1 J hm u) (hrow1 J' hm' u)
  have hcol : ∀ i k : Fin d, ∀ c, ∑' u, eW pos r u c * wD J J' i k u c ≤ if k = i then mD else 2 * mS := by
    intro i k c
    unfold wD
    split_ifs
    · exact hcolD c
    · simp only [mul_add]
      rw [ENNReal.tsum_add, two_mul]
      exact add_le_add (hcol1 J hm c) (hcol1 J' hm' c)
  rw [Lib.Series.kernANorm_eq]
  refine iSup₂_le fun c j => ?_
  calc Lib.Series.anch (pos ∘ Sum.inr) r (fun s => ‖MKern.substJ J F s - MKern.substJ J' F s‖ₑ) c j
      ≤ Lib.Series.anch (pos ∘ Sum.inr) r (fun s => ∑ i, gAbs (wD J J' i) F s) c j :=
        Lib.Series.anch_mono _ r (fun s => substJ_dsub_pt J J' F s (hS s) (hS' s)) c j
    _ = ∑ i, Lib.Series.anch (pos ∘ Sum.inr) r (gAbs (wD J J' i) F) c j := anch_sum _ r _ _ c j
    _ ≤ ∑ i : Fin d, (∏ k, (if k = i then mD else 2 * mS)) * kernANorm pos r F :=
        Finset.sum_le_sum fun i _ => anch_gAbs_le pos hr (wD J J' i) _ (hrow i) (hcol i) F c j
    _ = d * (mD * (2 * mS) ^ (d - 1)) * kernANorm pos r F := by
        simp only [Lib.Misc.prod_ite_slot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end YMFlow.M2.Proofs.GraphsBound
