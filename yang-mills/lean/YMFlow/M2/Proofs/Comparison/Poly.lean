module

public import YMFlow.M2.Proofs.Comparison.Quad
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Majorant.Majorant04

/-!
# p.comparison: the polynomials `P_j`

For a coarse kernel `F` of degree `d` whose form has `‖F‖_ν ≤ C` (M1 `Form.wnorm` of `CKern.toForm F`),
the derivatives `CKern.polyDeriv F B` (the terms of `PjDerivZ`) at bounded fields:
* `symC_sum_le`: the coefficients of the symmetrised kernel with a slot at a given link, weighted by
  `exp(ν diam)` and summed over the other slots, are at most `C`;
* `poly_tail`, `poly_lip`: the tail over the tuples of diameter at least `ρ` and the Lipschitz bound;
* `poly_summable`: the sums of `polyDeriv` converge absolutely.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open YMFlow

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

/-- A sub-tuple has a smaller diameter. -/
theorem tupleDiam_comp_le {a b : ℕ} (t : Fin b → Link ℤ) (f : Fin a → Fin b) :
    tupleDiam (t ∘ f) ≤ tupleDiam t :=
  Finset.sup_le fun st _ => YMFlow.Lib.Misc.ldist_le_diam t (f st.1) (f st.2)

/-- A permuted tuple has the same diameter. -/
theorem tupleDiam_perm {d : ℕ} (t : Fin d → Link ℤ) (σ : Equiv.Perm (Fin d)) :
    tupleDiam (t ∘ σ) = tupleDiam t := by
  refine le_antisymm (tupleDiam_comp_le t σ) ?_
  have := tupleDiam_comp_le (t ∘ σ) σ.symm
  simpa [Function.comp_def] using this

/-- The fibre sums of the coefficients at a fixed slot are bounded by the norm of the form. -/
theorem coef_sum_le {d : ℕ} (F : CKern (Link ℤ) N d) {ν C : ℝ}
    (hF : (CKern.toForm F).wnorm ν ≤ ENNReal.ofReal C) (i₀ : Fin d) (e : Link ℤ)
    (β : Fin d → LieIdx N) :
    ∑' t : Fin d → Link ℤ, (if t i₀ = e then ENNReal.ofReal (Real.exp (ν * tupleDiam t)) *
      ‖F (fun i => (t i, β i))‖ₑ else 0) ≤ ENNReal.ofReal C := by
  classical
  refine le_trans ?_ hF
  have h1 : ∀ t : Fin d → Link ℤ, (if t i₀ = e then ENNReal.ofReal (Real.exp (ν * tupleDiam t)) *
      ‖F (fun i => (t i, β i))‖ₑ else 0) ≤
      ({t | t i₀ = e} : Set (Fin d → Link ℤ)).indicator (fun t =>
        ENNReal.ofReal (Real.exp (ν * tupleDiam t)) * (‖CKern.toForm F t‖₊ : ℝ≥0∞)) t := by
    intro t
    split_ifs with h
    · rw [Set.indicator_of_mem (show t ∈ {t : Fin d → Link ℤ | t i₀ = e} from h)]
      gcongr
      exact (YMFlow.Lib.Majorant.coef_le_toForm F t β).trans_eq (enorm_eq_nnnorm _)
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [← tsum_subtype]
  unfold Form.wnorm
  exact le_iSup₂_of_le (f := fun (e : Link ℤ) (i : Fin d) =>
    ∑' es : {es : Fin d → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖CKern.toForm F es.1‖₊ : ℝ≥0∞)) e i₀ le_rfl

/-- **The symmetrised coefficients** at a fixed slot, weighted and summed over the other slots. -/
theorem symC_sum_le {d : ℕ} (F : CKern (Link ℤ) N d) {ν C : ℝ}
    (hF : (CKern.toForm F).wnorm ν ≤ ENNReal.ofReal C) (i₀ : Fin d) (e : Link ℤ)
    (α : Fin d → LieIdx N) :
    ∑' t : Fin d → Link ℤ, (if t i₀ = e then ENNReal.ofReal (Real.exp (ν * tupleDiam t)) *
      ‖F.symC (fun i => (t i, α i))‖ₑ else 0) ≤ ENNReal.ofReal C := by
  classical
  set w : (Fin d → Link ℤ) → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (ν * tupleDiam t))
  have hsym : ∀ t : Fin d → Link ℤ, ‖F.symC (fun i => (t i, α i))‖ₑ ≤
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin d), ‖F (fun i => (t (σ i), α (σ i)))‖ₑ := by
    intro t
    unfold CKern.symC
    rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact enorm_sum_le _ _
  -- one permutation
  have hσ : ∀ σ : Equiv.Perm (Fin d), ∑' t : Fin d → Link ℤ, (if t i₀ = e then w t *
      ‖F (fun i => (t (σ i), α (σ i)))‖ₑ else 0) ≤ ENNReal.ofReal C := by
    intro σ
    set g : (Fin d → Link ℤ) → ℝ≥0∞ := fun t' => if t' (σ.symm i₀) = e then
      ENNReal.ofReal (Real.exp (ν * tupleDiam t')) * ‖F (fun i => (t' i, (α ∘ σ) i))‖ₑ else 0
    have hg : ∀ t : Fin d → Link ℤ, (if t i₀ = e then w t *
        ‖F (fun i => (t (σ i), α (σ i)))‖ₑ else 0) = g (t ∘ σ) := by
      intro t
      simp only [g, w, Function.comp_apply, Equiv.apply_symm_apply, tupleDiam_perm]
    simp_rw [hg]
    refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun t : Fin d → Link ℤ => t ∘ σ)
      (fun t t' h => by
        funext i
        have := congrFun h (σ.symm i)
        simpa using this) g).trans ?_
    exact coef_sum_le F hF (σ.symm i₀) e (α ∘ σ)
  calc ∑' t : Fin d → Link ℤ, (if t i₀ = e then w t * ‖F.symC (fun i => (t i, α i))‖ₑ else 0)
      ≤ ∑' t : Fin d → Link ℤ, ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin d), (if t i₀ = e then w t *
            ‖F (fun i => (t (σ i), α (σ i)))‖ₑ else 0) := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        split_ifs with h
        · rw [← Finset.mul_sum, mul_left_comm]
          exact mul_le_mul_right (hsym t) _
        · exact zero_le
    _ = ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin d),
          ∑' t : Fin d → Link ℤ, (if t i₀ = e then w t *
            ‖F (fun i => (t (σ i), α (σ i)))‖ₑ else 0) := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * ∑ _σ : Equiv.Perm (Fin d), ENNReal.ofReal C := by
        gcongr with σ; exact hσ σ
    _ = ENNReal.ofReal C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc]
        have hd : ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * (d.factorial : ℝ≥0∞) = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos d).ne'), ENNReal.ofReal_one]
        rw [hd, one_mul]

/-! ## The derivatives of the polynomials -/

/-- The links of the slots of `derivSlots`: `es` first, then `cs`. -/
def slotL {d l : ℕ} (es : Fin l → Link ℤ) (cs : Fin (d - l) → Link ℤ) : Fin d → Link ℤ := fun i =>
  if hi : (i : ℕ) < l then es ⟨i, hi⟩ else cs ⟨i - l, by omega⟩

theorem derivSlots_fst {d l : ℕ} (B : Link ℤ → Lie N) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (cs : Fin (d - l) → Link ℤ) (i : Fin d) : (derivSlots B es Xs cs i).1 = slotL es cs i := by
  unfold derivSlots slotL
  split_ifs <;> rfl

theorem norm_derivSlots_snd_le {d l : ℕ} {B : Link ℤ → Lie N} {M : ℝ} (hB : ∀ f, ‖B f‖ ≤ M)
    (_hM : 1 ≤ M) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hXs : ∀ i, ‖Xs i‖ ≤ M)
    (cs : Fin (d - l) → Link ℤ) (i : Fin d) : ‖(derivSlots B es Xs cs i).2‖ ≤ M := by
  unfold derivSlots
  split_ifs
  · exact hXs _
  · exact hB _

/-- `slotL` is injective in the pair of tuples. -/
theorem slotL_injective {d l : ℕ} (hl : l ≤ d) :
    Function.Injective fun p : (Fin l → Link ℤ) × (Fin (d - l) → Link ℤ) => slotL p.1 p.2 := by
  intro p p' h
  have h' := fun i => congrFun h i
  simp only [slotL] at h'
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · have := h' ⟨i, by omega⟩
    simpa [i.2] using this
  · have := h' ⟨k + l, by omega⟩
    simp only [show ¬ ((k : ℕ) + l < l) by omega, dite_false] at this
    simpa using this

/-- The product of `d` numbers of size at most `M ≥ 1` is `M^d`-Lipschitz in the sum norm. -/
theorem abs_prod_sub_prod_le {d : ℕ} (a b : Fin d → ℝ) {M : ℝ} (hM : 1 ≤ M)
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M) :
    |∏ i, a i - ∏ i, b i| ≤ M ^ d * ∑ i, |a i - b i| := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h1 := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _)
    have hB : |∏ i : Fin d, b i.succ| ≤ M ^ d := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin d, |b i.succ| ≤ ∏ _i : Fin d, M :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hb _
        _ = M ^ d := by simp
    have hMd : M ^ d ≤ M ^ (d + 1) := pow_le_pow_right₀ hM (Nat.le_succ d)
    have e1 : a 0 * ∏ i : Fin d, a i.succ - b 0 * ∏ i : Fin d, b i.succ =
        a 0 * (∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ) +
          (a 0 - b 0) * ∏ i : Fin d, b i.succ := by ring
    rw [e1]
    have hs : 0 ≤ ∑ i : Fin d, |a i.succ - b i.succ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hM0 : 0 ≤ M := by linarith
    calc |a 0 * (∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ) +
          (a 0 - b 0) * ∏ i : Fin d, b i.succ|
        ≤ |a 0| * |∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ| +
            |a 0 - b 0| * |∏ i : Fin d, b i.succ| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
      _ ≤ M * (M ^ d * ∑ i : Fin d, |a i.succ - b i.succ|) + |a 0 - b 0| * M ^ d := by
          gcongr
          · exact ha 0
      _ ≤ M ^ (d + 1) * (|a 0 - b 0| + ∑ i : Fin d, |a i.succ - b i.succ|) := by
          rw [pow_succ]
          have hx : 0 ≤ M ^ d * |a 0 - b 0| := mul_nonneg (pow_nonneg hM0 d) (abs_nonneg _)
          have h2 : M ^ d * |a 0 - b 0| * 1 ≤ M ^ d * |a 0 - b 0| * M :=
            mul_le_mul_of_nonneg_left hM hx
          nlinarith

/-- A summand of `polyDeriv` at a bounded field. -/
theorem enorm_polyDerivTerm_le {d l : ℕ} (F : CKern (Link ℤ) N d) {B : Link ℤ → Lie N} {M : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ M) (hM : 1 ≤ M) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N}
    (hXs : ∀ i, ‖Xs i‖ ≤ M) (cs : Fin (d - l) → Link ℤ) :
    ‖polyDerivTerm F B es Xs cs‖ₑ ≤ ENNReal.ofReal (M ^ d) *
      ∑ α : Fin d → LieIdx N, ‖F.symC (fun i => (slotL es cs i, α i))‖ₑ := by
  unfold polyDerivTerm
  refine (enorm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [enorm_mul, mul_comm]
  simp_rw [derivSlots_fst]
  gcongr
  rw [← ofReal_norm, Real.norm_eq_abs, Finset.abs_prod]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∏ i, |inner ℝ (lieBasis N (α i)) (derivSlots B es Xs cs i).2| ≤ ∏ _i : Fin d, M :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
          (abs_real_inner_le_norm _ _).trans (by
            rw [OrthonormalBasis.norm_eq_one, one_mul]
            exact norm_derivSlots_snd_le hB hM es hXs cs i)
    _ = M ^ d := by simp

/-- The sum over the free slots of the weighted symmetrised coefficients, the first `l` slots fixed. -/
theorem slot_sum_le {d l : ℕ} (hl : 1 ≤ l) (hld : l ≤ d) (F : CKern (Link ℤ) N d) {ν C : ℝ}
    (hF : (CKern.toForm F).wnorm ν ≤ ENNReal.ofReal C) (e : Link ℤ)
    (G : (Fin d → Link ℤ) → ℝ≥0∞)
    (hG : ∀ t, G t ≤ ∑ α : Fin d → LieIdx N,
      ENNReal.ofReal (Real.exp (ν * tupleDiam t)) * ‖F.symC (fun i => (t i, α i))‖ₑ)
    {j : ℕ} (hj : j + 1 = l) :
    ∑' p : (Fin l → Link ℤ) × (Fin (d - l) → Link ℤ),
        (if p.1 ⟨0, by omega⟩ = e then G (slotL p.1 p.2) else 0) ≤
      (Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) * ENNReal.ofReal C := by
  classical
  set g : (Fin d → Link ℤ) → ℝ≥0∞ := fun t => if t ⟨0, by omega⟩ = e then G t else 0
  have hg : ∀ p : (Fin l → Link ℤ) × (Fin (d - l) → Link ℤ),
      (if p.1 ⟨0, by omega⟩ = e then G (slotL p.1 p.2) else 0) = g (slotL p.1 p.2) := by
    intro p
    simp only [g, slotL, show (0 : ℕ) < l by omega, dite_true]
  simp_rw [hg]
  refine (ENNReal.tsum_comp_le_tsum_of_injective (slotL_injective hld) g).trans ?_
  calc ∑' t, g t ≤ ∑' t : Fin d → Link ℤ, ∑ α : Fin d → LieIdx N,
        (if t ⟨0, by omega⟩ = e then ENNReal.ofReal (Real.exp (ν * tupleDiam t)) *
          ‖F.symC (fun i => (t i, α i))‖ₑ else 0) := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        simp only [g]
        split_ifs
        · exact hG t
        · exact zero_le
    _ = ∑ α : Fin d → LieIdx N, ∑' t : Fin d → Link ℤ,
        (if t ⟨0, by omega⟩ = e then ENNReal.ofReal (Real.exp (ν * tupleDiam t)) *
          ‖F.symC (fun i => (t i, α i))‖ₑ else 0) :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ ∑ _α : Fin d → LieIdx N, ENNReal.ofReal C :=
        Finset.sum_le_sum fun α _ => symC_sum_le F hF _ e α
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The first `l` slots of `slotL` are `es`. -/
theorem slotL_castLE {d l : ℕ} (hld : l ≤ d) (es : Fin l → Link ℤ) (cs : Fin (d - l) → Link ℤ) :
    slotL es cs ∘ Fin.castLE hld = es := by
  funext i
  simp [slotL, i.2]

/-- The sum over the free slots, `es` fixed. -/
theorem slot_sum_fixed_le {d l : ℕ} (hl : 1 ≤ l) (hld : l ≤ d) (F : CKern (Link ℤ) N d) {ν C : ℝ}
    (hF : (CKern.toForm F).wnorm ν ≤ ENNReal.ofReal C) (es : Fin l → Link ℤ)
    (G : (Fin d → Link ℤ) → ℝ≥0∞)
    (hG : ∀ t, G t ≤ ∑ α : Fin d → LieIdx N,
      ENNReal.ofReal (Real.exp (ν * tupleDiam t)) * ‖F.symC (fun i => (t i, α i))‖ₑ) :
    ∑' cs : Fin (d - l) → Link ℤ, G (slotL es cs) ≤
      (Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) * ENNReal.ofReal C := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  refine le_trans ?_ (slot_sum_le hl hld F hF (es ⟨0, by omega⟩) G hG rfl)
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun cs : Fin (d - (j + 1)) → Link ℤ => (es, cs))
    (fun a b h => by simpa using h) _)
  simp

/-- The sum of the absolute values of the summands of `polyDeriv`. -/
theorem sum_terms_le {d l : ℕ} (hl : 1 ≤ l) (hld : l ≤ d) (F : CKern (Link ℤ) N d) {ν C : ℝ}
    (hν : 0 ≤ ν) (hF : (CKern.toForm F).wnorm ν ≤ ENNReal.ofReal C) {B : Link ℤ → Lie N} {M : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ M) (hM : 1 ≤ M) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N}
    (hXs : ∀ i, ‖Xs i‖ ≤ M) :
    ∑' cs : Fin (d - l) → Link ℤ, ‖polyDerivTerm F B es Xs cs‖ₑ ≤
      ENNReal.ofReal (M ^ d) * ((Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) * ENNReal.ofReal C) := by
  refine (ENNReal.tsum_le_tsum fun cs => enorm_polyDerivTerm_le F hB hM es hXs cs).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  refine slot_sum_fixed_le hl hld F hF es (fun t => ∑ α : Fin d → LieIdx N,
    ‖F.symC (fun i => (t i, α i))‖ₑ) fun t => Finset.sum_le_sum fun α _ => ?_
  exact le_mul_of_one_le_left zero_le (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity)))

/-- **The sums of `polyDeriv` converge absolutely** at bounded fields. -/
theorem poly_summable {d l : ℕ} (F : CKern (Link ℤ) N d) {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hF : (CKern.toForm F).wnorm ν ≤ ENNReal.ofReal C) {B : Link ℤ → Lie N} {M : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ M) (hM : 1 ≤ M) (hl : 1 ≤ l) (es : Fin l → Link ℤ) {Xs : Fin l → Lie N}
    (hXs : ∀ i, ‖Xs i‖ ≤ M) : F.PolyDerivSummable B es Xs := by
  unfold CKern.PolyDerivSummable
  by_cases hld : l ≤ d
  · have h := sum_terms_le hl hld F hν hF hB hM es hXs
    have h' : ∑' cs : Fin (d - l) → Link ℤ, ENNReal.ofReal |polyDerivTerm F B es Xs cs| ≤
        ENNReal.ofReal (M ^ d * ((Fintype.card (Fin d → LieIdx N) : ℝ) * C)) := by
      refine le_trans (le_of_eq (tsum_congr fun cs => by rw [← Real.norm_eq_abs, ofReal_norm]))
        (h.trans (le_of_eq ?_))
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]
    exact (YMFlow.Lib.Series.real_of_ennreal_tsum (fun _ => abs_nonneg _) (by positivity) h').1
  · haveI : IsEmpty (Fin (d - l)) := ⟨fun i => by have := i.2; omega⟩
    exact Summable.of_finite

/-- `‖polyDeriv‖ ≤ Σ ‖summands‖`. -/
theorem enorm_polyDeriv_le {d l : ℕ} (F : CKern (Link ℤ) N d) (B : Link ℤ → Lie N)
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    ‖F.polyDeriv B es Xs‖ₑ ≤ ∑' cs : Fin (d - l) → Link ℤ, ‖polyDerivTerm F B es Xs cs‖ₑ := by
  unfold CKern.polyDeriv
  split_ifs
  · rw [enorm_mul]
    refine (mul_le_of_le_one_left zero_le ?_).trans enorm_tsum_le_tsum_enorm
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← ENNReal.ofReal_one]
    have h1 : (1 : ℝ) ≤ ((d - l).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ h1)
  · simp

/-- **The tail** of the derivatives of `B ↦ F[B^d]/d!`. -/
theorem poly_tail {d : ℕ} (F : CKern (Link ℤ) N d) {ν C : ℝ} (hν : 0 < ν)
    (hF : (CKern.toForm F).wnorm ν ≤ ENNReal.ofReal C) {B : Link ℤ → Lie N} {M : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ M) (hM : 1 ≤ M) {D ρ : ℝ} (hD : 0 ≤ D) (e : Link ℤ) {j : ℕ}
    (Xs : Fin (j + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' es : Fin j → Link ℤ,
        (if ρ ≤ (tupleDiam (Fin.cons e es : Fin (j + 1) → Link ℤ) : ℝ) then
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) else 0) *
        ‖F.polyDeriv B (Fin.cons e es) Xs‖ₑ ≤
      ENNReal.ofReal ((2 * D / ν) ^ D * Real.exp (ν / 2) * Real.exp (-(ν / 2 * ρ)) * M ^ d) *
        ((Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) * ENNReal.ofReal C) := by
  classical
  by_cases hld : j + 1 ≤ d
  · set κ := ν / 2 with hκ
    have hκ0 : 0 < κ := by positivity
    set A : ℝ := (D / κ) ^ D * Real.exp κ * Real.exp (-(κ * ρ)) with hA
    have hA' : A = (2 * D / ν) ^ D * Real.exp (ν / 2) * Real.exp (-(ν / 2 * ρ)) := by
      rw [hA, hκ]; congr 3; field_simp
    set G : (Fin d → Link ℤ) → ℝ≥0∞ := fun t => ∑ α : Fin d → LieIdx N,
      ENNReal.ofReal (Real.exp (ν * tupleDiam t)) * ‖F.symC (fun i => (t i, α i))‖ₑ
    have hpt : ∀ (es : Fin j → Link ℤ) (cs : Fin (d - (j + 1)) → Link ℤ),
        (if ρ ≤ (tupleDiam (Fin.cons e es : Fin (j + 1) → Link ℤ) : ℝ) then
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) else 0) *
          ‖polyDerivTerm F B (Fin.cons e es) Xs cs‖ₑ ≤
        ENNReal.ofReal (A * M ^ d) * G (slotL (Fin.cons e es) cs) := by
      intro es cs
      set t := slotL (Fin.cons e es : Fin (j + 1) → Link ℤ) cs
      have hdt : tupleDiam (Fin.cons e es : Fin (j + 1) → Link ℤ) ≤ tupleDiam t := by
        have := tupleDiam_comp_le t (Fin.castLE hld)
        rwa [slotL_castLE] at this
      refine (mul_le_mul' le_rfl (enorm_polyDerivTerm_le F hB hM _ (fun i => (hXs i).trans hM) cs)).trans ?_
      split_ifs with hρd
      · set d1 := tupleDiam (Fin.cons e es : Fin (j + 1) → Link ℤ)
        have hw := far_weight_le (Nat.cast_nonneg d1) hD hκ0 hρd
        have he : Real.exp (2 * κ * d1) ≤ Real.exp (ν * tupleDiam t) :=
          Real.exp_le_exp.2 (by rw [hκ]; have : (d1 : ℝ) ≤ tupleDiam t := by exact_mod_cast hdt
                                nlinarith)
        have hw' : (1 + (d1 : ℝ)) ^ D ≤ A * Real.exp (ν * tupleDiam t) := by
          calc (1 + (d1 : ℝ)) ^ D ≤ (D / κ) ^ D * Real.exp κ * Real.exp (2 * κ * d1) *
                Real.exp (-(κ * ρ)) := hw
            _ ≤ (D / κ) ^ D * Real.exp κ * Real.exp (ν * tupleDiam t) * Real.exp (-(κ * ρ)) := by
                gcongr
            _ = _ := by rw [hA]; ring
        calc ENNReal.ofReal ((1 + (d1 : ℝ)) ^ D) * (ENNReal.ofReal (M ^ d) *
              ∑ α : Fin d → LieIdx N, ‖F.symC (fun i => (t i, α i))‖ₑ)
            ≤ ENNReal.ofReal (A * Real.exp (ν * tupleDiam t)) * (ENNReal.ofReal (M ^ d) *
              ∑ α : Fin d → LieIdx N, ‖F.symC (fun i => (t i, α i))‖ₑ) := by gcongr
          _ = ENNReal.ofReal (A * M ^ d) * G t := by
            simp only [G]
            have hA0 : 0 ≤ A := by positivity
            rw [ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul hA0, mul_assoc, mul_assoc,
              mul_left_comm (ENNReal.ofReal (Real.exp _)), Finset.mul_sum (s := Finset.univ)
              (a := ENNReal.ofReal (Real.exp (ν * tupleDiam t)))]
      · rw [zero_mul]; exact zero_le
    calc _ ≤ ∑' es : Fin j → Link ℤ, ∑' cs : Fin (d - (j + 1)) → Link ℤ,
          ENNReal.ofReal (A * M ^ d) * G (slotL (Fin.cons e es) cs) := by
          refine ENNReal.tsum_le_tsum fun es => ?_
          refine (mul_le_mul' le_rfl (enorm_polyDeriv_le F B _ Xs)).trans ?_
          rw [← ENNReal.tsum_mul_left]
          exact ENNReal.tsum_le_tsum fun cs => hpt es cs
      _ = ENNReal.ofReal (A * M ^ d) * ∑' p : (Fin j → Link ℤ) × (Fin (d - (j + 1)) → Link ℤ),
          G (slotL (Fin.cons e p.1) p.2) := by
          rw [ENNReal.tsum_prod (f := fun a b => G (slotL (Fin.cons e a) b)),
            ← ENNReal.tsum_mul_left]
          exact tsum_congr fun es => ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (A * M ^ d) * ∑' p : (Fin (j + 1) → Link ℤ) × (Fin (d - (j + 1)) → Link ℤ),
          (if p.1 ⟨0, by omega⟩ = e then G (slotL p.1 p.2) else 0) := by
          gcongr
          refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
            (f := fun p : (Fin j → Link ℤ) × (Fin (d - (j + 1)) → Link ℤ) =>
              ((Fin.cons e p.1 : Fin (j + 1) → Link ℤ), p.2))
            (fun a b h => by
              simp only [Prod.mk.injEq] at h
              exact Prod.ext (Fin.cons_right_injective _ h.1) h.2) _)
          refine tsum_congr fun p => ?_
          simp
      _ ≤ ENNReal.ofReal (A * M ^ d) *
          ((Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) * ENNReal.ofReal C) := by
          gcongr
          exact slot_sum_le (by omega) hld F hF e G (fun t => le_rfl) rfl
      _ = _ := by rw [hA']
  · have h0 : ∀ es : Fin j → Link ℤ, F.polyDeriv B (Fin.cons e es) Xs = 0 := fun es => by
      unfold CKern.polyDeriv; rw [if_neg hld]
    simp [h0]

/-- The values in the slots at two fields. -/
theorem norm_derivSlots_sub_le {d l : ℕ} (hl : 1 ≤ l) {B B' : Link ℤ → Lie N} (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) (cs : Fin (d - l) → Link ℤ) {ν ρ δ M' : ℝ} (hν : 0 ≤ ν) (hδ : 0 ≤ δ)
    (hM' : 0 ≤ M')
    (hBB : ∀ c, (ldist (es ⟨0, by omega⟩) c : ℝ) < ρ → ‖B c - B' c‖ ≤ δ)
    (hBM : ∀ c, ‖B c - B' c‖ ≤ M') (i : Fin d) :
    ‖(derivSlots B es Xs cs i).2 - (derivSlots B' es Xs cs i).2‖ ≤
      (δ + M' * Real.exp (-(ν * ρ))) * Real.exp (ν * tupleDiam (slotL es cs)) := by
  have hE : 1 ≤ Real.exp (ν * tupleDiam (slotL es cs)) := Real.one_le_exp (by positivity)
  have hK : 0 ≤ δ + M' * Real.exp (-(ν * ρ)) := by positivity
  unfold derivSlots
  split_ifs with hi
  · simp only [sub_self, norm_zero]; positivity
  · set c := cs ⟨i - l, by omega⟩
    have hc : slotL es cs i = c := by simp [slotL, hi, c]
    have h0 : slotL es cs ⟨0, by omega⟩ = es ⟨0, by omega⟩ := by simp [slotL, show 0 < l by omega]
    have hdist : (ldist (es ⟨0, by omega⟩) c : ℝ) ≤ tupleDiam (slotL es cs) := by
      rw [← h0, ← hc]; exact_mod_cast YMFlow.Lib.Misc.ldist_le_diam _ _ _
    show ‖B c - B' c‖ ≤ _
    by_cases hf : (ldist (es ⟨0, by omega⟩) c : ℝ) < ρ
    · calc ‖B c - B' c‖ ≤ δ := hBB c hf
        _ ≤ δ * Real.exp (ν * tupleDiam (slotL es cs)) := le_mul_of_one_le_right hδ hE
        _ ≤ _ := by gcongr; nlinarith [Real.exp_pos (-(ν * ρ))]
    · replace hf := le_of_not_gt hf
      have h1 : 1 ≤ Real.exp (-(ν * ρ)) * Real.exp (ν * tupleDiam (slotL es cs)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc ‖B c - B' c‖ ≤ M' := hBM c
        _ ≤ M' * (Real.exp (-(ν * ρ)) * Real.exp (ν * tupleDiam (slotL es cs))) :=
          le_mul_of_one_le_right hM' h1
        _ ≤ _ := by
          have : 0 ≤ δ * Real.exp (ν * tupleDiam (slotL es cs)) := by positivity
          nlinarith

/-- A summand of `polyDeriv` at two fields. -/
theorem abs_polyDerivTerm_sub_le {d l : ℕ} (hl : 1 ≤ l) (F : CKern (Link ℤ) N d)
    {B B' : Link ℤ → Lie N} {M : ℝ} (hB : ∀ f, ‖B f‖ ≤ M) (hB' : ∀ f, ‖B' f‖ ≤ M) (hM : 1 ≤ M)
    (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hXs : ∀ i, ‖Xs i‖ ≤ 1)
    (cs : Fin (d - l) → Link ℤ) {ν ρ δ M' : ℝ} (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hM' : 0 ≤ M')
    (hBB : ∀ c, (ldist (es ⟨0, by omega⟩) c : ℝ) < ρ → ‖B c - B' c‖ ≤ δ)
    (hBM : ∀ c, ‖B c - B' c‖ ≤ M') :
    |polyDerivTerm F B es Xs cs - polyDerivTerm F B' es Xs cs| ≤
      M ^ d * d * (δ + M' * Real.exp (-(ν * ρ))) * ∑ α : Fin d → LieIdx N,
        Real.exp (ν * tupleDiam (slotL es cs)) * |F.symC (fun i => (slotL es cs i, α i))| := by
  unfold polyDerivTerm
  simp_rw [derivSlots_fst]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [← mul_sub, abs_mul]
  set E := Real.exp (ν * tupleDiam (slotL es cs))
  set K := δ + M' * Real.exp (-(ν * ρ))
  have hprod := abs_prod_sub_prod_le
    (fun i => inner ℝ (lieBasis N (α i)) (derivSlots B es Xs cs i).2)
    (fun i => inner ℝ (lieBasis N (α i)) (derivSlots B' es Xs cs i).2) hM
    (fun i => (abs_real_inner_le_norm _ _).trans (by
      rw [OrthonormalBasis.norm_eq_one, one_mul]; exact norm_derivSlots_snd_le hB hM es (fun i => (hXs i).trans hM) cs i))
    (fun i => (abs_real_inner_le_norm _ _).trans (by
      rw [OrthonormalBasis.norm_eq_one, one_mul]; exact norm_derivSlots_snd_le hB' hM es (fun i => (hXs i).trans hM) cs i))
  have hsum : ∑ i, |inner ℝ (lieBasis N (α i)) (derivSlots B es Xs cs i).2 -
      inner ℝ (lieBasis N (α i)) (derivSlots B' es Xs cs i).2| ≤ d * (K * E) := by
    calc _ ≤ ∑ _i : Fin d, K * E := Finset.sum_le_sum fun i _ => by
          rw [← inner_sub_right]
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [OrthonormalBasis.norm_eq_one, one_mul]
          exact norm_derivSlots_sub_le hl es Xs cs hν hδ hM' hBB hBM i
      _ = _ := by simp
  have hM0 : 0 ≤ M ^ d := by positivity
  calc |F.symC (fun i => (slotL es cs i, α i))| *
        |∏ i, inner ℝ (lieBasis N (α i)) (derivSlots B es Xs cs i).2 -
          ∏ i, inner ℝ (lieBasis N (α i)) (derivSlots B' es Xs cs i).2|
      ≤ |F.symC (fun i => (slotL es cs i, α i))| * (M ^ d * (d * (K * E))) :=
        mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_left hsum hM0)) (abs_nonneg _)
    _ = _ := by ring

/-- **The Lipschitz bound** of the derivatives of `B ↦ F[B^d]/d!`. -/
theorem poly_lip {d l : ℕ} (hl : 1 ≤ l) (F : CKern (Link ℤ) N d) {ν C : ℝ} (hν : 0 ≤ ν)
    (hC : 0 ≤ C) (hF : (CKern.toForm F).wnorm ν ≤ ENNReal.ofReal C) {B B' : Link ℤ → Lie N}
    {M : ℝ} (hB : ∀ f, ‖B f‖ ≤ M) (hB' : ∀ f, ‖B' f‖ ≤ M) (hM : 1 ≤ M)
    (es : Fin l → Link ℤ) {Xs : Fin l → Lie N} (hXs : ∀ i, ‖Xs i‖ ≤ 1) {ρ δ M' : ℝ}
    (hδ : 0 ≤ δ) (hM' : 0 ≤ M')
    (hBB : ∀ c, (ldist (es ⟨0, by omega⟩) c : ℝ) < ρ → ‖B c - B' c‖ ≤ δ)
    (hBM : ∀ c, ‖B c - B' c‖ ≤ M') :
    ‖F.polyDeriv B es Xs - F.polyDeriv B' es Xs‖ₑ ≤
      ENNReal.ofReal (M ^ d * d * (δ + M' * Real.exp (-(ν * ρ)))) *
        ((Fintype.card (Fin d → LieIdx N) : ℝ≥0∞) * ENNReal.ofReal C) := by
  classical
  by_cases hld : l ≤ d
  · have s1 := (poly_summable F hν hC hF hB hM hl es (fun i => (hXs i).trans hM)).of_abs
    have s2 := (poly_summable F hν hC hF hB' hM hl es (fun i => (hXs i).trans hM)).of_abs
    have e1 : F.polyDeriv B es Xs - F.polyDeriv B' es Xs = ((d - l).factorial : ℝ)⁻¹ *
        ∑' cs, (polyDerivTerm F B es Xs cs - polyDerivTerm F B' es Xs cs) := by
      unfold CKern.polyDeriv
      rw [if_pos hld, if_pos hld, ← mul_sub, s1.tsum_sub s2]
    rw [e1, enorm_mul]
    refine (mul_le_of_le_one_left zero_le ?_).trans (enorm_tsum_le_tsum_enorm.trans ?_)
    · rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_one]
      have h1 : (1 : ℝ) ≤ ((d - l).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ h1)
    set K := M ^ d * d * (δ + M' * Real.exp (-(ν * ρ))) with hK
    have hK0 : 0 ≤ K := by positivity
    set G : (Fin d → Link ℤ) → ℝ≥0∞ := fun t => ∑ α : Fin d → LieIdx N,
      ENNReal.ofReal (Real.exp (ν * tupleDiam t)) * ‖F.symC (fun i => (t i, α i))‖ₑ
    have hpt : ∀ cs, ‖polyDerivTerm F B es Xs cs - polyDerivTerm F B' es Xs cs‖ₑ ≤
        ENNReal.ofReal K * G (slotL es cs) := by
      intro cs
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine (ENNReal.ofReal_le_ofReal (abs_polyDerivTerm_sub_le hl F hB hB' hM es hXs cs hν hδ
        hM' hBB hBM)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm, Real.norm_eq_abs]
    refine (ENNReal.tsum_le_tsum hpt).trans ?_
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact slot_sum_fixed_le hl hld F hF es G fun t => le_rfl
  · have h0 : ∀ B'' : Link ℤ → Lie N, F.polyDeriv B'' es Xs = 0 := fun B'' => by
      unfold CKern.polyDeriv; rw [if_neg hld]
    simp [h0]

end YMFlow.M2.Proofs.Comparison
