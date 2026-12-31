module

public import SigmaModel.Statements.Count.NearParts
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Perturbation of the retained joined cover (L7080–L7092). -/

public section

namespace SigmaModel.CountRawKept

open Bg.Polymer
open scoped ENNReal

/-- The finite-product bound used for joined covers. The induction adapts the product
estimate in the repository's Count/TerminalCover/Proof.lean. -/
theorem product_value_difference {ι : Type*} (s : Finset ι) {f g : ι → ℂ}
    {B τ : ℝ} (hB : 1 ≤ B) (hτ : 0 ≤ τ)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ B) (hg : ∀ x ∈ s, ‖g x‖ ≤ B)
    (hd : ∀ x ∈ s, ‖f x - g x‖ ≤ τ) :
    ‖(∏ x ∈ s, f x) - ∏ x ∈ s, g x‖ ≤ s.card * B ^ s.card * τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' x hx := hf x (Finset.mem_insert_of_mem hx)
    have hg' x hx := hg x (Finset.mem_insert_of_mem hx)
    have hd' x hx := hd x (Finset.mem_insert_of_mem hx)
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    let p := ∏ x ∈ s, f x
    let q := ∏ x ∈ s, g x
    change ‖f a * p - g a * q‖ ≤ (s.card + 1) * B ^ (s.card + 1) * τ
    have hq : ‖q‖ ≤ B ^ s.card := by
      rw [show q = ∏ x ∈ s, g x from rfl, norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hg'
    rw [show f a * p - g a * q = f a * (p - q) + (f a - g a) * q by ring]
    calc
      _ ≤ ‖f a‖ * ‖p - q‖ + ‖f a - g a‖ * ‖q‖ := by
        simpa only [norm_mul] using norm_add_le (f a * (p - q)) ((f a - g a) * q)
      _ ≤ B * (s.card * B ^ s.card * τ) + τ * B ^ s.card :=
        add_le_add (mul_le_mul (hf a (Finset.mem_insert_self ..)) (ih hf' hg' hd')
          (norm_nonneg _) (by linarith))
          (mul_le_mul (hd a (Finset.mem_insert_self ..)) hq (norm_nonneg _) hτ)
      _ ≤ B * (s.card * B ^ s.card * τ) + τ * (B ^ s.card * B) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (show 0 ≤ B ^ s.card by positivity) hB) hτ)
      _ = _ := by rw [pow_succ]; ring

/-- The exponentials in a joined correction are uniformly Lipschitz on bounded disks. -/
theorem correction_exp_difference {x y : ℂ} {B : ℝ}
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(Complex.exp x - 1) - (Complex.exp y - 1)‖ ≤
      Real.exp (2 * B) * Real.exp B * ‖x - y‖ := by
  rw [sub_sub_sub_cancel_right]
  have hxy : ‖x - y‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith)
  have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp (x - y) 1
  simp at ht
  have he : Complex.exp x - Complex.exp y =
      (Complex.exp (x - y) - 1) * Complex.exp y := by
    rw [sub_mul, one_mul, ← Complex.exp_add, sub_add_cancel]
  rw [he, norm_mul]
  calc
    _ ≤ (‖x - y‖ * Real.exp (2 * B)) * Real.exp B := by
      apply mul_le_mul
      · exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) (norm_nonneg _))
      · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hy)
      · positivity
      · positivity
    _ = _ := by ring

variable {n : ℕ} {G Λ : Type} [AddCommGroup G]

/-- The joined summand has a uniform difference bound when the member and correction
factors do, keeping the geometric tests fixed. -/
theorem coverSummand_near (S : Selections ℂ n G Λ) (T : Periods G) (u : ℝ)
    (w : Finset Λ → Config G n → ℂ) (P : Finset G) (J : Finset (EdgeOf G))
    (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) (q : Config G n)
    (B τ : ℝ) (hB : 1 ≤ B) (hτ : 0 ≤ τ)
    (hf : ∀ l ∈ D.toLeft, ‖S.corr T u l q‖ ≤ B ∧
      ‖({S with weight := w} : Selections ℂ n G Λ).corr T u l q‖ ≤ B ∧
      ‖S.corr T u l q - ({S with weight := w} : Selections ℂ n G Λ).corr T u l q‖ ≤ τ)
    (hg : ∀ C ∈ D.toRight, ‖S.member T u C q‖ ≤ B ∧
      ‖({S with weight := w} : Selections ℂ n G Λ).member T u C q‖ ≤ B ∧
      ‖S.member T u C q - ({S with weight := w} : Selections ℂ n G Λ).member T u C q‖ ≤ τ) :
    ‖S.coverSummand T u P J D q -
      ({S with weight := w} : Selections ℂ n G Λ).coverSummand T u P J D q‖ ≤
      D.card * B ^ D.card * τ := by
  classical
  let S' := {S with weight := w}
  change ‖S.coverSummand T u P J D q - S'.coverSummand T u P J D q‖ ≤ _
  by_cases h : S.IsJoined D ∧ Bg.Polymer.supportUnion S.joinSupp D = P ∧
    D.toRight.biUnion S.outsOf = J
  · have h' : S'.IsJoined D ∧ Bg.Polymer.supportUnion S'.joinSupp D = P ∧
        D.toRight.biUnion S'.outsOf = J := h
    unfold Selections.coverSummand
    rw [ite_eq_left h, ite_eq_left h']
    let f := Sum.elim (fun l => S.corr T u l q) (fun C => S.member T u C q)
    let g := Sum.elim (fun l => S'.corr T u l q) (fun C => S'.member T u C q)
    have hb (x : Selections.CorrKey G ⊕ Finset Λ) (hx : x ∈ D) :
        ‖f x‖ ≤ B ∧ ‖g x‖ ≤ B ∧ ‖f x - g x‖ ≤ τ := by
      cases x with
      | inl l => exact hf l (by simpa using hx)
      | inr C => exact hg C (by simpa using hx)
    exact product_value_difference D hB hτ
      (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2.1) (fun x hx => (hb x hx).2.2)
  · have h' : ¬ (S'.IsJoined D ∧ Bg.Polymer.supportUnion S'.joinSupp D = P ∧
        D.toRight.biUnion S'.outsOf = J) := h
    unfold Selections.coverSummand
    rw [ite_eq_right h, ite_eq_right h', sub_self, norm_zero]
    positivity

/-- The anchored smooth norm controls each value on its short-graph region. -/
theorem smoothNorm_value {T : Periods G} {r M : ℕ} {u p : ℝ}
    (F : TermFamily ℂ n G) (hu : 0 < u) (hp : 0 ≤ p)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
    (hq : T.Short u E q) :
    ENNReal.ofReal ‖F o P E q‖ ≤ CountRemainder.smoothNorm T r M u p F := by
  have hj : ENNReal.ofReal ‖F o P E q‖ ≤ CountRemainder.jet T r u o E (F o P E) := by
    apply le_iInf
    intro N
    exact ENNReal.ofReal_le_ofReal (Tools.jetLe_value N.property hu q
      (fun e he => (hq e he).trans_lt (by linarith)))
  have hw : 1 ≤ ENNReal.ofReal (Real.exp (p * T.load M P)) := by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity :
      0 ≤ p * T.load M P))
  refine hj.trans ((le_mul_of_one_le_left bot_le hw).trans ?_)
  exact (ENNReal.le_tsum (P, E)).trans
    (le_iSup (fun o => ∑' k : Finset G × Finset (EdgeOf G),
      ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
        CountRemainder.jet T r u o k.2 (F o k.1 k.2)) o)

/-- A correction is an exponential of a finite sum of full background coefficients.
Their common bound and the short-graph value comparison control the correction. -/
theorem corr_near (S : Selections ℂ n G Λ) (T : Periods G) (u : ℝ)
    (w : Finset Λ → Config G n → ℂ) (l : Selections.CorrKey G)
    (B C τ : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hc : (l.1.card : ℝ) ≤ C)
    (h : ∀ o ∈ l.1, ∀ q, T.Short u l.2 q →
      ‖S.smoothOut T u o l.1 l.2 q‖ ≤ B ∧
      ‖({S with weight := w} : Selections ℂ n G Λ).smoothOut T u o l.1 l.2 q‖ ≤ B ∧
      ‖S.smoothOut T u o l.1 l.2 q -
        ({S with weight := w} : Selections ℂ n G Λ).smoothOut T u o l.1 l.2 q‖ ≤ τ)
    (q : Config G n) :
    ‖S.corr T u l q‖ ≤ Real.exp (C * B) + 1 ∧
    ‖({S with weight := w} : Selections ℂ n G Λ).corr T u l q‖ ≤ Real.exp (C * B) + 1 ∧
    ‖S.corr T u l q - ({S with weight := w} : Selections ℂ n G Λ).corr T u l q‖ ≤
      Real.exp (2 * (C * B)) * Real.exp (C * B) * C * τ := by
  classical
  let S' := {S with weight := w}
  by_cases hq : T.Short u l.2 q
  · let x := ∑ o ∈ l.1, S.smoothOut T u o l.1 l.2 q
    let y := ∑ o ∈ l.1, S'.smoothOut T u o l.1 l.2 q
    have hx : ‖x‖ ≤ C * B := by
      calc
        _ ≤ ∑ o ∈ l.1, ‖S.smoothOut T u o l.1 l.2 q‖ := norm_sum_le _ _
        _ ≤ ∑ _o ∈ l.1, B := Finset.sum_le_sum fun o ho => (h o ho q hq).1
        _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right hc hB
    have hy : ‖y‖ ≤ C * B := by
      calc
        _ ≤ ∑ o ∈ l.1, ‖S'.smoothOut T u o l.1 l.2 q‖ := norm_sum_le _ _
        _ ≤ ∑ _o ∈ l.1, B := Finset.sum_le_sum fun o ho => (h o ho q hq).2.1
        _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right hc hB
    have hd : ‖x - y‖ ≤ C * τ := by
      dsimp [x, y]
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ o ∈ l.1, ‖S.smoothOut T u o l.1 l.2 q - S'.smoothOut T u o l.1 l.2 q‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _o ∈ l.1, τ := Finset.sum_le_sum fun o ho => (h o ho q hq).2.2
        _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right hc hτ
    have he : S.corr T u l q = Complex.exp x - 1 := by
      rw [Selections.corr, ite_eq_left hq, ← Complex.exp_eq_exp_ℂ]
    have he' : S'.corr T u l q = Complex.exp y - 1 := by
      rw [Selections.corr, ite_eq_left hq, ← Complex.exp_eq_exp_ℂ]
    change ‖S.corr T u l q‖ ≤ _ ∧ ‖S'.corr T u l q‖ ≤ _ ∧
      ‖S.corr T u l q - S'.corr T u l q‖ ≤ _
    rw [he, he']
    refine ⟨?_, ?_, ?_⟩
    · exact (norm_sub_le _ _).trans (by
        rw [norm_one]; exact add_le_add_left
          ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hx)) _)
    · exact (norm_sub_le _ _).trans (by
        rw [norm_one]; exact add_le_add_left
          ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hy)) _)
    · calc
        _ ≤ Real.exp (2 * (C * B)) * Real.exp (C * B) * (C * τ) :=
          (correction_exp_difference hx hy).trans
            (mul_le_mul_of_nonneg_left hd (by positivity))
        _ = _ := by ring
  · change ‖S.corr T u l q‖ ≤ _ ∧ ‖S'.corr T u l q‖ ≤ _ ∧
      ‖S.corr T u l q - S'.corr T u l q‖ ≤ _
    simp only [Selections.corr, ite_eq_right hq, NormedSpace.exp_zero, sub_self, norm_zero]
    exact ⟨by positivity, by positivity, by positivity⟩

/-- A cover summand has finite support in its correction and member keys. -/
theorem coverSummand_zero_outside (S : Selections ℂ n G Λ) (T : Periods G) (u : ℝ)
    (hS : S.IsLocal T u) (P : Finset G) (J : Finset (EdgeOf G))
    (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) (q : Config G n)
    (hc : ∃ l ∈ D.toLeft, ¬ T.sites l.2 ⊆ l.1) :
    S.coverSummand T u P J D q = 0 := by
  classical
  obtain ⟨l, hl, hbad⟩ := hc
  have hz (o : G) : S.smoothOut T u o l.1 l.2 q = 0 := by
    unfold Selections.smoothOut Selections.smoothPart
    have hz' (c : Tuple (Finset Λ)) :
        S.smoothSummand T (fun _ => True) o l.1 l.2 c q = 0 := by
      by_cases h : (∀ i, S.IsBase (c.2 i)) ∧ True ∧ S.tupleSupp c = l.1 ∧
          S.tupleGraphOf T c = l.2
      · exact (hbad (by rw [← h.2.2.1, ← h.2.2.2, LogSmooth.sites_tuple hS])).elim
      · rw [Selections.smoothSummand, ite_eq_right h]
    simp [hz']
  have hcorr : S.corr T u l q = 0 := by
    unfold Selections.corr
    simp [hz]
  unfold Selections.coverSummand
  split
  · apply Finset.prod_eq_zero (i := Sum.inl l)
    · simpa using hl
    · exact hcorr
  · rfl

/-- Full raw smooth distance bounds every background coefficient used by a correction. -/
theorem raw_smooth_values {G' : Type} [AddCommGroup G']
    (X Y : StepData) (U : Periods G) (U' : Periods G') (a : CountRemainder n G)
    (s : StepScales n) (i : ℕ) (p τ : ℝ)
    (hp : 0 ≤ p) (hτ : 0 ≤ τ) (hδ : 0 < s.δ (i + 1)) (hu : 0 < s.u (i + 1))
    (hX : X.u' = s.u (i + 1))
    (h : ((countRawLists X U U' a - countRawLists Y U U' a).part false).atLevel
      U' s (i + 1) 7 p ≤ ENNReal.ofReal (τ / s.δ (i + 1))) :
    (∀ o P E q, Periods.plane.Short X.u' E q →
      ‖(X.onPlane a.bulk).smoothOut o P E q -
        (Y.onPlane a.bulk).smoothOut o P E q‖ ≤ τ) ∧
    (∀ o P E q, U'.Short X.u' E q →
      ‖(X.onTorus U U' a.smooth a.cover).smoothOut o P E q -
        (Y.onTorus U U' a.smooth a.cover).smoothOut o P E q‖ ≤ τ) := by
  let d := (countRawLists X U U' a - countRawLists Y U U' a).part false
  have hh : max (CountRemainder.smoothNorm Periods.plane 7 (s.M (i + 1))
      (s.u (i + 1)) p d.bulkSmooth)
      (max (CountRemainder.smoothNorm U' 7 (s.M (i + 1)) (s.u (i + 1)) p d.foldedSmooth)
        (CountRemainder.smoothNorm U' 7 (s.M (i + 1)) (s.u (i + 1)) p d.periodSmooth)) ≤
      ENNReal.ofReal τ := by
    have hh := (le_max_left _ _).trans h
    change _ / ENNReal.ofReal (s.δ (i + 1)) ≤ ENNReal.ofReal (τ / s.δ (i + 1)) at hh
    have hh' := (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
      ENNReal.ofReal_ne_top).mp hh
    rw [← ENNReal.ofReal_mul (div_nonneg hτ hδ.le), div_mul_cancel₀ _ hδ.ne'] at hh'
    exact hh'
  refine ⟨?_, ?_⟩
  · intro o P E q hq
    rw [hX] at hq
    have hval := smoothNorm_value (r := 7) (M := s.M (i + 1)) d.bulkSmooth hu hp o P E q hq
    have hval' := hval.trans ((le_max_left _ _).trans hh)
    apply (ENNReal.ofReal_le_ofReal_iff hτ).mp
    exact hval'
  · intro o P E q hq
    rw [hX] at hq
    have hval := smoothNorm_value (r := 7) (M := s.M (i + 1)) d.periodSmooth hu hp o P E q hq
    have hval' := hval.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh))
    apply (ENNReal.ofReal_le_ofReal_iff hτ).mp
    exact hval'

end SigmaModel.CountRawKept
