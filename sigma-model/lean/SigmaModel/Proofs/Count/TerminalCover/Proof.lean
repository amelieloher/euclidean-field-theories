module

public import SigmaModel.Statements.Count.TerminalIntegrands

/-! Terminal comparisons, `CountTerminalSmooth` and `CountTerminalCover` (L7104–L7107).
The period is fixed before the comparison constant is chosen. -/

public section

open scoped ENNReal

namespace SigmaModel

namespace TerminalCover

variable {n : ℕ} {G : Type} [AddCommGroup G] (U : Periods G)

private theorem jet_value {r : ℕ} {u N : ℝ} {o : G} {X : Finset (EdgeOf G)}
    {f : Config G n → ℂ} (h : U.JetLe r u o X f N) (hu : 0 < u)
    (q : Config G n) (hq : U.Short u X q) : ‖f q‖ ≤ N := by
  obtain ⟨a, ha, hb⟩ := h
  have hshort : ∀ e ∈ X, ‖U.diff q e‖ < 4 * u :=
    fun e he => (hq e he).trans_lt (by linarith)
  have hzero (m : ℕ) (hm : m ≤ r) := hb m hm q hshort (fun _ _ => (0 : Skew n)) (by
    intro j x v
    simp [show 0 ≤ u * (1 + (U.graphDist x o : ℝ)) ^ 8 * ‖v‖ by positivity])
  have hnonneg (m : ℕ) (hm : m ∈ Finset.range (r + 1)) : 0 ≤ a m :=
    (norm_nonneg _).trans (hzero m (by simpa using hm))
  have h0 := hzero 0 (Nat.zero_le r)
  rw [iteratedFDeriv_zero_apply] at h0
  have hrot : rotateSpins (fun (_ : Fin 0) (_ : G) => (0 : Skew n)) 0 q = q := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  change ‖f (rotateSpins (fun (_ : Fin 0) (_ : G) => (0 : Skew n)) 0 q)‖ ≤ a 0 at h0
  rw [hrot] at h0
  exact h0.trans ((Finset.single_le_sum hnonneg (by simp)).trans ha)


private theorem smooth_regular_value {r M : ℕ} {u s A : ℝ} {F : TermFamily ℂ n G}
    (hF : F.IsRegular U r M u s A) (hu : 0 < u) (hs : 0 ≤ s)
    (o : G) (P : Finset G) (X : Finset (EdgeOf G)) (q : Config G n)
    (hq : U.Short u X q) : ‖F o P X q‖ ≤ A := by
  obtain ⟨N, hN, hsum⟩ := hF.bound
  have hv := jet_value U (hN o P X) hu q hq
  have h₁ : 1 ≤ Real.exp (s * U.load M P) := Real.one_le_exp (by positivity)
  have h₂ := hsum o {(P, X)}
  simp only [Finset.sum_singleton] at h₂
  exact hv.trans ((le_mul_of_one_le_left ((norm_nonneg _).trans hv) h₁).trans h₂)


private theorem smooth_norm_value {r M : ℕ} {u s : ℝ} (F : TermFamily ℂ n G)
    (hu : 0 < u) (hs : 0 ≤ s) (o : G) (P : Finset G) (X : Finset (EdgeOf G))
    (q : Config G n) (hq : U.Short u X q) :
    ENNReal.ofReal ‖F o P X q‖ ≤ CountRemainder.smoothNorm U r M u s F := by
  have hj : ENNReal.ofReal ‖F o P X q‖ ≤ CountRemainder.jet U r u o X (F o P X) := by
    apply le_iInf
    intro N
    exact ENNReal.ofReal_le_ofReal (jet_value U N.property hu q hq)
  have hw : 1 ≤ ENNReal.ofReal (Real.exp (s * U.load M P)) := by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity :
      0 ≤ s * U.load M P))
  refine hj.trans ((le_mul_of_one_le_left bot_le hw).trans ?_)
  exact (ENNReal.le_tsum (P, X)).trans
    (le_iSup (fun o => ∑' p : Finset G × Finset (EdgeOf G),
      ENNReal.ofReal (Real.exp (s * U.load M p.1)) *
        CountRemainder.jet U r u o p.2 (F o p.1 p.2)) o)


private theorem value_of_normalized_bound {v A : ℝ} {x D : ℝ≥0∞}
    (hA : 0 < A) (hD : D < ∞) (hv : ENNReal.ofReal v ≤ x)
    (hx : x / ENNReal.ofReal A ≤ D) : v ≤ D.toReal * A := by
  have h := hv.trans ((ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp hx)
  rw [← ENNReal.ofReal_toReal hD.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h


private theorem smooth_difference_value {M : ℕ} {u δ ω : ℝ} (e e' : CountRemainder n G)
    (hu : 0 < u) (hδ : 0 < δ) (hfin : (e - e').norm U 7 M u 32 δ ω < ∞)
    (o : G) (P : Finset G) (X : Finset (EdgeOf G)) (q : Config G n)
    (hq : U.Short u X q) :
    ‖e.smooth o P X q - e'.smooth o P X q‖ ≤
      2 * ((e - e').norm U 7 M u 32 δ ω).toReal * δ := by
  let D := (e - e').norm U 7 M u 32 δ ω
  have hf : ‖(e - e').foldedSmooth o P X q‖ ≤ D.toReal * δ := by
    apply value_of_normalized_bound hδ hfin
      (smooth_norm_value (r := 7) (M := M) U (e - e').foldedSmooth hu
        (by norm_num : (0 : ℝ) ≤ 32) o P X q hq)
    unfold CountRemainder.norm
    exact (ENNReal.div_le_div_right
      ((le_max_left _ _).trans (le_max_right _ _)) _).trans (le_max_left _ _)
  have hp : ‖(e - e').periodSmooth o P X q‖ ≤ D.toReal * δ := by
    apply value_of_normalized_bound hδ hfin
      (smooth_norm_value (r := 7) (M := M) U (e - e').periodSmooth hu
        (by norm_num : (0 : ℝ) ≤ 32) o P X q hq)
    unfold CountRemainder.norm
    exact (ENNReal.div_le_div_right
      ((le_max_right _ _).trans (le_max_right _ _)) _).trans (le_max_left _ _)
  change ‖e.foldedSmooth o P X q - e'.foldedSmooth o P X q‖ ≤ _ at hf
  change ‖e.periodSmooth o P X q - e'.periodSmooth o P X q‖ ≤ _ at hp
  change ‖(e.foldedSmooth o P X q + e.periodSmooth o P X q) -
    (e'.foldedSmooth o P X q + e'.periodSmooth o P X q)‖ ≤ _
  rw [show (e.foldedSmooth o P X q + e.periodSmooth o P X q) -
    (e'.foldedSmooth o P X q + e'.periodSmooth o P X q) =
    (e.foldedSmooth o P X q - e'.foldedSmooth o P X q) +
      (e.periodSmooth o P X q - e'.periodSmooth o P X q) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hf hp).trans_eq (by ring))


private noncomputable def maskedSum [Fintype G] (u : ℝ) (F : TermFamily ℂ n G)
    (q : Config G n) : ℂ :=
  open Classical in
  ∑ o, ∑ P, ∑ X, if U.Short u X q then F o P X q else 0

private theorem masked_sum_bound [Fintype G] {u A : ℝ} (F : TermFamily ℂ n G)
    (q : Config G n) (hA : 0 ≤ A)
    (h : ∀ o P X, U.Short u X q → ‖F o P X q‖ ≤ A) :
    ‖maskedSum U u F q‖ ≤
      (Fintype.card G : ℝ) * Fintype.card (Finset G) *
        Fintype.card (Finset (EdgeOf G)) * A := by
  classical
  unfold maskedSum
  calc
    _ ≤ ∑ o : G, ∑ P : Finset G, ∑ X : Finset (EdgeOf G), A := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      split_ifs with hX
      · exact h o P X hX
      · simpa using hA
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


private theorem masked_sum_sub [Fintype G] (u : ℝ) (F F' : TermFamily ℂ n G)
    (q : Config G n) :
    maskedSum U u F q - maskedSum U u F' q = maskedSum U u (F - F') q := by
  classical
  simp only [maskedSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro X _
  split_ifs <;> simp


private theorem complex_exp_difference {x y : ℂ} {A : ℝ} (hx : ‖x‖ ≤ A)
    (hy : ‖y‖ ≤ A) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp (2 * A) * Real.exp A * ‖x - y‖ := by
  have hxy : ‖x - y‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith)
  have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp (x - y) 1
  simp at ht
  have he : Complex.exp x - Complex.exp y =
      (Complex.exp (x - y) - 1) * Complex.exp y := by
    rw [sub_mul, one_mul, ← Complex.exp_add, sub_add_cancel]
  rw [he, norm_mul]
  calc
    _ ≤ (‖x - y‖ * Real.exp (2 * A)) * Real.exp A := by
      apply mul_le_mul
      · exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) (norm_nonneg _))
      · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hy)
      · positivity
      · positivity
    _ = _ := by ring


private theorem exp_comparison {x y : ℂ} {A C D t : ℝ}
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hxy : ‖x - y‖ ≤ C * D)
    (hD : 0 ≤ D) (ht : 0 ≤ t) :
    let K := max (Real.exp A) (Real.exp (2 * A) * Real.exp A * C)
    ‖Complex.exp (-x)‖ ≤ K ∧ ‖Complex.exp (-y)‖ ≤ K ∧
      ‖Complex.exp (-x) - Complex.exp (-y)‖ ≤ K * (D + t) := by
  dsimp only
  let K := max (Real.exp A) (Real.exp (2 * A) * Real.exp A * C)
  have hK : 0 ≤ K := (Real.exp_pos A).le.trans (le_max_left _ _)
  change _ ≤ K ∧ _ ≤ K ∧ _ ≤ K * (D + t)
  refine ⟨?_, ?_, ?_⟩
  · exact (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.mpr (by simpa using hx)).trans (le_max_left _ _))
  · exact (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.mpr (by simpa using hy)).trans (le_max_left _ _))
  · have hz := complex_exp_difference (x := -x) (y := -y) (A := A)
      (by simpa using hx) (by simpa using hy)
    rw [neg_sub_neg, norm_sub_rev y x] at hz
    calc
      _ ≤ Real.exp (2 * A) * Real.exp A * ‖x - y‖ := hz
      _ ≤ Real.exp (2 * A) * Real.exp A * (C * D) :=
        mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = (Real.exp (2 * A) * Real.exp A * C) * D := by ring
      _ ≤ K * (D + t) := mul_le_mul (le_max_right _ _) (by linarith) hD hK


private theorem cover_support_nonempty {M : ℕ} {u s A : ℝ} {F : WeightFamily ℂ n G}
    (hF : F.IsRegular U M u s A) {P : Finset G} {J : Finset (EdgeOf G)}
    {q : Config G n} (h : F P J q ≠ 0) : P.Nonempty := by
  obtain ⟨hJ, hsub, _, _⟩ := hF.active P J q h
  obtain ⟨e, he⟩ := hJ
  classical
  exact ⟨e.1, hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))⟩


private theorem cover_regular_value {M : ℕ} {u s A : ℝ} {F : WeightFamily ℂ n G}
    (hF : F.IsRegular U M u s A) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n) : ‖F P J q‖ ≤ A := by
  by_cases h : F P J q = 0
  · simpa [h] using hA
  obtain ⟨x, hx⟩ := cover_support_nonempty U hF h
  obtain ⟨N, hN, hsum⟩ := hF.bound
  have h₁ : 1 ≤ Real.exp (s * U.load M P) := Real.one_le_exp (by positivity)
  have h₂ := hsum x {(P, J)} (by simpa using hx)
  simp only [Finset.sum_singleton] at h₂
  exact (hN P J q).trans
    ((le_mul_of_one_le_left ((norm_nonneg _).trans (hN P J q)) h₁).trans h₂)


private theorem cover_norm_value {M : ℕ} {s : ℝ} (F : WeightFamily ℂ n G)
    (hs : 0 ≤ s) (P : Finset G) (J : Finset (EdgeOf G))
    (q : Config G n) (hP : P.Nonempty) :
    ENNReal.ofReal ‖F P J q‖ ≤ CountRemainder.coverNorm U M s F := by
  classical
  obtain ⟨x, hx⟩ := hP
  rw [ofReal_norm]
  have hw : 1 ≤ ENNReal.ofReal (Real.exp (s * U.load M P)) := by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity :
      0 ≤ s * U.load M P))
  calc
    _ ≤ ⨆ q, ‖F P J q‖ₑ := le_iSup _ q
    _ ≤ ENNReal.ofReal (Real.exp (s * U.load M P)) * (⨆ q, ‖F P J q‖ₑ) :=
      le_mul_of_one_le_left bot_le hw
    _ ≤ CountRemainder.coverNorm U M s F := by
      unfold CountRemainder.coverNorm
      apply le_trans _ (le_iSup _ x)
      have h := ENNReal.le_tsum (f := fun p : Finset G × Finset (EdgeOf G) =>
        if x ∈ p.1 then
          ENNReal.ofReal (Real.exp (s * U.load M p.1)) * (⨆ q, ‖F p.1 p.2 q‖ₑ)
        else 0) (P, J)
      simpa [hx] using h


private theorem cover_difference_value {M : ℕ} {u δ ω : ℝ} (e e' : CountRemainder n G)
    (hω : 0 < ω) (hfin : (e - e').norm U 7 M u 32 δ ω < ∞)
    (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n) (hP : P.Nonempty) :
    ‖e.cover P J q - e'.cover P J q‖ ≤
      2 * ((e - e').norm U 7 M u 32 δ ω).toReal * ω := by
  let D := (e - e').norm U 7 M u 32 δ ω
  have hf : ‖(e - e').foldedCover P J q‖ ≤ D.toReal * ω := by
    apply value_of_normalized_bound hω hfin
      (cover_norm_value (M := M) U (e - e').foldedCover
        (by norm_num : (0 : ℝ) ≤ 32) P J q hP)
    unfold CountRemainder.norm
    exact (ENNReal.div_le_div_right
      ((le_max_left _ _).trans (le_max_right _ _)) _).trans (le_max_right _ _)
  have hp : ‖(e - e').periodCover P J q‖ ≤ D.toReal * ω := by
    apply value_of_normalized_bound hω hfin
      (cover_norm_value (M := M) U (e - e').periodCover
        (by norm_num : (0 : ℝ) ≤ 32) P J q hP)
    unfold CountRemainder.norm
    exact (ENNReal.div_le_div_right
      ((le_max_right _ _).trans (le_max_right _ _)) _).trans (le_max_right _ _)
  change ‖e.foldedCover P J q - e'.foldedCover P J q‖ ≤ _ at hf
  change ‖e.periodCover P J q - e'.periodCover P J q‖ ≤ _ at hp
  change ‖(e.foldedCover P J q + e.periodCover P J q) -
    (e'.foldedCover P J q + e'.periodCover P J q)‖ ≤ _
  rw [show (e.foldedCover P J q + e.periodCover P J q) -
    (e'.foldedCover P J q + e'.periodCover P J q) =
    (e.foldedCover P J q - e'.foldedCover P J q) +
      (e.periodCover P J q - e'.periodCover P J q) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hf hp).trans_eq (by ring))


private theorem product_value {ι : Type*} (S : Finset ι) {f : ι → ℂ} {L : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ L) : ‖∏ x ∈ S, f x‖ ≤ L ^ S.card := by
  rw [norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun x _ => hf x)


private theorem product_difference {ι : Type*} (S : Finset ι) {f g : ι → ℂ} {L E : ℝ}
    (hL : 1 ≤ L) (hE : 0 ≤ E) (hf : ∀ x, ‖f x‖ ≤ L) (hg : ∀ x, ‖g x‖ ≤ L)
    (hfg : ∀ x, ‖f x - g x‖ ≤ E) :
    ‖(∏ x ∈ S, f x) - ∏ x ∈ S, g x‖ ≤ S.card * L ^ S.card * E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    let p := ∏ x ∈ S, f x
    let q := ∏ x ∈ S, g x
    change ‖f a * p - g a * q‖ ≤ (S.card + 1) * L ^ (S.card + 1) * E
    rw [show f a * p - g a * q = f a * (p - q) + (f a - g a) * q by ring]
    calc
      _ ≤ ‖f a‖ * ‖p - q‖ + ‖f a - g a‖ * ‖q‖ := by
        simpa only [norm_mul] using norm_add_le (f a * (p - q)) ((f a - g a) * q)
      _ ≤ L * (S.card * L ^ S.card * E) + E * L ^ S.card :=
        add_le_add (mul_le_mul (hf a) ih (norm_nonneg _) (by linarith))
          (mul_le_mul (hfg a) (product_value S hg) (norm_nonneg _) hE)
      _ ≤ L * (S.card * L ^ S.card * E) + E * (L ^ S.card * L) :=
        add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (show 0 ≤ L ^ S.card by positivity) hL) hE)
      _ = _ := by rw [pow_succ]; ring


private theorem finite_sum_bound {ι : Type*} [Fintype ι] (S : Finset ι) {f : ι → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ x ∈ S, ‖f x‖ ≤ A) :
    ‖∑ x ∈ S, f x‖ ≤ Fintype.card ι * A := by
  calc
    _ ≤ ∑ x ∈ S, A := (norm_sum_le _ _).trans (Finset.sum_le_sum hf)
    _ = S.card * A := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_le_univ) hA


private theorem finite_cover_comparison {ι : Type*} [Fintype ι] (S : Finset (Finset ι))
    {f g : ι → ℂ} {L E : ℝ} (hL : 1 ≤ L) (hE : 0 ≤ E)
    (hf : ∀ x, ‖f x‖ ≤ L) (hg : ∀ x, ‖g x‖ ≤ L)
    (hfg : ∀ x, ‖f x - g x‖ ≤ E) :
    let A : ℝ := Fintype.card (Finset ι) * L ^ Fintype.card ι
    let C : ℝ := Fintype.card (Finset ι) * (Fintype.card ι * L ^ Fintype.card ι)
    ‖∑ Γ ∈ S, ∏ x ∈ Γ, f x‖ ≤ A ∧
    ‖∑ Γ ∈ S, ∏ x ∈ Γ, g x‖ ≤ A ∧
    ‖(∑ Γ ∈ S, ∏ x ∈ Γ, f x) - ∑ Γ ∈ S, ∏ x ∈ Γ, g x‖ ≤ C * E := by
  have hL₀ : 0 ≤ L := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact finite_sum_bound S (by positivity) (fun Γ _ =>
      (product_value Γ hf).trans (pow_le_pow_right₀ hL Γ.card_le_univ))
  · exact finite_sum_bound S (by positivity) (fun Γ _ =>
      (product_value Γ hg).trans (pow_le_pow_right₀ hL Γ.card_le_univ))
  · rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ Fintype.card (Finset ι) * (Fintype.card ι * L ^ Fintype.card ι * E) := by
        apply finite_sum_bound S (by positivity)
        intro Γ _
        refine (product_difference Γ hL hE hf hg hfg).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by exact_mod_cast Γ.card_le_univ)
            (pow_le_pow_right₀ hL Γ.card_le_univ) (by positivity) (by positivity)) hE
      _ = _ := by ring


private theorem cover_value_bound {M : ℕ} {u δ ω w : ℝ} (v : CountRemainder n G)
    (hω : 0 < ω) (hv : v.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w)
    (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n) :
    ‖v.cover P J q‖ ≤ 4 * ω := by
  have hf := cover_regular_value U hv.2.2.2.1 (by positivity) (by norm_num) P J q
  have hp := cover_regular_value U hv.2.2.2.2.1 (by positivity) (by norm_num) P J q
  change ‖v.foldedCover P J q + v.periodCover P J q‖ ≤ _
  exact (norm_add_le _ _).trans (by linarith)


private theorem cover_difference_all {M : ℕ} {u δ ω w : ℝ} (e e' : CountRemainder n G)
    (hω : 0 < ω) (hfin : (e - e').norm U 7 M u 32 δ ω < ∞)
    (he : e.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w)
    (he' : e'.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w)
    (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n) :
    ‖e.cover P J q - e'.cover P J q‖ ≤
      2 * ((e - e').norm U 7 M u 32 δ ω).toReal * ω := by
  by_cases hP : P.Nonempty
  · exact cover_difference_value U e e' hω hfin P J q hP
  · have hz (v : CountRemainder n G)
        (hv : v.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w) :
        v.cover P J q = 0 := by
      have hf : v.foldedCover P J q = 0 := by
        by_contra h
        exact hP (cover_support_nonempty U hv.2.2.2.1 h)
      have hp : v.periodCover P J q = 0 := by
        by_contra h
        exact hP (cover_support_nonempty U hv.2.2.2.2.1 h)
      change v.foldedCover P J q + v.periodCover P J q = 0
      rw [hf, hp, add_zero]
    rw [hz e he, hz e' he', sub_self, norm_zero]
    positivity


private theorem cover_sum_bounds [Fintype G] {M : ℕ} {u δ ω w : ℝ}
    (e e' : CountRemainder n G) (hω : 0 < ω)
    (hfin : (e - e').norm U 7 M u 32 δ ω < ∞)
    (he : e.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w)
    (he' : e'.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w) (q : Config G n) :
    let ι := Finset G × Finset (EdgeOf G)
    let L := max 1 (4 * ω)
    let A : ℝ := Fintype.card (Finset ι) * L ^ Fintype.card ι
    let C : ℝ := Fintype.card (Finset ι) * (Fintype.card ι * L ^ Fintype.card ι) * (2 * ω)
    ‖U.coverSum e.cover u q‖ ≤ A ∧ ‖U.coverSum e'.cover u q‖ ≤ A ∧
    ‖U.coverSum e.cover u q - U.coverSum e'.cover u q‖ ≤
      C * ((e - e').norm U 7 M u 32 δ ω).toReal := by
  classical
  let ι := Finset G × Finset (EdgeOf G)
  let S : Finset (Finset ι) := Finset.univ.filter
    (IsSignedCover (Finset.univ.filter fun z => u < ‖U.diff q z‖))
  let L := max 1 (4 * ω)
  let D := (e - e').norm U 7 M u 32 δ ω
  have hf (x : ι) : ‖e.cover x.1 x.2 q‖ ≤ L :=
    (cover_value_bound U e hω he x.1 x.2 q).trans (le_max_right _ _)
  have hg (x : ι) : ‖e'.cover x.1 x.2 q‖ ≤ L :=
    (cover_value_bound U e' hω he' x.1 x.2 q).trans (le_max_right _ _)
  have hfg (x : ι) : ‖e.cover x.1 x.2 q - e'.cover x.1 x.2 q‖ ≤ 2 * D.toReal * ω :=
    cover_difference_all U e e' hω hfin he he' x.1 x.2 q
  obtain ⟨h₁, h₂, h₃⟩ := finite_cover_comparison S (le_max_left _ _ : 1 ≤ L)
    (by positivity : 0 ≤ 2 * D.toReal * ω) hf hg hfg
  dsimp only
  refine ⟨h₁, h₂, ?_⟩
  refine h₃.trans_eq ?_
  change (Fintype.card (Finset ι) : ℝ) * (Fintype.card ι * L ^ Fintype.card ι) *
    (2 * D.toReal * ω) =
    Fintype.card (Finset ι) * (Fintype.card ι * L ^ Fintype.card ι) * (2 * ω) * D.toReal
  ring

end TerminalCover


open TerminalCover in
theorem CountTerminalSmooth.proof : CountTerminalSmooth.Stmt := by
  intro n hn G _ _ U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hbmin hbmax
  let N : ℝ := (Fintype.card G : ℝ) * Fintype.card (Finset G) *
    Fintype.card (Finset (EdgeOf G))
  let A := N * (4 * δ)
  let C := N * (2 * δ)
  let K := max (Real.exp A) (Real.exp (2 * A) * Real.exp A * C)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 < K := (Real.exp_pos A).trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd'
    dist hfin f f' hReal q
  have hbound (v : CountRemainder n G)
      (hv : v.IsAdmissible U turnCodes 8 M u 64 (2 * δ) (2 * ω) w) :
      ‖maskedSum U u v.smooth q‖ ≤ A := by
    apply masked_sum_bound U _ q (by positivity : 0 ≤ 4 * δ)
    intro o P X hX
    have hf := smooth_regular_value U hv.2.1 hu (by norm_num) o P X q hX
    have hp := smooth_regular_value U hv.2.2.1 hu (by norm_num) o P X q hX
    change ‖v.foldedSmooth o P X q + v.periodSmooth o P X q‖ ≤ 4 * δ
    exact (norm_add_le _ _).trans (by linarith)
  have hx := hbound e hAd
  have hy := hbound e' hAd'
  have hdiff : ‖maskedSum U u e.smooth q - maskedSum U u e'.smooth q‖ ≤ C * dist.toReal := by
    rw [masked_sum_sub]
    have h := masked_sum_bound U (e.smooth - e'.smooth) q
      (show 0 ≤ 2 * dist.toReal * δ by positivity)
      (fun o P X hX => smooth_difference_value U e e' hu hδ hfin o P X q hX)
    exact h.trans_eq (by dsimp [C, N]; ring)
  simp only [countSmoothFactor, ← Complex.exp_eq_exp_ℂ]
  change ‖Complex.exp (-maskedSum U u e.smooth q)‖ ≤ K ∧
    ‖Complex.exp (-maskedSum U u e'.smooth q)‖ ≤ K ∧
    ‖Complex.exp (-maskedSum U u e.smooth q) -
      Complex.exp (-maskedSum U u e'.smooth q)‖ ≤ K * (dist.toReal + t)
  exact exp_comparison hx hy hdiff ENNReal.toReal_nonneg ht


open TerminalCover in
theorem CountTerminalCover.proof : CountTerminalCover.Stmt := by
  intro n hn G _ _ U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hbmin hbmax
  let ι := Finset G × Finset (EdgeOf G)
  let L := max 1 (4 * ω)
  let A : ℝ := Fintype.card (Finset ι) * L ^ Fintype.card ι
  let C : ℝ := Fintype.card (Finset ι) * (Fintype.card ι * L ^ Fintype.card ι) * (2 * ω)
  let K := 1 + A + C
  have hL : 0 ≤ L := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; linarith
  have hKA : A ≤ K := by dsimp [K]; linarith
  have hKC : C ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd'
    dist hfin f f' hReal q
  obtain ⟨hf, hg, hfg⟩ := cover_sum_bounds U e e' hω hfin hAd hAd' q
  refine ⟨hf.trans hKA, hg.trans hKA, hfg.trans ?_⟩
  exact mul_le_mul hKC (by linarith) ENNReal.toReal_nonneg hK.le

end SigmaModel
