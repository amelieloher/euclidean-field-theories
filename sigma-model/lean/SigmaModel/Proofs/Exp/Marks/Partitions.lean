module

public import SigmaModel.Statements.Exp.Product

/-!
# The profile and cover partitions for MarkExpansion

At L1497 the two branches of each profile sum to one, with the declared active bonds
identified by the support of the profiles and signed weights.
-/

public section

namespace SigmaModel.ExpMarks

open Classical

private theorem sum_finset_profiles {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ)
    (h : ∀ i, f i true + f i false = 1) :
    (∑ m : Finset ι, ∏ i, f i (decide (i ∈ m))) = 1 := by
  let e : Finset ι ≃ (ι → Bool) :=
    { toFun m i := decide (i ∈ m)
      invFun p := Finset.univ.filter fun i => p i = true
      left_inv m := by ext i; simp
      right_inv p := by funext i; simp }
  calc
    _ = ∑ p : ι → Bool, ∏ i, f i (p i) := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = 1 := by simp only [Fintype.sum_bool, h, Finset.prod_const_one]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']

private noncomputable def splitProfile (p : ℝ) (b : Bool) : ℝ := if b then 1 - p else p

private noncomputable def plainTests (X : StepOn 𝕜 n G G') (q : Config G n) (V : Config G' n)
    (A : G' → Option Lattice) (m : Finset (Mark G G')) : ℝ :=
  let P := X.profile q V (X.chosen A q)
  (∏ e : EdgeOf G, splitProfile (P (Sum.inl e)) (decide (Sum.inl e ∈ m))) *
  (∏ Y : G', splitProfile (P (Sum.inr Y)) (decide (Sum.inr (Sum.inl Y) ∈ m))) *
  ∏ Y : G', X.choiceWeight A q Y

private theorem sum_plainTests (X : StepOn 𝕜 n G G') (q : Config G n) (V : Config G' n)
    (A : G' → Option Lattice) :
    (∑ m : Finset (Mark G G'),
      if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
      then plainTests X q V A m else 0) = ∏ Y, X.choiceWeight A q Y := by
  let P := X.profile q V (X.chosen A q)
  let g : Mark G G' → Bool → ℝ := Sum.elim
    (fun e => splitProfile (P (Sum.inl e))) (Sum.elim
      (fun Y => splitProfile (P (Sum.inr Y)))
      (fun f b => if (b = true ↔ X.u' < ‖X.T'.diff V f‖) then 1 else 0))
  have hg (j : Mark G G') : g j true + g j false = 1 := by
    rcases j with e | Y | f
    · simp [g, splitProfile]
    · simp [g, splitProfile]
    · by_cases h : X.u' < ‖X.T'.diff V f‖ <;> simp [g, h]
  have he (m : Finset (Mark G G')) :
      (if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
        then plainTests X q V A m else 0) =
      (∏ j, g j (decide (j ∈ m))) * ∏ Y, X.choiceWeight A q Y := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    by_cases h : ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
    · rw [ite_eq_left h]
      have ho : (∏ f : EdgeOf G', g (Sum.inr (Sum.inr f))
          (decide (Sum.inr (Sum.inr f) ∈ m))) = 1 := by
        apply Finset.prod_eq_one
        intro f _
        simp [g, h f]
      rw [ho, mul_one]
      rfl
    · obtain ⟨f, hf⟩ := not_forall.mp h
      have ho : (∏ z : EdgeOf G', g (Sum.inr (Sum.inr z))
          (decide (Sum.inr (Sum.inr z) ∈ m))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ f) (by simp [g, hf])
      rw [ite_eq_right h, ho, mul_zero, mul_zero, zero_mul]
  simp_rw [he]
  rw [← Finset.sum_mul, sum_finset_profiles g hg, one_mul]

omit [Fintype G] [Fintype G'] in
private theorem fine_profile_zero (X : StepOn 𝕜 n G G') (hu : 0 < X.u)
    (q : Config G n) (V : Config G' n) (A : G' → Option Lattice) {e : EdgeOf G}
    (he : X.u < ‖X.T.diff q e‖) :
    X.profile q V (X.chosen A q) (Sum.inl e) = 0 := by
  change 1 - Real.smoothTransition
    ((‖X.T.diff q e‖ ^ 2 - (X.u / 4) ^ 2) / ((X.u / 2) ^ 2 - (X.u / 4) ^ 2)) = 0
  have hpos : 0 < (X.u / 2) ^ 2 - (X.u / 4) ^ 2 := by nlinarith
  have hs : (X.u / 2) ^ 2 ≤ ‖X.T.diff q e‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hpos).2 (by linarith)), sub_self]

private theorem plainTests_eq (X : StepOn 𝕜 n G G') (he : X.edges Finset.univ = Finset.univ)
    (q : Config G n) (V : Config G' n) (A : G' → Option Lattice) (m : Finset (Mark G G'))
    (D : Finset (EdgeOf G)) (hD : ∀ e, e ∈ D ↔ X.u < ‖X.T.diff q e‖) :
    X.allTests ⟨Finset.univ, m, V, q⟩ D A = plainTests X q V A m := by
  simp only [StepOn.allTests, he,
    hD, iff_self, ite_true, mul_one, plainTests, splitProfile, decide_eq_true_eq,
    Finset.prod_mul_distrib]
  ring

private theorem cover_tests_eq (X : StepOn 𝕜 n G G') (he : X.edges Finset.univ = Finset.univ)
    (hu : 0 < X.u) {M : ℕ} {s κ : ℝ} (hK : X.K.IsRegular X.T M X.u s κ)
    (q : Config G n) (V : Config G' n) (A : G' → Option Lattice) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) :
    (if Γ ∈ X.patternCovers m then
      (X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A : 𝕜) *
        ∏ α ∈ Γ, X.K α.1 α.2 q else 0) =
    if IsSignedCover (Finset.univ.filter fun e => X.u < ‖X.T.diff q e‖) Γ then
      (plainTests X q V A m : 𝕜) * ∏ α ∈ Γ, X.K α.1 α.2 q else 0 := by
  let act := Γ.biUnion Prod.snd
  let D : Finset (EdgeOf G) := Finset.univ.filter fun e => X.u < ‖X.T.diff q e‖
  have hD (e : EdgeOf G) : e ∈ D ↔ X.u < ‖X.T.diff q e‖ := by simp [D]
  by_cases hcover : IsSignedCover D Γ
  · have ha : act = D := Finset.ext fun e => by
      simpa only [act, Finset.mem_biUnion] using (hcover.2.2 e).symm
    have hp : Γ ∈ X.patternCovers m ↔ ∀ e ∈ D, Sum.inl e ∈ m := by
      rw [StepOn.patternCovers, Finset.mem_filter]
      change (_ ∧ IsSignedCover act Γ ∧ (∀ e ∈ act, Sum.inl e ∈ m)) ↔ _
      rw [ha]
      simp only [Finset.mem_univ, hcover, true_and]
    rw [ite_eq_left hcover]
    by_cases hm : ∀ e ∈ D, Sum.inl e ∈ m
    · rw [ite_eq_left (hp.mpr hm)]
      rw [show Γ.biUnion Prod.snd = D from ha, plainTests_eq X he q V A m D hD]
    · rw [ite_eq_right (fun h => hm (hp.mp h))]
      obtain ⟨e, hem⟩ := not_forall.mp hm
      have hed : e ∈ D := by
        by_contra h
        exact hem (fun hd => False.elim (h hd))
      have hn : Sum.inl e ∉ m := fun h => hem (fun _ => h)
      have hz : plainTests X q V A m = 0 := by
        have hf : (∏ j : EdgeOf G, splitProfile
            (X.profile q V (X.chosen A q) (Sum.inl j)) (decide (Sum.inl j ∈ m))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e)
            (by simp [splitProfile, hn, fine_profile_zero X hu q V A ((hD e).mp hed)])
        simp only [plainTests, hf, zero_mul]
      simp [hz]
  · rw [ite_eq_right hcover]
    by_cases hm : Γ ∈ X.patternCovers m
    · rw [ite_eq_left hm]
      have hc : IsSignedCover act Γ := (Finset.mem_filter.mp hm).2.1
      have hne : act ≠ D := fun h => hcover (h ▸ hc)
      have hex : ∃ e : EdgeOf G, ¬ (e ∈ act ↔ e ∈ D) := not_forall.mp fun h =>
        hne (Finset.ext h)
      obtain ⟨e, h⟩ := hex
      by_cases ha : e ∈ act
      · have hed : e ∉ D := fun hd => h ⟨fun _ => hd, fun _ => ha⟩
        obtain ⟨α, hα, hmem⟩ := Finset.mem_biUnion.mp ha
        have hz : X.K α.1 α.2 q = 0 := by
          by_contra hn
          exact hed ((hD e).mpr ((hK.active α.1 α.2 q hn).2.2.2 e hmem))
        rw [Finset.prod_eq_zero hα hz, mul_zero]
      · have hed : e ∈ D := by
          by_contra hn
          exact h ⟨fun h => (ha h).elim, fun h => (hn h).elim⟩
        have hl := (hD e).mp hed
        have hz : X.allTests ⟨Finset.univ, m, V, q⟩ act A = 0 := by
          unfold StepOn.allTests
          rw [he]
          refine mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero (Finset.mem_univ e) ?_))
          simp [ha, hl, fine_profile_zero X hu q V A hl]
        change (X.allTests _ act A : 𝕜) * _ = 0
        simp [hz]
    · rw [ite_eq_right hm]

theorem tests_cover_sum_eq (X : StepOn 𝕜 n G G') (he : X.edges Finset.univ = Finset.univ)
    (hu : 0 < X.u) {M : ℕ} {s κ : ℝ} (hK : X.K.IsRegular X.T M X.u s κ)
    (q : Config G n) (V : Config G' n) (A : G' → Option Lattice) :
    (∑ m : Finset (Mark G G'), if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
      then ∑ Γ ∈ X.patternCovers m,
        (X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A : 𝕜) *
          ∏ α ∈ Γ, X.K α.1 α.2 q else 0) =
    (↑(∏ Y, X.choiceWeight A q Y) : 𝕜) * X.T.coverSum X.K X.u q := by
  let D : Finset (EdgeOf G) := Finset.univ.filter fun e => X.u < ‖X.T.diff q e‖
  let out (m : Finset (Mark G G')) := ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
  let left (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G))) : 𝕜 :=
    if Γ ∈ X.patternCovers m then
      (X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A : 𝕜) *
        ∏ α ∈ Γ, X.K α.1 α.2 q else 0
  let right (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G))) : 𝕜 :=
    if IsSignedCover D Γ then
      ((if out m then plainTests X q V A m else 0 : ℝ) : 𝕜) *
        ∏ α ∈ Γ, X.K α.1 α.2 q else 0
  have hleft (m : Finset (Mark G G')) :
      (if out m then ∑ Γ ∈ X.patternCovers m,
        (X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A : 𝕜) *
          ∏ α ∈ Γ, X.K α.1 α.2 q else 0) = ∑ Γ, right m Γ := by
    have hfilter : X.patternCovers m =
        Finset.univ.filter (fun Γ => Γ ∈ X.patternCovers m) := by ext; simp
    conv_lhs => rw [hfilter, Finset.sum_filter]
    by_cases ho : out m
    · rw [ite_eq_left ho]
      refine Finset.sum_congr rfl fun Γ _ => ?_
      change left m Γ = right m Γ
      simpa only [right, ho, ite_true] using cover_tests_eq X he hu hK q V A m Γ
    · rw [ite_eq_right ho]
      simp [right, ho]
  dsimp only [out] at hleft
  simp_rw [hleft]
  rw [Finset.sum_comm]
  unfold Periods.coverSum
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  by_cases hg : IsSignedCover D Γ
  · simp only [right, out, hg, ite_true, ← Finset.sum_mul, ← RCLike.ofReal_sum]
    rw [sum_plainTests X q V A]
    have hh : IsSignedCover (Finset.univ.filter fun e => X.u < ‖X.T.diff q e‖) Γ := hg
    rw [ite_eq_left hh]
  · have hh : ¬ IsSignedCover (Finset.univ.filter fun e => X.u < ‖X.T.diff q e‖) Γ := hg
    simp [right, hg, hh]

end SigmaModel.ExpMarks
