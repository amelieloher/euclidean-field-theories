module

public import SigmaModel.Proofs.Exp.LogSmooth.Grouping
public import SigmaModel.Proofs.Exp.LogTuples.Proof

/-! LogSmoothBounds: grouped smooth terms of the logarithm, with the order multipliers
removed (L1680–L1685, L1729–L1741).
-/

public section

namespace SigmaModel

open Bg.Polymer LogSmooth
open scoped Classical Topology

namespace LogSmooth

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
  {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}

private theorem jet_mono {r : ℕ} {o : G} {E : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} {N N' : ℝ} (h : T.JetLe r u o E f N) (hN : N ≤ N') :
    T.JetLe r u o E f N' := by
  obtain ⟨d, hd, hj⟩ := h
  exact ⟨d, hd.trans hN, hj⟩

private theorem jet_zero {r : ℕ} {o : G} {E : Finset (EdgeOf G)} {N : ℝ}
    (hN : 0 ≤ N) : T.JetLe r u o E (fun _ : Config G n => (0 : 𝕜)) N := by
  refine ⟨fun _ => 0, by simpa using hN, ?_⟩
  intro j hj q hq A hA
  by_cases h : j = 0
  · subst j
    simp
  · rw [iteratedFDeriv_const_of_ne h]
    simp

private noncomputable def groupBound (S : Selections 𝕜 n G Λ) (T : Periods G)
    (W : G → Tuple (Finset Λ) → ℝ) (θ : ℝ) (o : G) (P : Finset G)
    (E : Finset (EdgeOf G)) (c : Tuple (Finset Λ)) : ℝ :=
  if (S.tupleSupp c, S.tupleGraphOf T c) = (P, E) then W o c / θ else 0

private theorem unscale_jet {r M : ℕ} {Q X : ℝ} {m : ℕ} {a t : Λ → ℝ}
    (hb : S.HasBounds T u r M Q X m a) (ht : ∀ l, 1 ≤ t l)
    (W : G → Tuple (Finset Λ) → ℝ) (hW : ∀ o c, 0 ≤ W o c)
    (hjet : ∀ sel o P E c, T.JetLe r u o E ((scaled S t).smoothSummand T sel o P E c)
      (W o c))
    (sel : Tuple (Finset Λ) → Prop) (θ : ℝ) (hθ : 0 < θ)
    (hm : ∀ c, (∀ i, S.IsBase (c.2 i)) → sel c → θ ≤ ∏ i, ∏ l ∈ c.2 i, t l)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (c : Tuple (Finset Λ)) :
    T.JetLe r u o E (S.smoothSummand T sel o P E c) (groupBound S T W θ o P E c) := by
  by_cases hc : (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧
      S.tupleGraphOf T c = E
  · have hkey : (S.tupleSupp c, S.tupleGraphOf T c) = (P, E) :=
      Prod.ext hc.2.2.1 hc.2.2.2
    let k := ∏ i, ∏ l ∈ c.2 i, t l
    have hk : θ ≤ k := hm c hc.1 hc.2.1
    have hk0 : 0 < k := hθ.trans_le hk
    have hj := jet_smul (inv_nonneg.mpr hk0.le) (hjet sel o P E c)
      (fun q hq j A => summand_smooth (scaled_bounds hb ht) sel o P E c q hq j A)
    have he : (fun q => k⁻¹ • (scaled S t).smoothSummand T sel o P E c q) =
        S.smoothSummand T sel o P E c := by
      funext q
      rw [scaled_summand]
      change k⁻¹ • (k • _) = _
      rw [smul_smul, inv_mul_cancel₀ hk0.ne', one_smul]
    rw [he] at hj
    apply jet_mono hj
    rw [groupBound, ite_eq_left hkey, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hk0 hθ).mpr hk) (hW o c)
  · have hz : S.smoothSummand T sel o P E c = fun _ => 0 := by
      funext q
      simp [Selections.smoothSummand, hc]
    rw [hz]
    apply jet_zero
    unfold groupBound
    split
    · exact div_nonneg (hW o c) hθ.le
    · exact le_rfl

private theorem weighted_summable {M : ℕ} {s B : ℝ}
    (_hs : 0 ≤ s) (W : G → Tuple (Finset Λ) → ℝ) (hW : ∀ o c, 0 ≤ W o c)
    (hbound : ∀ o (Y : Finset (Tuple (Finset Λ))),
      ∑ c ∈ Y, Real.exp (s * T.load M (S.tupleSupp c)) * 2 ^ (c.1 + 1) * W o c ≤ B)
    (o : G) :
    Summable (fun c => Real.exp (s * T.load M (S.tupleSupp c)) * W o c) ∧
      (∑' c, Real.exp (s * T.load M (S.tupleSupp c)) * W o c) ≤ B := by
  have h (Y : Finset (Tuple (Finset Λ))) :
      ∑ c ∈ Y, Real.exp (s * T.load M (S.tupleSupp c)) * W o c ≤ B := by
    refine (Finset.sum_le_sum fun c _ => ?_).trans (hbound o Y)
    apply mul_le_mul_of_nonneg_right _ (hW o c)
    exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by norm_num))
  have hsum := summable_of_sum_le (fun c => mul_nonneg (Real.exp_pos _).le (hW o c)) h
  exact ⟨hsum, hsum.tsum_le_of_sum_le h⟩

private theorem group_nonneg (W : G → Tuple (Finset Λ) → ℝ)
    (hW : ∀ o c, 0 ≤ W o c) {θ : ℝ} (hθ : 0 < θ)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (c : Tuple (Finset Λ)) :
    0 ≤ groupBound S T W θ o P E c := by
  unfold groupBound
  split
  · exact div_nonneg (hW o c) hθ.le
  · exact le_rfl

private theorem group_summable (W : G → Tuple (Finset Λ) → ℝ)
    (hW : ∀ o c, 0 ≤ W o c) {θ : ℝ} (hθ : 0 < θ)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (hn : Summable (W o)) :
    Summable (groupBound S T W θ o P E) := by
  refine (hn.div_const θ).of_nonneg_of_le (group_nonneg W hW hθ o P E) (fun c => ?_)
  unfold groupBound
  split
  · exact le_rfl
  · exact div_nonneg (hW o c) hθ.le

private theorem group_key_sum {M : ℕ} {s : ℝ} (W : G → Tuple (Finset Λ) → ℝ)
    (hW : ∀ o c, 0 ≤ W o c) (θ : ℝ) (hθ : 0 < θ)
    (o : G) (Y : Finset (Finset G × Finset (EdgeOf G))) (c : Tuple (Finset Λ)) :
    (∑ p ∈ Y, Real.exp (s * T.load M p.1) * groupBound S T W θ o p.1 p.2 c) ≤
      (Real.exp (s * T.load M (S.tupleSupp c)) * W o c) / θ := by
  let key := (S.tupleSupp c, S.tupleGraphOf T c)
  let v := (Real.exp (s * T.load M (S.tupleSupp c)) * W o c) / θ
  have he (p : Finset G × Finset (EdgeOf G)) :
      Real.exp (s * T.load M p.1) * groupBound S T W θ o p.1 p.2 c =
        if p = key then v else 0 := by
    by_cases hp : p = key
    · subst p
      rw [groupBound, ite_eq_left rfl, ite_eq_left rfl]
      exact mul_div_assoc' _ _ _
    · have hne : (S.tupleSupp c, S.tupleGraphOf T c) ≠ p := Ne.symm hp
      rw [groupBound, ite_eq_right hne, ite_eq_right hp, mul_zero]
  simp only [he, Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hW o c)) hθ.le

private theorem group_site_bound {M : ℕ} {s B : ℝ} (W : G → Tuple (Finset Λ) → ℝ)
    (hW : ∀ o c, 0 ≤ W o c) (θ : ℝ) (hθ : 0 < θ) (o : G)
    (Y : Finset (Finset G × Finset (EdgeOf G)))
    (hgroup : ∀ P E, Summable (groupBound S T W θ o P E))
    (hweighted : Summable (fun c => Real.exp (s * T.load M (S.tupleSupp c)) * W o c))
    (hbound : (∑' c, Real.exp (s * T.load M (S.tupleSupp c)) * W o c) ≤ B) :
    ∑ p ∈ Y, Real.exp (s * T.load M p.1) *
      (∑' c, groupBound S T W θ o p.1 p.2 c) ≤ B / θ := by
  let f (p : Finset G × Finset (EdgeOf G)) (c : Tuple (Finset Λ)) :=
    Real.exp (s * T.load M p.1) * groupBound S T W θ o p.1 p.2 c
  have hf (p : Finset G × Finset (EdgeOf G)) : Summable (f p) :=
    (hgroup p.1 p.2).mul_left _
  calc
    _ = ∑ p ∈ Y, ∑' c, f p c := by
      apply Finset.sum_congr rfl
      intro p _
      exact tsum_mul_left.symm
    _ = ∑' c, ∑ p ∈ Y, f p c :=
      (Summable.tsum_finsetSum (fun p _ => hf p)).symm
    _ ≤ ∑' c, (Real.exp (s * T.load M (S.tupleSupp c)) * W o c) / θ :=
      Summable.tsum_le_tsum (group_key_sum W hW θ hθ o Y)
        (summable_sum (s := Y) (fun p _ => hf p)) (hweighted.div_const θ)
    _ ≤ _ := by
      rw [tsum_div_const]
      exact div_le_div_of_nonneg_right hbound hθ.le

private theorem group_sums {M : ℕ} {s B : ℝ} (hs : 0 ≤ s) (W : G → Tuple (Finset Λ) → ℝ)
    (hW : ∀ o c, 0 ≤ W o c) (θ : ℝ) (hθ : 0 < θ)
    (hbound : ∀ o (Y : Finset (Tuple (Finset Λ))),
      ∑ c ∈ Y, Real.exp (s * T.load M (S.tupleSupp c)) * 2 ^ (c.1 + 1) * W o c ≤ B) :
    (∀ o P E, Summable (groupBound S T W θ o P E)) ∧
      ∀ o (Y : Finset (Finset G × Finset (EdgeOf G))),
        ∑ p ∈ Y, Real.exp (s * T.load M p.1) *
          (∑' c, groupBound S T W θ o p.1 p.2 c) ≤ B / θ := by
  have hn (o : G) : Summable (W o) := by
    refine (weighted_summable hs W hW hbound o).1.of_nonneg_of_le (hW o) (fun c => ?_)
    exact le_mul_of_one_le_left (hW o c) (Real.one_le_exp (by positivity))
  have hgroup (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
      Summable (groupBound S T W θ o P E) := group_summable W hW hθ o P E (hn o)
  exact ⟨hgroup, fun o Y => group_site_bound W hW θ hθ o Y (hgroup o)
    (weighted_summable hs W hW hbound o).1 (weighted_summable hs W hW hbound o).2⟩

private theorem regular_group {M r : ℕ} {s B : ℝ} {Q X : ℝ} {m : ℕ} {a t : Λ → ℝ}
    (hM : 1 ≤ M) (hu : 0 < u) (hs : 0 ≤ s) (hl : S.IsLocal T u)
    (hb : S.HasBounds T u r M Q X m a) (ht : ∀ l, 1 ≤ t l)
    (W : G → Tuple (Finset Λ) → ℝ) (hW : ∀ o c, 0 ≤ W o c)
    (hjet : ∀ sel o P E c, T.JetLe r u o E ((scaled S t).smoothSummand T sel o P E c)
      (W o c))
    (hbound : ∀ o (Y : Finset (Tuple (Finset Λ))),
      ∑ c ∈ Y, Real.exp (s * T.load M (S.tupleSupp c)) * 2 ^ (c.1 + 1) * W o c ≤ B)
    (sel : Tuple (Finset Λ) → Prop) (θ : ℝ) (hθ : 0 < θ)
    (hm : ∀ c, (∀ i, S.IsBase (c.2 i)) → sel c → θ ≤ ∏ i, ∏ l ∈ c.2 i, t l) :
    (S.smoothPart T u sel).IsRegular T r M u s (B / θ) := by
  obtain ⟨hgroup, hsum⟩ := group_sums hs W hW θ hθ hbound
  have hn (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (c : Tuple (Finset Λ)) :
      0 ≤ groupBound S T W θ o P E c := by
    unfold groupBound
    split
    · exact div_nonneg (hW o c) hθ.le
    · exact le_rfl
  have hj := unscale_jet hb ht W hW hjet sel θ hθ hm
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro o P E hf
    by_contra hbad
    apply hf
    funext q
    unfold Selections.smoothPart
    split
    next hq =>
      have hz (c : Tuple (Finset Λ)) : S.smoothSummand T sel o P E c q = 0 := by
        by_contra h
        exact hbad (summand_support hl hb hu sel o P E c q hq h)
      simp [hz]
    next => rfl
  · intro o P E q q' hq
    have he (e : EdgeOf G) (he : e ∈ E) :=
      chord_local (T := T) E (fun x hx => hq x hx) e he
    have hgood : (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) ↔
        (∀ e ∈ E, ‖T.diff q' e‖ < 4 * u) := by
      constructor <;> intro h e he'
      · rw [← he e he']; exact h e he'
      · rw [he e he']; exact h e he'
    have hval : (∑' c, S.smoothSummand T sel o P E c q) =
        ∑' c, S.smoothSummand T sel o P E c q' :=
      tsum_congr fun c => summand_local hl sel o P E c hq
    unfold Selections.smoothPart
    by_cases h : ∀ e ∈ E, ‖T.diff q' e‖ < 4 * u
    · rw [ite_eq_left (hgood.mpr h), ite_eq_left h, hval]
    · rw [ite_eq_right (fun h' => h (hgood.mp h')), ite_eq_right h]
  · intro o P E g q
    have hgood : (∀ e ∈ E, ‖T.diff (rotConfig g q) e‖ < 4 * u) ↔
        (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) := by
      simp only [chord_invariant]
    have hval : (∑' c, S.smoothSummand T sel o P E c (rotConfig g q)) =
        ∑' c, S.smoothSummand T sel o P E c q :=
      tsum_congr fun c => summand_invariant hl sel o P E c g q
    unfold Selections.smoothPart
    by_cases h : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u
    · rw [ite_eq_left (hgood.mpr h), ite_eq_left h, hval]
    · rw [ite_eq_right (fun h' => h (hgood.mp h')), ite_eq_right h]
  · intro o P E q hq j A
    have h := local_rotation_series hu (hgroup o P E) (hn o P E)
      (summand_local hl sel o P E)
      (summand_smooth hb sel o P E) (hj o P E) q hq j A
    refine h.1.neg.congr_of_eventuallyEq ?_
    filter_upwards [rotate_good hu q hq j A] with z hz
    rw [Selections.smoothPart, ite_eq_left hz]
  · refine ⟨fun o P E => ∑' c, groupBound S T W θ o P E c, ?_, hsum⟩
    intro o P E
    exact sum_jets hu (hgroup o P E) (hn o P E) (summand_local hl sel o P E)
      (summand_smooth hb sel o P E) (hj o P E)

end LogSmooth

theorem LogSmoothBounds.proof : LogSmoothBounds.Stmt := by
  intro s hs
  obtain ⟨s₁, hs₁, h⟩ := LogTupleBounds.proof s hs
  refine ⟨s₁, hs₁, fun r m => ?_⟩
  obtain ⟨C, N, hC, h⟩ := h r m
  refine ⟨C, N, hC, ?_⟩
  intro 𝕜 _ n G Λ _ _ S T u M Q X ε a t hS hu hM hMX hQ hB ht hsite hε hsmall
  obtain ⟨W, hW, hjet, hbound, _, _⟩ :=
    h 𝕜 n G Λ (scaled S t) T u M Q X ε (fun l => t l * a l) (fun _ => 1)
      (scaled_local hS t) hu hM hMX hQ (scaled_bounds hB ht) (fun _ => le_rfl)
      (by simpa only [scaled_supp, one_mul] using hsite) hε hsmall
  exact regular_group hM hu hs hS hB ht W hW hjet
    (fun o Y => by simpa only [scaled_tupleSupp] using hbound o Y)

end SigmaModel

