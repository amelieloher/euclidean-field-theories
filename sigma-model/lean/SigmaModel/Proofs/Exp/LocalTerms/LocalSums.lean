module

public import SigmaModel.Proofs.Exp.LocalTerms.Supports
public import SigmaModel.Proofs.Exp.LargeStep.IncidentGeometry
public import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-! # Incident row counts and finite jet sums for LocalTerms (L1592–L1596). -/

public section

namespace SigmaModel.ExpLocalTerms

open scoped Classical
open SquareNormal

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

omit [AddCommGroup G] in
theorem weighted_jet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n r : ℕ} {u A C : ℝ} {V : Config G n} {ι : Type}
    (S : Finset ι) (c : ι → ℝ) (f : ι → Config G n → W) (hA : 0 ≤ A)
    (hf : ∀ i ∈ S, c i ≠ 0 → JetAt r u (f i) V A)
    (hC : ∑ i ∈ S, |c i| ≤ C) :
    JetAt r u (fun v => ∑ i ∈ S, c i • f i v) V (C * A) := by
  have h (i : ι) (hi : i ∈ S) : JetAt r u (fun v => c i • f i v) V (|c i| * A) := by
    by_cases hc : c i = 0
    · simpa [hc] using jet_const (G := G) (r := r) (u := u) (V := V) (0 : W)
    · exact jet_smul (hf i hi hc) _
  apply jet_mono (jet_sum S _ _ h)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hC hA

theorem sum_abs_weights {ι : Type} (S : Finset ι) (c : ι → ℝ) (D : ℕ)
    (hc : ∀ i ∈ S, |c i| ≤ 1) (hD : (S.filter fun i => c i ≠ 0).card ≤ D) :
    ∑ i ∈ S, |c i| ≤ D := by
  calc
    _ = ∑ i ∈ S.filter (fun i => c i ≠ 0), |c i| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : c i = 0 <;> simp [h]
    _ ≤ ∑ _i ∈ S.filter (fun i => c i ≠ 0), (1 : ℝ) :=
      Finset.sum_le_sum (fun i hi => hc i (Finset.mem_filter.mp hi).1)
    _ ≤ _ := by simpa using (Nat.cast_le.mpr hD : ((S.filter _).card : ℝ) ≤ D)

private noncomputable def incident (T : Periods G) (A : Finset G) : Finset (EdgeOf G) :=
  (A ×ˢ Finset.univ) ∪ (A ×ˢ Finset.univ).image (fun e => (e.1 - T.step e.2, e.2))

private theorem incident_mem (T : Periods G) (A : Finset G) (e : EdgeOf G)
    (he : e.1 ∈ A ∨ T.tip e ∈ A) : e ∈ incident T A := by
  rcases he with he | he
  · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩)
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(T.tip e, e.2), Finset.mem_product.mpr
      ⟨he, Finset.mem_univ _⟩, by simp [Periods.tip]⟩

private theorem incident_card (T : Periods G) (A : Finset G) :
    (incident T A).card ≤ 4 * A.card := by
  unfold incident
  refine (Finset.card_union_le _ _).trans ?_
  have h := Finset.card_image_le (s := A ×ˢ (Finset.univ : Finset (Fin 2)))
    (f := fun e => (e.1 - T.step e.2, e.2))
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h ⊢
  omega

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem fine_weight_row (e : EdgeOf G) (o : G') (i : Fin 2)
    (he : endWeight X.g X.T X.T' e o ≠ 0) : X.IsRowAt (.inl (i,e)) o := by
  unfold endWeight at he
  change X.T.blockOf X.g X.T' e.1 = o ∨ X.T.blockOf X.g X.T' (X.T.tip e) = o
  by_contra! h
  simp [h.1, h.2] at he

theorem fine_weight_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G') :
    ∑ e ∈ X.edges s.B, |endWeight X.g X.T X.T' e o| ≤ 4 * (X.g.block.card : ℝ) := by
  have h := sum_abs_weights (X.edges s.B) (fun e => endWeight X.g X.T X.T' e o)
    (4 * X.g.block.card) ?_ ?_
  · exact_mod_cast h
  · intro e _
    unfold endWeight
    split <;> split <;> norm_num
  · refine (Finset.card_le_card (t := incident X.T (X.sites {o})) ?_).trans
      ((incident_card X.T _).trans (Nat.mul_le_mul_left _ ?_))
    · intro e he
      have hh := fine_weight_row X e o 0 (Finset.mem_filter.mp he).2
      apply incident_mem
      change X.T.blockOf X.g X.T' e.1 = o ∨ X.T.blockOf X.g X.T' (X.T.tip e) = o at hh
      rcases hh with hh | hh
      · exact Or.inl (fine_mem_sitesOf hg hc (by simp [hh]))
      · exact Or.inr (fine_mem_sitesOf hg hc (by simp [hh]))
    · simpa [StepOn.sites] using (sitesOf_card (g := X.g) (T := X.T) (T' := X.T') {o})

theorem coarse_weight_bound (o : G') :
    ∑ f : X.T'.bondsIn s.B, |coarseEndWeight X.T' f.1 o| ≤ 4 := by
  apply sum_abs_weights _ _ 4
  · intro f _
    unfold coarseEndWeight
    split <;> split <;> norm_num
  · let S := (Finset.univ : Finset (X.T'.bondsIn s.B)).filter
      (fun f => coarseEndWeight X.T' f.1 o ≠ 0)
    have hi : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hi]
    refine (Finset.card_le_card (t := incident X.T' {o}) ?_).trans
      ((incident_card X.T' _).trans (by simp))
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    have hn := (Finset.mem_filter.mp hf).2
    apply incident_mem
    simp only [Finset.mem_singleton]
    by_contra! h
    simp [coarseEndWeight, h.1, h.2] at hn

theorem corner_weight_bound (o : G') :
    ∑ y : X.T'.plaquettesIn s.B, |cornerWeight X.T' y.1 o| ≤ 4 := by
  apply sum_abs_weights _ _ 4
  · intro y _
    unfold cornerWeight
    split <;> split <;> split <;> split <;> norm_num
  · let S := (Finset.univ : Finset (X.T'.plaquettesIn s.B)).filter
      (fun y => cornerWeight X.T' y.1 o ≠ 0)
    let A : Finset G' := {o, o - X.T'.step 0, o - X.T'.step 1,
      o - X.T'.step 0 - X.T'.step 1}
    have hi : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hi]
    refine (Finset.card_le_card (t := A) ?_).trans ?_
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hn := (Finset.mem_filter.mp hz).2
      have h : z.1 = o ∨ z.1 + X.T'.step 0 = o ∨ z.1 + X.T'.step 1 = o ∨
          z.1 + X.T'.step 0 + X.T'.step 1 = o := by
        by_contra! h
        simp [cornerWeight, h.1, h.2.1, h.2.2.1, h.2.2.2] at hn
      rcases h with h | h | h | h
      · simp [A, h]
      · have : z.1 = o - X.T'.step 0 := by rw [← h]; abel
        simp [A, this]
      · have : z.1 = o - X.T'.step 1 := by rw [← h]; abel
        simp [A, this]
      · have : z.1 = o - X.T'.step 0 - X.T'.step 1 := by rw [← h]; abel
        simp [A, this]
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))

theorem local_sum_jet (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (o : G') {A D J : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hb : 0 ≤ X.b)
    (hf : ∀ e ∈ X.edges s.B, ∀ i : Fin 2, endWeight X.g X.T X.T' e o ≠ 0 →
      JetAt 8 X.u' (fun V => X.rowFar {s with V := V} (.inl (i,e))) s.V A)
    (hy : o ∈ s.B → JetAt 8 X.u' (fun V => X.rowFar {s with V := V} (.inr o)) s.V A)
    (hcB : ∀ f : X.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o ≠ 0 →
      JetAt 8 X.u' (fun V => X.bondFar {s with V := V} f) s.V D)
    (hcP : ∀ y : X.T'.plaquettesIn s.B, cornerWeight X.T' y.1 o ≠ 0 →
      JetAt 8 X.u' (fun V => X.plaquetteFar {s with V := V} y) s.V D)
    (hjac : ∀ x ∈ X.free s.B s.m, X.T.blockOf X.g X.T' x = o →
      JetAt 8 X.u' (fun V => X.beyond s.m 14 (X.T.sitePlace x)
        (Real.log (inner ℝ (X.parent V x : Amb n) (s.q x)))) s.V J) :
    JetAt 8 X.u' (fun V => X.locExp {s with V := V} o) s.V
      (X.b * ((8 * X.g.block.card + 1) * A + 8 * D) + X.g.block.card * J) := by
  have h₁ := weighted_jet (r := 8) (u := X.u') (V := s.V) (X.edges s.B)
    (fun e => endWeight X.g X.T X.T' e o)
    (fun e V => ∑ i : Fin 2, X.rowFar {s with V := V} (.inl (i,e)))
    (A := 2 * A) (by positivity) ?_ (fine_weight_bound X s hg hc o)
  · have h₂ : JetAt 8 X.u' (fun V => ∑ y ∈ s.B.filter (· = o),
        X.rowFar {s with V := V} (.inr y)) s.V A := by
      by_cases he : o ∈ s.B
      · have hfilter : s.B.filter (· = o) = {o} := by ext y; simp; aesop
        simpa [hfilter] using hy he
      · have hfilter : s.B.filter (· = o) = ∅ := by ext y; simp; aesop
        simpa [hfilter] using jet_mono
          (jet_const (G := G') (r := 8) (u := X.u') (V := s.V) (0 : ℝ))
          (by simpa using hA)
    have h₃ := weighted_jet Finset.univ (fun f : X.T'.bondsIn s.B => coarseEndWeight X.T' f.1 o)
      (fun f V => X.bondFar {s with V := V} f) hD (fun f _ => hcB f)
      (coarse_weight_bound X s o)
    have h₄ := weighted_jet Finset.univ (fun y : X.T'.plaquettesIn s.B => cornerWeight X.T' y.1 o)
      (fun y V => X.plaquetteFar {s with V := V} y) hD (fun y _ => hcP y)
      (corner_weight_bound X s o)
    let S := (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o
    have hS : S.card ≤ X.g.block.card := by
      refine (Finset.card_le_card (t := X.sites {o}) ?_).trans ?_
      · intro x hx
        exact fine_mem_sitesOf hg hc (by simpa using (Finset.mem_filter.mp hx).2)
      · simpa [StepOn.sites] using (sitesOf_card (g := X.g) (T := X.T) (T' := X.T') {o})
    have h₅ := jet_sum S (fun x V => X.beyond s.m 14 (X.T.sitePlace x)
      (Real.log (inner ℝ (X.parent V x : Amb n) (s.q x)))) (fun _ => J)
      (fun x hx => hjac x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
    have h₅' := jet_mono h₅ (show ∑ _x ∈ S, J ≤ X.g.block.card * J by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hJ)
    have h := jet_sub (jet_smul (jet_add (jet_add (jet_add h₁ h₂) h₃) h₄) (-X.b)) h₅'
    convert h using 1
    · funext V
      simp [StepOn.locExp, S, smul_eq_mul]
    · rw [abs_neg, abs_of_nonneg hb]
      ring
  · intro e he hn
    simpa using jet_sum (Finset.univ : Finset (Fin 2))
      (fun i V => X.rowFar {s with V := V} (.inl (i,e))) (fun _ => A)
      (fun i _ => hf e he i hn)

end SigmaModel.ExpLocalTerms
