module

public import SigmaModel.Proofs.Hist.Log.Tools
public import SigmaModel.Statements.Hist.Locality
public import SigmaModel.Statements.Hist.Law

/-!
# u.hist.jetfactor/agreement (P2:L2288–2291)
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist ProbabilityTheory
open scoped ContDiff ENNReal ComplexConjugate

namespace SigmaModel.HistLog

noncomputable section

/-- P2:L2288-2291. -/
theorem _root_.SigmaModel.HistoryJetAgreement.proof_of (hNorm : HistoryNormalisation.Stmt)
    (hIns : HistoryJetInsertion.Stmt) (hSmall : HistoryInsertionSmallness.Stmt)
    (hLoc : HistoryJetLocalisation.Stmt) (hAgr : HistoryLocalAgreement.Stmt) :
    HistoryJetAgreement.Stmt := by
  intro α hα
  obtain ⟨v, hv, hLoc⟩ := hLoc α hα
  obtain ⟨va, hva, hAgr⟩ := hAgr α hα
  set v₀ := min v va with hv₀def
  have hv₀ : 0 < v₀ := lt_min hv hva
  refine ⟨v₀ / 2, by positivity, ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨b₁, hb₁, hIns⟩ := hIns n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₁, c₁, b₂, hB₁, hc₁, hb₂, hSmall⟩ := hSmall n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₂, Q, b₃, hB₂, hQ, hb₃, hLoc⟩ := hLoc n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Ba, ca, b₄, hBa, hca, hb₄, hAgr⟩ := hAgr n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨K₅, hK₅, hpoly⟩ := poly_exp Q (c := c₁ / 2) (by positivity)
  obtain ⟨K₃, hK₃, hsq⟩ := square_exp hva
  set P₁ := 3 * B₂ + B₂ * Ba * K₃ with hP₁
  have hP₁0 : 0 < P₁ := by positivity
  set BB := P₁ * K₅ + 2 * B₁ with hBB
  have hBB0 : 0 < BB := by positivity
  refine ⟨BB, c₁ / 4, max b₁ (max b₂ (max b₃ (max b₄ (Real.exp (2 / va))))), hBB0,
    by positivity, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi E hE r hr r' hr' m I₀ w₀ hI₀ hw₀ S hS s h1s hag
  simp only [max_le_iff] at hb
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hdb1 : 1 ≤ d.b := hb₁.trans hb1
  have hdb : 0 < d.b := by linarith
  obtain ⟨-, -, -, -, -, hnorm⟩ := hNorm n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs E hE
  obtain ⟨-, -, hprob, hae⟩ := hnorm r hr
  obtain ⟨-, -, hprob', -⟩ := hnorm r' hr'
  have hm9 : m ≤ 9 := by rcases hI₀.2 with h | h <;> omega
  rw [← normalizedJet_univ, ← normalizedJet_univ d E r']
  have hsites := jetSites_sub d I₀ S Finset.univ
  rw [map_univ_orderEmb] at hsites
  set I := I₀ ∘ S.orderEmbOfFin rfl
  set w := w₀ ∘ S.orderEmbOfFin rfl
  have hI : admissibleJet I := admissible_sub hI₀ hS
  have hw : ∀ i, ‖w i‖ ≤ 1 := fun i => hw₀ _
  rw [← hsites] at hag
  have hcard9 : (jetSites d I Finset.univ).card ≤ 9 := by
    rw [hsites]
    exact Finset.card_image_le.trans ((by simpa using S.card_le_univ : S.card ≤ m).trans hm9)
  have hne : (jetSites d I Finset.univ).Nonempty := by rw [hsites]; exact hS.image _
  set β := d.b ^ Q with hβ
  have hβ1 : 1 ≤ β := one_le_pow₀ hdb1
  set K := B₂ * β with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨_, hL2, hid⟩ := hIns R hR X Y J d hb1 hd hs hi E hE r hr _ I w hI hw
  obtain ⟨_, hL2', hid'⟩ := hIns R hR X Y J d hb1 hd hs hi E hE r' hr' _ I w hI hw
  have hz := abs_mean_le hL2 (by positivity)
    (hSmall R hR X Y J d hb2 hd hs hi E hE r hr _ I w hI hw)
  have hz' := abs_mean_le hL2' (by positivity)
    (hSmall R hR X Y J d hb2 hd hs hi E hE r' hr' _ I w hI hw)
  obtain ⟨hm, hl, hbd, hL, hcmp, -⟩ := hLoc R hR X Y J d hb3 hd hs hi E hE r hr _ I w hI hw s h1s
  obtain ⟨hm', hl', hbd', hL', -, -⟩ :=
    hLoc R hR X Y J d hb3 hd hs hi E hE r' hr' _ I w hI hw s h1s
  replace hcmp := hcmp r' hr' hag
  have hT := abs_mean_sub_le hL2 hm hbd (by positivity) hL
  have hT' := abs_mean_sub_le hL2' hm' hbd' (by positivity) hL'
  rw [← hid] at hz hT
  rw [← hid'] at hz' hT'
  set M := logarithmic B₂ Q d.b with hM
  set T := shortInsertionTest d E r M s I w with hTdef
  set T' := shortInsertionTest d E r' M s I w with hTdef'
  set zz := d.normalizedJet E r I w Finset.univ
  set zz' := d.normalizedJet E r' I w Finset.univ
  set e := Real.exp (-v₀ * s) with he
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : 0 < e := Real.exp_pos _
  have hve : Real.exp (-v * s) ≤ e := Real.exp_le_exp.mpr (by
    have : v₀ * s ≤ v * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs0
    linarith)
  have hKe : K * Real.exp (-v * s) ≤ K * e := mul_le_mul_of_nonneg_left hve hK0.le
  set G := K * Real.exp (va / 2 * s) with hG
  have hG0 : 0 < G := by positivity
  have hgrow : K * Real.exp (B₂ * s / M) ≤ G :=
    mul_le_mul_of_nonneg_left (growth hB₂ hQ hva hdb1 hb5 s) hK0.le
  have hTG : ∀ γ, |T γ| ≤ G := fun γ => (hbd γ).trans hgrow
  have hTG' : ∀ γ, |T' γ| ≤ G := fun γ => (hbd' γ).trans hgrow
  have h2 : |(∫ γ, T γ ∂d.π E r) - ∫ γ, T' γ ∂d.π E r| ≤ K * e := by
    rw [← integral_sub (integrable_of_bound hm hTG) (integrable_of_bound hm' hTG')]
    have hle : ∀ᵐ γ ∂d.π E r, ‖T γ - T' γ‖ ≤ K * e :=
      hae.mono fun γ hγ => (hcmp γ hγ.2.1).trans hKe
    simpa using norm_integral_le_of_norm_le_const hle
  have h3 : |(∫ γ, T' γ ∂d.π E r) - ∫ γ, T' γ ∂d.π E r'| ≤ K * Ba * K₃ * e := by
    have key := hAgr R hR X Y J d hb4 hd hs hi E E hE hE r hr r' hr'
      (Compact.neighbourhood (jetSites d I Finset.univ) s) (3 * s)
      (nonempty_neighbourhood hne s) (fun z hz => hag z (by
        have := neighbourhood_neighbourhood (jetSites d I Finset.univ) s (3 * s) hz
        rwa [show s + 3 * s = 4 * s by ring] at this)) (fun _ _ => Iff.rfl)
      (fun γ => ((T' γ / G : ℝ) : ℂ))
      ⟨Complex.measurable_ofReal.comp (hm'.div_const G), fun γ =>
        congrArg (fun x : ℝ => ((x / G : ℝ) : ℂ)) (hl' γ)⟩
      (fun γ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hG0, div_le_one hG0]
        exact hTG' γ)
    rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, integral_div, integral_div, ← sub_div, abs_div,
      abs_of_pos hG0, div_le_iff₀ hG0] at key
    refine key.trans ?_
    have hcard : ((Compact.neighbourhood (jetSites d I Finset.univ) s).card : ℝ) ≤
        K₃ * Real.exp (va * s) := by
      refine le_trans ?_ (hsq s h1s)
      have := (card_neighbourhood_le (jetSites d I Finset.univ) s).trans
        (Nat.mul_le_mul_right _ hcard9)
      exact_mod_cast this
    have hexp : Real.exp (-ca * d.b - va * ((3 * s : ℕ) : ℝ)) ≤ Real.exp (-(3 * va) * s) := by
      apply Real.exp_le_exp.mpr
      have h2 : 0 ≤ ca * d.b := by positivity
      push_cast
      linarith
    calc Ba * (Compact.neighbourhood (jetSites d I Finset.univ) s).card *
          Real.exp (-ca * d.b - va * ((3 * s : ℕ) : ℝ)) * G
        ≤ Ba * (K₃ * Real.exp (va * s)) * Real.exp (-(3 * va) * s) * G := by gcongr
      _ = K * Ba * K₃ * (Real.exp (va * s) * Real.exp (-(3 * va) * s) *
            Real.exp (va / 2 * s)) := by rw [hG]; ring
      _ ≤ K * Ba * K₃ * e := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : v₀ * s ≤ va * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs0
          have h0 : 0 ≤ va * s := by positivity
          linarith
  have hx1 : |zz - zz'| ≤ P₁ * β * e := by
    have h : zz - zz' = (zz - ∫ γ, T γ ∂d.π E r) +
        ((∫ γ, T γ ∂d.π E r) - ∫ γ, T' γ ∂d.π E r) +
        ((∫ γ, T' γ ∂d.π E r) - ∫ γ, T' γ ∂d.π E r') +
        -(zz' - ∫ γ, T' γ ∂d.π E r') := by ring
    have h4 : |-(zz' - ∫ γ, T' γ ∂d.π E r')| ≤ K * e := by
      rw [abs_neg]; exact hT'.trans hKe
    have hsum : |zz - zz'| ≤ K * e + K * e + K * Ba * K₃ * e + K * e := by
      rw [h]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (hT.trans hKe) h2)) h3)) h4)
    refine hsum.trans (le_of_eq ?_)
    rw [hP₁, hK]; ring
  have hx1' : |zz - zz'| ≤ BB * Real.exp (-(v₀ * s - c₁ / 2 * d.b)) := by
    have hp := hpoly d.b hdb1
    have hpb : β ≤ K₅ * Real.exp (c₁ / 2 * d.b) := by
      have h1 : Real.exp (-(c₁ / 2) * d.b) * Real.exp (c₁ / 2 * d.b) = 1 := by
        rw [← Real.exp_add]; simp
      calc β = β * Real.exp (-(c₁ / 2) * d.b) * Real.exp (c₁ / 2 * d.b) := by
            rw [mul_assoc, h1, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    have hsplit : Real.exp (-(v₀ * s - c₁ / 2 * d.b)) = Real.exp (c₁ / 2 * d.b) * e := by
      rw [he, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc |zz - zz'| ≤ P₁ * β * e := hx1
      _ ≤ P₁ * (K₅ * Real.exp (c₁ / 2 * d.b)) * e := by gcongr
      _ = (P₁ * K₅) * (Real.exp (c₁ / 2 * d.b) * e) := by ring
      _ ≤ BB * (Real.exp (c₁ / 2 * d.b) * e) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hBB]; linarith
  have hx2 : |zz - zz'| ≤ BB * Real.exp (-(c₁ * d.b)) := by
    calc |zz - zz'| ≤ |zz| + |zz'| := abs_sub _ _
      _ ≤ (2 * B₁) * Real.exp (-(c₁ * d.b)) := by
          rw [← neg_mul]; linarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hBB]; nlinarith [mul_pos hP₁0 hK₅]
  refine (interpolate hBB0.le hx1' hx2 (abs_nonneg _)).trans (le_of_eq ?_)
  congr 2
  ring

end

end SigmaModel.HistLog
