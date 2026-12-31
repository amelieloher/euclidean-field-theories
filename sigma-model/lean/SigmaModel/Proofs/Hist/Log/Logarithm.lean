module

public import SigmaModel.Proofs.Hist.Log.Tools

/-!
# p.hist.log: the logarithmic derivatives (P2:L2200–2208, L2293–2299)

Assembled from the factorisation, the agreement and the polynomial of the normalised
jets.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist ProbabilityTheory
open scoped ContDiff ENNReal ComplexConjugate

namespace SigmaModel.HistLog

noncomputable section

theorem logApproximateProduct (hCancel : ProbLogJetCancellation.Stmt.{0})
    (hLip : ProbLogJetLipschitz.Stmt) (m : ℕ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (Z : Finset (Fin m) → ℝ) (A D : Finset (Fin m)) (ε : ℝ),
      A.Nonempty → D.Nonempty → Disjoint A D → A ∪ D = Finset.univ →
      0 ≤ ε → Z ∅ = 1 → (∀ B, |Z B| ≤ M) →
      (∀ B, |Z B - Z (B ∩ A) * Z (B ∩ D)| ≤ ε) →
      |probLogJet Finset.univ Z| ≤ K * ε := by
  obtain ⟨K, hK, hl⟩ := hLip m (M ^ 2) (sq_nonneg M)
  refine ⟨K, hK, ?_⟩
  intro Z A D ε hA hD hdisj hUnion hε hzero hz hfactor
  let Z' : Finset (Fin m) → ℝ := fun B => Z (B ∩ A) * Z (B ∩ D)
  have hzero' : Z' ∅ = 1 := by simp [Z', hzero]
  have hdisj' : A ∩ D = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
  have hdisj'' : D ∩ A = ∅ := by rw [Finset.inter_comm, hdisj']
  have hfactor' : ∀ B ⊆ (Finset.univ : Finset (Fin m)),
      Z' B = Z' (B ∩ A) * Z' (B ∩ D) := by
    intro B _
    simp [Z', Finset.inter_assoc, hdisj', hdisj'', hzero]
  have hcancel' : probLogJet Finset.univ Z' = 0 :=
    hCancel (Fin m) Finset.univ A D Z' hdisj hA hD hUnion hzero' hfactor'
  have hLip' := hl Finset.univ Z Z' ε hε (by
    intro B _
    refine ⟨(hz B).trans ?_, ?_, hfactor B⟩
    · nlinarith
    · simp only [Z', abs_mul, pow_two]
      exact mul_le_mul (hz _) (hz _) (abs_nonneg _) (by linarith))
  simpa [hcancel'] using hLip'

/-- A polynomial without constant term is small with its variables. -/
theorem logSmall (hLip : ProbLogJetLipschitz.Stmt) (m : ℕ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Z : Finset (Fin m) → ℝ) (ε : ℝ), 1 ≤ m → 0 ≤ ε → Z ∅ = 1 →
      (∀ B, |Z B| ≤ M) → (∀ B, B.Nonempty → |Z B| ≤ ε) →
      |probLogJet Finset.univ Z| ≤ K * ε := by
  obtain ⟨K, hK, hl⟩ := hLip m M (by linarith)
  refine ⟨K, hK, ?_⟩
  intro Z ε hm hε hzero hz hsmall
  let Z' : Finset (Fin m) → ℝ := fun B => if B = ∅ then 1 else 0
  have h0 : probLogJet (Finset.univ : Finset (Fin m)) Z' = 0 := by
    unfold probLogJet
    refine Finset.sum_eq_zero fun π _ => ?_
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hparts : π.parts.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have := π.sup_parts
      rw [h] at this
      simp only [Finset.sup_empty, Finset.bot_eq_empty] at this
      exact hne.ne_empty this.symm
    obtain ⟨B, hB⟩ := hparts
    have hBne : B ≠ ∅ := fun h => π.bot_notMem (by simp [h] at hB)
    rw [Finset.prod_eq_zero hB (by simp [Z', hBne]), mul_zero]
  have h := hl Finset.univ Z Z' ε hε (by
    intro B _
    by_cases hB : B = ∅
    · subst hB; simp [Z', hzero, hM, hε]
    · refine ⟨hz B, by simp [Z', hB]; linarith, ?_⟩
      simpa [Z', hB] using hsmall B (Finset.nonempty_iff_ne_empty.mpr hB))
  simpa [h0] using h

/-- Among at most nine points of diameter 90q, a shell of width 10q about an
endpoint is free. -/
theorem gapSplit {m : ℕ} (hm : m ≤ 9) (f : Fin m → ℕ) (i₀ j₀ : Fin m) (q : ℕ) (hq : 1 ≤ q)
    (h0 : f i₀ = 0) (h1 : 90 * q ≤ f j₀) :
    ∃ A D : Finset (Fin m), A.Nonempty ∧ D.Nonempty ∧ Disjoint A D ∧ A ∪ D = Finset.univ ∧
      ∀ a ∈ A, ∀ d ∈ D, f a + 10 * q ≤ f d := by
  classical
  -- the nine shells
  have hk : ∃ k : Fin 9, ∀ i, ¬ (10 * q * k.val < f i ∧ f i ≤ 10 * q * (k.val + 1)) := by
    by_contra hcon
    push Not at hcon
    choose g hg using hcon
    have hinj : Function.Injective g := by
      intro a b hab
      have ha := hg a
      have hb := hg b
      rw [hab] at ha
      have h1 : 10 * q * a.val < 10 * q * (b.val + 1) := by omega
      have h2 : 10 * q * b.val < 10 * q * (a.val + 1) := by omega
      have h1' := Nat.lt_of_mul_lt_mul_left h1
      have h2' := Nat.lt_of_mul_lt_mul_left h2
      exact Fin.ext (by omega)
    have hnot : ∀ k, g k ≠ i₀ := by
      intro k hk
      have := (hg k).1
      rw [hk, h0] at this
      omega
    have hcard : (Finset.univ.image g).card ≤ (Finset.univ.erase i₀).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨hnot k, Finset.mem_univ _⟩
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem (Finset.mem_univ _)] at hcard
    simp at hcard
    omega
  obtain ⟨k, hk⟩ := hk
  have hk9 : k.val + 1 ≤ 9 := k.isLt
  have hupper : 10 * q * (k.val + 1) ≤ 90 * q := by nlinarith
  refine ⟨Finset.univ.filter fun i => f i ≤ 10 * q * k.val,
    Finset.univ.filter fun i => 10 * q * (k.val + 1) < f i, ⟨i₀, ?_⟩, ⟨j₀, ?_⟩, ?_, ?_, ?_⟩
  · simp [h0]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hk j₀
    by_contra hcon
    push Not at hcon
    apply this
    constructor
    · nlinarith [k.isLt]
    · exact hcon
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    nlinarith
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_contra hcon
    push Not at hcon
    exact hk x ⟨hcon.1, hcon.2⟩
  · intro a ha d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hd
    nlinarith

theorem exists_diameter {R m : ℕ} (I : Fin m → Site R R) (hm : 1 ≤ m) :
    ∃ i j, siteDist (I i) (I j) = diameter I := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ⨆ j, siteDist (I i) (I j))
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => siteDist (I i) (I j))
  exact ⟨i, j, by rw [hj]; exact hi⟩

theorem le_setDistance {R : ℕ} {A D : Finset (Site R R)} {s : ℕ} (hA : A.Nonempty)
    (hD : D.Nonempty) (h : ∀ a ∈ A, ∀ d ∈ D, s ≤ siteDist a d) : s ≤ setDistance A D := by
  unfold setDistance
  rw [dite_eq_left (hA.product hD)]
  exact Finset.le_inf' _ _ fun xy hxy =>
    h _ (Finset.mem_product.mp hxy).1 _ (Finset.mem_product.mp hxy).2

/-- P2:L2293-2298. The proof of p.hist.log/decay is complete modulo these
statements. The graph of the paper is replaced by one free shell. -/
theorem _root_.SigmaModel.HistoryLogDecay.proof_of (hFactor : HistoryJetFactorization.Stmt)
    (hPoly : HistoryLogPolynomial.Stmt) (hCancel : ProbLogJetCancellation.Stmt.{0})
    (hLip : ProbLogJetLipschitz.Stmt) : HistoryLogDecay.Stmt := by
  intro α hα
  obtain ⟨v, hv, hF⟩ := hFactor α hα
  refine ⟨v / 90, by positivity, ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B, c, b₀, hB, hc, hb₀, hF⟩ := hF n hn C P c₀ cPath sStar hC hc₀ hcPath
  have hM : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  choose K₁ hK₁ hprod using fun m => logApproximateProduct hCancel hLip m (max 1 B) hM
  choose K₂ hK₂ hsmall using fun m => logSmall hLip m (max 1 B) hM
  let K : ℝ := ∑ m ∈ Finset.range 10, (K₁ m + K₂ m)
  have hK : ∀ m ≤ 9, K₁ m ≤ K ∧ K₂ m ≤ K ∧ 0 ≤ K := by
    intro m hm
    have h : K₁ m + K₂ m ≤ K := Finset.single_le_sum
      (f := fun m => K₁ m + K₂ m) (fun i _ => add_nonneg (hK₁ i) (hK₂ i))
      (Finset.mem_range.mpr (by omega))
    exact ⟨by linarith [hK₂ m], by linarith [hK₁ m], by linarith [hK₁ m, hK₂ m]⟩
  have hK0 : 0 ≤ K := (hK 0 (by omega)).2.2
  refine ⟨(K + 1) * B * Real.exp v, c, b₀, by positivity, hc, hb₀, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi E hE r hr m I w hI hw
  obtain ⟨hzero, hbound, hfac⟩ := hF R hR X Y J d hb hd hs hi E hE r hr m I w hI hw
  have hm : 1 ≤ m := hI.1
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hdb : 0 ≤ d.b := by linarith
  have hexp1 : Real.exp (-c * d.b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [hPoly n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs E hE r hr m I w hI]
  set Z := d.normalizedJet E r I w with hZ
  have hbox : ∀ A, |Z A| ≤ max 1 B := by
    intro A
    rcases A.eq_empty_or_nonempty with h | h
    · rw [h, hzero]; simp
    · exact (hbound A h).trans ((mul_le_of_le_one_right hB.le hexp1).trans (le_max_right _ _))
  set D := diameter (d.blockOf ∘ I) with hD
  -- absorb the integer part
  have hfloor : -v * ((D / 90 : ℕ) : ℝ) ≤ v - v / 90 * (D : ℝ) := by
    have h : (D : ℝ) ≤ 90 * ((D / 90 : ℕ) : ℝ) + 90 := by
      exact_mod_cast (by omega : D ≤ 90 * (D / 90) + 90)
    nlinarith
  have hfinal : ∀ K' ≤ K, 0 ≤ K' →
      K' * (B * Real.exp (-c * d.b - v * ((D / 90 : ℕ) : ℝ))) ≤
        (K + 1) * B * Real.exp v * Real.exp (-c * d.b - v / 90 * (D : ℝ)) := by
    intro K' h h'
    have he : Real.exp (-c * d.b - v * ((D / 90 : ℕ) : ℝ)) ≤
        Real.exp v * Real.exp (-c * d.b - v / 90 * (D : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc K' * (B * Real.exp (-c * d.b - v * ((D / 90 : ℕ) : ℝ)))
        ≤ (K + 1) * (B * (Real.exp v * Real.exp (-c * d.b - v / 90 * (D : ℝ)))) := by
          apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left he hB.le)
            (by positivity) (by linarith)
      _ = _ := by ring
  by_cases hsmallD : D / 90 = 0
  · refine le_trans (hsmall m Z (B * Real.exp (-c * d.b)) hm (by positivity) hzero hbox
      hbound) ?_
    have := hfinal (K₂ m) (hK m hm9).2.1 (hK₂ m)
    simpa [hsmallD] using this
  · obtain ⟨i₀, j₀, hij⟩ := exists_diameter (d.blockOf ∘ I) hm
    let f : Fin m → ℕ := fun i => siteDist (d.blockOf (I i₀)) (d.blockOf (I i))
    obtain ⟨A, A', hA, hA', hdisj, hUnion, hgap⟩ := gapSplit hm9 f i₀ j₀ (D / 90)
      (by omega) (by simp [f, siteDist]) (by
        change 90 * (D / 90) ≤ siteDist (d.blockOf (I i₀)) (d.blockOf (I j₀))
        have : siteDist (d.blockOf (I i₀)) (d.blockOf (I j₀)) = D := hij
        omega)
    refine le_trans (hprod m Z A A' (B * Real.exp (-c * d.b - v * ((D / 90 : ℕ) : ℝ)))
      hA hA' hdisj hUnion (by positivity) hzero hbox ?_) (hfinal _ (hK m hm9).1 (hK₁ m))
    intro S
    have hpos : 0 ≤ B * Real.exp (-c * d.b - v * ((D / 90 : ℕ) : ℝ)) := by positivity
    have hS : S ∩ A ∪ S ∩ A' = S := by
      rw [← Finset.inter_union_distrib_left, hUnion, Finset.inter_univ]
    rcases (S ∩ A).eq_empty_or_nonempty with h | h
    · rw [h, Finset.empty_union] at hS
      rw [h, hzero, hS, one_mul, sub_self, abs_zero]; exact hpos
    rcases (S ∩ A').eq_empty_or_nonempty with h' | h'
    · rw [h', Finset.union_empty] at hS
      rw [h', hzero, hS, mul_one, sub_self, abs_zero]; exact hpos
    have key := hfac (S ∩ A) (S ∩ A') h h'
      (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right) (D / 90) (by omega)
      (le_setDistance (h.image _) (h'.image _) (by
        intro a ha a' ha'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp ha'
        have h1 := hgap i (Finset.mem_inter.mp hi).2 i' (Finset.mem_inter.mp hi').2
        have h2 := CompactLocalCentres.siteDist_triangle (d.blockOf (I i₀)) (d.blockOf (I i))
          (d.blockOf (I i'))
        simp only [f] at h1
        simp only [Function.comp_apply]
        omega))
    rwa [hS] at key

/-- P2:L2299. -/
theorem _root_.SigmaModel.HistoryLogAgreement.proof_of (hAgree : HistoryJetAgreement.Stmt)
    (hFactor : HistoryJetFactorization.Stmt) (hPoly : HistoryLogPolynomial.Stmt)
    (hCancel : ProbLogJetCancellation.Stmt.{0}) (hLip : ProbLogJetLipschitz.Stmt) :
    HistoryLogAgreement.Stmt := by
  intro α hα
  obtain ⟨v₁, hv₁, hA⟩ := hAgree α hα
  obtain ⟨v₂, hv₂, hD⟩ := SigmaModel.HistoryLogDecay.proof_of hFactor hPoly hCancel hLip α hα
  obtain ⟨v₃, _, hF⟩ := hFactor α hα
  refine ⟨min (v₁ / 8) (v₂ / 2), by positivity, ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, hb₁, hA⟩ := hA n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₂, c₂, b₂, hB₂, hc₂, hb₂, hD⟩ := hD n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₃, c₃, b₃, hB₃, hc₃, hb₃, hF⟩ := hF n hn C P c₀ cPath sStar hC hc₀ hcPath
  have hM : (0 : ℝ) ≤ max 1 B₃ := zero_le_one.trans (le_max_left _ _)
  choose K₁ hK₁ hl using fun m => hLip m (max 1 B₃) hM
  let K : ℝ := ∑ m ∈ Finset.range 10, K₁ m
  have hK : ∀ m ≤ 9, K₁ m ≤ K := fun m hm => Finset.single_le_sum
    (f := K₁) (fun i _ => hK₁ i) (Finset.mem_range.mpr (by omega))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => hK₁ i
  refine ⟨K * B₁ * Real.exp v₁ + 2 * B₂ * Real.exp (4 * v₂), min c₁ c₂, max b₁ (max b₂ b₃),
    by positivity, lt_min hc₁ hc₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi E hE r hr r' hr' m I w hI hw i l hag
  have hb1 : b₁ ≤ d.b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ d.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb3 : b₃ ≤ d.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hdb : 0 ≤ d.b := by linarith
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  set D := diameter (d.blockOf ∘ I) with hDdef
  set v := min (v₁ / 8) (v₂ / 2) with hvdef
  have hvle₁ : v ≤ v₁ / 8 := min_le_left _ _
  have hvle₂ : v ≤ v₂ / 2 := min_le_right _ _
  have hv : 0 < v := by positivity
  have hcle₁ : min c₁ c₂ * d.b ≤ c₁ * d.b := mul_le_mul_of_nonneg_right (min_le_left _ _) hdb
  have hcle₂ : min c₁ c₂ * d.b ≤ c₂ * d.b := mul_le_mul_of_nonneg_right (min_le_right _ _) hdb
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  by_cases hcase : l < 8 ∨ l ≤ 2 * D
  · have h1 := hD R hR X Y J d hb2 hd hs hi E hE r hr m I w hI hw
    have h2 := hD R hR X Y J d hb2 hd hs hi E hE r' hr' m I w hI hw
    have he : Real.exp (-c₂ * d.b - v₂ * (D : ℝ)) ≤
        Real.exp (4 * v₂) * Real.exp (-min c₁ c₂ * d.b - v * l) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlD : (l : ℝ) ≤ 8 + 2 * D := by
        exact_mod_cast (by omega : l ≤ 8 + 2 * D)
      have : v * l ≤ v₂ / 2 * l := mul_le_mul_of_nonneg_right hvle₂ hl0
      nlinarith
    calc _ ≤ |d.logJet E r I w| + |d.logJet E r' I w| := abs_sub _ _
      _ ≤ 2 * B₂ * (Real.exp (4 * v₂) * Real.exp (-min c₁ c₂ * d.b - v * l)) := by
        have := mul_le_mul_of_nonneg_left he hB₂.le
        linarith
      _ ≤ _ := by
        have : 0 ≤ K * B₁ * Real.exp v₁ * Real.exp (-min c₁ c₂ * d.b - v * l) := by positivity
        linarith
  · push Not at hcase
    obtain ⟨hl8, hDl⟩ := hcase
    have hs1 : 1 ≤ l / 8 := by omega
    have hjet : ∀ A : Finset (Fin m), A.Nonempty →
        |d.normalizedJet E r I w A - d.normalizedJet E r' I w A| ≤
          B₁ * Real.exp (-c₁ * d.b - v₁ * ((l / 8 : ℕ) : ℝ)) := by
      intro A hAne
      refine hA R hR X Y J d hb1 hd hs hi E hE r hr r' hr' m I w hI hw A hAne (l / 8) hs1 ?_
      intro z hz
      apply hag z
      obtain ⟨y, hy, hdist⟩ := (Finset.mem_filter.mp hz).2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      apply CompactLocalCentres.mem_ball_of_dist_le
      rw [SquareTorus.siteDist_comm]
      have h1 := CompactLocalCentres.siteDist_triangle (d.blockOf z) (d.blockOf (I k))
        (d.blockOf (I i))
      have h2 : siteDist (d.blockOf (I k)) (d.blockOf (I i)) ≤ D :=
        CompactLocalCentres.siteDist_le_diameter (d.blockOf ∘ I) k i
      simp only [Function.comp_apply] at hdist
      omega
    obtain ⟨hz, hbd, -⟩ := hF R hR X Y J d hb3 hd hs hi E hE r hr m I w hI hw
    obtain ⟨hz', hbd', -⟩ := hF R hR X Y J d hb3 hd hs hi E hE r' hr' m I w hI hw
    have hexp1 : Real.exp (-c₃ * d.b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hbox : ∀ {z : ℝ}, |z| ≤ B₃ * Real.exp (-c₃ * d.b) → |z| ≤ max 1 B₃ := fun h =>
      h.trans ((mul_le_of_le_one_right hB₃.le hexp1).trans (le_max_right _ _))
    rw [hPoly n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs E hE r hr m I w hI,
      hPoly n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs E hE r' hr' m I w hI]
    have key := hl m Finset.univ (d.normalizedJet E r I w) (d.normalizedJet E r' I w)
      (B₁ * Real.exp (-c₁ * d.b - v₁ * ((l / 8 : ℕ) : ℝ))) (by positivity) (by
        intro t _
        rcases t.eq_empty_or_nonempty with h | h
        · subst h
          rw [hz, hz']
          simp only [abs_one, sub_self, abs_zero]
          exact ⟨le_max_left _ _, le_max_left _ _, by positivity⟩
        · exact ⟨hbox (hbd t h), hbox (hbd' t h), hjet t h⟩)
    refine key.trans ?_
    have he : Real.exp (-c₁ * d.b - v₁ * ((l / 8 : ℕ) : ℝ)) ≤
        Real.exp v₁ * Real.exp (-min c₁ c₂ * d.b - v * l) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hfl : (l : ℝ) ≤ 8 * ((l / 8 : ℕ) : ℝ) + 8 := by
        exact_mod_cast (by omega : l ≤ 8 * (l / 8) + 8)
      have : v * l ≤ v₁ / 8 * l := mul_le_mul_of_nonneg_right hvle₁ hl0
      nlinarith
    calc K₁ m * (B₁ * Real.exp (-c₁ * d.b - v₁ * ((l / 8 : ℕ) : ℝ)))
        ≤ K * (B₁ * (Real.exp v₁ * Real.exp (-min c₁ c₂ * d.b - v * l))) := by
          apply mul_le_mul (hK m hm9) (mul_le_mul_of_nonneg_left he hB₁.le) (by positivity) hK0
      _ ≤ _ := by
        have : 0 ≤ 2 * B₂ * Real.exp (4 * v₂) * Real.exp (-min c₁ c₂ * d.b - v * l) := by
          positivity
        linarith

end

end SigmaModel.HistLog
