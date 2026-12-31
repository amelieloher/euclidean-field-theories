module

public import YMFlow.M3.Proofs.Annulus.SmallBd
public import YMFlow.M3.Proofs.Annulus.VarHyp
public import YMFlow.Lib.Misc.XQ1

/-!
# l.annulus, helper: the ghost graphs for `2 ≤ R ≤ 32`

Every ghost graph of (e.reduction) is bounded for `2 ≤ R ≤ 32` (`ghost_bdd` with the loop bounds of `slot1_bd`,
`slot2_bd`, `loop_W`): the main ghost graph (`small_main`), the four graphs with `𝒩̇` (`small_dot`), the two with
`𝒩^χ` (`small_nchi1`, `small_nchi2`) and the one with `𝒢^χ` (`small_g3`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT n3)
open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

lemma comm_GS {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) {R : ℝ} (hR : 2 ≤ R) :
    (M3.nOf X (S R)).CommColourX X ∧ (G R).CommColourX X := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCG, hCS, -⟩ := hF.1 R hR
  exact ⟨commColourX_mul_gen (YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCS) (commColourX_adj X),
    YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCG⟩

/-- A weight times a loop, bounded by a power of `3 + w` where the weight does not vanish. -/
lemma pt_decay {c T Kc A w B : ℝ} {M : ℕ} (hKc : 0 ≤ Kc) (hA : 0 ≤ A) (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hc : |c| ≤ Kc) (hT : |T| ≤ A * (3 + w) ^ M) (hs : c ≠ 0 → w ≤ B) :
    |c * T| ≤ Kc * A * (3 + B) ^ M * (1 + B) ^ 8 * ((1 + w) ^ 8)⁻¹ := by
  by_cases h0 : c = 0
  · rw [h0, zero_mul, abs_zero]; positivity
  · have h := decay_le hA hw (hs h0) hT
    rw [abs_mul]
    calc |c| * |T| ≤ Kc * (A * (3 + B) ^ M * (1 + B) ^ 8 * ((1 + w) ^ 8)⁻¹) :=
          mul_le_mul hc h (abs_nonneg _) hKc
      _ = _ := by ring

lemma n3_N32 {W0 : LocalTerms N c' Cj'} {X : Lie N} (hX : ‖X‖ ≤ 1) {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) :
    ∃ KN, 0 ≤ KN ∧ ∃ mN : ℕ, ∀ R, 2 ≤ R → R ≤ 32 → ∀ (x : Pt ℤ) (e : Link ℤ) (γ β : LieIdx N),
      n3 (tT fun t => (M3.nOf X (S R)).frame X ptSites linkSites t x e γ β) ≤
        KN * (1 + enorm4 (ptR x) + enorm4 (midpt e)) ^ mN := by
  obtain ⟨KN, hKN0, mN, hN⟩ := growth_N hX hF
  refine ⟨KN * 32, by positivity, mN, fun R hR hR' x e γ β => (hN R hR x e γ β).trans ?_⟩
  have hl := one_add_log_le (by linarith : (0 : ℝ) < R)
  have := YMFlow.Lib.Misc.enorm4_nonneg (ptR x)
  have := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
  gcongr
  linarith

/-- **A loop with a kernel of polynomial growth at the first slot**, `2 ≤ R ≤ 32`. -/
lemma slot1_small {W0 : LocalTerms N c' Cj'} {X : Lie N} (hX : ‖X‖ ≤ 1) {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) :
    ∃ Q, 0 ≤ Q ∧ ∃ M0 : ℕ, ∀ R, 2 ≤ R → R ≤ 32 → ∀ (K : TKer N (Pt ℤ) (Link ℤ)) (Bn : ℝ) (m : ℕ), 0 ≤ Bn →
      (∀ (x : Pt ℤ) (e : Link ℤ) (γ β : LieIdx N), n3 (tT fun t => K.frame X ptSites linkSites t x e γ β) ≤
        Bn * (1 + enorm4 (ptR x) + enorm4 (midpt e)) ^ m) →
      ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ), |tT (gLoop X K (M3.nOf X (S R)) (G R) a d b' b v) 2| ≤
        Q * Bn * (3 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ (M0 + m) := by
  obtain ⟨Q, hQ0, M0, hQ⟩ := slot1_bd hX hF
  refine ⟨Q * 32 ^ 2, by positivity, M0, fun R hR hR' K Bn m hBn hK a d b' b v => ?_⟩
  have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  refine (hQ R hR K a d b' b v _ (by positivity) fun γ β => (slots_of_growth hBn hK a d b' b v γ β).1).trans ?_
  set w := enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  have h2 : R ^ 2 ≤ 32 ^ 2 := pow_le_pow_left₀ (by linarith) hR' 2
  have e : Q * R ^ 2 * (3 + w) ^ M0 * (Bn * (3 + w) ^ m) = (Q * Bn * (3 + w) ^ M0 * (3 + w) ^ m) * R ^ 2 := by
    ring
  rw [e, pow_add]
  calc (Q * Bn * (3 + w) ^ M0 * (3 + w) ^ m) * R ^ 2 ≤ (Q * Bn * (3 + w) ^ M0 * (3 + w) ^ m) * 32 ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **A loop with a kernel of polynomial growth at the second slot**, `2 ≤ R ≤ 32`. -/
lemma slot2_small {W0 : LocalTerms N c' Cj'} {X : Lie N} (hX : ‖X‖ ≤ 1) {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) :
    ∃ Q, 0 ≤ Q ∧ ∃ M0 : ℕ, ∀ R, 2 ≤ R → R ≤ 32 → ∀ (K : TKer N (Pt ℤ) (Link ℤ)) (Bn : ℝ) (m : ℕ), 0 ≤ Bn →
      (∀ (x : Pt ℤ) (e : Link ℤ) (γ β : LieIdx N), n3 (tT fun t => K.frame X ptSites linkSites t x e γ β) ≤
        Bn * (1 + enorm4 (ptR x) + enorm4 (midpt e)) ^ m) →
      ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ), |tT (gLoop X (M3.nOf X (S R)) K (G R) a d b' b v) 2| ≤
        Q * Bn * (3 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ (M0 + m) := by
  obtain ⟨Q, hQ0, M0, hQ⟩ := slot2_bd hX hF
  refine ⟨Q * 32 ^ 2, by positivity, M0, fun R hR hR' K Bn m hBn hK a d b' b v => ?_⟩
  have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  refine (hQ R hR K a d b' b v _ (by positivity) fun γ β => (slots_of_growth hBn hK a d b' b v γ β).2).trans ?_
  set w := enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  have h2 : R ^ 2 ≤ 32 ^ 2 := pow_le_pow_left₀ (by linarith) hR' 2
  have e : Q * R ^ 2 * (3 + w) ^ M0 * (Bn * (3 + w) ^ m) = (Q * Bn * (3 + w) ^ M0 * (3 + w) ^ m) * R ^ 2 := by
    ring
  rw [e, pow_add]
  calc (Q * Bn * (3 + w) ^ M0 * (3 + w) ^ m) * R ^ 2 ≤ (Q * Bn * (3 + w) ^ M0 * (3 + w) ^ m) * 32 ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **The main ghost graph is bounded for `2 ≤ R ≤ 32`.** -/
theorem small_main (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 →
      Summable (fun p => |(oneLatticeG X).ghostSummand (psi1 χ R) (M3.nOf X (S R)).labGF
        (M3.nOf X (S R)).labGF (G R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (psi1 χ R) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF (G R).labFF 2| ≤ C := by
  obtain ⟨D, hD0, hD⟩ := ghost_bdd (N := N)
  obtain ⟨Q, hQ0, M0, hQ⟩ := slot1_small hX hF
  obtain ⟨KN, hKN0, mN, hN⟩ := n3_N32 hX hF
  obtain ⟨Kψ, hKψ⟩ := psi1_bound hχ
  have hKψ0 : 0 ≤ Kψ := (abs_nonneg _).trans (hKψ 1 one_pos 0)
  refine ⟨Kψ * (Q * KN) * (3 + 64) ^ (M0 + mN) * (1 + 64) ^ 8 * D, by positivity, fun R hR hR' hs => ?_⟩
  refine hD X _ _ _ _ (Or.inl (comm_GS hF hR)) _ (by positivity) (fun a d b' b v => ?_) hs
  have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
  exact pt_decay hKψ0 (by positivity) hw (by norm_num) (hKψ R (by linarith) _)
    (hQ R hR hR' _ KN mN hKN0 (hN R hR hR') a d b' b v)
    (fun h => by have := (psi1_supp hχ (by linarith) h).2; linarith)

/-- **The ghost graphs with `𝒩̇` are bounded for `2 ≤ R ≤ 32`.** -/
theorem small_dot (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 →
      (Summable (fun p => |(oneLatticeG X).ghostSummand (chiR χ R) (M3.NdotKer X).labGF (M3.nOf X (S R)).labGF
        (G R).labFF 2 p|) →
        |(oneLatticeG X).ghostGraph (chiR χ R) (M3.NdotKer X).labGF (M3.nOf X (S R)).labGF (G R).labFF 2| ≤ C) ∧
      (Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1)
        ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 p|) →
        |(oneLatticeG X).ghostGraph (fun _ => 1) ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF
          (M3.nOf X (S R)).labGF (G R).labFF 2| ≤ C) ∧
      (Summable (fun p => |(oneLatticeG X).ghostSummand (chiR χ R) (M3.nOf X (S R)).labGF (M3.NdotKer X).labGF
        (G R).labFF 2 p|) →
        |(oneLatticeG X).ghostGraph (chiR χ R) (M3.nOf X (S R)).labGF (M3.NdotKer X).labGF (G R).labFF 2| ≤ C) ∧
      (Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (M3.nOf X (S R)).labGF
        ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (G R).labFF 2 p|) →
        |(oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF
          ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (G R).labFF 2| ≤ C) := by
  obtain ⟨D, hD0, hD⟩ := ghost_bdd (N := N)
  obtain ⟨Q₁, hQ₁, M₁, hQ1⟩ := slot1_small hX hF
  obtain ⟨Q₂, hQ₂, M₂, hQ2⟩ := slot2_small hX hF
  obtain ⟨KD, hKD0, mD, hKD⟩ := growth_Ndot hX hF
  set C₁ := 1 * (Q₁ * KD) * (3 + 65) ^ (M₁ + mD) * (1 + 65) ^ 8
  set C₂ := 1 * (Q₂ * KD) * (3 + 65) ^ (M₂ + mD) * (1 + 65) ^ 8
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨(C₁ + C₂) * D, by positivity, fun R hR hR' => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨hN, hG⟩ := comm_GS hF hR
  have hD' : ∀ C, 0 ≤ C → C ≤ C₁ + C₂ → C * D ≤ (C₁ + C₂) * D := fun C _ h => mul_le_mul_of_nonneg_right h hD0
  have one1 : |(1 : ℝ)| ≤ 1 := by rw [abs_one]
  have chi1 : ∀ y, |chiR χ R y| ≤ 1 := fun y => YMFlow.Lib.Misc.chiR_abs hχ R y
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · refine (hD X _ _ _ _ (Or.inl ⟨hN, hG⟩) C₁ hC₁ (fun a d b' b v => ?_) hs).trans (hD' _ hC₁ (by linarith))
    have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
    exact pt_decay zero_le_one (by positivity) hw (by norm_num) (chi1 _) (hQ1 R hR hR' _ KD mD hKD0 hKD a d b' b v)
      (fun h => by have := YMFlow.Lib.Misc.chiR_supp hχ hR0 h; linarith)
  · refine (hD X _ _ _ _ (Or.inl ⟨hN, hG⟩) C₁ hC₁ (fun a d b' b v => ?_) hs).trans (hD' _ hC₁ (by linarith))
    have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
    rw [gLoop_cut1, tT_cmul2, one_mul]
    obtain ⟨-, s2, -, -⟩ := sep_bds (ptR (endp (v, d) b) - midpt (v, d)) (midpt ((0 : Pt ℤ), a) - midpt (v, d))
      (endp_off4 _ _)
    have esep : ptR (endp (v, d) b) - midpt (v, d) - (midpt ((0 : Pt ℤ), a) - midpt (v, d)) =
        ptR (endp (v, d) b) - midpt ((0 : Pt ℤ), a) := by abel
    rw [esep] at s2
    exact pt_decay zero_le_one (by positivity) hw (by norm_num) (chi1 _) (hQ1 R hR hR' _ KD mD hKD0 hKD a d b' b v)
      (fun h => by have := YMFlow.Lib.Misc.chiR_supp hχ hR0 h; linarith)
  · refine (hD X _ _ _ _ (Or.inr hN) C₂ hC₂ (fun a d b' b v => ?_) hs).trans (hD' _ hC₂ (by linarith))
    have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
    exact pt_decay zero_le_one (by positivity) hw (by norm_num) (chi1 _) (hQ2 R hR hR' _ KD mD hKD0 hKD a d b' b v)
      (fun h => by have := YMFlow.Lib.Misc.chiR_supp hχ hR0 h; linarith)
  · refine (hD X _ _ _ _ (Or.inr hN) C₂ hC₂ (fun a d b' b v => ?_) hs).trans (hD' _ hC₂ (by linarith))
    have hw := YMFlow.Lib.Misc.enorm4_nonneg (midpt ((0 : Pt ℤ), a) - midpt (v, d))
    rw [gLoop_cut2, tT_cmul2, one_mul]
    obtain ⟨-, -, -, s2⟩ := sep_bds (ptR (endp ((0 : Pt ℤ), a) b') - midpt ((0 : Pt ℤ), a))
      (midpt ((0 : Pt ℤ), a) - midpt (v, d)) (endp_off4 _ _)
    have esep : ptR (endp ((0 : Pt ℤ), a) b') - midpt ((0 : Pt ℤ), a) + (midpt ((0 : Pt ℤ), a) - midpt (v, d)) =
        ptR (endp ((0 : Pt ℤ), a) b') - midpt (v, d) := by abel
    rw [esep] at s2
    exact pt_decay zero_le_one (by positivity) hw (by norm_num) (chi1 _) (hQ2 R hR hR' _ KD mD hKD0 hKD a d b' b v)
      (fun h => by have := YMFlow.Lib.Misc.chiR_supp hχ hR0 h; linarith)

end YMFlow.M3.Proofs.Annulus
