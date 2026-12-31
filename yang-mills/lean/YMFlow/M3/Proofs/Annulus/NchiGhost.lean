module

public import YMFlow.M3.Proofs.Annulus.NchiTail

/-!
# l.annulus, helper: the ghost graphs with `𝒩^χ` (B:976-986)

With the data of l.insert for `𝒩^χ` (`InsN`: the frames are `N̊^χ` plus `FN`; `InsBdN`: the bounds of `FN`; `InsNs`:
the frames are smaller than every power of `R⁻¹` for `|x - m| ≤ R/2` and `|x - m| ≥ 3R`): the ghost graph with `𝒩^χ`
at the first (`nchi_slot1`) and at the second slot (`nchi_slot2`) is the integral of its continuum loop up to `C R⁻¹`
(`gen_ghost2`: on `R/4 ≤ |z| ≤ 4R` by `gen_pt`, near by `InsNs`, far by `frame_far`); hence `NchiGhost` (`nchi_ghost`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT n3)
open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

/-- The bounds of l.insert for `FN`. -/
def InsBdN (FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (Cd : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (R : ℝ), 2 ≤ R → ∀ (j : Fin 3) (i' : Dir) (α β : LieIdx N) (x : Dir → ℝ),
    ‖iteratedFDeriv ℝ m (FN R j i' α β) x‖ ≤ Cd m * R ^ (-5 + 2 * (j : ℝ) - m)

/-- The smallness of `𝒩^χ` near and far (l.insert). -/
def InsNs (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (X : Lie N) (Cs : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (R : ℝ), 2 ≤ R → ∀ (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N),
    (enorm4 (ptR x - midpt e') ≤ R / 2 ∨ 3 * R ≤ enorm4 (ptR x - midpt e')) →
      |taylorCoeff j (fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' α β)| ≤ Cs k * R ^ (-(k : ℝ))

lemma bdR_FN {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (hcd : ∀ R j i' α β, ContDiff ℝ ∞ (FN R j i' α β)) {Cd : ℕ → ℝ} (hb : InsBdN FN Cd) (j : Fin 3) (a : Dir)
    (α β : LieIdx N) :
    BdR (OA (1 / 8) 8) (-(((3 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1 (fun R => FN R j a α β) :=
  ((BdR.global (e := -5 + 2 * ((j : ℕ) : ℤ))
    (fun R _ => (hcd R j a α β).of_le (WithTop.coe_le_coe.2 le_top))
    (fun q R hR z => by have := hb q R (by linarith) j a α β z; push_cast; exact this) (1 / 8) 8).mono
    le_rfl (Nat.zero_le 1)).of_eq (by push_cast; ring)

lemma agree_N {W0 : LocalTerms N c' Cj'} {X : Lie N}
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN) {R : ℝ} (hR : 32 ≤ R)
    (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N) (h1 : 1 ≤ enorm4 (ptR x - midpt e')) :
    taylorCoeff j (fun t => ((NchiKer W0 χ X R).frame X ptSites linkSites t x e' -
      LNchi χ X e'.2 t R (ptR x - midpt e')) α β) = FN R j e'.2 α β (ptR x - midpt e') := by
  have hz : ptR x - midpt e' ≠ 0 := ne_zero_of_enorm4 (by linarith)
  have := hN R (by linarith) j x e' α β
  simpa only [extZero, hz, if_false, LNchi] using this

lemma n3_small {W0 : LocalTerms N c' Cj'} {X : Lie N} {Cs : ℕ → ℝ} (hs : InsNs W0 χ X Cs) (k : ℕ) {R : ℝ}
    (hR : 2 ≤ R) (x : Pt ℤ) (e' : Link ℤ)
    (h : enorm4 (ptR x - midpt e') ≤ R / 2 ∨ 3 * R ≤ enorm4 (ptR x - midpt e')) (γ β : LieIdx N) :
    n3 (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β) ≤ 3 * Cs k * (R ^ k)⁻¹ := by
  have e : R ^ (-(k : ℝ)) = (R ^ k)⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
  have h0 : |taylorCoeff 0 (fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β)| ≤ _ :=
    hs k R hR 0 x e' γ β h
  have h1 : |taylorCoeff 1 (fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β)| ≤ _ :=
    hs k R hR 1 x e' γ β h
  have h2 : |taylorCoeff 2 (fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β)| ≤ _ :=
    hs k R hR 2 x e' γ β h
  rw [e] at h0 h1 h2
  show |taylorCoeff 0 _| + |taylorCoeff 1 _| + |taylorCoeff 2 _| ≤ _
  linarith

lemma sep_bds (o z : Dir → ℝ) (ho : enorm4 o = 1 / 2) :
    enorm4 (o - z) ≤ enorm4 z + 1 / 2 ∧ enorm4 z ≤ enorm4 (o - z) + 1 / 2 ∧
      enorm4 (o + z) ≤ enorm4 z + 1 / 2 ∧ enorm4 z ≤ enorm4 (o + z) + 1 / 2 := by
  have a1 := enorm4_sub_le o z
  have a2 := enorm4_sub_le o (o - z)
  have a3 := YMFlow.Lib.Taylor.enorm4_add_le o z
  have a4 := enorm4_sub_le (o + z) o
  rw [sub_sub_cancel] at a2
  rw [add_sub_cancel_left] at a4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma rpow5 {C R : ℝ} (hR : 32 ≤ R) :
    C * ((R ^ 2)⁻¹ * (R ^ 3)⁻¹ * (R ^ 3)⁻¹) * R⁻¹ * R ^ 4 = C * (R ^ 5)⁻¹ := by
  have : 0 < R := by linarith
  field_simp

lemma fs_ann {f : ℝ → (Dir → ℝ) → ℝ} (h : ∀ R, 0 < R → ∀ y, f R y ≠ 0 → R ≤ enorm4 y ∧ enorm4 y ≤ 2 * R) (R : ℝ)
    (hR : 32 ≤ R) (y : Dir → ℝ) (hy : f R y ≠ 0) : R / 2 ≤ enorm4 y ∧ enorm4 y ≤ 3 * R := by
  have := h R (by linarith) y hy
  exact ⟨by linarith, by linarith⟩

/-- **The ghost graph with `𝒩^χ` at the first slot.** -/
theorem nchi_slot1 (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN)
    (hcd : ∀ R j i' α β, ContDiff ℝ ∞ (FN R j i' α β)) {Cd : ℕ → ℝ} (hb : InsBdN FN Cd) {Cs : ℕ → ℝ}
    (hs : InsNs W0 χ X Cs) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (NchiKer W0 χ X R).labGF
        (M3.nOf X (S R)).labGF (G R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (fun _ => 1) (NchiKer W0 χ X R).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 -
        ∑ s : Dir × Dir × Bool × Bool, ∫ y, fN1 χ X s.1 s.2.1 R y| ≤ C * R⁻¹ := by
  choose FG FS FF hFG using hF.2.1
  have hF3 : ∀ (j : Fin 3) a d α β, BdR (OA (1 / 8) 8) (-(((2 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FG j a d α β) := fun j a d α β =>
    (BdR.fund ((hFG j).1 a d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  have hF2 : ∀ (j : Fin 3) d α β, BdR (OA (1 / 8) 8) (-(((3 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FF j d α β) := fun j d α β =>
    (BdR.fund ((hFG j).2.2.1 d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  obtain ⟨Cp, hCp0, hCp⟩ := gen_pt X (m3 := 2) (m2 := 3) (m1 := 3) G (fun R => M3.nOf X (S R))
    (fun R => NchiKer W0 χ X R) (LGc X) (LNc X) (LNchi χ X) (fun a d => cline_Gcirc X a d)
    (fun d => cline_Ncirc X d) (fun a => cline_Nchi hχ X a) (fun _ => FG) (fun _ => FF) FN hF3 hF2
    (bdR_FN hcd hb)
    (fun R hR j e e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.1 e e' α β h1)
    (fun R hR j x e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.2.2 x e' α β h1)
    (fun R hR j x e' α β h1 => agree_N hN hR j x e' α β h1)
  obtain ⟨Q, hQ0, M0, hQ⟩ := slot1_bd hX hF
  obtain ⟨CF, hCF0, hCF⟩ := frame_far hχ W0 hX hN (M0 + 11)
  refine gen_ghost2 X G (fun R => M3.nOf X (S R)) (fun R => NchiKer W0 χ X R) (fun R hR => ?_) (fN1 χ X)
    (bdR_fN1 hχ X) (fun a d => fs_ann (fun R hR y hy => fN1_supp hχ X a d hR hy))
    ⟨Cp, hCp0, fun R hR a d b' b v h1 h2 => ?_⟩
    ⟨Q * (3 * |Cs (M0 + 7)|), by positivity, fun R hR a d b' b v hz => ?_⟩
    ⟨Q * CF * 3 ^ M0 * 2 ^ (M0 + 11), by positivity, fun R hR a d b' b v hz => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCG, hCS, -⟩ := hF.1 R (by linarith)
    exact Or.inl ⟨commColourX_mul_gen (YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCS)
      (commColourX_adj X), YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCG⟩
  · have := hCp R hR a d b' b v h1 h2
    rw [rpow5 hR] at this
    exact this
  · have hR2 : 2 ≤ R := by linarith
    set z := midpt ((0 : Pt ℤ), a) - midpt (v, d) with hzd
    have hw := YMFlow.Lib.Misc.enorm4_nonneg z
    obtain ⟨s1, -, -, -⟩ := sep_bds (ptR (endp (v, d) b) - midpt (v, d)) z (endp_off4 _ _)
    have esep : ptR (endp (v, d) b) - midpt (v, d) - z = ptR (endp (v, d) b) - midpt ((0 : Pt ℤ), a) := by
      simp only [z]; abel
    rw [esep] at s1
    have hn : ∀ γ β, n3 (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t (endp (v, d) b)
        ((0 : Pt ℤ), a) γ β) ≤ 3 * |Cs (M0 + 7)| * (R ^ (M0 + 7))⁻¹ := fun γ β =>
      (n3_small hs (M0 + 7) hR2 (endp (v, d) b) ((0 : Pt ℤ), a) (Or.inl (by linarith)) γ β).trans
        (by gcongr; exact le_abs_self _)
    refine (hQ R hR2 _ a d b' b v _ (by positivity) hn).trans ?_
    exact near_num hQ0 (by linarith) (by positivity) (by linarith) le_rfl (by positivity)
  · have hR2 : 2 ≤ R := by linarith
    set z := midpt ((0 : Pt ℤ), a) - midpt (v, d) with hzd
    have hw := YMFlow.Lib.Misc.enorm4_nonneg z
    obtain ⟨-, s2, -, -⟩ := sep_bds (ptR (endp (v, d) b) - midpt (v, d)) z (endp_off4 _ _)
    have esep : ptR (endp (v, d) b) - midpt (v, d) - z = ptR (endp (v, d) b) - midpt ((0 : Pt ℤ), a) := by
      simp only [z]; abel
    rw [esep] at s2
    have hs0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp (v, d) b) - midpt ((0 : Pt ℤ), a))
    have hn := hCF R hR2 (endp (v, d) b) ((0 : Pt ℤ), a) (by linarith)
    refine (hQ R hR2 _ a d b' b v _ (mul_nonneg hCF0 (inv_nonneg.2 (pow_nonneg (by linarith) _))) hn).trans ?_
    exact far_num hQ0 hCF0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
      (mul_nonneg hCF0 (inv_nonneg.2 (pow_nonneg (by linarith) _)))

/-- **The ghost graph with `𝒩^χ` at the second slot.** -/
theorem nchi_slot2 (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN)
    (hcd : ∀ R j i' α β, ContDiff ℝ ∞ (FN R j i' α β)) {Cd : ℕ → ℝ} (hb : InsBdN FN Cd) {Cs : ℕ → ℝ}
    (hs : InsNs W0 χ X Cs) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (M3.nOf X (S R)).labGF
        (NchiKer W0 χ X R).labGF (G R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (NchiKer W0 χ X R).labGF (G R).labFF 2 -
        ∑ s : Dir × Dir × Bool × Bool, ∫ y, fN2 χ X s.1 s.2.1 R y| ≤ C * R⁻¹ := by
  choose FG FS FF hFG using hF.2.1
  have hF3 : ∀ (j : Fin 3) a d α β, BdR (OA (1 / 8) 8) (-(((2 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FG j a d α β) := fun j a d α β =>
    (BdR.fund ((hFG j).1 a d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  have hF1 : ∀ (j : Fin 3) d α β, BdR (OA (1 / 8) 8) (-(((3 : ℕ) : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1
      (fun _ => FF j d α β) := fun j d α β =>
    (BdR.fund ((hFG j).2.2.1 d α β) (a := 1 / 8) (b := 8) (by norm_num)).of_eq (by push_cast; ring)
  obtain ⟨Cp, hCp0, hCp⟩ := gen_pt X (m3 := 2) (m2 := 3) (m1 := 3) G (fun R => NchiKer W0 χ X R)
    (fun R => M3.nOf X (S R)) (LGc X) (LNchi χ X) (LNc X) (fun a d => cline_Gcirc X a d)
    (fun d => cline_Nchi hχ X d) (fun a => cline_Ncirc X a) (fun _ => FG) FN (fun _ => FF) hF3
    (bdR_FN hcd hb) hF1
    (fun R hR j e e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.1 e e' α β h1)
    (fun R hR j x e' α β h1 => agree_N hN hR j x e' α β h1)
    (fun R hR j x e' α β h1 => (hFG j).2.2.2 R (by linarith) |>.2.2 x e' α β h1)
  obtain ⟨Q, hQ0, M0, hQ⟩ := slot2_bd hX hF
  obtain ⟨CF, hCF0, hCF⟩ := frame_far hχ W0 hX hN (M0 + 11)
  refine gen_ghost2 X G (fun R => NchiKer W0 χ X R) (fun R => M3.nOf X (S R)) (fun R hR => ?_) (fN2 χ X)
    (bdR_fN2 hχ X) (fun a d => fs_ann (fun R hR y hy => fN2_supp hχ X a d hR hy))
    ⟨Cp, hCp0, fun R hR a d b' b v h1 h2 => ?_⟩
    ⟨Q * (3 * |Cs (M0 + 7)|), by positivity, fun R hR a d b' b v hz => ?_⟩
    ⟨Q * CF * 3 ^ M0 * 2 ^ (M0 + 11), by positivity, fun R hR a d b' b v hz => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCS, -⟩ := hF.1 R (by linarith)
    exact Or.inr (commColourX_mul_gen (YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCS) (commColourX_adj X))
  · have := hCp R hR a d b' b v h1 h2
    rw [rpow5 hR] at this
    exact this
  · have hR2 : 2 ≤ R := by linarith
    set z := midpt ((0 : Pt ℤ), a) - midpt (v, d) with hzd
    have hw := YMFlow.Lib.Misc.enorm4_nonneg z
    obtain ⟨-, -, s1, -⟩ := sep_bds (ptR (endp ((0 : Pt ℤ), a) b') - midpt ((0 : Pt ℤ), a)) z (endp_off4 _ _)
    have esep : ptR (endp ((0 : Pt ℤ), a) b') - midpt ((0 : Pt ℤ), a) + z = ptR (endp ((0 : Pt ℤ), a) b') - midpt (v, d) := by
      simp only [z]; abel
    rw [esep] at s1
    have hn : ∀ γ β, n3 (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t (endp ((0 : Pt ℤ), a) b')
        (v, d) γ β) ≤ 3 * |Cs (M0 + 7)| * (R ^ (M0 + 7))⁻¹ := fun γ β =>
      (n3_small hs (M0 + 7) hR2 (endp ((0 : Pt ℤ), a) b') (v, d) (Or.inl (by linarith)) γ β).trans
        (by gcongr; exact le_abs_self _)
    refine (hQ R hR2 _ a d b' b v _ (by positivity) hn).trans ?_
    exact near_num hQ0 (by linarith) (by positivity) (by linarith) le_rfl (by positivity)
  · have hR2 : 2 ≤ R := by linarith
    set z := midpt ((0 : Pt ℤ), a) - midpt (v, d) with hzd
    have hw := YMFlow.Lib.Misc.enorm4_nonneg z
    obtain ⟨-, -, -, s2⟩ := sep_bds (ptR (endp ((0 : Pt ℤ), a) b') - midpt ((0 : Pt ℤ), a)) z (endp_off4 _ _)
    have esep : ptR (endp ((0 : Pt ℤ), a) b') - midpt ((0 : Pt ℤ), a) + z = ptR (endp ((0 : Pt ℤ), a) b') - midpt (v, d) := by
      simp only [z]; abel
    rw [esep] at s2
    have hs0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp ((0 : Pt ℤ), a) b') - midpt (v, d))
    have hn := hCF R hR2 (endp ((0 : Pt ℤ), a) b') (v, d) (by linarith)
    refine (hQ R hR2 _ a d b' b v _ (mul_nonneg hCF0 (inv_nonneg.2 (pow_nonneg (by linarith) _))) hn).trans ?_
    exact far_num hQ0 hCF0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
      (mul_nonneg hCF0 (inv_nonneg.2 (pow_nonneg (by linarith) _)))

/-- **`NchiGhost`** from the data of l.insert for `𝒩^χ`. -/
theorem nchi_ghost (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN)
    (hcd : ∀ R j i' α β, ContDiff ℝ ∞ (FN R j i' α β)) {Cd : ℕ → ℝ} (hb : InsBdN FN Cd) {Cs : ℕ → ℝ}
    (hs : InsNs W0 χ X Cs) : NchiGhost W0 χ G S X := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := nchi_slot1 hχ W0 hX G S hF hN hcd hb hs
  obtain ⟨C₂, hC₂0, hC₂⟩ := nchi_slot2 hχ W0 hX G S hF hN hcd hb hs
  refine ⟨(C₁ + C₂) / 2, by positivity, fun R hR hcv => ?_⟩
  obtain ⟨-, -, -, h3⟩ := hcv
  have e1 := hC₁ R hR (h3 2).2.2.2.1
  have e2 := hC₂ R hR (h3 2).2.2.2.2.1
  have i1 := int_graph (f := fun a d => fN1 χ X a d R) (fun a d => fN1_int hχ X a d hR)
  have i2 := int_graph (f := fun a d => fN2 χ X a d R) (fun a d => fN2_int hχ X a d hR)
  simp only [fN1_ident, fN2_ident]
  rw [i1.2, i2.2]
  set g1 := (oneLatticeG X).ghostGraph (fun _ => 1) (NchiKer W0 χ X R).labGF (M3.nOf X (S R)).labGF (G R).labFF 2
  set g2 := (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (NchiKer W0 χ X R).labGF (G R).labFF 2
  set I1 := ∑ s : Dir × Dir × Bool × Bool, ∫ y, fN1 χ X s.1 s.2.1 R y
  set I2 := ∑ s : Dir × Dir × Bool × Bool, ∫ y, fN2 χ X s.1 s.2.1 R y
  have e : (1 / 2 : ℝ) * (g1 + g2) - ((1 / 2) * I1 + (1 / 2) * I2) = (1 / 2) * (g1 - I1) + (1 / 2) * (g2 - I2) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have : (C₁ + C₂) / 2 * R⁻¹ = 1 / 2 * (C₁ * R⁻¹) + 1 / 2 * (C₂ * R⁻¹) := by ring
  rw [this]
  gcongr

end YMFlow.M3.Proofs.Annulus
