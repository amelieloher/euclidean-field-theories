module

public import YMFlow.M3.Proofs.Annulus.NchiGhost
public import YMFlow.M3.Proofs.Annulus.GDot3
public import YMFlow.M3.Proofs.Annulus.GMainSum

/-!
# l.annulus, helper: tools for bounded `R`

For `2 ≤ R ≤ 32` the ghost graphs are bounded: a ghost graph whose loops decay like `(1+|z|)⁻⁸` is bounded
(`ghost_bdd`); a loop bounded by a power of `3 + |z|` on a bounded set decays (`decay_le`); the frames of `𝒩_R`,
`𝒩̇` (`growth_Ndot`) and `𝒩^χ` (`n3_nchi_all`) at the slots of a loop.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT n3)
open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

/-- **A ghost graph is bounded** if its loops decay like `(1+|z|)⁻⁸`. -/
theorem ghost_bdd : ∃ D, 0 ≤ D ∧ ∀ (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ))
    (G : TKer N (Link ℤ) (Link ℤ)), LoopRot X N₁ N₂ G → ∀ C : ℝ, 0 ≤ C →
    (∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ), |ψ (midpt ((0 : Pt ℤ), a) - midpt (v, d)) *
      tT (gLoop X N₁ N₂ G a d b' b v) 2| ≤ C * ((1 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ 8)⁻¹) →
    Summable (fun p => |(oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF 2 p|) →
    |(oneLatticeG X).ghostGraph ψ N₁.labGF N₂.labGF G.labFF 2| ≤ C * D := by
  obtain ⟨D, hD0, hD⟩ := sum_decay
  refine ⟨64 * D, by positivity, fun X ψ N₁ N₂ G hR C hC hb hs => ?_⟩
  obtain ⟨-, hsplit⟩ := ghost_splitR X ψ N₁ N₂ G hR 2 hs
  have eG : (oneLatticeG X).ghostGraph ψ N₁.labGF N₂.labGF G.labFF 2 =
      ∑' p, (oneLatticeG X).ghostSummand ψ N₁.labGF N₂.labGF G.labFF 2 p := rfl
  rw [eG, hsplit, show C * (64 * D) = 64 * (C * D) by ring]
  refine sum64 fun s => ?_
  have h := tsum_of_norm_bounded (((hD s.1 s.2.1).1.hasSum).mul_left C) fun v => by
    rw [Real.norm_eq_abs]; exact hb s.1 s.2.1 s.2.2.1 s.2.2.2 v
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hD s.1 s.2.1).2 hC)

/-- A bound by a power of `3 + w` on `w ≤ B` is a bound by `(1+w)⁻⁸`. -/
lemma decay_le {F A w B : ℝ} {M : ℕ} (hA : 0 ≤ A) (hw : 0 ≤ w) (hwB : w ≤ B) (hF : |F| ≤ A * (3 + w) ^ M) :
    |F| ≤ A * (3 + B) ^ M * (1 + B) ^ 8 * ((1 + w) ^ 8)⁻¹ := by
  have h8 : 0 < (1 + w) ^ 8 := by positivity
  have hAB : 0 ≤ A * (3 + B) ^ M := mul_nonneg hA (pow_nonneg (by linarith) _)
  calc |F| ≤ A * (3 + w) ^ M := hF
    _ ≤ A * (3 + B) ^ M * ((1 + w) ^ 8 * ((1 + w) ^ 8)⁻¹) := by
        rw [mul_inv_cancel₀ h8.ne', mul_one]; gcongr
    _ ≤ A * (3 + B) ^ M * ((1 + B) ^ 8 * ((1 + w) ^ 8)⁻¹) := by
        gcongr
    _ = _ := by ring

/-- The frames of a kernel of polynomial growth at the two slots of a loop. -/
lemma slots_of_growth {X : Lie N} {K : TKer N (Pt ℤ) (Link ℤ)} {B : ℝ} {m : ℕ} (hB : 0 ≤ B)
    (h : ∀ (x : Pt ℤ) (e : Link ℤ) (γ β : LieIdx N), n3 (tT fun t => K.frame X ptSites linkSites t x e γ β) ≤
      B * (1 + enorm4 (ptR x) + enorm4 (midpt e)) ^ m)
    (a d : Dir) (b' b : Bool) (v : Pt ℤ) (γ β : LieIdx N) :
    n3 (tT fun t => K.frame X ptSites linkSites t (endp (v, d) b) ((0 : Pt ℤ), a) γ β) ≤
      B * (3 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ m ∧
    n3 (tT fun t => K.frame X ptSites linkSites t (endp ((0 : Pt ℤ), a) b') (v, d) γ β) ≤
      B * (3 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ m := by
  have hj := pos_bds a d v
  have hi := enorm4_midpt0 a
  have he := enorm4_endp_le ((0 : Pt ℤ), a) b'
  have he' := enorm4_endp_le (v, d) b
  have n1 := YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp (v, d) b))
  have n2 := YMFlow.Lib.Misc.enorm4_nonneg (ptR (endp ((0 : Pt ℤ), a) b'))
  have n3' := YMFlow.Lib.Misc.enorm4_nonneg (midpt (v, d))
  constructor
  · refine (h _ _ γ β).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) hB)
    linarith
  · refine (h _ _ γ β).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) hB)
    linarith

/-- **The frames of `𝒩̇` grow polynomially.** -/
lemma growth_Ndot {W0 : LocalTerms N c' Cj'} {X : Lie N} (hX : ‖X‖ ≤ 1)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ m : ℕ, ∀ (x : Pt ℤ) (e : Link ℤ) (γ β : LieIdx N),
      n3 (tT fun t => (M3.NdotKer X).frame X ptSites linkSites t x e γ β) ≤
        K * (1 + enorm4 (ptR x) + enorm4 (midpt e)) ^ m := by
  obtain ⟨C₂, hC₂, k₂, hk₂⟩ := YMFlow.Lib.Majorant.polyGrowth_nat (hF.1 2 le_rfl).2.2.2.2.2.1
  obtain ⟨C₄, hC₄, k₄, hk₄⟩ := YMFlow.Lib.Majorant.polyGrowth_nat (hF.1 4 (by norm_num)).2.2.2.2.2.1
  have e4 : ∀ n x x' α β, S 4 n x x' α β = S 2 n x x' α β + Real.log 2 * SdK X n x x' α β :=
    fun n x x' α β => by
      have := YMFlow.Lib.Ward.mk_aff X ptSites ptSites S (fun t x x' => Sdot X t (ptR x - ptR x'))
        (fun _ _ _ _ => ((cd_Sdot_t X _ _ _).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
        (fun R hR j s s' α β => (hF.2.2 R hR j).2 s s' α β) (by norm_num : (2 : ℝ) ≤ 4) x x' α β
      have h := congrFun this n
      rwa [show (4 : ℝ) / 2 = 2 by norm_num] at h
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set k := k₂ + k₄
  set B := 2 * (C₂ + C₄) / Real.log 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hSd : ∀ n x x' α β, |SdK X n x x' α β| ≤ B * (1 + enorm4 (ptR x) + enorm4 (ptR x')) ^ k := by
    intro n x x' α β
    have hd : SdK X n x x' α β = (S 4 n x x' α β - S 2 n x x' α β) / Real.log 2 := by
      rw [e4, add_sub_cancel_left]; exact (mul_div_cancel_left₀ _ l2.ne').symm
    have hx := YMFlow.Lib.Misc.enorm4_nonneg (ptR x)
    have hx' := YMFlow.Lib.Misc.enorm4_nonneg (ptR x')
    have hP1 : 1 ≤ 1 + enorm4 (ptR x) + enorm4 (ptR x') := by linarith
    set Q := (1 + enorm4 (ptR x) + enorm4 (ptR x')) ^ k with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have b2 : |S 2 n x x' α β| ≤ C₂ * Q :=
      (hk₂ n x x' α β).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by omega)) hC₂)
    have b4 : |S 4 n x x' α β| ≤ C₄ * Q :=
      (hk₄ n x x' α β).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by omega)) hC₄)
    have hs := abs_sub (S 4 n x x' α β) (S 2 n x x' α β)
    rw [hd, abs_div, abs_of_pos l2, div_le_iff₀ l2]
    have : B * Q * Real.log 2 = 2 * (C₂ + C₄) * Q := by rw [hBdef]; field_simp
    rw [this]
    nlinarith
  have h1 := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have h2 := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  have h3 := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  exact ⟨_, by positivity, k + 2 + 8, fun x e γ β =>
    n3_frame_le X ptSites linkSites (M3.nOf X (SdK X)) (fun n s s' α β => raw_nOf hX hB0 hSd n s s' α β) x e γ β⟩

lemma cd_t_NchiCirc (hχ : IsCutoff χ) (X : Lie N) (R : ℝ) (j : Dir) {y : Dir → ℝ} (hy : y ≠ 0)
    (γ ρ : LieIdx N) : ContDiff ℝ ∞ (fun t => NchiCirc χ X t R j y γ ρ) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (sm_NchiCirc hχ.1 X R j (p := ((t, 0, y) : P3)) hy γ ρ).comp t (f := fun t : ℝ => ((t, 0, y) : P3))
      (by fun_prop)

/-- **The frames of `𝒩^χ` between `R/2` and `3R`.** -/
lemma n3_nchi_mid (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') (X : Lie N)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN) {Cd : ℕ → ℝ}
    (hb : InsBdN FN Cd) :
    ∃ KM, 0 ≤ KM ∧ ∀ R, 2 ≤ R → ∀ (x : Pt ℤ) (e' : Link ℤ), R / 2 ≤ enorm4 (ptR x - midpt e') →
      enorm4 (ptR x - midpt e') ≤ 3 * R → ∀ γ β : LieIdx N,
        n3 (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β) ≤ KM * R := by
  obtain ⟨K, hK0, hK⟩ := unif (ι := Dir × Fin 3 × LieIdx N × LieIdx N)
    (P := fun i C => ∀ R : ℝ, 0 < R → ∀ y : Dir → ℝ, 1 / 2 * R ≤ enorm4 y → enorm4 y ≤ 3 * R →
      ‖iteratedFDeriv ℝ 0 (fun y => taylorCoeff (i.2.1 : ℕ) (fun t => NchiCirc χ X t R i.1 y i.2.2.1 i.2.2.2)) y‖ ≤
        C * (R ^ 3)⁻¹ * R ^ (2 * (i.2.1 : ℕ)) * R⁻¹ ^ 0)
    (fun i => scaleBd_NchiCirc X hχ.1 i.1 (1 / 2) (by norm_num) 3 i.2.1 0 i.2.2.1 i.2.2.2)
    (fun i C C' h hP R hR y h1 h2 => (hP R hR y h1 h2).trans (by gcongr))
  refine ⟨3 * (K + |Cd 0|), by positivity, fun R hR x e' h1 h2 γ β => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hy0 : ptR x - midpt e' ≠ 0 := ne_zero_of_enorm4 (by linarith)
  have hcoef : ∀ n : Fin 3, |taylorCoeff n (fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β)| ≤
      (K + |Cd 0|) * R := by
    intro n
    have hn : (n : ℕ) ≤ 2 := by omega
    have h3 := hN R hR n x e' γ β
    simp only [extZero, if_neg hy0, Matrix.sub_apply] at h3
    rw [YMFlow.Lib.Taylor.taylorCoeff_sub (YMFlow.Lib.Ward.contDiff_frame (n := 2) X ptSites linkSites _ x e' γ β)
      ((cd_t_NchiCirc hχ X R e'.2 hy0 γ β).of_le (WithTop.coe_le_coe.2 le_top)) hn] at h3
    have h4 : taylorCoeff n (fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β) =
        taylorCoeff n (fun t => NchiCirc χ X t R e'.2 (ptR x - midpt e') γ β) +
          FN R n e'.2 γ β (ptR x - midpt e') := by linarith
    rw [h4]
    have hc := hK (e'.2, n, γ, β) R hR0 (ptR x - midpt e') (by linarith) h2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hc
    have hF := hb 0 R hR n e'.2 γ β (ptR x - midpt e')
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hF
    have hn' : ((n : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hn
    have hpow : R ^ (-5 + 2 * ((n : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1 (by rw [Nat.cast_zero, sub_zero]; linarith)
    have hpow0 : 0 ≤ R ^ (-5 + 2 * ((n : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) := Real.rpow_nonneg hR0.le _
    have hF' : |FN R n e'.2 γ β (ptR x - midpt e')| ≤ |Cd 0| := by
      refine hF.trans ?_
      calc Cd 0 * R ^ (-5 + 2 * ((n : ℕ) : ℝ) - ((0 : ℕ) : ℝ))
          ≤ |Cd 0| * R ^ (-5 + 2 * ((n : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hpow0
        _ ≤ |Cd 0| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = |Cd 0| := mul_one _
    have hRn : (R ^ 3)⁻¹ * R ^ (2 * (n : ℕ)) * R⁻¹ ^ 0 ≤ R := by
      rw [pow_zero, mul_one, inv_mul_le_iff₀ (by positivity)]
      calc R ^ (2 * (n : ℕ)) ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by omega)
        _ = R ^ 3 * R := by ring
    have hc' : |taylorCoeff n (fun t => NchiCirc χ X t R e'.2 (ptR x - midpt e') γ β)| ≤ K * R := by
      refine hc.trans ?_
      rw [mul_assoc, mul_assoc]
      rw [mul_assoc] at hRn
      exact mul_le_mul_of_nonneg_left hRn hK0
    calc |taylorCoeff n (fun t => NchiCirc χ X t R e'.2 (ptR x - midpt e') γ β) +
          FN R n e'.2 γ β (ptR x - midpt e')| ≤ K * R + |Cd 0| := (abs_add_le _ _).trans (add_le_add hc' hF')
      _ ≤ (K + |Cd 0|) * R := by nlinarith [abs_nonneg (Cd 0)]
  unfold Lib.Ward.n3
  rw [Lib.Ward.tT_apply, Lib.Ward.tT_apply, Lib.Ward.tT_apply]
  linarith [hcoef 0, hcoef 1, hcoef 2]

/-- **The frames of `𝒩^χ` are bounded for `2 ≤ R ≤ 32`.** -/
lemma n3_nchi_all (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN) {Cd : ℕ → ℝ}
    (hb : InsBdN FN Cd) {Cs : ℕ → ℝ} (hs : InsNs W0 χ X Cs) :
    ∃ n0, 0 ≤ n0 ∧ ∀ R, 2 ≤ R → R ≤ 32 → ∀ (x : Pt ℤ) (e' : Link ℤ) (γ β : LieIdx N),
      n3 (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β) ≤ n0 := by
  obtain ⟨KM, hKM0, hKM⟩ := n3_nchi_mid hχ W0 X hN hb
  obtain ⟨CF, hCF0, hCF⟩ := frame_far hχ W0 hX hN 0
  refine ⟨3 * |Cs 0| + KM * 32 + CF, by positivity, fun R hR hR' x e' γ β => ?_⟩
  have hn := Lib.Ward.n3_nonneg (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β)
  have hK32 : KM * R ≤ KM * 32 := mul_le_mul_of_nonneg_left hR' hKM0
  by_cases h1 : enorm4 (ptR x - midpt e') ≤ R / 2
  · have := n3_small hs 0 hR x e' (Or.inl h1) γ β
    rw [pow_zero, _root_.inv_one, mul_one] at this
    have := le_abs_self (Cs 0)
    nlinarith
  by_cases h2 : 3 * R ≤ enorm4 (ptR x - midpt e')
  · have := hCF R hR x e' h2 γ β
    rw [pow_zero, _root_.inv_one, mul_one] at this
    nlinarith [abs_nonneg (Cs 0)]
  · have := hKM R hR x e' (by linarith) (by linarith) γ β
    nlinarith [abs_nonneg (Cs 0)]

end YMFlow.M3.Proofs.Annulus
