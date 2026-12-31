module

public import YMFlow.M3.Proofs.Annulus.NchiSum

/-!
# l.annulus, helper: ghost graphs with tails (B:976-986)

`loop_size`: the size of a loop by the sizes of its lines and its phases; `gen_ghost2`: a ghost graph with weight `1`
whose loops are close to a continuum integrand on `R/4 ≤ |z| ≤ 4R`, of size `R⁻⁵` for `|z| < R/4` and decaying like
`R⁻¹(1 + |z|)⁻⁸` for `|z| > 4R`, is the integral of the integrand up to `C R⁻¹`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT n3)

variable {N : ℕ}

lemma nR_one_eq (a : T3) : nR 1 a = n3 a := by
  unfold nR n3; simp

lemma MR_one_le {F : TM N} {g : ℝ} (h : ∀ α β, n3 (F α β) ≤ g) :
    MR 1 F ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * g := by
  unfold MR
  calc ∑ a, ∑ b, nR 1 (F a b) ≤ ∑ _a : LieIdx N, ∑ _b : LieIdx N, g :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by rw [nR_one_eq]; exact h a b
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma MR_one_IM : MR 1 (IM : TM N) = Fintype.card (LieIdx N) := by
  have h : ∀ a b : LieIdx N, nR 1 ((IM : TM N) a b) = if a = b then 1 else 0 := fun a b => by
    unfold IM; split_ifs
    · exact nR_one 1
    · exact nR_zero 1
  unfold MR
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

lemma MR_one_Ex (X : Lie N) (r : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : |r| ≤ ρ) :
    MR 1 (tM fun t => Ex X (r * t)) ≤ (Fintype.card (LieIdx N) + KX X) * (1 + ρ + ρ ^ 2) := by
  have h1 := MR_add 1 (tM (fun t => Ex X (r * t)) - IM) IM
  rw [sub_add_cancel] at h1
  have h2 := MR_Ex_sub X r one_pos
  simp only [one_pow, div_one] at h2
  have hK := KX_nonneg X
  have hr2 : r ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hc : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
  rw [MR_one_IM] at h1
  have : KX X * (|r| + r ^ 2) ≤ KX X * (ρ + ρ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK
  nlinarith [mul_nonneg hc (by positivity : (0 : ℝ) ≤ ρ + ρ ^ 2), mul_nonneg hK (by positivity : (0 : ℝ) ≤ ρ)]

/-- The constant of `loop_size`. -/
def Kl (X : Lie N) : ℝ :=
  (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (Fintype.card (LieIdx N) : ℝ) ^ 6 *
    (Fintype.card (LieIdx N) + KX X) ^ 2

lemma Kl_nonneg (X : Lie N) : 0 ≤ Kl X := by
  unfold Kl; have := KX_nonneg X; have := KC_nonneg N; positivity

/-- **The size of a loop** by the sizes of its lines and its phases. -/
lemma loop_size (X : Lie N) {F3 F2 F1 : ℝ → LieEnd N} (c3 : Lib.Taylor.SmoothM F3) (c2 : Lib.Taylor.SmoothM F2) (c1 : Lib.Taylor.SmoothM F1)
    {r₂ r₁ ρ g n₂ n₁ : ℝ} (hρ : 0 ≤ ρ) (hr₂ : |r₂| ≤ ρ) (hr₁ : |r₁| ≤ ρ) (hg0 : 0 ≤ g) (hn₂ : 0 ≤ n₂)
    (hg : ∀ α β, n3 (tM F3 α β) ≤ g) (h₂ : ∀ α β, n3 (tM F2 α β) ≤ n₂) (h₁ : ∀ α β, n3 (tM F1 α β) ≤ n₁) :
    |taylorCoeff 2 (fun t => (1 / 4 : ℝ) * ∑ γ, ∑ ε, F3 t γ ε *
        Matrix.trace (Cm N γ * (Ex X (r₂ * t) * F2 t) * Cm N ε * (Ex X (r₁ * t) * F1 t)))| ≤
      Kl X * (1 + ρ + ρ ^ 2) ^ 2 * (g * n₂ * n₁) := by
  have ex : ∀ f : ℝ → ℝ, taylorCoeff 2 f = tT f 2 := fun f => rfl
  rw [ex, tT_loop c3 ((Lib.Taylor.smoothM_Ex X r₂).mul c2) ((Lib.Taylor.smoothM_Ex X r₁).mul c1)]
  refine (abs_two_le one_pos _).trans ?_
  rw [one_pow, one_mul]
  refine (nR_loopT one_pos _ _ _).trans ?_
  rw [tM_mul (Lib.Taylor.smoothM_Ex X r₂) c2, tM_mul (Lib.Taylor.smoothM_Ex X r₁) c1]
  set c := (Fintype.card (LieIdx N) : ℝ)
  set P := (c + KX X) * (1 + ρ + ρ ^ 2)
  have hP : 0 ≤ P := by have := KX_nonneg X; positivity
  have m3 := MR_one_le hg
  have m2 : MR 1 (mmul (tM fun t => Ex X (r₂ * t)) (tM F2)) ≤ P * (c ^ 2 * n₂) :=
    (MR_mmul one_pos _ _).trans (mul_le_mul (MR_one_Ex X r₂ hρ hr₂) (MR_one_le h₂) (MR_nonneg _ _) hP)
  have m1 : MR 1 (mmul (tM fun t => Ex X (r₁ * t)) (tM F1)) ≤ P * (c ^ 2 * n₁) :=
    (MR_mmul one_pos _ _).trans (mul_le_mul (MR_one_Ex X r₁ hρ hr₁) (MR_one_le h₁) (MR_nonneg _ _) hP)
  have hK : 0 ≤ c ^ 4 * KC N ^ 2 := by have := KC_nonneg N; positivity
  calc c ^ 4 * KC N ^ 2 * (MR 1 (tM F3) * MR 1 (mmul (tM fun t => Ex X (r₂ * t)) (tM F2)) *
        MR 1 (mmul (tM fun t => Ex X (r₁ * t)) (tM F1))) ≤
        c ^ 4 * KC N ^ 2 * (c ^ 2 * g * (P * (c ^ 2 * n₂)) * (P * (c ^ 2 * n₁))) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        exact mul_le_mul (mul_le_mul m3 m2 (MR_nonneg _ _) (by positivity)) m1 (MR_nonneg _ _) (by positivity)
    _ = Kl X * (1 + ρ + ρ ^ 2) ^ 2 * (g * n₂ * n₁) := by simp only [Kl, P, c]; ring

/-- **A ghost graph with weight `1` with tails**, close to a continuum integrand on the annulus. -/
theorem gen_ghost2 (X : Lie N) (K3 : ℝ → TKer N (Link ℤ) (Link ℤ)) (K2 K1 : ℝ → TKer N (Pt ℤ) (Link ℤ))
    (hrot : ∀ R, 32 ≤ R → LoopRot X (K1 R) (K2 R) (K3 R))
    (f : Dir → Dir → ℝ → (Dir → ℝ) → ℝ) (hf : ∀ a d, BdR (OA (1 / 8) 8) (-4) 0 (f a d))
    (hfs : ∀ a d R, 32 ≤ R → ∀ y, f a d R y ≠ 0 → R / 2 ≤ enorm4 y ∧ enorm4 y ≤ 3 * R)
    (hpt : ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      R / 4 ≤ enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ 4 * R →
      |tT (gLoop X (K1 R) (K2 R) (K3 R) a d b' b v) 2 - f a d R (midpt ((0 : Pt ℤ), a) - midpt (v, d))| ≤
        C * (R ^ 5)⁻¹)
    (hnear : ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) < R / 4 →
      |tT (gLoop X (K1 R) (K2 R) (K3 R) a d b' b v) 2| ≤ C * (R ^ 5)⁻¹)
    (hfar : ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ (a d : Dir) (b' b : Bool) (v : Pt ℤ),
      4 * R < enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) →
      |tT (gLoop X (K1 R) (K2 R) (K3 R) a d b' b v) 2| ≤
        C * R⁻¹ * ((1 + enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d))) ^ 8)⁻¹) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (fun _ => 1) (K1 R).labGF (K2 R).labGF (K3 R).labFF 2 p|) →
      |(oneLatticeG X).ghostGraph (fun _ => 1) (K1 R).labGF (K2 R).labGF (K3 R).labFF 2 -
        ∑ s : Dir × Dir × Bool × Bool, ∫ y, f s.1 s.2.1 R y| ≤ C * R⁻¹ := by
  obtain ⟨Cp, hCp0, hCp⟩ := hpt
  obtain ⟨Cn, hCn0, hCn⟩ := hnear
  obtain ⟨Cf, hCf0, hCf⟩ := hfar
  obtain ⟨D, hD0, hD⟩ := sum_decay
  obtain ⟨C₂, hC₂0, hC₂⟩ := unif (ι := Dir × Dir) (P := fun ad C => ∀ R, 32 ≤ R → ∀ a' d' : Dir,
      |∑' v : Pt ℤ, f ad.1 ad.2 R (midpt ((0 : Pt ℤ), a') - midpt (v, d')) - ∫ y, f ad.1 ad.2 R y| ≤ C * R⁻¹)
    (fun ad => lat_int_v (hf ad.1 ad.2) (hfs ad.1 ad.2))
    (fun _ C C' h hP R hR a' d' => (hP R hR a' d').trans (mul_le_mul_of_nonneg_right h (by
      have : 0 < R := by linarith
      positivity)))
  set K := 6561 * (Cp + Cn) + Cf * D + C₂
  refine ⟨64 * K, by positivity, fun R hR hs => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨hsv, hsplit⟩ := ghost_splitR X (fun _ => 1) (K1 R) (K2 R) (K3 R) (hrot R hR) 2 hs
  have eG : (oneLatticeG X).ghostGraph (fun _ => 1) (K1 R).labGF (K2 R).labGF (K3 R).labFF 2 =
      ∑' p, (oneLatticeG X).ghostSummand (fun _ => 1) (K1 R).labGF (K2 R).labGF (K3 R).labFF 2 p := rfl
  rw [eG, hsplit, ← Finset.sum_sub_distrib]
  have hb : ∀ s : Dir × Dir × Bool × Bool,
      |∑' v : Pt ℤ, (fun _ => (1 : ℝ)) (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) *
          tT (gLoop X (K1 R) (K2 R) (K3 R) s.1 s.2.1 s.2.2.1 s.2.2.2 v) 2 -
        ∫ y, f s.1 s.2.1 R y| ≤ K * R⁻¹ := fun s => by
    have hsA := hsv s
    simp only [one_mul] at hsA ⊢
    set A := fun v : Pt ℤ => tT (gLoop X (K1 R) (K2 R) (K3 R) s.1 s.2.1 s.2.2.1 s.2.2.2 v) 2 with hAdef
    set z := fun v : Pt ℤ => midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1) with hz
    set B := fun v : Pt ℤ => f s.1 s.2.1 R (z v) with hB
    set Ai := fun v => if enorm4 (z v) ≤ 4 * R then A v else 0 with hAi
    set Ao := fun v => if enorm4 (z v) ≤ 4 * R then 0 else A v with hAo
    have hsplitA : A = fun v => Ai v + Ao v := funext fun v => by
      simp only [Ai, Ao]; split_ifs <;> simp
    have hbo : ∀ v, |Ao v| ≤ Cf * R⁻¹ * ((1 + enorm4 (z v)) ^ 8)⁻¹ := fun v => by
      simp only [Ao]
      split_ifs with h
      · rw [abs_zero]; have := YMFlow.Lib.Misc.enorm4_nonneg (z v); positivity
      · exact hCf R hR s.1 s.2.1 s.2.2.1 s.2.2.2 v (lt_of_not_ge h)
    have hso : Summable Ao :=
      Summable.of_norm_bounded ((hD s.1 s.2.1).1.mul_left (Cf * R⁻¹)) fun v => by
        rw [Real.norm_eq_abs]; exact hbo v
    have hsi : Summable Ai := by
      have : Ai = fun v => A v - Ao v := funext fun v => by
        simp only [Ai, Ao]; split_ifs <;> simp
      rw [this]; exact hsA.sub hso
    have e1 : ∑' v, A v = ∑' v, Ai v + ∑' v, Ao v := by
      rw [hsplitA]; exact hsi.tsum_add hso
    have h1 := sum_close (A := Ai) (B := B) (by positivity : (0 : ℝ) ≤ 4 * R)
      (by positivity : 0 ≤ (Cp + Cn) * (R ^ 5)⁻¹) s.1 s.2.1
      (fun v hv => by
        simp only [Ai] at hv
        split_ifs at hv with h
        · exact h
        · exact absurd rfl hv)
      (fun v hv => by have := (hfs s.1 s.2.1 R hR _ hv).2; linarith)
      (fun v hv => by
        have hv' : enorm4 (z v) ≤ 4 * R := hv
        simp only [Ai, if_pos hv']
        by_cases h0 : R / 4 ≤ enorm4 (z v)
        · exact (hCp R hR s.1 s.2.1 s.2.2.1 s.2.2.2 v h0 hv).trans
            (mul_le_mul_of_nonneg_right (by linarith : Cp ≤ Cp + Cn) (by positivity))
        · have hBz : B v = 0 := by
            by_contra h; have := (hfs s.1 s.2.1 R hR _ h).1; exact h0 (by linarith)
          rw [hBz, sub_zero]
          exact (hCn R hR s.1 s.2.1 s.2.2.1 s.2.2.2 v (lt_of_not_ge h0)).trans
            (mul_le_mul_of_nonneg_right (by linarith : Cn ≤ Cp + Cn) (by positivity)))
    have h2 := hC₂ (s.1, s.2.1) R hR s.1 s.2.1
    have h3 : (2 * (4 * R) + 1) ^ 4 * ((Cp + Cn) * (R ^ 5)⁻¹) ≤ 6561 * (Cp + Cn) * R⁻¹ := by
      have h9 : (2 * (4 * R) + 1) ^ 4 ≤ (9 * R) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      calc (2 * (4 * R) + 1) ^ 4 * ((Cp + Cn) * (R ^ 5)⁻¹) ≤ (9 * R) ^ 4 * ((Cp + Cn) * (R ^ 5)⁻¹) := by gcongr
        _ = 6561 * (Cp + Cn) * R⁻¹ := by field_simp; ring
    have h4 : |∑' v, Ao v| ≤ Cf * D * R⁻¹ := by
      have h0 := norm_tsum_le_tsum_norm hso.norm
      simp only [Real.norm_eq_abs] at h0
      refine h0.trans ?_
      have hw := (hD s.1 s.2.1)
      calc ∑' v, |Ao v| ≤ ∑' v, Cf * R⁻¹ * ((1 + enorm4 (z v)) ^ 8)⁻¹ :=
            hso.abs.tsum_le_tsum hbo (hw.1.mul_left _)
        _ = Cf * R⁻¹ * ∑' v, ((1 + enorm4 (z v)) ^ 8)⁻¹ := tsum_mul_left
        _ ≤ Cf * R⁻¹ * D := mul_le_mul_of_nonneg_left hw.2 (by positivity)
        _ = Cf * D * R⁻¹ := by ring
    rw [e1]
    have e5 : K * R⁻¹ = 6561 * (Cp + Cn) * R⁻¹ + Cf * D * R⁻¹ + C₂ * R⁻¹ := by simp only [K]; ring
    rw [e5]
    have := abs_sub_le (∑' v, Ai v) (∑' v, B v) (∫ y, f s.1 s.2.1 R y)
    have h6 : |∑' v, Ai v + ∑' v, Ao v - ∫ y, f s.1 s.2.1 R y| ≤
        |∑' v, Ai v - ∫ y, f s.1 s.2.1 R y| + |∑' v, Ao v| := by
      rw [show ∑' v, Ai v + ∑' v, Ao v - ∫ y, f s.1 s.2.1 R y =
        (∑' v, Ai v - ∫ y, f s.1 s.2.1 R y) + ∑' v, Ao v by ring]
      exact abs_add_le _ _
    linarith
  calc |∑ s : Dir × Dir × Bool × Bool, _| ≤ ∑ _s : Dir × Dir × Bool × Bool, K * R⁻¹ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hb s)
    _ = 64 * K * R⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        rw [show Fintype.card Dir = 4 from rfl]
        push_cast
        ring

end YMFlow.M3.Proofs.Annulus
