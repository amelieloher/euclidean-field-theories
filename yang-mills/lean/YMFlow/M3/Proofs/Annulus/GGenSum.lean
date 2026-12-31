module

public import YMFlow.M3.Proofs.Annulus.GGen
public import YMFlow.M3.Proofs.Annulus.GMain

/-!
# l.annulus, helper: sums over the separation for general ghost lines (B:984-986)

`lat_int_v`: the lattice sum of an integrand with `BdR (-4)` supported in `R/2 ≤ |y| ≤ 3R` is its integral up to
`C R⁻¹`; `sum_close`: two lattice sums supported in `|z| ≤ 3R` whose terms differ by `ε`; `gGen_ident`: the continuum
loops are the graph `𝔑_y`; `gLoop_zero`: the loop vanishes where its matrix line vanishes.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

/-- **The lattice sum of an integrand on the annulus.** -/
lemma lat_ann {f : ℝ → (Dir → ℝ) → ℝ} (hf : BdR (OA (1 / 8) 8) (-4) 0 f)
    (hs : ∀ R, 32 ≤ R → ∀ y, f R y ≠ 0 → R / 2 ≤ enorm4 y ∧ enorm4 y ≤ 3 * R) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ c : Dir → ℝ, |∑' v : Pt ℤ, f R (ptR v + c) - ∫ y, f R y| ≤ C * R⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hf
  refine ⟨4 * (7 ^ 4 * C), by positivity, fun R hR c => ?_⟩
  have hR0 : 0 < R := by linarith
  have hts : tsupport (f R) ⊆ OA (1 / 8) 8 R := by
    refine (closure_minimal (fun y hy => hs R hR y hy) (isClosed_ann (R / 2) (3 * R))).trans ?_
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨hcd, hb⟩ := (hC R hR).global (by positivity) hts
  have hsupp : ∀ y : Dir → ℝ, 3 * R < ‖y‖ → f R y = 0 := fun y hy => by
    by_contra h
    have := (hs R hR y h).2
    linarith [YMFlow.Lib.Poly.norm_le_enorm4 y]
  have key := latSum_fun hcd (by linarith) hsupp (fun y => hb y 3 le_rfl) c
  refine key.trans ?_
  have e : C * (R ^ (-4 : ℤ) * Real.log R ^ 0) * R⁻¹ ^ 3 = C * (R ^ 7)⁻¹ := by
    rw [pow_zero, mul_one, zpow_neg, zpow_ofNat, inv_pow, mul_assoc, ← mul_inv, ← pow_add]
  rw [e]
  have h5 : (2 * (3 * R) + 3) ^ 4 ≤ (7 * R) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc 4 * ((2 * (3 * R) + 3) ^ 4 * (C * (R ^ 7)⁻¹)) ≤ 4 * ((7 * R) ^ 4 * (C * (R ^ 7)⁻¹)) := by gcongr
    _ = 4 * (7 ^ 4 * C) * R⁻¹ * (R ^ 2)⁻¹ := by field_simp
    _ ≤ 4 * (7 ^ 4 * C) * R⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    _ = 4 * (7 ^ 4 * C) * R⁻¹ := mul_one _

lemma lat_int_v {f : ℝ → (Dir → ℝ) → ℝ} (hf : BdR (OA (1 / 8) 8) (-4) 0 f)
    (hs : ∀ R, 32 ≤ R → ∀ y, f R y ≠ 0 → R / 2 ≤ enorm4 y ∧ enorm4 y ≤ 3 * R) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ a d : Dir,
      |∑' v : Pt ℤ, f R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) - ∫ y, f R y| ≤ C * R⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := lat_ann hf hs
  refine ⟨C, hC0, fun R hR a d => ?_⟩
  have e : ∑' v : Pt ℤ, f R (midpt ((0 : Pt ℤ), a) - midpt (v, d)) =
      ∑' v : Pt ℤ, f R (ptR v + (midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d))) := by
    rw [show (fun v : Pt ℤ => f R (midpt ((0 : Pt ℤ), a) - midpt (v, d))) =
        fun v => f R (ptR (-v) + (midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d))) from
      funext fun v => by rw [midpt_sep]]
    exact (Equiv.neg (Pt ℤ)).tsum_eq (fun v => f R (ptR v + (midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d))))
  rw [e]
  exact hC R hR _

/-- **Two lattice sums over the separations** with terms supported in `|z| ≤ ρ`. -/
lemma sum_close {A B : Pt ℤ → ℝ} {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (a d : Dir)
    (hA : ∀ v, A v ≠ 0 → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ ρ)
    (hB : ∀ v, B v ≠ 0 → enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ ρ)
    (hd : ∀ v, enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ ρ → |A v - B v| ≤ ε) :
    |∑' v, A v - ∑' v, B v| ≤ (2 * ρ + 1) ^ 4 * ε := by
  set c := midpt ((0 : Pt ℤ), a) - midpt ((0 : Pt ℤ), d)
  set Bx := box ρ (-c)
  have hz : ∀ v : Pt ℤ, enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ ρ → v ∈ Bx := fun v h2 => by
    refine mem_box.2 fun k => ?_
    have hk : |(midpt ((0 : Pt ℤ), a) - midpt (v, d)) k| ≤ ρ :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ k)).trans
        ((YMFlow.Lib.Poly.norm_le_enorm4 _).trans h2)
    rw [midpt_sep] at hk
    have : (ptR (-v) + c) k = -((v k : ℝ) + (-c) k) := by
      simp only [ptR, Pi.add_apply, Pi.neg_apply, Int.cast_neg]; ring
    rwa [this, abs_neg] at hk
  have hA' : ∀ v ∉ Bx, A v = 0 := fun v hv => by
    by_contra h; exact hv (hz v (hA v h))
  have hB' : ∀ v ∉ Bx, B v = 0 := fun v hv => by
    by_contra h; exact hv (hz v (hB v h))
  rw [tsum_eq_sum hA', tsum_eq_sum hB', ← Finset.sum_sub_distrib]
  have hpt : ∀ v ∈ Bx, |A v - B v| ≤ ε := fun v _ => by
    by_cases h : enorm4 (midpt ((0 : Pt ℤ), a) - midpt (v, d)) ≤ ρ
    · exact hd v h
    · have h1 : A v = 0 := by by_contra h'; exact h (hA v h')
      have h2 : B v = 0 := by by_contra h'; exact h (hB v h')
      rw [h1, h2, sub_zero, abs_zero]; exact hε
  have hcard : (Bx.card : ℝ) ≤ (2 * ρ + 1) ^ 4 := card_box hρ _
  calc |∑ v ∈ Bx, (A v - B v)| ≤ ∑ v ∈ Bx, |A v - B v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ Bx, ε := Finset.sum_le_sum hpt
    _ = Bx.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ρ + 1) ^ 4 * ε := by gcongr

lemma gGen_cPair (L3 : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N) (L2 L1 : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N)
    (R : ℝ) (a d : Dir) (y : Dir → ℝ) (t : ℝ) :
    gGen L3 L2 L1 R a d y t = -(1 / 4 : ℝ) * cPair (L1 a t R (-y)).transpose (L3 a d t R y) (L2 d t R y) := by
  unfold gGen
  rw [loop_cPair]
  ring

/-- **The continuum loops are the graph `𝔑_y`.** -/
lemma gGen_ident (L3 : Dir → Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N) (L2 L1 : Dir → ℝ → ℝ → (Dir → ℝ) → LieEnd N)
    (R : ℝ) (y : Dir → ℝ) :
    2 * ∑ a, ∑ d, taylorCoeff 2 (gGen L3 L2 L1 R a d y) =
      Ngraph y (fun t i y => (L1 i t R (-y)).transpose) (fun t i i' y => L3 i i' t R y) (fun t i y => L2 i t R y) := by
  unfold Ngraph
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [show gGen L3 L2 L1 R a d y = fun t => -(1 / 4 : ℝ) *
      cPair (L1 a t R (-y)).transpose (L3 a d t R y) (L2 d t R y) from funext (gGen_cPair L3 L2 L1 R a d y),
    YMFlow.Lib.Taylor.taylorCoeff_const_mul]
  ring

lemma frame_zero_of {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') {s : S}
    {s' : S'} (h : ∀ n, K n s s' = 0) (t : ℝ) : K.frame X dS dS' t s s' = 0 := by
  simp only [TKer.frame, TKer.eval, h, smul_zero, Finset.sum_const_zero, Matrix.mul_zero]

/-- The loop vanishes where its matrix line vanishes. -/
lemma gLoop_zero (X : Lie N) (N₁ N₂ : TKer N (Pt ℤ) (Link ℤ)) (G : TKer N (Link ℤ) (Link ℤ)) (a d : Dir)
    (b' b : Bool) (v : Pt ℤ) (h : ∀ n, G n ((0 : Pt ℤ), a) (v, d) = 0) :
    gLoop X N₁ N₂ G a d b' b v = fun _ => 0 := by
  funext t
  simp only [gLoop, frame_zero_of X linkSites linkSites G h t, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, mul_zero]

end YMFlow.M3.Proofs.Annulus
