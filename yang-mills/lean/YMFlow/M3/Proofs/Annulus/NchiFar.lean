module

public import YMFlow.M3.Proofs.Annulus.Core32
public import YMFlow.Lib.Critical.Critical10
public import YMFlow.Lib.Misc.XQ1

/-!
# l.annulus, helper: the decay of `𝒩^χ` far from the annulus (B:829, B:974)

`𝒩^χ = -(χ_Rℳ̇)𝒦`: the cutoff `χ_R` vanishes beyond `2R`, so at a point `x` with `|x - m_{e''}| ≥ 3R` only the links
`e` with `|m_e - m_{e''}| ≥ |x - m_{e''}|/3` contribute, and `𝒦(e,e'')` decays in `|m_e - m_{e''}|` (the dominating
function `dom` of the library, summable against every polynomial weight for a fixed `e''`). For `e'' = (0,d)` this
gives `|𝒩^χ(x,e'')| ≤ C_M(1 + |x - m_{e''}|)^{-M}` uniformly in `R ≥ 2` (`raw_far`), and the same for the frames
(`frame_far0`). By l.insert, the coefficients of the frames of `𝒩^χ` depend only on `x - m_{e'}` and the direction of
`e'` (`frame_far`), so the bound holds at every link.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.Ward
open scoped ContDiff

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

/-- **A frame at one pair of sites** from a bound of the kernel there. -/
lemma n3_frame_pt {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (s : S) (s' : S')
    {B : ℝ} (hF : ∀ (n : Fin 3) α β, |F n s s' α β| ≤ B) (γ β : LieIdx N) :
    n3 (tT fun t => F.frame X dS dS' t s s' γ β) ≤
      Fintype.card (LieIdx N) * (9 * YMFlow.Lib.Taylor.cA (adMat X) * B) *
        (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ 8 := by
  rw [tT_frame_eq]
  set P := 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF 0 γ β)
  have hb : ∀ δ, n3 (tT (fun t => Upsilon X t (dS'.pos s') (dS.pos s) γ δ) * T3.mk (fun n => F n s s' δ β)) ≤
      9 * YMFlow.Lib.Taylor.cA (adMat X) * B * P ^ 8 := fun δ => by
    refine (n3_mul_le _ _).trans ?_
    have h1 := n3_tT_Ups_le X (dS'.pos s') (dS.pos s) γ δ
    have h2 : n3 (T3.mk fun n => F n s s' δ β) ≤ 3 * B := n3_le_of _ _ fun n => hF n δ β
    have e : 1 + enorm4 (dS'.pos s') + enorm4 (dS.pos s) = P := by simp only [P]; ring
    rw [e] at h1
    calc _ ≤ 3 * YMFlow.Lib.Taylor.cA (adMat X) * P ^ 8 * (3 * B) :=
          mul_le_mul h1 h2 (n3_nonneg _) (by positivity)
      _ = _ := by ring
  refine (n3_sum_le _ _).trans ((Finset.sum_le_sum fun δ _ => hb δ).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma enorm4_half (c : ℝ) (i : Dir) : enorm4 (c • (Pi.single i 1 : Dir → ℝ)) = |c| := by
  unfold enorm4 esq
  have : ∑ k, (c • (Pi.single i 1 : Dir → ℝ)) k ^ 2 = c ^ 2 := by
    simp [Pi.single_apply]
  rw [this, Real.sqrt_sq_eq_abs]

lemma enorm4_midpt0 (d : Dir) : enorm4 (midpt ((0 : Pt ℤ), d)) = 1 / 2 := by
  have : midpt ((0 : Pt ℤ), d) = (1 / 2 : ℝ) • (Pi.single d 1 : Dir → ℝ) := by
    funext k; simp [midpt, ptR]
  rw [this, enorm4_half]; norm_num

/-- The links at a point have their midpoints at distance `1/2`. -/
lemma sL_close {p : Pt ℤ} {e : Link ℤ} (h : e ∈ YMFlow.Lib.Misc.sL p) : enorm4 (midpt e - ptR p) = 1 / 2 := by
  simp only [YMFlow.Lib.Misc.sL, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have : midpt (p, i) - ptR p = (1 / 2 : ℝ) • (Pi.single i 1 : Dir → ℝ) := by
      funext k; simp [midpt, ptR]
    rw [this, enorm4_half]; norm_num
  · have : midpt (p - YMFlow.unit i, i) - ptR p = (-(1 / 2) : ℝ) • (Pi.single i 1 : Dir → ℝ) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [midpt, ptR, YMFlow.unit]; ring
      · simp [midpt, ptR, YMFlow.unit, hk]
    rw [this, enorm4_half]; norm_num

lemma tgt0 (d : Dir) : ptR (Link.tgt ((0 : Pt ℤ), d)) = (1 : ℝ) • (Pi.single d 1 : Dir → ℝ) := by
  funext k; simp [ptR, Link.tgt, YMFlow.unit, Pi.single_apply]

/-- Links near `e'' = (0,d)` in the sense of `𝒟𝒟*` are close to it. -/
lemma sL_near0 {d : Dir} {e : Link ℤ}
    (h : e ∈ YMFlow.Lib.Misc.sL (((0 : Pt ℤ), d) : Link ℤ).1 ∪ YMFlow.Lib.Misc.sL (Link.tgt ((0 : Pt ℤ), d))) :
    enorm4 (midpt e - midpt ((0 : Pt ℤ), d)) ≤ 1 := by
  rcases Finset.mem_union.1 h with h | h
  · have h1 := sL_close h
    have h2 := enorm4_midpt0 d
    have := enorm4_sub_le (midpt e - ptR (0 : Pt ℤ)) (midpt ((0 : Pt ℤ), d))
    have e0 : midpt e - ptR (0 : Pt ℤ) - midpt ((0 : Pt ℤ), d) = midpt e - midpt ((0 : Pt ℤ), d) := by
      funext k; simp [ptR]
    rw [e0] at this
    linarith
  · have h1 := sL_close h
    have e0 : midpt e - midpt ((0 : Pt ℤ), d) =
        (midpt e - ptR (Link.tgt ((0 : Pt ℤ), d))) + (1 / 2 : ℝ) • (Pi.single d 1 : Dir → ℝ) := by
      rw [tgt0]; funext k; simp [midpt, ptR]; ring
    rw [e0]
    refine (YMFlow.Lib.Taylor.enorm4_add_le _ _).trans ?_
    rw [h1, enorm4_half]; norm_num

/-- The sums of `dom` against a polynomial weight, at the links `(0,d)`. -/
lemma dom_const {c₀ : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c₀ Cj) (P : ℕ) :
    ∃ D, 0 ≤ D ∧ ∀ d : Dir, Summable (fun e => YMFlow.Lib.Taylor.dom W ((0 : Pt ℤ), d) e *
        (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ P) ∧
      ∑' e, YMFlow.Lib.Taylor.dom W ((0 : Pt ℤ), d) e * (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ P ≤ D := by
  refine ⟨∑ d : Dir, ∑' e, YMFlow.Lib.Taylor.dom W ((0 : Pt ℤ), d) e * (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ P,
    Finset.sum_nonneg fun d _ => tsum_nonneg fun e => mul_nonneg (YMFlow.Lib.Taylor.dom_nonneg _ _ _)
      (by positivity), fun d => ⟨YMFlow.Lib.Taylor.summable_dom_weight W _ P, ?_⟩⟩
  exact Finset.single_le_sum (f := fun d => ∑' e, YMFlow.Lib.Taylor.dom W ((0 : Pt ℤ), d) e *
    (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ P)
    (fun d _ => tsum_nonneg fun e => mul_nonneg (YMFlow.Lib.Taylor.dom_nonneg _ _ _) (by positivity))
    (Finset.mem_univ d)

/-- One term of `(χ_Rℳ̇)𝒦` at a point far from the link `(0,d)`. -/
lemma term_far (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1) {Cm : ℝ} (hCm : 0 ≤ Cm)
    {k : ℕ} (hk : ∀ n (y : Pt ℤ) (e : Link ℤ) α β, |MdotKer X n y e α β| ≤
      Cm * (1 + enorm4 (ptR y) + enorm4 (midpt e)) ^ k) (M : ℕ)
    {R : ℝ} (hR : 2 ≤ R) (d : Dir) (y : Pt ℤ) (hz : 3 * R ≤ enorm4 (ptR y - midpt ((0 : Pt ℤ), d)))
    (a b : Fin 3) (e : Link ℤ) (α β : LieIdx N) :
    |((((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) * Kker W0 X b e ((0 : Pt ℤ), d)) α β| ≤
      (Fintype.card (LieIdx N) : ℝ) ^ 2 * Cm * 4 ^ k * (3 * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
        ((1 + YMFlow.Lib.Taylor.KA N) ^ 2 * 256))) * 3 ^ M * 2 ^ (k + 4 + M) *
        ((1 + enorm4 (ptR y - midpt ((0 : Pt ℤ), d))) ^ M)⁻¹ *
        (YMFlow.Lib.Taylor.dom W0 ((0 : Pt ℤ), d) e * (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ (k + 4 + M)) := by
  have hR0 : 0 < R := by linarith
  have hm'' : enorm4 (midpt ((0 : Pt ℤ), d)) = 1 / 2 := enorm4_midpt0 d
  have hcut : ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e =
      chiR χ R (ptR y - midpt e) • MdotKer X a y e := rfl
  have hdom := YMFlow.Lib.Taylor.dom_nonneg W0 ((0 : Pt ℤ), d) e
  have hKA := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  have hmx1 := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  have hz0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR y - midpt ((0 : Pt ℤ), d))
  rw [hcut]
  by_cases hc : chiR χ R (ptR y - midpt e) = 0
  · rw [hc, zero_smul, Matrix.zero_mul, Matrix.zero_apply, abs_zero]; positivity
  have h2R : enorm4 (ptR y - midpt e) ≤ 2 * R := by
    by_contra h; exact hc (chiR_out hχ hR0 (lt_of_not_ge h))
  set z := ptR y - midpt ((0 : Pt ℤ), d) with hzdef
  set w := midpt e - midpt ((0 : Pt ℤ), d) with hwdef
  have hw0 := YMFlow.Lib.Misc.enorm4_nonneg w
  have hzw : z = (ptR y - midpt e) + w := by simp only [z, w]; abel
  have hz1 : enorm4 z ≤ 2 * R + enorm4 w := by
    rw [hzw]; linarith [YMFlow.Lib.Taylor.enorm4_add_le (ptR y - midpt e) w]
  have hw3 : 1 + enorm4 z ≤ 3 * (1 + enorm4 w) := by linarith
  have hwR : 2 ≤ enorm4 w := by linarith
  have hDD : e ∉ YMFlow.Lib.Misc.sL (((0 : Pt ℤ), d) : Link ℤ).1 ∪ YMFlow.Lib.Misc.sL (Link.tgt ((0 : Pt ℤ), d)) :=
    fun h => by have := sL_near0 h; linarith
  have hK : Kker W0 X b e ((0 : Pt ℤ), d) = YMFlow.Lib.Critical.PPk W0 X b e ((0 : Pt ℤ), d) := by
    rw [YMFlow.Lib.Critical.Kker_split W0 hX]
    simp only [Pi.sub_apply, YMFlow.Lib.Critical.DDk_zero X b hDD, sub_zero]
  have he1 : enorm4 (midpt e) ≤ enorm4 w + 1 / 2 := by
    have := YMFlow.Lib.Taylor.enorm4_add_le w (midpt ((0 : Pt ℤ), d))
    rw [show w + midpt ((0 : Pt ℤ), d) = midpt e by simp only [w]; abel] at this
    linarith
  have hy1 : enorm4 (ptR y) ≤ enorm4 z + 1 / 2 := by
    have := YMFlow.Lib.Taylor.enorm4_add_le z (midpt ((0 : Pt ℤ), d))
    rw [show z + midpt ((0 : Pt ℤ), d) = ptR y by simp only [z]; abel] at this
    linarith
  set u := 1 + enorm4 w with hu
  have hu1 : 1 ≤ u := by linarith
  -- the cutoff `ℳ̇`
  have hA : YMFlow.Lib.Taylor.mx (chiR χ R (ptR y - midpt e) • MdotKer X a y e) ≤
      (Fintype.card (LieIdx N) : ℝ) ^ 2 * (Cm * (4 * u) ^ k) := by
    rw [Lib.Taylor.mx_smul]
    have h01 := chiR_mem hχ R (ptR y - midpt e)
    have hp : 1 + enorm4 (ptR y) + enorm4 (midpt e) ≤ 4 * u := by linarith
    have hp0 : 0 ≤ 1 + enorm4 (ptR y) + enorm4 (midpt e) := by
      linarith [YMFlow.Lib.Misc.enorm4_nonneg (ptR y), YMFlow.Lib.Misc.enorm4_nonneg (midpt e)]
    have hM : YMFlow.Lib.Taylor.mx (MdotKer X a y e) ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * (Cm * (4 * u) ^ k) :=
      YMFlow.Lib.Misc.mx_le_of_abs fun α β => (hk a y e α β).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp k) hCm)
    rw [abs_of_nonneg h01.1]
    calc _ ≤ 1 * YMFlow.Lib.Taylor.mx (MdotKer X a y e) :=
          mul_le_mul_of_nonneg_right h01.2 (YMFlow.Lib.Taylor.mx_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hM
  -- the kernel `𝒦`
  have hKb : YMFlow.Lib.Taylor.mx (Kker W0 X b e ((0 : Pt ℤ), d)) ≤
      3 * YMFlow.Lib.Taylor.dom W0 ((0 : Pt ℤ), d) e *
        (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * ((1 + YMFlow.Lib.Taylor.KA N) ^ 2 * 256 * u ^ 4)) := by
    rw [hK]
    refine (YMFlow.Lib.Critical.mx_PPk_le W0 hX b e ((0 : Pt ℤ), d)).trans ?_
    have hku := YMFlow.Lib.Ward.abs_kU_le' (midpt e) (midpt ((0 : Pt ℤ), d))
    have hk1 : 1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt ((0 : Pt ℤ), d))| ≤ 16 * u ^ 2 := by
      refine hku.trans ?_
      have h4 : (1 + enorm4 (midpt e)) * (1 + enorm4 (midpt ((0 : Pt ℤ), d))) ≤ 4 * u := by
        rw [hm'']; nlinarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt e)]
      have h40 : 0 ≤ (1 + enorm4 (midpt e)) * (1 + enorm4 (midpt ((0 : Pt ℤ), d))) := by
        rw [hm'']; have := YMFlow.Lib.Misc.enorm4_nonneg (midpt e); positivity
      calc _ ≤ (4 * u) ^ 2 := pow_le_pow_left₀ h40 h4 2
        _ = 16 * u ^ 2 := by ring
    have hkabs := abs_nonneg (YMFlow.Lib.Misc.kU (midpt e) (midpt ((0 : Pt ℤ), d)))
    have h3 : 1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt ((0 : Pt ℤ), d))| * YMFlow.Lib.Taylor.KA N ≤
        (1 + YMFlow.Lib.Taylor.KA N) * (16 * u ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hk1 hKA]
    have h30 : 0 ≤ 1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt ((0 : Pt ℤ), d))| * YMFlow.Lib.Taylor.KA N := by
      positivity
    have h5 : (1 + |YMFlow.Lib.Misc.kU (midpt e) (midpt ((0 : Pt ℤ), d))| * YMFlow.Lib.Taylor.KA N) ^ 2 ≤
        (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * 256 * u ^ 4 := by
      calc _ ≤ ((1 + YMFlow.Lib.Taylor.KA N) * (16 * u ^ 2)) ^ 2 := pow_le_pow_left₀ h30 h3 2
        _ = _ := by ring
    gcongr
  -- the decay
  have hdec : 1 ≤ 3 ^ M * u ^ M * ((1 + enorm4 z) ^ M)⁻¹ := by
    have hp : (1 + enorm4 z) ^ M ≤ 3 ^ M * u ^ M := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hw3 M
    have hpos : 0 < (1 + enorm4 z) ^ M := by positivity
    rw [le_mul_inv_iff₀ hpos, one_mul]; exact hp
  have hnorm : u ≤ 2 * (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) := by
    have := Lib.Poly.enorm4_le w
    rw [show ‖midpt ((0 : Pt ℤ), d) - midpt e‖ = ‖w‖ by rw [norm_sub_rev]]
    linarith
  have hupow : u ^ (k + 4 + M) ≤ 2 ^ (k + 4 + M) * (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ (k + 4 + M) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hnorm _
  set Q := (Fintype.card (LieIdx N) : ℝ) ^ 2 * Cm * 4 ^ k * (3 * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
        ((1 + YMFlow.Lib.Taylor.KA N) ^ 2 * 256))) * YMFlow.Lib.Taylor.dom W0 ((0 : Pt ℤ), d) e with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hdec0 : 0 ≤ 3 ^ M * u ^ M * ((1 + enorm4 z) ^ M)⁻¹ := by positivity
  calc |(chiR χ R (ptR y - midpt e) • MdotKer X a y e * Kker W0 X b e ((0 : Pt ℤ), d)) α β|
      ≤ YMFlow.Lib.Taylor.mx (chiR χ R (ptR y - midpt e) • MdotKer X a y e * Kker W0 X b e ((0 : Pt ℤ), d)) :=
        YMFlow.Lib.Taylor.abs_le_mx _ α β
    _ ≤ YMFlow.Lib.Taylor.mx (chiR χ R (ptR y - midpt e) • MdotKer X a y e) *
          YMFlow.Lib.Taylor.mx (Kker W0 X b e ((0 : Pt ℤ), d)) := YMFlow.Lib.Taylor.mx_mul_le _ _
    _ ≤ ((Fintype.card (LieIdx N) : ℝ) ^ 2 * (Cm * (4 * u) ^ k)) *
          (3 * YMFlow.Lib.Taylor.dom W0 ((0 : Pt ℤ), d) e *
            (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * ((1 + YMFlow.Lib.Taylor.KA N) ^ 2 * 256 * u ^ 4))) :=
        mul_le_mul hA hKb (YMFlow.Lib.Taylor.mx_nonneg _) (by positivity)
    _ = Q * u ^ (k + 4) := by simp only [Q, mul_pow]; ring
    _ ≤ Q * u ^ (k + 4) * (3 ^ M * u ^ M * ((1 + enorm4 z) ^ M)⁻¹) :=
        le_mul_of_one_le_right (by positivity) hdec
    _ = Q * 3 ^ M * ((1 + enorm4 z) ^ M)⁻¹ * u ^ (k + 4 + M) := by ring
    _ ≤ Q * 3 ^ M * ((1 + enorm4 z) ^ M)⁻¹ *
          (2 ^ (k + 4 + M) * (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ (k + 4 + M)) :=
        mul_le_mul_of_nonneg_left hupow (by positivity)
    _ = _ := by simp only [Q]; ring

/-- **The decay of `𝒩^χ` at the links `(0,d)`**, uniformly in `R ≥ 2`. -/
theorem raw_far (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → ∀ (d : Dir) (y : Pt ℤ), 3 * R ≤ enorm4 (ptR y - midpt ((0 : Pt ℤ), d)) →
      ∀ (n : Fin 3) (α β : LieIdx N),
      |NchiKer W0 χ X R n y ((0 : Pt ℤ), d) α β| ≤ C * ((1 + enorm4 (ptR y - midpt ((0 : Pt ℤ), d))) ^ M)⁻¹ := by
  obtain ⟨Cm, hCm0, k, hk⟩ := YMFlow.Lib.Majorant.polyGrowth_nat (YMFlow.Lib.Critical.Mdot_polyGrowth X)
  obtain ⟨D, hD0, hD⟩ := dom_const W0 (k + 4 + M)
  have hmx := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  have hKA := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  refine ⟨9 * (((Fintype.card (LieIdx N) : ℝ) ^ 2 * Cm * 4 ^ k * (3 * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
        ((1 + YMFlow.Lib.Taylor.KA N) ^ 2 * 256))) * 3 ^ M * 2 ^ (k + 4 + M)) * D), by positivity,
    fun R hR d y hz n α β => ?_⟩
  set c₁ := (Fintype.card (LieIdx N) : ℝ) ^ 2 * Cm * 4 ^ k * (3 * (YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
        ((1 + YMFlow.Lib.Taylor.KA N) ^ 2 * 256))) * 3 ^ M * 2 ^ (k + 4 + M) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hz0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR y - midpt ((0 : Pt ℤ), d))
  set q := ((1 + enorm4 (ptR y - midpt ((0 : Pt ℤ), d))) ^ M)⁻¹ with hqdef
  have hq : 0 ≤ q := by positivity
  have hg : Summable fun e => c₁ * q * (YMFlow.Lib.Taylor.dom W0 ((0 : Pt ℤ), d) e *
      (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ (k + 4 + M)) := (hD d).1.mul_left (c₁ * q)
  have hgs : ∑' e, c₁ * q * (YMFlow.Lib.Taylor.dom W0 ((0 : Pt ℤ), d) e *
      (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ (k + 4 + M)) ≤ c₁ * q * D := by
    rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hD d).2 (by positivity)
  have hb : ∀ (a b : Fin 3) (α β : LieIdx N) (e : Link ℤ),
      |((((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) * Kker W0 X b e ((0 : Pt ℤ), d)) α β| ≤
        c₁ * q * (YMFlow.Lib.Taylor.dom W0 ((0 : Pt ℤ), d) e *
          (1 + ‖midpt ((0 : Pt ℤ), d) - midpt e‖) ^ (k + 4 + M)) := fun a b α β e =>
    (term_far hχ W0 hX hCm0 hk M hR d y hz a b e α β).trans (le_of_eq (by simp only [c₁, q]))
  have hs : ∀ (a b : Fin 3) (α β : LieIdx N), Summable fun e =>
      ((((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) * Kker W0 X b e ((0 : Pt ℤ), d)) α β :=
    fun a b α β => Summable.of_norm_bounded hg (fun e => by rw [Real.norm_eq_abs]; exact hb a b α β e)
  have hsM : ∀ a b : Fin 3, Summable fun e =>
      (((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) * Kker W0 X b e ((0 : Pt ℤ), d) := fun a b =>
    Pi.summable.2 fun α => Pi.summable.2 fun β => hs a b α β
  have habs : ∀ a b : Fin 3, |(∑' e, (((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) *
      Kker W0 X b e ((0 : Pt ℤ), d)) α β| ≤ c₁ * q * D := fun a b => by
    have t1 : (∑' e, (((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) * Kker W0 X b e ((0 : Pt ℤ), d)) α β =
        ∑' e, ((((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) * Kker W0 X b e ((0 : Pt ℤ), d)) α β :=
      (Pi.hasSum.1 (Pi.hasSum.1 (hsM a b).hasSum α) β).tsum_eq.symm
    rw [t1]
    have h1 := Summable.tsum_le_tsum (fun e => (le_abs_self _).trans (hb a b α β e)) (hs a b α β) hg
    have h2 := Summable.tsum_le_tsum (fun e => neg_le_of_abs_le (hb a b α β e)) hg.neg (hs a b α β)
    rw [tsum_neg] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e1 : NchiKer W0 χ X R n y ((0 : Pt ℤ), d) α β =
      -(∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then
        (∑' e, (((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) * Kker W0 X b e ((0 : Pt ℤ), d)) α β
        else 0) := by
    simp only [NchiKer, TKer.mul, Pi.neg_apply, Matrix.neg_apply, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [e1, abs_neg]
  calc _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, |if (a : ℕ) + b = n then
        (∑' e, (((MdotKer X).cutoff ptSites linkSites (chiR χ R)) a y e) * Kker W0 X b e ((0 : Pt ℤ), d)) α β
        else 0| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, c₁ * q * D := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
        split_ifs
        · exact habs a b
        · rw [abs_zero]; positivity
    _ = 9 * (c₁ * D) * q := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The frames of `𝒩^χ` at the links `(0,d)`** far from the link. -/
theorem frame_far0 (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → ∀ (d : Dir) (y : Pt ℤ), 3 * R ≤ enorm4 (ptR y - midpt ((0 : Pt ℤ), d)) →
      ∀ γ β : LieIdx N, n3 (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t y ((0 : Pt ℤ), d) γ β) ≤
        C * ((1 + enorm4 (ptR y - midpt ((0 : Pt ℤ), d))) ^ M)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := raw_far hχ W0 hX (M + 8)
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  refine ⟨Fintype.card (LieIdx N) * (9 * YMFlow.Lib.Taylor.cA (adMat X) * C) * 2 ^ 8, by positivity,
    fun R hR d y hz γ β => ?_⟩
  set z := ptR y - midpt ((0 : Pt ℤ), d) with hzdef
  have hz0 := YMFlow.Lib.Misc.enorm4_nonneg z
  have h1 := n3_frame_pt X ptSites linkSites (NchiKer W0 χ X R) y ((0 : Pt ℤ), d)
    (fun n α β => hC R hR d y hz n α β) γ β
  have hy1 : enorm4 (ptR y) ≤ enorm4 z + 1 / 2 := by
    have := YMFlow.Lib.Taylor.enorm4_add_le z (midpt ((0 : Pt ℤ), d))
    rw [show z + midpt ((0 : Pt ℤ), d) = ptR y by simp only [z]; abel, enorm4_midpt0] at this
    exact this
  have hP : 1 + enorm4 (ptSites.pos y) + enorm4 (linkSites.pos ((0 : Pt ℤ), d)) ≤ 2 * (1 + enorm4 z) := by
    show 1 + enorm4 (ptR y) + enorm4 (midpt ((0 : Pt ℤ), d)) ≤ _
    rw [enorm4_midpt0]; linarith
  have hP0 : 0 ≤ 1 + enorm4 (ptSites.pos y) + enorm4 (linkSites.pos ((0 : Pt ℤ), d)) := by
    have := YMFlow.Lib.Misc.enorm4_nonneg (ptSites.pos y)
    have := YMFlow.Lib.Misc.enorm4_nonneg (linkSites.pos ((0 : Pt ℤ), d))
    linarith
  have hp8 := pow_le_pow_left₀ hP0 hP 8
  have hpos : 0 < 1 + enorm4 z := by linarith
  refine h1.trans ?_
  calc (Fintype.card (LieIdx N) : ℝ) * (9 * YMFlow.Lib.Taylor.cA (adMat X) * (C * ((1 + enorm4 z) ^ (M + 8))⁻¹)) *
        (1 + enorm4 (ptSites.pos y) + enorm4 (linkSites.pos ((0 : Pt ℤ), d))) ^ 8
      ≤ (Fintype.card (LieIdx N) : ℝ) * (9 * YMFlow.Lib.Taylor.cA (adMat X) * (C * ((1 + enorm4 z) ^ (M + 8))⁻¹)) *
        (2 * (1 + enorm4 z)) ^ 8 := mul_le_mul_of_nonneg_left hp8 (by positivity)
    _ = _ := by
        rw [pow_add, mul_inv, mul_pow]
        field_simp

/-- The data of l.insert for `𝒩^χ`. -/
def InsN (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (X : Lie N)
    (FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) : Prop :=
  ∀ R, 2 ≤ R → ∀ (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N),
    taylorCoeff j (fun t => ((NchiKer W0 χ X R).frame X ptSites linkSites t x e' -
      extZero (NchiCirc χ X t R e'.2) (ptR x - midpt e')) α β) = FN R j e'.2 α β (ptR x - midpt e')

lemma tc_far (hχ : IsCutoff χ) {W0 : LocalTerms N c' Cj'} {X : Lie N}
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN) {R : ℝ} (hR : 2 ≤ R)
    (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N) (hz : 3 * R ≤ enorm4 (ptR x - midpt e')) :
    taylorCoeff j (fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' α β) =
      FN R j e'.2 α β (ptR x - midpt e') := by
  have h := hN R hR j x e' α β
  have h0 : ∀ t, extZero (NchiCirc χ X t R e'.2) (ptR x - midpt e') = 0 := fun t => by
    unfold extZero
    split_ifs
    · rfl
    · exact NchiCirc_supp hχ (by linarith) (fun h => by linarith [h.2]) t e'.2
  simpa only [h0, sub_zero] using h

lemma sep_shift (x : Pt ℤ) (e' : Link ℤ) :
    ptR (x - e'.1) - midpt ((0 : Pt ℤ), e'.2) = ptR x - midpt e' := by
  funext k; simp [ptR, midpt]; ring

/-- **The frames of `𝒩^χ` far from the link**, at every link (l.insert: they depend only on the separation). -/
theorem frame_far (hχ : IsCutoff χ) (W0 : LocalTerms N c' Cj') {X : Lie N} (hX : ‖X‖ ≤ 1)
    {FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (hN : InsN W0 χ X FN) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → ∀ (x : Pt ℤ) (e' : Link ℤ), 3 * R ≤ enorm4 (ptR x - midpt e') →
      ∀ γ β : LieIdx N, n3 (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β) ≤
        C * ((1 + enorm4 (ptR x - midpt e')) ^ M)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := frame_far0 hχ W0 hX M
  refine ⟨C, hC0, fun R hR x e' hz γ β => ?_⟩
  have hz' : 3 * R ≤ enorm4 (ptR (x - e'.1) - midpt ((0 : Pt ℤ), e'.2)) := by rw [sep_shift]; exact hz
  have e1 : (tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' γ β) =
      tT fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t (x - e'.1) ((0 : Pt ℤ), e'.2) γ β := by
    refine T3.ext fun j => ?_
    rw [tT_apply, tT_apply, tc_far hχ hN hR j x e' γ β hz, tc_far hχ hN hR j _ _ γ β hz', sep_shift]
  rw [e1]
  have := hC R hR e'.2 (x - e'.1) hz' γ β
  rwa [sep_shift] at this

end YMFlow.M3.Proofs.Annulus
