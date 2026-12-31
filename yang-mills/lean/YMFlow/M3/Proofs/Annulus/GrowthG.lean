module

public import YMFlow.M3.Proofs.Annulus.FrameBd
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Misc.XQ1

/-!
# l.annulus, helper: the growth of the frames of `𝒢_R`, `𝒢̇` (B:974)

`[tʲ]𝒢̇(z)` is a polynomial of degree at most four in `z`; the frames of `𝒢_R` grow polynomially in the positions,
with a factor `1 + log R` (`𝒢_R = 𝒢_2 + log(R/2)𝒢̇`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ}

lemma esq_le_sq (z : Dir → ℝ) : esq z ≤ (1 + enorm4 z) ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ esq z by unfold esq; positivity)
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg z
  rw [enorm4] at h0 ⊢
  nlinarith

/-- **`𝒢̇` grows quadratically.** -/
lemma n3_Gdot_le (X : Lie N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (i j : Dir) (z : Dir → ℝ) (γ β : LieIdx N),
    n3 (tT fun t => Gdot X t i j z γ β) ≤ K * (1 + enorm4 z) ^ 2 := by
  set c : ℝ := 1 / (4 * Real.pi ^ 2)
  set B : ℝ := ∑ i : Dir, ∑ j : Dir, ∑ γ : LieIdx N, ∑ β : LieIdx N,
    (|c * (OmegaM i j * adMat X γ β)| + |c| * (1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) * |(adMat X * adMat X) γ β|)
  have hB : ∀ i j γ β, |c * (OmegaM i j * adMat X γ β)| + |c| * (1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) *
      |(adMat X * adMat X) γ β| ≤ B := fun i j γ β => by
    have h0 : ∀ i j γ β, 0 ≤ |c * (OmegaM i j * adMat X γ β)| + |c| * (1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) *
        |(adMat X * adMat X) γ β| := fun _ _ _ _ => by positivity
    refine (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun β _ => h0 i j γ β)
      (Finset.mem_univ j)).trans' ?_ |>.trans (Finset.single_le_sum (f := fun i => ∑ j : Dir, ∑ γ : LieIdx N,
        ∑ β : LieIdx N, (|c * (OmegaM i j * adMat X γ β)| + |c| * (1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) *
          |(adMat X * adMat X) γ β|)) (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun γ _ =>
            Finset.sum_nonneg fun β _ => h0 i j γ β) (Finset.mem_univ i))
    refine (Finset.single_le_sum (fun β _ => h0 i j γ β) (Finset.mem_univ β)).trans
      (Finset.single_le_sum (f := fun γ => ∑ β : LieIdx N, (|c * (OmegaM i j * adMat X γ β)| + |c| *
        (1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) * |(adMat X * adMat X) γ β|))
        (fun γ _ => Finset.sum_nonneg fun β _ => h0 i j γ β) (Finset.mem_univ γ))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨3 * B, by positivity, fun i j z γ β => ?_⟩
  have e : (fun t => Gdot X t i j z γ β) = fun t => t ^ 1 * (c * (OmegaM i j * adMat X γ β)) +
      t ^ 2 * (c * (((if i = j then qfrak z / 48 else 0) - esq z / 4 * (OmegaM * OmegaM) i j) *
        (adMat X * adMat X) γ β)) := funext fun t => gdot_entry X t i j z γ β
  rw [e, tT_add (by fun_prop) (by fun_prop)]
  have hz : esq z ≤ (1 + enorm4 z) ^ 2 := esq_le_sq z
  have hz1 : 1 ≤ (1 + enorm4 z) ^ 2 := by
    have := YMFlow.Lib.Misc.enorm4_nonneg z; nlinarith
  have hq : |(if i = j then qfrak z / 48 else 0) - esq z / 4 * (OmegaM * OmegaM) i j| ≤
      (1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) * (1 + enorm4 z) ^ 2 := by
    have h1 : |(if i = j then qfrak z / 48 else 0)| ≤ (1 + enorm4 z) ^ 2 / 48 := by
      split_ifs
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 48)]
        exact div_le_div_of_nonneg_right ((YMFlow.Lib.Misc.gs_qfrak_le z).trans hz) (by norm_num)
      · rw [abs_zero]; positivity
    have h2 : |esq z / 4 * (OmegaM * OmegaM) i j| ≤ 1 / 4 * |(OmegaM * OmegaM) i j| * (1 + enorm4 z) ^ 2 := by
      rw [abs_mul, abs_div, abs_of_nonneg (show 0 ≤ esq z by unfold esq; positivity),
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [abs_nonneg ((OmegaM * OmegaM) i j)]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ (1 + enorm4 z) ^ 2 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j| * (1 + enorm4 z) ^ 2 := add_le_add h1 h2
      _ = _ := by ring
  refine (n3_le_of _ (B * (1 + enorm4 z) ^ 2) fun n => ?_).trans (le_of_eq (by ring))
  have hb := hB i j γ β
  have k1 : |c * (OmegaM i j * adMat X γ β)| ≤ |c * (OmegaM i j * adMat X γ β)| * (1 + enorm4 z) ^ 2 :=
    le_mul_of_one_le_right (abs_nonneg _) hz1
  have k2 : |c * (((if i = j then qfrak z / 48 else 0) - esq z / 4 * (OmegaM * OmegaM) i j) *
      (adMat X * adMat X) γ β)| ≤ |c| * (1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) *
        |(adMat X * adMat X) γ β| * (1 + enorm4 z) ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |c| * (|(if i = j then qfrak z / 48 else 0) - esq z / 4 * (OmegaM * OmegaM) i j| *
          |(adMat X * adMat X) γ β|) ≤ |c| * ((1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) * (1 + enorm4 z) ^ 2 *
          |(adMat X * adMat X) γ β|) := by gcongr
      _ = _ := by ring
  set a := c * (OmegaM i j * adMat X γ β)
  set b := c * (((if i = j then qfrak z / 48 else 0) - esq z / 4 * (OmegaM * OmegaM) i j) * (adMat X * adMat X) γ β)
  rw [T3.add_apply, tT_pow_mul, tT_pow_mul]
  have i1 : |(if (n : ℕ) = 1 then a else 0)| ≤ |a| := by split_ifs <;> simp
  have i2 : |(if (n : ℕ) = 2 then b else 0)| ≤ |b| := by split_ifs <;> simp
  calc _ ≤ |a| + |b| := (abs_add_le _ _).trans (add_le_add i1 i2)
    _ ≤ (|a| + |c| * (1 / 48 + 1 / 4 * |(OmegaM * OmegaM) i j|) * |(adMat X * adMat X) γ β|) * (1 + enorm4 z) ^ 2 := by
        nlinarith
    _ ≤ B * (1 + enorm4 z) ^ 2 := mul_le_mul_of_nonneg_right hb (by positivity)

/-- The frame of `𝒢̇` is `Gdot`. -/
lemma tT_frame_GdotKer (X : Lie N) (e f : Link ℤ) (γ β : LieIdx N) :
    tT (fun t => (GdotKer X).frame X linkSites linkSites t e f γ β) =
      tT (fun t => Gdot X t e.2 f.2 (midpt e - midpt f) γ β) := by
  refine T3.ext fun j => ?_
  rw [tT_apply, tT_apply]
  have := YMFlow.Lib.Taylor.tcM_frame_ofFrame X linkSites linkSites (fun t e e' => Gdot X t e.2 e'.2 (midpt e - midpt e')) e f
    (fun a b => contDiff_gdot X _ _ _ a b) j
  exact congrFun (congrFun this γ) β

/-- **The frames of `𝒢_R` grow polynomially**, uniformly in `R` up to `1 + log R`. -/
theorem growth_G {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W0 X G S) : ∃ K : ℝ, 0 ≤ K ∧ ∃ m : ℕ, ∀ R : ℝ, 2 ≤ R →
      ∀ (e f : Link ℤ) (γ β : LieIdx N), n3 (tT fun t => (G R).frame X linkSites linkSites t e f γ β) ≤
        K * (1 + Real.log R) * (1 + enorm4 (midpt e) + enorm4 (midpt f)) ^ m := by
  obtain ⟨C, hC0, k, hk⟩ := YMFlow.Lib.Majorant.polyGrowth_nat (h.1 2 le_rfl).2.2.2.2.1
  obtain ⟨K₂, hK₂, hG⟩ := n3_Gdot_le X
  set K₁ : ℝ := Fintype.card (LieIdx N) * (9 * YMFlow.Lib.Taylor.cA (adMat X) * C)
  have hK₁ : 0 ≤ K₁ := by have := YMFlow.Lib.Taylor.cA_nonneg (adMat X); positivity
  refine ⟨K₁ + K₂, by positivity, k + 8, fun R hR e f γ β => ?_⟩
  have hl : 0 ≤ Real.log (R / 2) := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hl' : Real.log (R / 2) ≤ Real.log R := Real.log_le_log (by positivity) (by linarith)
  have haff := mk_aff X linkSites linkSites G (fun t e e' => Gdot X t e.2 e'.2 (midpt e - midpt e'))
    (fun _ _ _ _ => (contDiff_gdot _ _ _ _ _ _).contDiffAt) (fun R hR j s s' α β => (h.2.2 R hR j).1 s s' α β) hR e f
  rw [tT_frame_aff X linkSites linkSites (F₂ := GdotKer X) (Real.log (R / 2)) e f haff γ β, tT_frame_GdotKer]
  set P := 1 + enorm4 (midpt e) + enorm4 (midpt f)
  have hP : 1 ≤ P := by have := YMFlow.Lib.Misc.enorm4_nonneg (midpt e); have := YMFlow.Lib.Misc.enorm4_nonneg (midpt f); simp only [P]; linarith
  have h1 := n3_frame_le X linkSites linkSites (G 2) (K := k) (C := C) (fun n s s' α β => hk n s s' α β) e f γ β
  have h2 := hG e.2 f.2 (midpt e - midpt f) γ β
  have hz : 1 + enorm4 (midpt e - midpt f) ≤ P := by
    have := enorm4_sub_le (midpt e) (midpt f); simp only [P]; linarith
  have h2' : (1 + enorm4 (midpt e - midpt f)) ^ 2 ≤ P ^ (k + 8) :=
    (pow_le_pow_left₀ (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt e - midpt f)]) hz 2).trans (pow_le_pow_right₀ hP (by omega))
  have hlogR : 0 ≤ Real.log R := hl.trans hl'
  calc n3 (tT (fun t => (G 2).frame X linkSites linkSites t e f γ β) + Real.log (R / 2) •
        tT (fun t => Gdot X t e.2 f.2 (midpt e - midpt f) γ β))
      ≤ n3 (tT (fun t => (G 2).frame X linkSites linkSites t e f γ β)) + Real.log (R / 2) *
        n3 (tT (fun t => Gdot X t e.2 f.2 (midpt e - midpt f) γ β)) := by
        refine (n3_add_le _ _).trans (le_of_eq ?_); rw [n3_smul, abs_of_nonneg hl]
    _ ≤ K₁ * P ^ (k + 8) + Real.log R * (K₂ * P ^ (k + 8)) := by
        exact add_le_add h1 (mul_le_mul hl' (h2.trans (mul_le_mul_of_nonneg_left h2' hK₂)) (n3_nonneg _) hlogR)
    _ ≤ (K₁ + K₂) * (1 + Real.log R) * P ^ (k + 8) := by
        have : 0 ≤ P ^ (k + 8) := by positivity
        nlinarith [mul_nonneg hK₁ hlogR, mul_nonneg hK₂ this, mul_nonneg (mul_nonneg hK₁ hlogR) this]

end YMFlow.M3.Proofs.Annulus
