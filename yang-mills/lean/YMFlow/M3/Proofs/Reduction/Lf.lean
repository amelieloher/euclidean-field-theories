module

public import YMFlow.M3.Proofs.Reduction.Wd

/-!
# l.reduction, helper: the lines of (e.reduction) over `T3`

The lines of `𝒢^χ` and `𝒩^χ` through `𝒟`, `χ_Rℳ̇` and `𝒦` (`line_Gchi`, `line_Nchi`); their decay (`DecL`), the growth
of `𝒢̇`, `𝒩̇` (from the affinity of `𝒢_R`, `𝒩_R` in `log R`), the covariance (`C2`) and the symmetry of the lines.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

/-- `𝒟` has finite range: the products with it on the left converge. -/
theorem nn_D {S : Type} (X : Lie N) (F : TKer N (Pt ℤ) S) : Lib.Ward.NN (Dker0 X) F := by
  intro p q
  refine summable_of_ne_finset_zero (s := ({p.1.1, p.1.tgt} : Finset (Pt ℤ)) ×ˢ Finset.univ) fun r hr => ?_
  have h1 : p.1.1 ≠ r.1 := fun e => hr (Finset.mem_product.2 ⟨by simp [e], Finset.mem_univ _⟩)
  have h2 : p.1.tgt ≠ r.1 := fun e => hr (Finset.mem_product.2 ⟨by simp [e], Finset.mem_univ _⟩)
  have : Lib.Ward.tl (Dker0 X).lab p r = 0 := Lib.Ward.T3.ext fun n => by
    show Dker0 X n p.1 r.1 p.2 r.2 = 0
    rw [Lib.SUChart.Dker0_eq_zero X n p.1 h1 h2]; rfl
  rw [this, Lib.Ward.n3_zero, zero_mul]

/-- `𝒟(e,x) ≠ 0` only at the end points `x` of `e`, at distance `½` from the midpoint. -/
theorem near_of_D (X : Lie N) (n : Fin 3) (e : Link ℤ) (x : Pt ℤ) (h : Dker0 X n e x ≠ 0) :
    enorm4 (ptR x - midpt e) ≤ 1 := by
  by_cases h1 : e.1 = x
  · subst h1
    rw [show ptR e.1 - midpt e = -((1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ)) by simp [midpt], Lib.Taylor.enorm4_neg]
    exact Lib.Ward.enorm4_half _
  by_cases h2 : e.tgt = x
  · subst h2
    have : ptR e.tgt - midpt e = (1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ) := by
      funext i
      simp only [ptR, Link.tgt, unit, midpt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = e.2
      · subst hi; simp; norm_num
      · simp [Pi.single_eq_of_ne hi]
    rw [this]; exact Lib.Ward.enorm4_half _
  exact absurd (Lib.SUChart.Dker0_eq_zero X n e h1 h2) h

theorem tl_D_eq_zero (X : Lie N) (i : FLab N) (m : GLab N) (h : 1 < enorm4 (ptR m.1 - midpt i.1)) :
    Lib.Ward.tl (Dker0 X).lab i m = 0 := Lib.Ward.T3.ext fun n => by
  show Dker0 X n i.1 m.1 i.2 m.2 = 0
  by_contra hne
  have : Dker0 X n i.1 m.1 ≠ 0 := fun e => hne (by rw [e]; rfl)
  exact absurd (near_of_D X n i.1 m.1 this) (not_le.2 h)

theorem sm_of_nn {S S' S'' : Type} {F : TKer N S S'} {G : TKer N S' S''} (h : Lib.Ward.NN F G) (p : S × LieIdx N)
    (q : S'' × LieIdx N) : Lib.Ward.Sm fun m => Lib.Ward.tl F.lab p m * Lib.Ward.tl G.lab m q :=
  Lib.Ward.Sm.of_le (h p q) fun _ => Lib.Ward.n3_mul_le _ _

section Lines

variable (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) {X : Lie N} (hM : (MdotKer X).PairSymm X ptSites linkSites)
  (χ : ℝ → ℝ) (R : ℝ)

/-- `χ_Rℳ̇`. -/
abbrev Mc (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) : TKer N (Pt ℤ) (Link ℤ) := (MdotKer X).cutoff ptSites linkSites (chiR χ R)

/-- The line of `𝒟(χ_Rℳ̇) - χ_R(𝒟ℳ̇)`. -/
def lineA (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) : FLab N → FLab N → Lib.Ward.T3 :=
  fun i j => Lib.Ward.mm (Lib.Ward.tl (Dker0 X).lab) (Lib.Ward.tl (Mc X χ R).lab) i j -
    cut linkSites linkSites (chiR χ R) (Lib.Ward.mm (Lib.Ward.tl (Dker0 X).lab) (Lib.Ward.tl (MdotKer X).lab)) i j

theorem line_Gchi (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) :
    Lib.Ward.tl (GchiKer χ X R).labFF = fun i j => lineA X χ R i j + lineA X χ R j i := by
  have e1 := (nn_D X (Mc X χ R)).mul_lab
  have e2 := (nn_D X (MdotKer X)).mul_lab
  funext i j
  simp only [GchiKer]
  show Lib.Ward.tl ((Dker0 X).mul (Mc X χ R) - ((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)).lab i j +
    Lib.Ward.tl ((Dker0 X).mul (Mc X χ R) - ((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)).adj.lab i j = _
  rw [Lib.Ward.adj_lab]
  show Lib.Ward.tl ((Dker0 X).mul (Mc X χ R)).lab i j - Lib.Ward.tl (((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites
    (chiR χ R)).lab i j + (Lib.Ward.tl ((Dker0 X).mul (Mc X χ R)).lab j i - Lib.Ward.tl (((Dker0 X).mul (MdotKer X)).cutoff linkSites
    linkSites (chiR χ R)).lab j i) = _
  rw [tl_cutoff, e1, e2]
  rfl

include hM in
theorem ggMd : Lib.Ward.GG (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) (Lib.Ward.tl (MdotKer X).lab) := Lib.Ward.gg_of_poly hM.2.2.2

variable {χ}
variable (hχ : IsCutoff χ)

include hM hχ in
theorem decMc (hR : 0 < R) : Lib.Ward.DecL (fun p : GLab N => ptR p.1) (fun p : FLab N => midpt p.1) (Lib.Ward.tl (Mc X χ R).lab) := by
  rw [tl_cutoff]
  exact decL_cut hχ R (ggMd hM) hR

include W1 hM hχ in
theorem nnMcK (hR : 0 < R) : Lib.Ward.NN (Mc X χ R) (Kker W0 X) :=
  (mm_dec_dec Lib.Ward.isWt_link (decMc hM R hχ hR) (decK W0 W1 X)).1

theorem line_Nchi (h : Lib.Ward.NN (Mc X χ R) (Kker W0 X)) :
    Lib.Ward.tl (NchiKer W0 χ X R).labGF = fun φ j => -Lib.Ward.mm (Lib.Ward.tl (Mc X χ R).lab) (Lib.Ward.tl (Kker W0 X).lab) φ j := by
  rw [← h.mul_lab]; rfl

include W0 W1 hM hχ in
theorem decA (hR : 0 < R) : Lib.Ward.DecL (fun p : FLab N => midpt p.1) (fun p : FLab N => midpt p.1) (lineA X χ R) :=
  decL_sub (mm_dec_dec Lib.Ward.isWt_pt (Lib.Ward.decD W0 W1 X) (decMc hM R hχ hR)).2
    (decL_cut hχ R (mm_dec_gg Lib.Ward.isWt_pt (Lib.Ward.decD W0 W1 X) (ggMd hM)).2 hR)

include W0 W1 hM hχ in
theorem decGchi (hR : 0 < R) :
    Lib.Ward.DecL (fun p : FLab N => midpt p.1) (fun p : FLab N => midpt p.1) (Lib.Ward.tl (GchiKer χ X R).labFF) := by
  rw [line_Gchi]
  exact decL_add (decA W0 W1 hM R hχ hR) (DecL.flip (decA W0 W1 hM R hχ hR))

include W1 hM hχ in
theorem decNchi (hR : 0 < R) :
    Lib.Ward.DecL (fun p : GLab N => ptR p.1) (fun p : FLab N => midpt p.1) (Lib.Ward.tl (NchiKer W0 χ X R).labGF) := by
  rw [line_Nchi W0 R (nnMcK W0 W1 hM R hχ hR)]
  exact decL_neg (mm_dec_dec Lib.Ward.isWt_link (decMc hM R hχ hR) (decK W0 W1 X)).2

end Lines

end YMFlow.M3.Proofs.Reduction
