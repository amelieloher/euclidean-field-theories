module

public import YMFlow.M3.Proofs.Vertex.Bnd

/-!
# l.vertex, helper: the weighted sum over the two other links

With `c = c_W/16` the weight `exp(c|m₁-m₀| + c|m₂-m₀|)` is at most `C exp(c_W d/2)` for three links of one term, and a term has
`|X|²` pairs of links. The translation invariance gives every `e₀` (`main_bound`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The weight of B.14 (i). -/
def wgt (a : ℝ) (e₀ : Link ℤ) (q : Link ℤ × Link ℤ) : ℝ :=
  Real.exp (a * enorm4 (midpt q.1 - midpt e₀) + a * enorm4 (midpt q.2 - midpt e₀))

theorem wgt_pos (a : ℝ) (e₀ : Link ℤ) (q : Link ℤ × Link ℤ) : 0 < wgt a e₀ q := Real.exp_pos _

theorem wgt_shL (a : ℝ) (u : Pt ℤ) (e₀ : Link ℤ) (q : Link ℤ × Link ℤ) :
    wgt a (Lib.Misc.tl u e₀) (Lib.Misc.tl u q.1, Lib.Misc.tl u q.2) = wgt a e₀ q := by
  simp only [wgt, Lib.Taylor.midpt_shL_Ward, add_sub_add_right_eq_sub]

theorem enorm4_midpt_le {p : Pt ℤ × Finset (Link ℤ)} {e f : Link ℤ} (h0 : e.1 = 0) (he : e ∈ shiftLinks p.1 p.2)
    (hf : f ∈ shiftLinks p.1 p.2) : enorm4 (midpt f - midpt e) ≤ 4 * (dOrigin p.2 : ℝ) + 4 := by
  have hd : (0 : ℝ) ≤ (dOrigin p.2 : ℝ) := Nat.cast_nonneg _
  refine (Lib.Misc.enorm4_le_of (s := 2 * (dOrigin p.2 : ℝ) + 2) (by positivity) fun k => ?_).trans (by linarith)
  have h1 : |(f.1 k : ℝ)| ≤ 2 * (dOrigin p.2 : ℝ) := by
    have := Lib.Majorant.abs_coord_le_of_mem he hf k
    simpa [h0] using this
  have h2 := abs_midpt_le h1
  have h3 : |midpt e k| ≤ 0 + 1 := abs_midpt_le (by simp [h0])
  rw [Pi.sub_apply]
  linarith [abs_sub (midpt f k) (midpt e k)]

/-! ## The weights of the terms -/

/-- `|X|² e^{c/2} exp(c d/2) gW`. -/
def hW (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) : ℝ :=
  (S.card : ℝ) ^ 2 * (Real.exp (c / 2) * Real.exp (c / 2 * (dOrigin S : ℝ)) * gW W S)

theorem hW_nonneg (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) : 0 ≤ hW W S := by
  have := gW_nonneg W S
  unfold hW; positivity

theorem summable_exp_cNorm (W : LocalTerms N c Cj) (q k : ℕ) :
    Summable fun S : Finset (Link ℤ) =>
      Real.exp (c / 2 * (dOrigin S : ℝ)) * (1 + (dOrigin S : ℝ)) ^ q * (cNorm (W.a S) S k).toReal := by
  have hs := ENNReal.summable_toReal (Lib.OneStep.weighted_ne_top W k)
  have hc := W.c_pos
  refine Summable.of_nonneg_of_le (fun S => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (fun S => ?_) (hs.mul_left (q.factorial * Real.exp (c / 2) / (c / 2) ^ q))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  set d : ℝ := (dOrigin S : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h4 : (c / 2 * (1 + d)) ^ q / q.factorial ≤ Real.exp (c / 2 * (1 + d)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) _
  have hcq : 0 < (c / 2) ^ q := pow_pos (by positivity) _
  have hf : (0 : ℝ) < q.factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h7 : Real.exp (c / 2 * (1 + d)) = Real.exp (c / 2) * Real.exp (c / 2 * d) := by
    rw [← Real.exp_add]; ring_nf
  have h8 : Real.exp (c * d) = Real.exp (c / 2 * d) * Real.exp (c / 2 * d) := by
    rw [← Real.exp_add]; ring_nf
  rw [div_le_iff₀ hf, mul_pow, h7] at h4
  have h5 : (1 + d) ^ q ≤ q.factorial * Real.exp (c / 2) / (c / 2) ^ q * Real.exp (c / 2 * d) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcq]; linarith
  calc Real.exp (c / 2 * d) * (1 + d) ^ q
      ≤ Real.exp (c / 2 * d) * (q.factorial * Real.exp (c / 2) / (c / 2) ^ q * Real.exp (c / 2 * d)) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = _ := by rw [h8]; ring

theorem summable_card_hW (W : LocalTerms N c Cj) : Summable fun S : Finset (Link ℤ) => (S.card : ℝ) * hW W S := by
  have hs : Summable fun S : Finset (Link ℤ) => ∑ k ∈ Finset.range 3, (64 ^ 3 * Real.exp (c / 2)) *
      (Real.exp (c / 2 * (dOrigin S : ℝ)) * (1 + (dOrigin S : ℝ)) ^ 29 * (cNorm (W.a S) S (k + 3)).toReal) :=
    summable_sum fun k _ => (summable_exp_cNorm W 29 (k + 3)).mul_left _
  refine Summable.of_nonneg_of_le (fun S => mul_nonneg (Nat.cast_nonneg _) (hW_nonneg W S)) (fun S => ?_) hs
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  set d : ℝ := (dOrigin S : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : (S.card : ℝ) ≤ 64 * (1 + d) ^ 4 := by
    have h3 := Lib.Graphs.card_le_ball S
    have h2 : (2 * d + 1) ^ 4 ≤ (2 * (1 + d)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    nlinarith
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
  have hg := gW_nonneg W S
  calc (S.card : ℝ) * hW W S
      = (S.card : ℝ) ^ 3 * (Real.exp (c / 2) * Real.exp (c / 2 * d) * gW W S) := by unfold hW; ring
    _ ≤ (64 * (1 + d) ^ 4) ^ 3 * (Real.exp (c / 2) * Real.exp (c / 2 * d) * gW W S) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by unfold gW; ring

/-! ## The sum -/

open Classical in
/-- The weighted majorant of one term. -/
theorem majorant_sum (W : LocalTerms N c Cj) {e₀ : Link ℤ} (h0 : e₀.1 = 0) (p : Pt ℤ × Finset (Link ℤ)) :
    Summable (fun q : Link ℤ × Link ℤ => wgt (c / 16) e₀ q * allG W ![e₀, q.1, q.2] p) ∧
      ∑' q : Link ℤ × Link ℤ, wgt (c / 16) e₀ q * allG W ![e₀, q.1, q.2] p ≤
        if e₀ ∈ shiftLinks p.1 p.2 then hW W p.2 else 0 := by
  set S := shiftLinks p.1 p.2
  have hz : ∀ q ∉ S ×ˢ S, wgt (c / 16) e₀ q * allG W ![e₀, q.1, q.2] p = 0 := by
    intro q hq
    rw [allG, if_neg, mul_zero]
    intro h
    exact hq (Finset.mem_product.2 ⟨h 1, h 2⟩)
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  split_ifs with he
  · have hcard : S.card = p.2.card := by
      refine Finset.card_image_of_injective _ fun a b h => ?_
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
    have hb : ∀ q ∈ S ×ˢ S, wgt (c / 16) e₀ q * allG W ![e₀, q.1, q.2] p ≤
        Real.exp (c / 2) * Real.exp (c / 2 * (dOrigin p.2 : ℝ)) * gW W p.2 := by
      intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
      have hc := W.c_pos
      have hw : wgt (c / 16) e₀ q ≤ Real.exp (c / 2) * Real.exp (c / 2 * (dOrigin p.2 : ℝ)) := by
        rw [wgt, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have b1 := mul_le_mul_of_nonneg_left (enorm4_midpt_le h0 he h1) (by positivity : 0 ≤ c / 16)
        have b2 := mul_le_mul_of_nonneg_left (enorm4_midpt_le h0 he h2) (by positivity : 0 ≤ c / 16)
        linarith
      refine mul_le_mul hw ?_ (allG_nonneg W _ p) (by positivity)
      unfold allG
      split_ifs
      · exact le_rfl
      · exact gW_nonneg W _
    refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_product, hcard, nsmul_eq_mul, hW]
    push_cast; ring
  · refine le_of_eq (Finset.sum_eq_zero fun q _ => ?_)
    rw [allG, if_neg, mul_zero]
    exact fun h => he (h 0)

open Classical in
theorem origin_bound (W : LocalTerms N c Cj) {e₀ : Link ℤ} (h0 : e₀.1 = 0) :
    Summable (fun q : Link ℤ × Link ℤ => wgt (c / 16) e₀ q * ∑' p, allG W ![e₀, q.1, q.2] p) ∧
      ∑' q : Link ℤ × Link ℤ, wgt (c / 16) e₀ q * ∑' p, allG W ![e₀, q.1, q.2] p ≤
        ∑' p : Pt ℤ × Finset (Link ℤ), if e₀ ∈ shiftLinks p.1 p.2 then hW W p.2 else 0 := by
  let f : Link ℤ × Link ℤ → ℝ := fun q => wgt (c / 16) e₀ q * ∑' p, allG W ![e₀, q.1, q.2] p
  let M : Pt ℤ × Finset (Link ℤ) → Link ℤ × Link ℤ → ℝ := fun p q =>
    wgt (c / 16) e₀ q * allG W ![e₀, q.1, q.2] p
  have hf0 : ∀ q, 0 ≤ f q := fun q => mul_nonneg (wgt_pos _ _ _).le (tsum_nonneg fun p => allG_nonneg W _ p)
  have hM0 : ∀ p q, 0 ≤ M p q := fun p q => mul_nonneg (wgt_pos _ _ _).le (allG_nonneg W _ p)
  have hfin : ∀ p, Summable (M p) := fun p => (majorant_sum W h0 p).1
  have hg : Summable fun p : Pt ℤ × Finset (Link ℤ) => if e₀ ∈ shiftLinks p.1 p.2 then hW W p.2 else 0 :=
    Lib.Taylor.summable_mem_weight_Ward e₀ (hW W) (hW_nonneg W) (summable_card_hW W)
  have hs : Summable fun p => ∑' q, M p q :=
    Summable.of_nonneg_of_le (fun p => tsum_nonneg (hM0 p)) (fun p => (majorant_sum W h0 p).2) hg
  have hf : ∀ q, |f q| ≤ ∑' p, M p q := fun q => by
    rw [abs_of_nonneg (hf0 q)]; exact le_of_eq tsum_mul_left.symm
  have h1 := Lib.Majorant.summable_abs_of_majorant f M hM0 hfin hs hf
  have h2 := Lib.Majorant.tsum_le_of_majorant f M hM0 hfin hs hf
  simp only [abs_of_nonneg (hf0 _)] at h1 h2
  exact ⟨h1, h2.trans (Summable.tsum_le_tsum (fun p => (majorant_sum W h0 p).2) hs hg)⟩

theorem vec3_shL (u : Pt ℤ) (a b d : Link ℤ) :
    (![Lib.Misc.tl u a, Lib.Misc.tl u b, Lib.Misc.tl u d] : Fin 3 → Link ℤ) = fun m => Lib.Misc.tl u ((![a, b, d] : Fin 3 → Link ℤ) m) := by
  funext m; fin_cases m <;> rfl

/-- **The weighted bound of the 2-jets of `Φ'''`**, uniform in `e₀`, in the base point `t₀` and in `X`. -/
theorem main_bound (W : LocalTerms N c Cj) : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ e₀ : Link ℤ,
    ∃ B : Link ℤ × Link ℤ → ℝ, (∀ q, 0 ≤ B q) ∧ Summable (fun q => wgt a e₀ q * B q) ∧
      ∑' q, wgt a e₀ q * B q ≤ C ∧
      ∀ X : Lie N, ‖X‖ = 1 → ∀ (Y : Fin 3 → Lie N) (t₀ : ℝ) (q : Link ℤ × Link ℤ),
        Lib.Taylor.t3n (Lib.Taylor.tay fun s => Phi3 W X (t₀ + s) ![e₀, q.1, q.2] Y) ≤ B q * (‖Y 0‖ * ‖Y 1‖ * ‖Y 2‖) := by
  classical
  obtain ⟨C₁, hC₁, hj⟩ := jet_bound W
  let T : Dir → ℝ := fun i => ∑' p : Pt ℤ × Finset (Link ℤ),
    if ((0, i) : Link ℤ) ∈ shiftLinks p.1 p.2 then hW W p.2 else 0
  have hT0 : ∀ i, 0 ≤ T i := fun i => tsum_nonneg fun p => by
    split_ifs
    · exact hW_nonneg W _
    · exact le_rfl
  have hc := W.c_pos
  refine ⟨c / 16, C₁ * ∑ i, T i, by positivity, mul_nonneg hC₁ (Finset.sum_nonneg fun i _ => hT0 i), fun e₀ => ?_⟩
  let z : Link ℤ := (0, e₀.2)
  have hz : Lib.Misc.tl e₀.1 z = e₀ := by simp [Lib.Misc.tl, z]
  let B₀ : Link ℤ × Link ℤ → ℝ := fun q => C₁ * ∑' p, allG W ![z, q.1, q.2] p
  obtain ⟨s0, b0⟩ := origin_bound W (e₀ := z) rfl
  let E : Link ℤ × Link ℤ ≃ Link ℤ × Link ℤ := Equiv.prodCongr (Lib.Torus.shE e₀.1) (Lib.Torus.shE e₀.1)
  have hE : ∀ q, E q = (Lib.Misc.tl e₀.1 q.1, Lib.Misc.tl e₀.1 q.2) := fun q => rfl
  have hB0 : ∀ q, 0 ≤ B₀ q := fun q => mul_nonneg hC₁ (tsum_nonneg fun p => allG_nonneg W _ p)
  have hcomp : ∀ q, wgt (c / 16) e₀ (E q) * B₀ (E.symm (E q)) =
      C₁ * (wgt (c / 16) z q * ∑' p, allG W ![z, q.1, q.2] p) := by
    intro q
    have h := wgt_shL (c / 16) e₀.1 z q
    rw [hz] at h
    rw [Equiv.symm_apply_apply, hE, h]
    simp only [B₀]; ring
  refine ⟨fun q => B₀ (E.symm q), fun q => hB0 _, ?_, ?_, ?_⟩
  · rw [← E.summable_iff]
    exact (s0.mul_left C₁).congr fun q => (hcomp q).symm
  · rw [← E.tsum_eq]
    rw [tsum_congr hcomp, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (b0.trans (Finset.single_le_sum (f := T) (fun i _ => hT0 i) (Finset.mem_univ e₀.2))) hC₁
  · intro X hX Y t₀ q
    obtain ⟨q, rfl⟩ := E.surjective q
    have h1 : ∀ t, Phi3 W X t ![e₀, (E q).1, (E q).2] Y = Phi3 W X t ![z, q.1, q.2] Y := fun t => by
      have h := vec3_shL e₀.1 z q.1 q.2
      rw [hz] at h
      rw [hE, h]
      exact Lib.Ward.Phi3_shL W X t _ _ Y
    simp only [h1, Equiv.symm_apply_apply]
    refine (hj X hX ![z, q.1, q.2] rfl Y t₀).trans (le_of_eq ?_)
    simp only [B₀]; ring

end YMFlow.M3.Proofs.Vertex
