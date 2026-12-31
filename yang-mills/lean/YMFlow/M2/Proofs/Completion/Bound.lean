module

public import YMFlow.M2.Proofs.Completion.Fam
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.SUChart.SUChart01

/-!
# The bound of the raw family

`Σ_X exp(ν/4 · d(X)) ‖rawFam 𝓕 X‖_{C^j} ≤ R_j ‖𝓕‖_ν` (06:436-438): a term `t_ps` has the links of
the loops, within distance `2D + 2` of the origin (`D` the diameter of the corners, the first at the
origin), and its derivatives grow like the `j`-th power of the length of the loops, a polynomial in
`D`, absorbed by `exp(ν D / 2)`. Every tuple appears in one `rawFam 𝓕 X`; splitting by the first
plaquette gives the factor `6` (the number of planes) times `‖𝓕‖_ν`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Completion

open YMFlow
open scoped ENNReal NNReal ContDiff Matrix.Norms.L2Operator

variable {N l : ℕ}

/-- The diameter of the corners of a tuple of plaquettes. -/
def dm (ps : Fin l → Plaq ℤ) : ℕ := tupleDiam fun s => (ps s).cornerLink

theorem pdist_corner_le [NeZero l] (ps : Fin l → Plaq ℤ) (h0 : (ps 0).1 = 0) (s : Fin l) :
    pdist (ps s).1 0 ≤ dm ps := by
  have h := Finset.le_sup (f := fun st : Fin l × Fin l =>
    ldist ((ps st.1).cornerLink) ((ps st.2).cornerLink)) (Finset.mem_univ (s, 0))
  simp only [ldist, Plaq.cornerLink, h0] at h
  exact h

theorem pdist_termLinks_le [NeZero l] (ps : Fin l → Plaq ℤ) (h0 : (ps 0).1 = 0) (e : Link ℤ)
    (he : e ∈ termLinks ps) : pdist e.1 0 ≤ dm ps + 1 := by
  obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 he
  exact (loop_pdist _ e hs).trans (Nat.add_le_add_right (pdist_corner_le ps h0 s) 1)

theorem dOrigin_termLinks_le [NeZero l] (ps : Fin l → Plaq ℤ) (h0 : (ps 0).1 = 0) :
    dOrigin (termLinks ps) ≤ 2 * dm ps + 2 := by
  unfold dOrigin sdiam
  refine max_le (Finset.sup_le fun ee hee => ?_) (Finset.sup_le fun e he => ?_)
  · rw [Finset.mem_product] at hee
    have h1 := pdist_termLinks_le ps h0 _ hee.1
    have h2 := pdist_termLinks_le ps h0 _ hee.2
    have h3 := pdist_triangle ee.1.1 0 ee.2.1
    rw [Lib.LatticeSym.pdist_comm' 0] at h3
    show pdist ee.1.1 ee.2.1 ≤ _
    omega
  · have := pdist_termLinks_le ps h0 e he
    omega

theorem sumLen_le [NeZero l] (ps : Fin l → Plaq ℤ) (h0 : (ps 0).1 = 0) :
    ∑ s, ((loop (ps s)).length : ℝ) ≤ l * (8 * dm ps + 4) := by
  have h : ∀ s, ((loop (ps s)).length : ℝ) ≤ 8 * dm ps + 4 := fun s => by
    have h1 := length_loop_le (ps s)
    have h2 := pdist_corner_le ps h0 s
    exact_mod_cast h1.trans (by omega)
  refine (Finset.sum_le_sum fun s _ => h s).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_refl _

theorem coe_nnnorm_le {E : Type} [SeminormedAddCommGroup E] (x : E) (B : ℝ) (h : ‖x‖ ≤ B) :
    (‖x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  exact ENNReal.ofReal_le_ofReal h

theorem norm_termM_le (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) : ‖termM 𝓕 ps‖ ≤ ‖𝓕 ps‖ := by
  unfold termM
  refine (ContinuousMultilinearMap.opNorm_smul_le _ _).trans ?_
  have h1 : ‖((l.factorial : ℝ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero l))
  exact mul_le_of_le_one_left (ContinuousMultilinearMap.opNorm_nonneg _) h1

/-- The `C^j` norm of a term, for a tuple with the first corner at the origin. -/
theorem cNorm_term_le [NeZero l] (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (h0 : (ps 0).1 = 0)
    (X : Finset (Link ℤ)) (j : ℕ) :
    cNorm (term 𝓕 ps) X j ≤ ENNReal.ofReal (‖𝓕 ps‖ * ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l *
      (1 + Kc N j * (l * (8 * dm ps + 4))) ^ j) := by
  refine Lib.OneStep.cNorm_le_of_forall _ _ _ _ fun U i hi => coe_nnnorm_le _ _ ?_
  refine (derivX_term_bound 𝓕 ps X U j i hi).trans ?_
  have hK : 0 ≤ Kc N j := le_trans zero_le_one (one_le_Kc N j)
  have hL : 0 ≤ ∑ s, ((loop (ps s)).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hb : Kc N j * ∑ s, ((loop (ps s)).length : ℝ) ≤ 1 + Kc N j * (l * (8 * dm ps + 4)) := by
    have := mul_le_mul_of_nonneg_left (sumLen_le ps h0) hK
    linarith
  have hp : (Kc N j * ∑ s, ((loop (ps s)).length : ℝ)) ^ i ≤
      (1 + Kc N j * (l * (8 * dm ps + 4))) ^ j :=
    (pow_le_pow_left₀ (mul_nonneg hK hL) hb i).trans
      (pow_le_pow_right₀ (by
        have : 0 ≤ Kc N j * (l * (8 * dm ps + 4)) := by positivity
        linarith) hi)
  have hP : 0 ≤ ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l := pow_nonneg (ContinuousLinearMap.opNorm_nonneg _) l
  have hq : 0 ≤ (Kc N j * ∑ s, ((loop (ps s)).length : ℝ)) ^ i := pow_nonneg (mul_nonneg hK hL) i
  calc ‖termM 𝓕 ps‖ * ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l * (Kc N j * ∑ s, ((loop (ps s)).length : ℝ)) ^ i
      ≤ ‖𝓕 ps‖ * ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l * (Kc N j * ∑ s, ((loop (ps s)).length : ℝ)) ^ i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_termM_le 𝓕 ps) hP) hq
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg (ContinuousMultilinearMap.opNorm_nonneg _) hP)

/-- A polynomial is absorbed by an exponential. -/
theorem poly_exp (a b ν : ℝ) (hν : 0 < ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    ∃ R > 0, ∀ x : ℝ, 0 ≤ x → (a + b * x) ^ j ≤ R * Real.exp (ν * x) := by
  set M := a + b / ν
  have hM : 0 ≤ M := add_nonneg ha (div_nonneg hb hν.le)
  refine ⟨M ^ j * j.factorial * Real.exp 1 + 1, by positivity, fun x hx => ?_⟩
  have hνx : 0 ≤ ν * x := mul_nonneg hν.le hx
  have h1 : a + b * x ≤ M * (1 + ν * x) := by
    have : M * (1 + ν * x) = a + b * x + (a * (ν * x) + b / ν) := by
      simp only [M]; field_simp; ring
    rw [this]
    have : 0 ≤ a * (ν * x) + b / ν := add_nonneg (mul_nonneg ha hνx) (div_nonneg hb hν.le)
    linarith
  have h2 : (1 + ν * x) ^ j ≤ j.factorial * (Real.exp 1 * Real.exp (ν * x)) := by
    have := Real.pow_div_factorial_le_exp _ (by linarith : (0 : ℝ) ≤ 1 + ν * x) j
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j : (0 : ℝ) < j.factorial), Real.exp_add] at this
    linarith
  have hab : 0 ≤ a + b * x := add_nonneg ha (mul_nonneg hb hx)
  calc (a + b * x) ^ j ≤ (M * (1 + ν * x)) ^ j := pow_le_pow_left₀ hab h1 j
    _ = M ^ j * (1 + ν * x) ^ j := mul_pow _ _ _
    _ ≤ M ^ j * (j.factorial * (Real.exp 1 * Real.exp (ν * x))) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hM j)
    _ ≤ (M ^ j * j.factorial * Real.exp 1 + 1) * Real.exp (ν * x) := by
        nlinarith [Real.exp_pos (ν * x)]

/-- The weight of a term, against `exp(ν D)`. -/
theorem weight_bound (ν : ℝ) (hν : 0 < ν) (j : ℕ) :
    ∃ R > 0, ∀ D : ℕ, Real.exp (ν / 4 * (2 * D + 2)) * ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l *
      (1 + Kc N j * (l * (8 * D + 4))) ^ j ≤ R * Real.exp (ν * D) := by
  have hK : 0 ≤ Kc N j := le_trans zero_le_one (one_le_Kc N j)
  obtain ⟨R, hR, h⟩ := poly_exp (1 + Kc N j * l * 4) (Kc N j * l * 8) (ν / 2) (by positivity)
    (by positivity) (by positivity) j
  refine ⟨Real.exp (ν / 2) * ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l * R + 1, by positivity, fun D => ?_⟩
  have hD := h D (Nat.cast_nonneg D)
  have he : Real.exp (ν / 4 * (2 * D + 2)) = Real.exp (ν / 2) * Real.exp (ν / 2 * D) := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (ν * D) = Real.exp (ν / 2 * D) * Real.exp (ν / 2 * D) := by
    rw [← Real.exp_add]; ring_nf
  have hpoly : (1 + Kc N j * (l * (8 * D + 4))) = 1 + Kc N j * l * 4 + Kc N j * l * 8 * D := by ring
  rw [he, he2, hpoly]
  have hP : 0 ≤ ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l := pow_nonneg (ContinuousLinearMap.opNorm_nonneg _) l
  have hE := Real.exp_pos (ν / 2 * D)
  have hE1 := Real.exp_pos (ν / 2)
  have hE2 : 1 ≤ Real.exp (ν / 2 * D) := Real.one_le_exp (by positivity)
  set q := (1 + Kc N j * l * 4 + Kc N j * l * 8 * D) ^ j
  set A := Real.exp (ν / 2)
  set B := Real.exp (ν / 2 * D)
  set P := ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l
  have hq : 0 ≤ q := by positivity
  calc A * B * P * q = (A * B * P) * q := rfl
    _ ≤ (A * B * P) * (R * B) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (A * P * R) * (B * B) := by ring
    _ ≤ (A * P * R + 1) * (B * B) := by nlinarith [mul_pos hE hE]

/-! ## Regrouping the sum -/

/-- Every tuple with the first corner at the origin lies in exactly one `tuples X`. -/
theorem tsum_tuples [NeZero l] (g : (Fin l → Plaq ℤ) → ℝ≥0∞) :
    ∑' X : Finset (Link ℤ), ∑ ps ∈ tuples X, g ps =
      ∑' ps : Fin l → Plaq ℤ, if (ps 0).1 = 0 then g ps else 0 := by
  have h1 : ∀ X : Finset (Link ℤ), ∑ ps ∈ tuples X, g ps =
      ∑' ps, if ps ∈ tuples X then g ps else 0 := fun X => by
    rw [tsum_eq_sum (s := tuples X) (fun ps hps => if_neg hps)]
    exact Finset.sum_congr rfl fun ps hps => (if_pos hps).symm
  rw [tsum_congr h1, ENNReal.tsum_comm]
  refine tsum_congr fun ps => ?_
  by_cases h0 : (ps 0).1 = 0
  · simp only [mem_tuples, h0, true_and, if_true]
    simp_rw [eq_comm (a := termLinks ps)]
    exact tsum_ite_eq _ _
  · simp only [mem_tuples, h0, false_and, if_false, tsum_zero]

/-- The weight of a tuple in the norm `‖𝓕‖_ν`. -/
def wt (𝓕 : PForm N l) (ν : ℝ) (ps : Fin l → Plaq ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ν * dm ps)) * (‖𝓕 ps‖₊ : ℝ≥0∞)

theorem tsum_corner_le [NeZero l] (𝓕 : PForm N l) (ν : ℝ) :
    ∑' ps : Fin l → Plaq ℤ, (if (ps 0).1 = 0 then wt 𝓕 ν ps else 0) ≤
      (Fintype.card {ij : Dir × Dir // ij.1 < ij.2} : ℝ≥0∞) * 𝓕.wnorm ν := by
  have hsplit : ∀ ps : Fin l → Plaq ℤ, (if (ps 0).1 = 0 then wt 𝓕 ν ps else 0) =
      ∑ q : {ij : Dir × Dir // ij.1 < ij.2}, if ps 0 = ((0 : Pt ℤ), q) then wt 𝓕 ν ps else 0 := by
    intro ps
    by_cases h0 : (ps 0).1 = 0
    · rw [if_pos h0, Finset.sum_eq_single (ps 0).2]
      · rw [if_pos (show ps 0 = ((0 : Pt ℤ), (ps 0).2) from Prod.ext h0 rfl)]
      · intro q _ hq
        exact if_neg fun h' => hq (by rw [h'])
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h0]
      exact (Finset.sum_eq_zero fun q _ => if_neg fun h' => h0 (by rw [h'])).symm
  rw [tsum_congr hsplit, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun q _ => ?_
  have : (∑' ps : Fin l → Plaq ℤ, if ps 0 = ((0 : Pt ℤ), q) then wt 𝓕 ν ps else 0) =
      ∑' ps : {ps : Fin l → Plaq ℤ // ps 0 = ((0 : Pt ℤ), q)}, wt 𝓕 ν ps.1 := by
    rw [show (∑' ps : {ps : Fin l → Plaq ℤ // ps 0 = ((0 : Pt ℤ), q)}, wt 𝓕 ν ps.1) =
        ∑' ps : ({ps : Fin l → Plaq ℤ | ps 0 = ((0 : Pt ℤ), q)} : Set _), wt 𝓕 ν ps.1 from rfl,
      tsum_subtype]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [this]
  unfold PForm.wnorm
  exact le_iSup₂_of_le ((0 : Pt ℤ), q) (0 : Fin l) le_rfl

/-- The summability bound of the raw family (06:436-438). -/
theorem raw_summable [NeZero l] (ν : ℝ) (hν : 0 < ν) (j : ℕ) :
    ∃ R > 0, ∀ 𝓕 : PForm N l, (∑' X : Finset (Link ℤ),
      ENNReal.ofReal (Real.exp (ν / 4 * dOrigin X)) * cNorm (rawFam 𝓕 X) X j) ≤
        ENNReal.ofReal R * 𝓕.wnorm ν := by
  obtain ⟨R, hR, hw⟩ := weight_bound (N := N) (l := l) ν hν j
  have hc : 0 < (Fintype.card {ij : Dir × Dir // ij.1 < ij.2} : ℝ) := by
    have : Nonempty {ij : Dir × Dir // ij.1 < ij.2} := ⟨⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩⟩
    exact_mod_cast Fintype.card_pos
  refine ⟨R * Fintype.card {ij : Dir × Dir // ij.1 < ij.2}, mul_pos hR hc, fun 𝓕 => ?_⟩
  have hterm : ∀ X, ∀ ps ∈ tuples X, ENNReal.ofReal (Real.exp (ν / 4 * dOrigin X)) *
      cNorm (term 𝓕 ps) X j ≤ ENNReal.ofReal R * wt 𝓕 ν ps := by
    intro X ps hps
    obtain ⟨h0, rfl⟩ := mem_tuples.1 hps
    have hd := dOrigin_termLinks_le ps h0
    have he : Real.exp (ν / 4 * dOrigin (termLinks ps)) ≤ Real.exp (ν / 4 * (2 * dm ps + 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity))
    have hF : 0 ≤ ‖𝓕 ps‖ := ContinuousMultilinearMap.opNorm_nonneg _
    calc _ ≤ ENNReal.ofReal (Real.exp (ν / 4 * (2 * dm ps + 2))) *
          ENNReal.ofReal (‖𝓕 ps‖ * ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l *
            (1 + Kc N j * (l * (8 * dm ps + 4))) ^ j) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal he) (cNorm_term_le 𝓕 ps h0 _ j)
      _ = ENNReal.ofReal (Real.exp (ν / 4 * (2 * dm ps + 2)) * ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l *
            (1 + Kc N j * (l * (8 * dm ps + 4))) ^ j * ‖𝓕 ps‖) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (R * Real.exp (ν * dm ps) * ‖𝓕 ps‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw _) hF)
      _ = _ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hR.le (Real.exp_pos _).le), ENNReal.ofReal_mul hR.le,
            mul_assoc, wt, ← ENNReal.ofReal_coe_nnreal]
          rfl
  calc (∑' X, ENNReal.ofReal (Real.exp (ν / 4 * dOrigin X)) * cNorm (rawFam 𝓕 X) X j)
      ≤ ∑' X, ∑ ps ∈ tuples X, ENNReal.ofReal R * wt 𝓕 ν ps :=
        ENNReal.tsum_le_tsum fun X => by
          refine le_trans (b := ENNReal.ofReal (Real.exp (ν / 4 * dOrigin X)) *
            ∑ ps ∈ tuples X, cNorm (term 𝓕 ps) X j) (by gcongr; exact cNorm_rawFam_le 𝓕 X j) ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (hterm X)
    _ = ∑' ps, if (ps 0).1 = 0 then ENNReal.ofReal R * wt 𝓕 ν ps else 0 := tsum_tuples _
    _ = ENNReal.ofReal R * ∑' ps, if (ps 0).1 = 0 then wt 𝓕 ν ps else 0 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun ps => ?_
        split_ifs <;> simp
    _ ≤ ENNReal.ofReal R * ((Fintype.card {ij : Dir × Dir // ij.1 < ij.2} : ℝ≥0∞) * 𝓕.wnorm ν) :=
        by gcongr; exact tsum_corner_le 𝓕 ν
    _ = _ := by rw [← mul_assoc, ENNReal.ofReal_mul hR.le, ENNReal.ofReal_natCast]

/-- The raw family as local terms. -/
def rawLT [NeZero l] (𝓕 : PForm N l) (h𝓕 : 𝓕.ConjInv) {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ)
    (hsum : ∀ j, (∑' X : Finset (Link ℤ),
      ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (rawFam 𝓕 X) X j) ≤ ENNReal.ofReal (Cj j)) :
    LocalTerms N c Cj where
  c_pos := hc
  a := rawFam 𝓕
  dep := rawFam_dep 𝓕
  smooth := rawFam_smooth 𝓕
  gauge := rawFam_gauge 𝓕 h𝓕
  summable := hsum

end YMFlow.M2.Proofs.Completion
