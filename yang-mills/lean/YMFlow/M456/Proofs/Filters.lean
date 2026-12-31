module

public import YMFlow.M456.Statements.Local
public import YMFlow.M2.Statements.Linear
import YMFlow.M456.Proofs.Filters.PolyTrig
import YMFlow.M456.Proofs.Filters.Inst
import YMFlow.Lib.Taylor.Taylor03

/-!
# Proof of x.filters (13:162-178)

From l.km (ii) only the class (e.class) of every `K_m` is used: symmetry, `‖K_m‖_ν ≤ c⁻¹` and
`⟨A, K_m A⟩ ≥ c ‖curl A‖² ≥ 0`. Then `λ_* < ∞` (Schur) and `λ_* > 0` (`K_0(e,e) > 0`); the polynomial claims
(`PolyTrig`); the identity, the `ℓ²` bound (spectral theorem on finite sections, `Spectral`) and the
weighted bound with `ν' = ν` (`Inst`); `j₀` with `A^{r/j₀} ≤ e^{νr/8}` and the tail with `c = ν/8`.
-/

public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace YMFlow.M456.Proofs.Filters

/-! ## Balls -/

/-- The links with base point within distance `B` of `z`. -/
private def ballZ (z : Pt ℤ) (B : ℝ) : Finset (Link ℤ) :=
  ((ballLinks ⌈B⌉₊).image (fun e : Link ℤ => (e.1 + z, e.2))).filter (fun e => (pdist e.1 z : ℝ) ≤ B)

private theorem mem_ballZ {z : Pt ℤ} {B : ℝ} {e : Link ℤ} (h : (pdist e.1 z : ℝ) ≤ B) : e ∈ ballZ z B := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(e.1 - z, e.2), ?_, by simp⟩, h⟩
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]
  intro i
  have h1 : Int.natAbs (e.1 i - z i) ≤ pdist e.1 z :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - z i)) (Finset.mem_univ i)
  have h3 : pdist e.1 z ≤ ⌈B⌉₊ := by
    have := h.trans (Nat.le_ceil B); exact_mod_cast this
  simp only [Pi.sub_apply]
  omega

private theorem pdist_of_mem_ballZ {z : Pt ℤ} {B : ℝ} {e : Link ℤ} (h : e ∈ ballZ z B) :
    (pdist e.1 z : ℝ) ≤ B := (Finset.mem_filter.mp h).2

private theorem card_ballZ_le (z : Pt ℤ) (B : ℝ) : (ballZ z B).card ≤ (ballLinks ⌈B⌉₊).card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

/-! ## The Hilbert–Schmidt norm -/

private theorem hsNorm_le {N : ℕ} (q : LMat N) {a : ℝ} (ha : 0 ≤ a)
    (h : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ENNReal.ofReal (|q xy.1 xy.2| ^ 2) ≤
      ENNReal.ofReal (a ^ 2)) : q.hsNorm ≤ ENNReal.ofReal a := by
  unfold LMat.hsNorm
  have e : ∀ x : ℝ, ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|x| ^ 2) := fun x => by
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    norm_cast
  simp only [e]
  calc (∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ENNReal.ofReal (|q xy.1 xy.2| ^ 2)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (a ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal a := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg a) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha]

/-! ## `λ_*` -/

private theorem lamStar_facts {p : BlockParams} {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν)
    (hIn : ∀ m, InClass c ν (Kseq p m)) :
    lamStarE p ≠ ⊤ ∧ 0 < (lamStarE p).toReal ∧ ∀ m, (Kseq p m).opNormL2 ≠ ⊤ ∧
      2 * (Kseq p m).opNormL2.toReal ≤ (lamStarE p).toReal := by
  have hle : ∀ m, (Kseq p m).opNormL2 ≤ ENNReal.ofReal c⁻¹ := fun m =>
    (schurK_of_inClass (hIn m) hc hν).opNorm_le
  have hsup : (⨆ m, (Kseq p m).opNormL2) ≤ ENNReal.ofReal c⁻¹ := iSup_le hle
  have htop : lamStarE p ≠ ⊤ := by
    unfold lamStarE
    exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup)
  have hpos : 0 < lamStarE p := by
    unfold lamStarE
    have := (inClass_opNorm_pos (hIn 0) hc).trans_le (le_iSup (fun m => (Kseq p m).opNormL2) 0)
    exact ENNReal.mul_pos (by simp) this.ne'
  refine ⟨htop, ENNReal.toReal_pos hpos.ne' htop, fun m => ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle m), ?_⟩⟩
  have h2 : 2 * (Kseq p m).opNormL2 ≤ lamStarE p := by
    unfold lamStarE; gcongr; exact le_iSup (fun m => (Kseq p m).opNormL2) m
  have := ENNReal.toReal_mono htop h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

/-! ## Numbers -/

/-- `A^j ≤ e^{νr/8}` for `j = ⌊r/j₀⌋` and `j₀ ≥ 8 log A/ν`. -/
private theorem pow_le_exp_of_div {A ν : ℝ} (hA : 1 ≤ A) (hν : 0 < ν) {j₀ : ℕ}
    (hj₀ : 8 * Real.log A / ν ≤ j₀) (r j : ℕ) (hj : j = r / j₀) : A ^ j ≤ Real.exp (ν / 8 * r) := by
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA
  have hjr : (j : ℝ) * j₀ ≤ r := by rw [hj]; exact_mod_cast Nat.div_mul_le_self r j₀
  have h1 : Real.log A ≤ ν / 8 * j₀ := by
    rw [div_le_iff₀ hν] at hj₀; linarith
  rw [← Real.exp_log (by linarith : 0 < A), ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  calc (j : ℝ) * Real.log A ≤ j * (ν / 8 * j₀) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j)
    _ = ν / 8 * (j * j₀) := by ring
    _ ≤ ν / 8 * r := mul_le_mul_of_nonneg_left hjr (by positivity)

/-- The weighted bound: `L1 · M'^{3j} · W₀ ≤ (A D)^j` with `A = C₀ M³`. -/
private theorem weighted_num {C₀ Mx Mx' L1 W₀ D : ℝ} {j : ℕ} (hj : 1 ≤ j) (hC₀ : 1 ≤ C₀) (hMx' : 1 ≤ Mx')
    (hMM : Mx' ≤ Mx) (hL1 : L1 ≤ C₀ ^ j) (hW : W₀ ≤ D) (hW0 : 0 ≤ W₀) (hD : 1 ≤ D) :
    L1 * Mx' ^ (3 * j) * W₀ ≤ (C₀ * Mx ^ 3) ^ j * D ∧ (C₀ * Mx ^ 3) ^ j * D ≤ (C₀ * Mx ^ 3 * D) ^ j := by
  have hMx : 1 ≤ Mx := hMx'.trans hMM
  constructor
  · calc L1 * Mx' ^ (3 * j) * W₀ ≤ C₀ ^ j * Mx ^ (3 * j) * D := by
          gcongr
      _ = (C₀ * Mx ^ 3) ^ j * D := by rw [mul_pow, ← pow_mul]
  · rw [mul_pow (C₀ * Mx ^ 3) D]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by omega)) (by positivity)

/-- The three numerical bounds behind the `ℓ²`, the weighted and the tail clause. -/
private theorem bounds_of {C₀ Mx Mx' D card B ν C L1 : ℝ} {j j₀ : ℕ} (hj : 2 ≤ j) (hC₀ : 1 ≤ C₀)
    (hMx' : 1 ≤ Mx') (hMM : Mx' ≤ Mx) (hD : 1 ≤ D) (hcard : 0 ≤ card) (hB : 0 < B) (hν : 0 < ν)
    (hcW : card * (Real.exp (ν * B) * B) ≤ D) (hcB : card * B ^ 2 ≤ D)
    (hC1 : C₀ * D ≤ C) (hC2 : C₀ * Mx ^ 3 * D ≤ C) (hC3 : tailC ν * D ≤ C)
    (hL1 : L1 ≤ C₀ ^ j) (hL0 : 0 ≤ L1) (hj₀ : 8 * Real.log (C₀ * Mx ^ 3) / ν ≤ j₀) :
    (C₀ * (j : ℝ) ^ 2) ^ 2 * (card * B ^ 2) ≤ (C * (j : ℝ) ^ 2) ^ 2 ∧
    ENNReal.ofReal (L1 * Mx' ^ (3 * j)) * ENNReal.ofReal (card * (Real.exp (ν * B) * B)) ≤
      ENNReal.ofReal (C ^ j) ∧
    ∀ r : ℕ, j = r / j₀ → ENNReal.ofReal (tailC ν * Real.exp (-(ν / 4 * r))) *
      (ENNReal.ofReal (L1 * Mx' ^ (3 * j)) * ENNReal.ofReal (card * (Real.exp (ν * B) * B))) ≤
        ENNReal.ofReal (C * Real.exp (-(ν / 8 * r))) := by
  have hW0 : 0 ≤ card * (Real.exp (ν * B) * B) := by positivity
  have hMx : 1 ≤ Mx := hMx'.trans hMM
  obtain ⟨w1, w2⟩ := weighted_num (j := j) (by omega) hC₀ hMx' hMM hL1 hcW hW0 hD
  have hA : 1 ≤ C₀ * Mx ^ 3 := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hMx)
  have hprod : ENNReal.ofReal (L1 * Mx' ^ (3 * j)) * ENNReal.ofReal (card * (Real.exp (ν * B) * B)) ≤
      ENNReal.ofReal ((C₀ * Mx ^ 3) ^ j * D) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal w1
  refine ⟨?_, hprod.trans (ENNReal.ofReal_le_ofReal (w2.trans (pow_le_pow_left₀ (by positivity) hC2 j))), ?_⟩
  · have hj2 : (0 : ℝ) ≤ (j : ℝ) ^ 2 := by positivity
    have hDD : D ≤ D ^ 2 := by nlinarith
    calc (C₀ * (j : ℝ) ^ 2) ^ 2 * (card * B ^ 2) ≤ (C₀ * (j : ℝ) ^ 2) ^ 2 * D ^ 2 := by gcongr; linarith
      _ = (C₀ * D * (j : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (C * (j : ℝ) ^ 2) ^ 2 := by gcongr
  · intro r hr
    have hT := tailC_pos hν
    have hpow := pow_le_exp_of_div hA hν hj₀ r j hr
    refine (by gcongr : _ ≤ ENNReal.ofReal (tailC ν * Real.exp (-(ν / 4 * r))) *
      ENNReal.ofReal ((C₀ * Mx ^ 3) ^ j * D)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (-(ν / 4 * r)) * Real.exp (ν / 8 * r) = Real.exp (-(ν / 8 * r)) := by
      rw [← Real.exp_add]; ring_nf
    calc tailC ν * Real.exp (-(ν / 4 * r)) * ((C₀ * Mx ^ 3) ^ j * D)
        ≤ tailC ν * Real.exp (-(ν / 4 * r)) * (Real.exp (ν / 8 * r) * D) := by gcongr
      _ = tailC ν * D * Real.exp (-(ν / 8 * r)) := by rw [← he]; ring
      _ ≤ C * Real.exp (-(ν / 8 * r)) := by gcongr

/-! ## The clauses at one level -/

variable {N : ℕ}

/-- The clauses for fields at one level `m`, one `j ≥ 2` and one point `z`. -/
private theorem field_part {K : Kern} {c ν Λ C₀ B C D : ℝ} {j j₀ : ℕ} (hIn : InClass c ν K) (hc : 0 < c)
    (hν : 0 < ν) (hop : K.opNormL2 ≠ ⊤) (hΛ : 2 * K.opNormL2.toReal ≤ Λ) (hP : M456.Filters.PolyClaims Λ C₀)
    (hC₀ : 1 ≤ C₀) (hj : 2 ≤ j) (hB : 0 < B) (hD : 1 ≤ D)
    (hcW : ((ballLinks ⌈B⌉₊).card : ℝ) * (Real.exp (ν * B) * B) ≤ D)
    (hcB : ((ballLinks ⌈B⌉₊).card : ℝ) * B ^ 2 ≤ D)
    (hC1 : C₀ * D ≤ C) (hC2 : C₀ * max 1 (2 * c⁻¹) ^ 3 * D ≤ C) (hC3 : tailC ν * D ≤ C)
    (hj₀ : 8 * Real.log (C₀ * max 1 (2 * c⁻¹) ^ 3) / ν ≤ j₀) (z : Pt ℤ) (g : Field ℤ (Lie N))
    (hg : M456.Filters.IsLocalField B z g) :
    K.act (polyKern K (psiPoly Λ j) g) = g - polyKern K (chiPoly Λ j) g ∧
    ∑' e, ENNReal.ofReal (‖polyKern K (psiPoly Λ j) g e‖ ^ 2) ≤ ENNReal.ofReal ((C * (j : ℝ) ^ 2) ^ 2) ∧
    ∑' e, ENNReal.ofReal (Real.exp (ν * pdist e.1 z) * ‖polyKern K (psiPoly Λ j) g e‖) ≤
      ENNReal.ofReal (C ^ j) ∧
    ∀ r : ℕ, j = r / j₀ →
      ∑' e, (if (r : ℝ) / 2 ≤ pdist e.1 z then ENNReal.ofReal ((1 + (pdist e.1 z : ℝ)) ^ 12 *
          ‖polyKern K (psiPoly Λ j) g e‖) else 0) ≤ ENNReal.ofReal (C * Real.exp (-(ν / 8 * r))) := by
  obtain ⟨-, -, hX, -, hdeg, -, hl1, hev⟩ := hP j hj
  have hψ : ∀ x, 0 ≤ x → x ≤ Λ → |(psiPoly Λ j).eval x| ≤ C₀ * (j : ℝ) ^ 2 := fun x h0 h1 => by
    obtain ⟨-, -, a, b⟩ := hev x h0 h1; rw [abs_of_nonneg a]; exact b
  have hS : ∀ e, e ∉ ballZ z B → g e = 0 := fun e he => by
    by_contra h; exact he (mem_ballZ ((hg e).2 h))
  obtain ⟨hid, hl2, hw⟩ := field_claims hIn hc hν hop hΛ hX hdeg (by positivity) hψ (ballZ z B) g hS
    (fun e => (hg e).1) z (fun e he => pdist_of_mem_ballZ he)
  have hcard : ((ballZ z B).card : ℝ) ≤ (ballLinks ⌈B⌉₊).card := by exact_mod_cast card_ballZ_le z B
  have hMM : max 1 c⁻¹ ≤ max 1 (2 * c⁻¹) := max_le_max le_rfl (by have := inv_pos.mpr hc; linarith)
  obtain ⟨b1, b2, b3⟩ := bounds_of (Mx' := max 1 c⁻¹) hj hC₀ (le_max_left _ _) hMM hD (Nat.cast_nonneg _) hB hν
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hcW)
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hcB) hC1 hC2 hC3 hl1
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hj₀
  refine ⟨hid, hl2.trans (ENNReal.ofReal_le_ofReal b1), hw.trans b2, fun r hr => ?_⟩
  refine le_trans ?_ ((mul_le_mul' le_rfl hw).trans (b3 r hr))
  have := tail_sum hν (fun e => (pdist e.1 z : ℝ)) (fun e => ‖polyKern K (psiPoly Λ j) g e‖)
    (fun _ => Nat.cast_nonneg _) (fun _ => norm_nonneg _) r
  exact this

/-- The local square of a ball. -/
private def ballZ2 (N : ℕ) (z : Pt ℤ) (B : ℝ) : Finset (Lib.Taylor.Slot N × Lib.Taylor.Slot N) :=
  (ballZ z B ×ˢ Finset.univ) ×ˢ (ballZ z B ×ˢ Finset.univ)

private theorem card_ballZ2_le (z : Pt ℤ) (B : ℝ) :
    ((ballZ2 N z B).card : ℝ) ≤ (((ballLinks ⌈B⌉₊).card : ℝ) * Fintype.card (LieIdx N)) ^ 2 := by
  unfold ballZ2
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, ← sq]
  have := card_ballZ_le z B
  push_cast
  gcongr

/-- The clauses for matrices at one level `m`, one `j ≥ 2` and one point `z`. -/
private theorem mat_part {K : Kern} {c ν Λ C₀ B C D : ℝ} {j j₀ : ℕ} (hIn : InClass c ν K) (hc : 0 < c)
    (hν : 0 < ν) (hop : K.opNormL2 ≠ ⊤) (hΛ : 2 * K.opNormL2.toReal ≤ Λ) (hP : M456.Filters.PolyClaims Λ C₀)
    (hC₀ : 1 ≤ C₀) (hj : 2 ≤ j) (hB : 0 < B) (hD : 1 ≤ D)
    (hcW : (((ballLinks ⌈B⌉₊).card : ℝ) * Fintype.card (LieIdx N)) ^ 2 * (Real.exp (ν * B) * B) ≤ D)
    (hcB : (((ballLinks ⌈B⌉₊).card : ℝ) * Fintype.card (LieIdx N)) ^ 2 * B ^ 2 ≤ D)
    (hC1 : C₀ * D ≤ C) (hC2 : C₀ * max 1 (2 * c⁻¹) ^ 3 * D ≤ C) (hC3 : tailC ν * D ≤ C)
    (hj₀ : 8 * Real.log (C₀ * max 1 (2 * c⁻¹) ^ 3) / ν ≤ j₀) (z : Pt ℤ) (q : LMat N)
    (hq : M456.Filters.IsLocalMat B z q) :
    calK K (polyCalK K (psiPoly Λ j) q) = q - polyCalK K (chiPoly Λ j) q ∧
    (polyCalK K (psiPoly Λ j) q).hsNorm ≤ ENNReal.ofReal (C * (j : ℝ) ^ 2) ∧
    ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ENNReal.ofReal
        (Real.exp (ν * max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z)) *
          |polyCalK K (psiPoly Λ j) q xy.1 xy.2|) ≤ ENNReal.ofReal (C ^ j) ∧
    ∀ r : ℕ, j = r / j₀ →
      ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        (if (r : ℝ) / 2 ≤ max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) then ENNReal.ofReal
          ((1 + (max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) : ℝ)) ^ 12 *
            |polyCalK K (psiPoly Λ j) q xy.1 xy.2|) else 0) ≤
        ENNReal.ofReal (C * Real.exp (-(ν / 8 * r))) := by
  obtain ⟨-, -, hX, -, hdeg, -, hl1, hev⟩ := hP j hj
  have hψ : ∀ x, 0 ≤ x → x ≤ Λ → |(psiPoly Λ j).eval x| ≤ C₀ * (j : ℝ) ^ 2 := fun x h0 h1 => by
    obtain ⟨-, -, a, b⟩ := hev x h0 h1; rw [abs_of_nonneg a]; exact b
  have hS : ∀ xy, xy ∉ ballZ2 N z B → q xy.1 xy.2 = 0 := fun xy he => by
    by_contra h
    obtain ⟨h1, h2⟩ := (hq xy.1 xy.2).2 h
    exact he (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨mem_ballZ h1, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨mem_ballZ h2, Finset.mem_univ _⟩⟩)
  have hdB : ∀ xy ∈ ballZ2 N z B, ((max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) : ℕ) : ℝ) ≤ B := by
    intro xy h
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
    rw [Nat.cast_max]
    exact max_le (pdist_of_mem_ballZ (Finset.mem_product.mp h1).1)
      (pdist_of_mem_ballZ (Finset.mem_product.mp h2).1)
  obtain ⟨hid, hl2, hw⟩ := mat_claims hIn hc hν hop hΛ hX hdeg (by positivity) hψ (ballZ2 N z B) q hS
    (fun xy => (hq xy.1 xy.2).1) z hdB
  have hcard := card_ballZ2_le (N := N) z B
  obtain ⟨b1, b2, b3⟩ := bounds_of (Mx' := max 1 (2 * c⁻¹)) hj hC₀ (le_max_left _ _) le_rfl hD
    (Nat.cast_nonneg _) hB hν ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hcW)
    ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hcB) hC1 hC2 hC3 hl1
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hj₀
  have hC : 0 ≤ C * (j : ℝ) ^ 2 := by
    have : 0 ≤ C₀ * D := by positivity
    have : 0 ≤ C := by linarith
    positivity
  refine ⟨hid, hsNorm_le _ hC (hl2.trans (ENNReal.ofReal_le_ofReal b1)), hw.trans b2, fun r hr => ?_⟩
  refine le_trans ?_ ((mul_le_mul' le_rfl hw).trans (b3 r hr))
  have := tail_sum hν (fun xy : Lib.Taylor.Slot N × Lib.Taylor.Slot N => ((max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) : ℕ) : ℝ))
    (fun xy => |polyCalK K (psiPoly Λ j) q xy.1 xy.2|) (fun _ => Nat.cast_nonneg _) (fun _ => abs_nonneg _) r
  simp only [Nat.cast_max] at this ⊢
  exact this

/-! ## The constants -/

/-- `D = (n_B + n_B'^2)(e^{νB}B + B²) + 1` dominates the counting factors of both clauses. -/
private theorem dom_D {ν B nB n₂ x : ℝ} (hB : 0 < B) (hnB : 0 ≤ nB) (hn₂ : 0 ≤ n₂)
    (hxn : x ≤ nB + n₂) :
    1 ≤ (nB + n₂) * (Real.exp (ν * B) * B + B ^ 2) + 1 ∧
    x * (Real.exp (ν * B) * B) ≤ (nB + n₂) * (Real.exp (ν * B) * B + B ^ 2) + 1 ∧
    x * B ^ 2 ≤ (nB + n₂) * (Real.exp (ν * B) * B + B ^ 2) + 1 := by
  have hE : 0 ≤ Real.exp (ν * B) * B := by positivity
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have h0 : 0 ≤ nB + n₂ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hxn hE
  have h2 := mul_le_mul_of_nonneg_right hxn hB2
  have h3 := mul_nonneg h0 hE
  have h4 := mul_nonneg h0 hB2
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **x.filters** (13:162-178), from l.km (ii). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → _root_.YMFlow.M456.Filters.Stmt N ε K := by
  intro N ε K hKm
  obtain ⟨-, -, c, ν, _C, hc, -, hν, -, hall, -⟩ := hKm
  have hIn : ∀ m, InClass c ν (Kseq K.params m) := fun m => (hall m 0).1.2.1
  obtain ⟨htop, hpos, hm⟩ := lamStar_facts hc hν hIn
  obtain ⟨C₀, hC₀, hP⟩ := polyClaims_of_pos _ hpos
  refine ⟨htop, hpos, ⟨C₀, hP⟩, ν, ν / 8, ⌈8 * Real.log (C₀ * max 1 (2 * c⁻¹) ^ 3) / ν⌉₊ + 1, hν,
    by positivity, by omega, fun B hB => ?_⟩
  have hj₀ : 8 * Real.log (C₀ * max 1 (2 * c⁻¹) ^ 3) / ν ≤
      ((⌈8 * Real.log (C₀ * max 1 (2 * c⁻¹) ^ 3) / ν⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (8 * Real.log (C₀ * max 1 (2 * c⁻¹) ^ 3) / ν)]
  have hnB : (0 : ℝ) ≤ (ballLinks ⌈B⌉₊).card := Nat.cast_nonneg _
  have hn₂ : (0 : ℝ) ≤ (((ballLinks ⌈B⌉₊).card : ℝ) * Fintype.card (LieIdx N)) ^ 2 := sq_nonneg _
  obtain ⟨hD, hW1, hB1⟩ := dom_D (ν := ν) hB hnB hn₂ (le_add_of_nonneg_right hn₂)
  obtain ⟨-, hW2, hB2⟩ := dom_D (ν := ν) hB hnB hn₂ (le_add_of_nonneg_left hnB)
  refine ⟨max (C₀ * ((((ballLinks ⌈B⌉₊).card : ℝ) + (((ballLinks ⌈B⌉₊).card : ℝ) *
      Fintype.card (LieIdx N)) ^ 2) * (Real.exp (ν * B) * B + B ^ 2) + 1))
    (max (C₀ * max 1 (2 * c⁻¹) ^ 3 * ((((ballLinks ⌈B⌉₊).card : ℝ) + (((ballLinks ⌈B⌉₊).card : ℝ) *
      Fintype.card (LieIdx N)) ^ 2) * (Real.exp (ν * B) * B + B ^ 2) + 1))
      (tailC ν * ((((ballLinks ⌈B⌉₊).card : ℝ) + (((ballLinks ⌈B⌉₊).card : ℝ) *
      Fintype.card (LieIdx N)) ^ 2) * (Real.exp (ν * B) * B + B ^ 2) + 1))),
    fun m j hj z => ⟨fun g hg => ?_, fun q hq => ?_⟩⟩
  · exact field_part (hIn m) hc hν (hm m).1 (hm m).2 hP hC₀ hj hB hD hW1 hB1 (le_max_left _ _)
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) hj₀ z g hg
  · exact mat_part (hIn m) hc hν (hm m).1 (hm m).2 hP hC₀ hj hB hD hW2 hB2 (le_max_left _ _)
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) hj₀ z q hq

end YMFlow.M456.Proofs.Filters
