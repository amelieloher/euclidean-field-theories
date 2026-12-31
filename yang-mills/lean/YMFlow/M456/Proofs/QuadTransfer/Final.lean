module

public import YMFlow.M456.Proofs.QuadTransfer.PolyB
public import YMFlow.Lib.Haar.PK1
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: from `F̃` to `F`, the homogeneity of the errors, the size of `𝔪_R`
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks)

open YMFlow YMFlow.Lib.Haar YMFlow.M456

variable {N : ℕ}

/-- The errors are linear in the small factor `s` (the variance has a term in `s² ≤ s`). -/
theorem eCore_smul {R : ℕ} {CK M Bz b bm E s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    eCore N R CK M Bz (b * s) (bm * s) (E * s) s ≤ s * eCore N R CK M Bz b bm E 1 := by
  set d : ℝ := (Fintype.card (LieIdx N) : ℝ) with hd
  have h1 : eVar N Bz (E * s) ≤ s * eVar N Bz E := by
    have h2 : 0 ≤ (d * E) ^ 2 * (s * (1 - s)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hs0 (by linarith))
    unfold eVar
    rw [← hd]
    nlinarith
  have h2 : bmgam N R (b * s) = bmgam N R b * s := by unfold bmgam; ring
  have h3 : bgam N R (b * s) = bgam N R b * s := by unfold bgam; ring
  have h4 : ∀ g, eCross N R M Bz (g * s) (E * s) = s * eCross N R M Bz g E := fun g => by
    unfold eCross; ring
  have h5 : ∀ g, bGG N R M (g * s) = s * bGG N R M g := fun g => by unfold bGG; ring
  have h6 : bHess N R CK M Bz (b * s) (bm * s) = s * bHess N R CK M Bz b bm := by unfold bHess; ring
  have h7 : eMom N R CK M (E * s) = s * eMom N R CK M E := by unfold eMom; ring
  unfold eCore
  rw [h2, h3, h4, h5, h6, h7]
  linarith

/-- The entries of a matrix with finite support are at most its Hilbert–Schmidt norm. -/
theorem abs_entry_le_hs {R : ℕ} {q : LMat N} (hq : q.SupportedIn R) {B : ℝ} (hB : 0 ≤ B)
    (h : q.hsNorm ≤ ENNReal.ofReal B) (x y : Link ℤ × LieIdx N) : |q x y| ≤ B := by
  by_cases h0 : q x y = 0
  · rwa [h0, abs_zero]
  obtain ⟨hx, hy⟩ := hq x y h0
  have h1 : q.hsNorm.toReal ≤ B := ENNReal.toReal_le_of_le_ofReal hB h
  have h2 := hsNorm_sq hq
  have h3 : q x y ^ 2 ≤ q.hsNorm.toReal ^ 2 := by
    rw [h2, ← sum_bI (fun x => ∑ e' ∈ boxLinks R, ∑ b, q x (e', b) ^ 2)]
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ e' ∈ boxLinks R, ∑ b, q x (e', b) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_bI.2 hx))
    rw [← sum_bI (fun y => q x y ^ 2)]
    exact Finset.single_le_sum (f := fun y => q x y ^ 2) (fun _ _ => sq_nonneg _) (mem_bI.2 hy)
  exact (abs_le_of_sq_le_sq h3 ENNReal.toReal_nonneg).trans h1

/-- **From `F̃` to `F`.** -/
theorem residual_swap {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g F G : Ω → ℝ}
    (hg : MemLp g 2 μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (α : ℝ) :
    ∫ x, (g x - α * (F x - ∫ y, F y ∂μ)) ^ 2 ∂μ ≤
      2 * ∫ x, (g x - α * (G x - ∫ y, G y ∂μ)) ^ 2 ∂μ + 2 * (α ^ 2 * ∫ x, (F x - G x) ^ 2 ∂μ) := by
  have iF := hF.integrable one_le_two
  have iG := hG.integrable one_le_two
  have hD : MemLp (fun x => F x - G x) 2 μ := hF.sub hG
  have iD := hD.integrable one_le_two
  set k := ∫ x, (F x - G x) ∂μ with hk
  have hk' : k = ∫ y, F y ∂μ - ∫ y, G y ∂μ := integral_sub iF iG
  have m1 : MemLp (fun x => g x - α * (G x - ∫ y, G y ∂μ)) 2 μ :=
    hg.sub ((hG.sub (memLp_const _)).const_mul α)
  have m2 : MemLp (fun x => F x - G x - k) 2 μ := hD.sub (memLp_const _)
  have m3 : MemLp (fun x => g x - α * (F x - ∫ y, F y ∂μ)) 2 μ :=
    hg.sub ((hF.sub (memLp_const _)).const_mul α)
  have i1 := (memLp_two_iff_integrable_sq m1.1).1 m1
  have i2 := (memLp_two_iff_integrable_sq m2.1).1 m2
  have i3 := (memLp_two_iff_integrable_sq m3.1).1 m3
  have i4 : Integrable (fun x => (F x - G x) * (F x - G x)) μ := by
    simpa only [sq] using (memLp_two_iff_integrable_sq hD.1).1 hD
  have hvar : ∫ x, (F x - G x - k) ^ 2 ∂μ ≤ ∫ x, (F x - G x) ^ 2 ∂μ := by
    rw [integral_sub_sq iD i4, ← hk]
    simp only [sq]
    nlinarith [mul_self_nonneg k]
  have h1 : ∫ x, (g x - α * (F x - ∫ y, F y ∂μ)) ^ 2 ∂μ ≤
      ∫ x, (2 * (g x - α * (G x - ∫ y, G y ∂μ)) ^ 2 + 2 * α ^ 2 * (F x - G x - k) ^ 2) ∂μ := by
    refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul _)) fun x => ?_
    simp only
    have e : g x - α * (F x - ∫ y, F y ∂μ) = (g x - α * (G x - ∫ y, G y ∂μ)) - α * (F x - G x - k) := by
      rw [hk']; ring
    rw [e]
    nlinarith [sq_nonneg (g x - α * (G x - ∫ y, G y ∂μ) + α * (F x - G x - k))]
  rw [integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left hvar (mul_nonneg zero_le_two (sq_nonneg α))]

/-- `E(F - F̃)² ≤ C²B⁶` for `‖|U(p₀)|‖₆ ≤ B`. -/
theorem integral_rho_sub_sq {L : ℕ+} {R : ℕ} {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {C B : ℝ} (hC0 : 0 ≤ C) (hB : 0 ≤ B) (hC : ∀ V : SU N, |rhoErr V| ≤ C * absSU V ^ 3)
    (h6 : LpLe μ 6 (fun U => absSU (hol U (plaq0 L))) B)
    (hm : AEStronglyMeasurable (fun U => plaqRho U - ftil L R (plaqJ 0) U) μ) :
    ∫ U, (plaqRho U - ftil L R (plaqJ 0) U) ^ 2 ∂μ ≤ C ^ 2 * B ^ 6 := by
  have h2 := Lib.Misc.lpLe_const_mul (LpLe.mul (p := 6) (q := 3) (r := 2) h6
    (LpLe.mul (p := 6) (q := 6) (r := 3) h6 h6 hB) hB) C
  rw [abs_of_nonneg hC0] at h2
  have h3 := LpLe.integral_sq_le (Lib.Misc.lpLe_of_le h2 hm fun U =>
    ((plaqRho_sub_ftil (R := R) U hC).trans (le_of_eq (by ring))).trans (le_abs_self _)) (by positivity)
  exact h3.trans (le_of_eq (by ring))

/-- The last step of the assembly. -/
theorem assemble_arith {x y z Q s D Cq T Cr r8 p C : ℝ} (h : x ≤ 2 * y + 2 * z) (hy : y ≤ Q + D) (hD : D ≤ s * (T * p))
    (hQ : Q ≤ Cq * r8) (hz : z ≤ Cr * s) (hs : 0 ≤ s) (hr : 0 ≤ r8) (hp : 1 ≤ p)
    (hCr : 0 ≤ Cr) (h1 : 2 * Cq ≤ C) (h2 : 2 * T + 2 * Cr ≤ C) : x ≤ C * r8 + C * p * s := by
  have a1 := mul_le_mul_of_nonneg_right h1 hr
  have a2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hs (zero_le_one.trans hp))
  have a3 : Cr * s ≤ Cr * (s * p) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hs hp) hCr
  linarith

end YMFlow.M456.Proofs.QuadTransfer
