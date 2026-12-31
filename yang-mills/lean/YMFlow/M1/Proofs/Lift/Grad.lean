module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Proofs.Lift.Four
public import YMFlow.M1.Proofs.Lift.Hvec
import YMFlow.Lib.Haar.Haar03
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.XU1

/-!
# Lift: an `ℓ¹` field is its transverse part plus a gradient (helper of Lift)

For `B ∈ ℓ¹`, `Φ = Π(k) B̂(k)` is bounded, `g = (h*h)⁻¹ h*B̂` is integrable and
`ψ(x) = (2π)⁻⁴ Re ∫ g e^{ik·x}` is a potential with `B - ∇ψ = A`, `A_e = (2π)⁻⁴ Re ∫ Φ_i e^{ik·x}`.
`A` is square summable (Fact 2.1) and divergence free, hence orthogonal to finitely supported gradients.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix MeasureTheory

theorem measurable_gcoef (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) :
    Measurable fun k => Lib.SUChart.gcoef k (fourierField B k) := by
  unfold Lib.SUChart.gcoef
  refine Measurable.mul ?_ ?_
  · exact (Complex.measurable_ofReal.comp Lib.Misc.continuous_hsq.measurable).inv
  · have : (fun k => star (hvec k) ⬝ᵥ fourierField B k) =
        fun k => ∑ i, star (hvec k i) * fourierField B k i := rfl
    rw [this]
    refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ?_
    · exact ((continuous_apply i).comp Lib.Misc.continuous_hvec).star.measurable
    · exact (Lib.Haar.continuous_fourierField B hB i).measurable

theorem measurable_piK_apply (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) (i : Dir) :
    Measurable fun k => (piK k *ᵥ fourierField B k) i := by
  have : (fun k => (piK k *ᵥ fourierField B k) i) =
      fun k => fourierField B k i - hvec k i * Lib.SUChart.gcoef k (fourierField B k) :=
    funext fun k => Lib.SUChart.piK_apply k _ i
  rw [this]
  exact (Lib.Haar.continuous_fourierField B hB i).measurable.sub
    (((continuous_apply i).comp Lib.Misc.continuous_hvec).measurable.mul (measurable_gcoef B hB))

/-! ## Plane waves at a unit vector -/

theorem star_ewave_mul_self (k : Dir → ℝ) (x : Pt ℤ) : star (ewave k x) * ewave k x = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_ewave]
  simp

theorem ewave_sub_unit (k : Dir → ℝ) (x : Pt ℤ) (i : Dir) :
    ewave k (x - unit i) = ewave k x * star (ewave k (unit i)) := by
  have h1 : ewave k x = ewave k (x - unit i) * ewave k (unit i) := by
    rw [← ewave_add]; congr 1; abel
  rw [h1, mul_assoc, mul_comm (ewave k (unit i)), star_ewave_mul_self]
  simp

theorem star_ewave_unit_sub_one (k : Dir → ℝ) (i : Dir) :
    star (ewave k (unit i)) - 1 = star (hvec k i) := by
  rw [Lib.Torus.ewave_unit_Legendre]
  simp

/-! ## The functions `Φ`, `g` -/

/-- `Φ(k) = Π(k) B̂(k)`. -/
def Phi (B : Field ℤ ℝ) (k : Dir → ℝ) : Dir → ℂ := piK k *ᵥ fourierField B k

theorem phi_bound (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) (k : Dir → ℝ) (i : Dir) :
    ‖Phi B k i‖ ≤ 5 * ∑' e, |B e| :=
  norm_piK_apply_le k _ _ (fun j => Lib.Haar.norm_fourierField_le B hB k j) (tsum_nonneg fun _ => abs_nonneg _) i

theorem phi_integrable (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) (i : Dir) :
    IntegrableOn (fun k => Phi B k i) kbox := by
  refine Measure.integrableOn_of_bounded (M := 5 * ∑' e, |B e|) Lib.Taylor.volume_kbox_lt_top.ne
    (measurable_piK_apply B hB i).aestronglyMeasurable ?_
  exact ae_of_all _ fun k => phi_bound B hB k i

theorem gcoef_integrable (hLap : Facts.LaplacianStmt) (B : Field ℤ ℝ)
    (hB : Summable fun e => |B e|) :
    IntegrableOn (fun k => Lib.SUChart.gcoef k (fourierField B k)) kbox := by
  set S := ∑' e, |B e| with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
  have hconst : IntegrableOn (fun _ : Dir → ℝ => 2 * S) kbox volume :=
    integrableOn_const Lib.Taylor.volume_kbox_lt_top.ne
  have hbound : IntegrableOn (fun k => 2 * S * (1 + (hsq k)⁻¹)) kbox := by
    have := hconst.add (hLap.2.2.1.const_mul (2 * S))
    refine this.congr_fun (fun k _ => by simp only [Pi.add_apply]; ring) measurableSet_Icc
  refine Integrable.mono' hbound (measurable_gcoef B hB).aestronglyMeasurable ?_
  exact ae_of_all _ fun k => (norm_gcoef_le k _ S (fun j => Lib.Haar.norm_fourierField_le B hB k j) hS0).1

theorem integrable_mul_ewave {G : (Dir → ℝ) → ℂ} (hG : IntegrableOn G kbox) (x : Pt ℤ) :
    IntegrableOn (fun k => G k * ewave k x) kbox := by
  refine Integrable.mono' hG.norm (hG.1.mul (continuous_ewave x).aestronglyMeasurable.restrict) ?_
  exact ae_of_all _ fun k => by simp [norm_ewave]

/-- The transverse part `A = ΠB`, by its inversion integral. -/
def Afield (B : Field ℤ ℝ) : Field ℤ ℝ :=
  fun e => ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * Phi B k e.2).re

/-- The potential `ψ`. -/
def psi (B : Field ℤ ℝ) (x : Pt ℤ) : ℝ :=
  ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, Lib.SUChart.gcoef k (fourierField B k) * ewave k x).re

theorem grad_psi (hLap : Facts.LaplacianStmt) (B : Field ℤ ℝ) (hB : Summable fun e => |B e|)
    (x : Pt ℤ) (i : Dir) :
    grad (psi B) (x, i) = ((2 * Real.pi) ^ 4)⁻¹ *
      (∫ k in kbox, (hvec k i * Lib.SUChart.gcoef k (fourierField B k)) * ewave k x).re := by
  have hg := gcoef_integrable hLap B hB
  have hsub : (∫ k in kbox, Lib.SUChart.gcoef k (fourierField B k) * ewave k (x + unit i)) -
      ∫ k in kbox, Lib.SUChart.gcoef k (fourierField B k) * ewave k x =
      ∫ k in kbox, (hvec k i * Lib.SUChart.gcoef k (fourierField B k)) * ewave k x := by
    rw [← integral_sub (integrable_mul_ewave hg _) (integrable_mul_ewave hg _)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [ewave_add, Lib.Torus.ewave_unit_Legendre]
    ring
  unfold grad psi Link.tgt
  simp only
  rw [← mul_sub, ← Complex.sub_re, hsub]

theorem Afield_add_grad (hL1 : Facts.Fourier.L1Stmt) (hLap : Facts.LaplacianStmt)
    (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) (e : Link ℤ) :
    B e = Afield B e + grad (psi B) e := by
  obtain ⟨x, i⟩ := e
  rw [grad_psi hLap B hB]
  have hinv := (hL1 B hB).2.1 (x, i)
  have hΦ := phi_integrable B hB i
  have hBi : IntegrableOn (fun k => fourierField B k i) kbox :=
    (Lib.Haar.continuous_fourierField B hB i).continuousOn.integrableOn_Icc
  have h1 : IntegrableOn (fun k => fourierField B k i * ewave k x) kbox := integrable_mul_ewave hBi x
  have h2 : IntegrableOn (fun k => Phi B k i * ewave k x) kbox := integrable_mul_ewave hΦ x
  have h3 : ∫ k in kbox, fourierField B k i * ewave k x =
      (∫ k in kbox, Phi B k i * ewave k x) +
        ∫ k in kbox, (hvec k i * Lib.SUChart.gcoef k (fourierField B k)) * ewave k x := by
    rw [← integral_add h2 (h1.sub h2 |>.congr_fun (fun k _ => by
      simp only [Pi.sub_apply, Phi, Lib.SUChart.piK_apply]; ring) measurableSet_Icc)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [Phi, Lib.SUChart.piK_apply]
    ring
  have h4 : ∫ k in kbox, ewave k x * Phi B k i = ∫ k in kbox, Phi B k i * ewave k x := by
    simp_rw [mul_comm]
  unfold Afield
  simp only at hinv ⊢
  rw [h4]
  have h5 : B (x, i) = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, fourierField B k i * ewave k x).re := hinv
  rw [h5, h3, Complex.add_re]
  ring

theorem Afield_eq_re (hF : Facts.Fourier.Stmt) (B : Field ℤ ℝ) (hB : Summable fun e => |B e|)
    (i : Dir) : ∃ a : FourierSeq, ∀ x : Pt ℤ, Afield B (x, i) = (a x).re := by
  obtain ⟨a, ha⟩ := exists_seq hF (fun k => Phi B k i)
    (measurable_piK_apply B hB i).aestronglyMeasurable (5 * ∑' e, |B e|)
    (fun k _ => phi_bound B hB k i)
  refine ⟨a, fun x => ?_⟩
  rw [ha x]
  unfold Afield
  simp only
  rw [Complex.re_ofReal_mul]
  congr 2
  simp_rw [mul_comm]

theorem Afield_memℓ2 (hF : Facts.Fourier.Stmt) (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) :
    Memℓ2 (Afield B) := by
  choose a ha using fun i => Afield_eq_re hF B hB i
  have hs : ∀ i : Dir, Summable fun x : Pt ℤ => ‖a i x‖ ^ 2 := by
    intro i
    have := ((a i).2).summable (by norm_num)
    simpa using this
  have h0 : ∀ e : Link ℤ, 0 ≤ Afield B e ^ 2 := fun e => sq_nonneg _
  let F : Pt ℤ × Dir → ℝ := fun p => Afield B (p.1, p.2) ^ 2
  have hF' : Summable F := by
    refine (summable_prod_of_nonneg (f := F) (fun p => h0 (p.1, p.2))).2 ⟨fun x => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun x => tsum_nonneg fun i => h0 (x, i)) (fun x => ?_)
      (summable_sum (s := Finset.univ) fun i _ => hs i)
    rw [tsum_fintype]
    refine Finset.sum_le_sum fun i _ => ?_
    show Afield B (x, i) ^ 2 ≤ ‖a i x‖ ^ 2
    rw [ha i x]
    have := Complex.abs_re_le_norm (a i x)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  exact hF'

theorem Afield_div (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) (x : Pt ℤ) :
    ∑ i : Dir, (Afield B (x - unit i, i) - Afield B (x, i)) = 0 := by
  have hI : ∀ i : Dir, IntegrableOn (fun k => ewave k (x - unit i) * Phi B k i -
      ewave k x * Phi B k i) kbox := fun i =>
    (Lib.Torus.integrable_ewave_mul (phi_integrable B hB i) _).sub (Lib.Torus.integrable_ewave_mul (phi_integrable B hB i) _)
  have hterm : ∀ i : Dir, Afield B (x - unit i, i) - Afield B (x, i) = ((2 * Real.pi) ^ 4)⁻¹ *
      (∫ k in kbox, (ewave k (x - unit i) * Phi B k i - ewave k x * Phi B k i)).re := by
    intro i
    unfold Afield
    simp only
    rw [integral_sub (Lib.Torus.integrable_ewave_mul (phi_integrable B hB i) _)
      (Lib.Torus.integrable_ewave_mul (phi_integrable B hB i) _), Complex.sub_re, mul_sub]
  simp only [hterm]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← integral_finsetSum _ fun i _ => hI i]
  have : ∀ k : Dir → ℝ, ∑ i : Dir, (ewave k (x - unit i) * Phi B k i - ewave k x * Phi B k i) = 0 := by
    intro k
    have h0 := Lib.SUChart.star_hvec_dot_piK k (fourierField B k)
    have : ∑ i : Dir, (ewave k (x - unit i) * Phi B k i - ewave k x * Phi B k i) =
        ewave k x * (star (hvec k) ⬝ᵥ Phi B k) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ewave_sub_unit, Pi.star_apply, ← star_ewave_unit_sub_one]
      ring
    rw [this]
    simp only [Phi]
    rw [h0, mul_zero]
  simp [this]

/-! ## Orthogonality to gradients -/

theorem finite_support_shift (φ : Pt ℤ →₀ ℝ) (u : Pt ℤ) :
    ((fun x : Pt ℤ => φ (x + u)) ⁻¹' {0}ᶜ).Finite := by
  have : ((fun x : Pt ℤ => φ (x + u)) ⁻¹' {0}ᶜ) = (fun x => x + u) ⁻¹' (↑φ.support : Set (Pt ℤ)) := by
    ext x; simp
  rw [this]
  exact (φ.support.finite_toSet).preimage (fun a _ b _ h => add_right_cancel h)

theorem summable_mul_shift (A : Pt ℤ → ℝ) (φ : Pt ℤ →₀ ℝ) (u : Pt ℤ) :
    Summable fun x : Pt ℤ => A x * φ (x + u) := by
  refine summable_of_hasFiniteSupport ((finite_support_shift φ u).subset fun x hx => ?_)
  intro h
  apply hx
  simp [show φ (x + u) = 0 from h]

theorem summable_mul_self (A : Pt ℤ → ℝ) (φ : Pt ℤ →₀ ℝ) :
    Summable fun x : Pt ℤ => A x * φ x := by
  simpa using summable_mul_shift A φ 0

theorem summable_of_slices {f : Pt ℤ × Dir → ℝ} (h : ∀ i : Dir, Summable fun x : Pt ℤ => f (x, i)) :
    Summable f := by
  have hg : ∀ i : Dir, Summable fun p : Pt ℤ × Dir => if p.2 = i then f p else 0 := by
    intro i
    have hinj : Function.Injective (fun x : Pt ℤ => ((x, i) : Pt ℤ × Dir)) :=
      fun a b h => (Prod.mk.inj h).1
    rw [← hinj.summable_iff (fun p hp => by
      have : p.2 ≠ i := fun h' => hp ⟨p.1, Prod.ext rfl h'.symm⟩
      simp [this])]
    exact (h i).congr fun x => by simp [Function.comp]
  have := summable_sum (s := Finset.univ) fun i _ => hg i
  refine this.congr fun p => ?_
  simp

theorem l2inner_grad_eq_zero (A : Field ℤ ℝ)
    (hdiv : ∀ x : Pt ℤ, ∑ i : Dir, (A (x - unit i, i) - A (x, i)) = 0) (φ : Pt ℤ →₀ ℝ) :
    l2inner A (gradFin φ) = 0 := by
  unfold l2inner
  have hg : ∀ e : Link ℤ, A e * gradFin φ e = A e * φ (e.1 + unit e.2) - A e * φ e.1 := by
    intro e
    rw [gradFin_apply]
    simp only [grad, Link.tgt]
    ring
  simp only [hg]
  have hs1 : ∀ i : Dir, Summable fun x : Pt ℤ => A (x, i) * φ (x + unit i) := fun i =>
    summable_mul_shift (fun x => A (x, i)) φ (unit i)
  have hs2 : ∀ i : Dir, Summable fun x : Pt ℤ => A (x, i) * φ x := fun i =>
    summable_mul_self (fun x => A (x, i)) φ
  have hsum : Summable fun e : Link ℤ => A e * φ (e.1 + unit e.2) - A e * φ e.1 :=
    summable_of_slices fun i => (hs1 i).sub (hs2 i)
  rw [hsum.tsum_prod' (fun x => Summable.of_finite)]
  simp only [tsum_fintype]
  have hsl : ∀ i ∈ (Finset.univ : Finset Dir), Summable fun x : Pt ℤ =>
      A (x, i) * φ (x + unit i) - A (x, i) * φ x := fun i _ => (hs1 i).sub (hs2 i)
  rw [Summable.tsum_finsetSum hsl]
  have hshift : ∀ i : Dir, ∑' x : Pt ℤ, A (x, i) * φ (x + unit i) =
      ∑' y : Pt ℤ, A (y - unit i, i) * φ y := by
    intro i
    have := (Equiv.addRight (unit i : Pt ℤ)).tsum_eq (fun y : Pt ℤ => A (y - unit i, i) * φ y)
    simpa using this
  have hs3 : ∀ i : Dir, Summable fun y : Pt ℤ => A (y - unit i, i) * φ y := fun i =>
    summable_mul_self (fun y => A (y - unit i, i)) φ
  have hterm : ∀ i : Dir, ∑' x : Pt ℤ, (A (x, i) * φ (x + unit i) - A (x, i) * φ x) =
      ∑' y : Pt ℤ, (A (y - unit i, i) - A (y, i)) * φ y := by
    intro i
    rw [(hs1 i).tsum_sub (hs2 i), hshift i, ← (hs3 i).tsum_sub (hs2 i)]
    exact tsum_congr fun y => by ring
  simp only [hterm]
  have hs4 : ∀ i ∈ (Finset.univ : Finset Dir), Summable fun y : Pt ℤ =>
      (A (y - unit i, i) - A (y, i)) * φ y := fun i _ => by
    simpa [sub_mul] using (hs3 i).sub (hs2 i)
  rw [← Summable.tsum_finsetSum hs4]
  refine (tsum_congr fun y => ?_).trans tsum_zero
  rw [← Finset.sum_mul, hdiv y, zero_mul]

/-- The decomposition of an `ℓ¹` field into its transverse part and a gradient. -/
theorem base_exists (hF : Facts.Fourier.Stmt) (hL1 : Facts.Fourier.L1Stmt)
    (hLap : Facts.LaplacianStmt) (B : Field ℤ ℝ) (hB : Summable fun e => |B e|) :
    ∃ (A : Field ℤ ℝ) (ψ : Pt ℤ → ℝ), Memℓ2 A ∧ (∀ φ : Pt ℤ →₀ ℝ, l2inner A (gradFin φ) = 0) ∧
      B = A + grad ψ ∧ ∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ *
        (∫ k in kbox, ewave k e.1 * Phi B k e.2).re :=
  ⟨Afield B, psi B, Afield_memℓ2 hF B hB,
    fun φ => l2inner_grad_eq_zero _ (Afield_div B hB) φ,
    funext fun e => by simpa using Afield_add_grad hL1 hLap B hB e, fun _ => rfl⟩

end YMFlow.M1.Lift

end
