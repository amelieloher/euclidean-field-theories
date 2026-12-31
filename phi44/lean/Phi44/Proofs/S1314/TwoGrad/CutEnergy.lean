module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.TwoGrad.CorrectorEnergyIncrement
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Energy after multiplication by a corrector

The contribution of one block in equation (5219) comes from the
difference of the two outer resolvents and the local energy
errors at the intermediate and smaller lengths.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private abbrev Vec (L : ℕ) := TorusField L → TorusSite L → ℂ
private theorem field_sq_add {μ : Measure (TorusField L)} {u v : Vec L}
    (hu : ∀ i, MemLp (fun φ => u φ i) 2 μ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
    (sqNormField μ (u + v)).toReal ≤ 2 * (sqNormField μ u).toReal + 2 * (sqNormField μ v).toReal := by
  have hU : 2 * sqNormField μ u ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (sqNormField_ne_top hu)
  have hV : 2 * sqNormField μ v ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (sqNormField_ne_top hv)
  have hn := ENNReal.add_ne_top.mpr ⟨hU, hV⟩
  have hh := ENNReal.toReal_mono hn (sqNormField_add_le u v hu hv)
  rwa [ENNReal.toReal_add hU hV, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hh

private theorem field_sq_neg (μ : Measure (TorusField L)) (u : Vec L) :
    sqNormField μ (-u) = sqNormField μ u := by
  simp only [sqNormField, Pi.neg_apply, enorm_neg]

/-- The (L²) term and the energy term in (5219) for one block. The
two scalar errors bound the pairings at the outer scales in (5214).
The two nonnegative energy errors come from (5203). -/
public theorem local_cut_energy_le (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {s r t : ℝ} (hsr : s ^ 2 ≤ r ^ 2) (hrt : 2 * r ^ 2 ≤ t ^ 2)
    {V Ps Pr Pt Ns Nr : TorusField L → TorusSite L → ℂ}
    {Gs Gr Gt Js Jr : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hs : IsHResolvent (torusGibbs L mass g) mass g s V Ps Gs)
    (hr : IsHResolvent (torusGibbs L mass g) mass g r V Pr Gr)
    (ht : IsHResolvent (torusGibbs L mass g) mass g t V Pt Gt)
    (hNs : HVecDomain (torusGibbs L mass g) (Ns - Ps) Js)
    (hNr : HVecDomain (torusGibbs L mass g) (Nr - Pr) Jr)
    (ms mt : ℝ) {Es Er Ds Dt : ℝ}
    (hEs : rNormSq (torusGibbs L mass g) mass g s (Ns - Ps) Js ≤ Es)
    (hEr : rNormSq (torusGibbs L mass g) mass g r (Nr - Pr) Jr ≤ Er)
    (hDs : ‖l2InnerField (torusGibbs L mass g) V Ps -
      (ms : ℂ) * l2InnerField (torusGibbs L mass g) V V‖ ≤ Ds)
    (hDt : ‖l2InnerField (torusGibbs L mass g) V Pt -
      (mt : ℂ) * l2InnerField (torusGibbs L mass g) V V‖ ≤ Dt) :
    let μ := torusGibbs L mass g
    HVecDomain μ Nr (Gr + Jr) ∧
    r ^ 2 * (hForm μ mass g Nr (Gr + Jr) Nr (Gr + Jr)).re + (sqNormField μ (Ns - Nr)).toReal ≤
      8 * ((ms - mt) * (sqNormField μ V).toReal + Ds + Dt) + 4 * (Es + Er) := by
  intro μ
  have hadd : Pr + (Nr - Pr) = Nr := by abel
  have hNr' : HVecDomain μ Nr (Gr + Jr) := by
    rw [← hadd]
    change HVecDomain (torusGibbs L mass g) (fun φ x => Pr φ x + (Nr - Pr) φ x)
      (fun x φ y => Gr x φ y + Jr x φ y)
    simpa only [one_mul] using hVecDomain_lincomb hr.2.2.1 hNr 1 1
  refine ⟨hNr', ?_⟩
  have hmem {v : Vec L} {G : TorusSite L → TorusField L → TorusSite L → ℂ} (hv : HVecDomain μ v G) (i : TorusSite L) :
      MemLp (fun φ => v φ i) 2 μ := (hv i).1.1
  have hps := hmem hs.2.2.1
  have hpr := hmem hr.2.2.1
  have hpt := hmem ht.2.2.1
  have heS := hmem hNs
  have heR := hmem hNr
  have heSum (v : Vec L) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
      (l2InnerField μ v v).re = (sqNormField μ v).toReal := by
    rw [field_norm_sum hv, l2InnerField_self_re μ v hv]
    rfl
  have hV := heSum V hs.2.1
  have hres := corrector_resolvent_energy_increment hOne mass g hg hsr hrt hs hr ht
  rw [heSum (Ps - Pr) (fun i => (hps i).sub (hpr i))] at hres
  have hQ := corrector_form_add_le hOne mass g hg hr.2.2.1 hNr
  rw [hadd] at hQ
  have hQs := corrector_form_nonneg hOne mass g hg _ Js hNs
  have hQr := corrector_form_nonneg hOne mass g hg _ Jr hNr
  have hQp := corrector_form_nonneg hOne mass g hg Pr Gr hr.2.2.1
  have hs' : (sqNormField μ (Ns - Ps)).toReal ≤ Es :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg s) hQs)).trans hEs
  have hr' : (sqNormField μ (Nr - Pr)).toReal +
      r^2 * (hForm μ mass g (Nr - Pr) Jr (Nr - Pr) Jr).re ≤ Er := hEr
  have hY := field_sq_add (u := Ps - Pr) (v := (Ns - Ps) - (Nr - Pr))
    (fun i => (hps i).sub (hpr i)) (fun i => (heS i).sub (heR i))
  have hZ := field_sq_add (v := -(Nr - Pr)) heS (fun i => (heR i).neg)
  have heq : (Ps - Pr) + ((Ns - Ps) - (Nr - Pr)) = Ns - Nr := by abel
  rw [heq] at hY
  rw [field_sq_neg, ← sub_eq_add_neg] at hZ
  have hsub : l2InnerField μ V (Ps - Pt) = l2InnerField μ V Ps - l2InnerField μ V Pt := by
    change l2InnerField (torusGibbs L mass g) V (fun φ i => Ps φ i - Pt φ i) = _
    simpa only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul, Pi.add_apply, Pi.neg_apply] using
      l2InnerField_lincomb hs.2.1 hps hpt 1 (-1)
  have hDS := (Complex.abs_re_le_norm _).trans hDs
  have hDT := (Complex.abs_re_le_norm _).trans hDt
  change |(l2InnerField μ V Ps - (ms : ℂ) * l2InnerField μ V V).re| ≤ Ds at hDS
  change |(l2InnerField μ V Pt - (mt : ℂ) * l2InnerField μ V V).re| ≤ Dt at hDT
  simp only [Complex.sub_re, Complex.re_ofReal_mul, hV] at hDS hDT
  rw [hsub, Complex.sub_re] at hres
  have hR := mul_le_mul_of_nonneg_left hQ (sq_nonneg r)
  have hSQ : 0 ≤ (sqNormField μ (Nr - Pr)).toReal := ENNReal.toReal_nonneg
  have hRp : 0 ≤ r^2 * (hForm μ mass g Pr Gr Pr Gr).re := mul_nonneg (sq_nonneg r) hQp
  have hPr : 0 ≤ (sqNormField μ (Ps - Pr)).toReal := ENNReal.toReal_nonneg
  nlinarith only [hR, hres, hY, hZ, hs', hr', hSQ, hRp, hPr,
    mul_nonneg (sq_nonneg r) hQr, (abs_le.mp hDS).2, (abs_le.mp hDT).1]

end Phi44.Proofs.TwoGrad
