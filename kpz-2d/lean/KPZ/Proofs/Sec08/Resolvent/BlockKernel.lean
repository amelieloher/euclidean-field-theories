module

public import KPZ.Statements.Sec08.Moments
public import Mathlib.MeasureTheory.Constructions.Pi
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.Weight
import Mathlib.MeasureTheory.Measure.Prod
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# Measurability and symmetry of the pair blocks

Tonelli's theorem puts the free heat evolution inside the time integral
in the Schur row estimates of Step 2.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

/-- An unordered pair of particle labels, represented in increasing order. -/
public abbrev ResolventPair (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

@[expose] public noncomputable def resolventBlock (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (lam : ℝ) {n : ℕ} (e e' : ResolventPair n) (xy : (Fin n → Plane) × (Fin n → Plane)) : ℝ≥0∞ :=
  ENNReal.ofReal (pairFactor η d l e xy.1) * freeResolventKernel lam xy.1 xy.2 *
    ENNReal.ofReal (pairFactor η d l e' xy.2)

private theorem resolvent_measurable_freeHeat (lam : ℝ) {n : ℕ} :
    Measurable (fun z : ((Fin n → Plane) × (Fin n → Plane)) × ℝ =>
      ENNReal.ofReal (Real.exp (-lam * z.2) * ∏ i, heatKernel z.2 (z.1.2 i - z.1.1 i))) := by
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.mul (by fun_prop)
  apply Finset.measurable_prod
  intro i _
  exact resolvent_measurable_heatKernel.comp (measurable_snd.prodMk
    (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).sub
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))))

public theorem resolvent_measurable_freeResolvent (lam : ℝ) {n : ℕ} :
    Measurable (fun xy : (Fin n → Plane) × (Fin n → Plane) =>
      freeResolventKernel lam xy.1 xy.2) :=
  Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi 0)) (resolvent_measurable_freeHeat lam)

public theorem resolvent_freeResolvent_symm (lam : ℝ) {n : ℕ} (x y : Fin n → Plane) :
    freeResolventKernel lam x y = freeResolventKernel lam y x := by
  unfold freeResolventKernel
  apply lintegral_congr
  intro s
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  rw [heatKernel, heatKernel, norm_sub_rev]

public theorem resolvent_freeResolvent_row {n : ℕ} (lam : ℝ) (x : Fin n → Plane)
    {F : (Fin n → Plane) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, freeResolventKernel lam x y * F y) =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-lam * s)) *
        ∫⁻ y, (∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) * F y := by
  let G : (Fin n → Plane) × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (-lam * z.2) * ∏ i, heatKernel z.2 (z.1 i - x i)) * F z.1
  have hG : Measurable G :=
    ((resolvent_measurable_freeHeat lam).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul (hF.comp measurable_fst)
  have he (y : Fin n → Plane) : freeResolventKernel lam x y * F y =
      ∫⁻ s in Ioi 0, G (y, s) := by
    unfold freeResolventKernel
    have hm : Measurable (fun s =>
        ENNReal.ofReal (Real.exp (-lam * s) * ∏ i, heatKernel s (y i - x i))) :=
      (resolvent_measurable_freeHeat (n := n) lam).comp
        ((measurable_const (a := (x, y))).prodMk measurable_id)
    exact (lintegral_mul_const _ hm).symm
  calc
    _ = ∫⁻ y, ∫⁻ s in Ioi 0, G (y, s) := lintegral_congr he
    _ = ∫⁻ s in Ioi 0, ∫⁻ y, G (y, s) :=
      lintegral_lintegral_swap (f := fun y s => G (y, s)) hG.aemeasurable
    _ = _ := ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hm : Measurable (fun y : Fin n → Plane =>
      (∏ i, ENNReal.ofReal (heatKernel s (y i - x i))) * F y) := by
    apply Measurable.mul _ hF
    apply Finset.measurable_prod
    intro i _
    have hproj : Measurable (fun y : Fin n → Plane => y i) := measurable_pi_apply i
    have hi : Measurable (fun y : Fin n → Plane => y i - x i) :=
      hproj.sub (measurable_const (a := x i))
    exact ENNReal.measurable_ofReal.comp (resolvent_measurable_heatKernel.comp
      ((measurable_const (a := s)).prodMk hi))
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro y
  dsimp only [G]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => resolvent_heatKernel_nonneg hs.le _), mul_assoc]

public theorem resolvent_pairFactor_sq (η : Mollifier) {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞}
    (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l) {n : ℕ}
    (e : ResolventPair n) (x : Fin n → Plane) :
    (ENNReal.ofReal (pairFactor η d l e x)) ^ (2 : ℕ) =
      ENNReal.ofReal (periodize l (rescale d η.autocorr) (x e.1.1 - x e.1.2)) := by
  rw [pairFactor, pow_two, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← sq,
    Real.sq_sqrt (resolvent_periodize_autocorr_bounds η hd hl hdl _).1]

public theorem resolvent_measurable_pairFactor (η : Mollifier) {d : ℝ} (hd : 0 < d)
    {l : ℝ≥0∞} (hl : 0 < l) {n : ℕ} (e : ResolventPair n) :
    Measurable (fun x : Fin n → Plane => ENNReal.ofReal (pairFactor η d l e x)) :=
  ((resolvent_continuous_periodize_autocorr η hd hl).measurable.comp
    ((measurable_pi_apply e.1.1).sub (measurable_pi_apply e.1.2))).sqrt.ennreal_ofReal

public theorem resolvent_periodize_autocorr_even (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (x : Plane) :
    periodize l (rescale d η.autocorr) (-x) = periodize l (rescale d η.autocorr) x := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  unfold periodize
  conv_lhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro β
  change rescale d η.autocorr (-x - -(β : Plane)) = rescale d η.autocorr (x - β)
  rw [show -x - -(β : Plane) = -(x - β) by abel, rescale, rescale, smul_neg, η.autocorr_neg]

end KPZ
