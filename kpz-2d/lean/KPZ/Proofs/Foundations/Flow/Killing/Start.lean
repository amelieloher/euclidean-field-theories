module

public import KPZ.Statements.Sec05.Basic
public import KPZ.Proofs.Foundations.Flow.Killing.BridgeIntegral
public import KPZ.Proofs.Foundations.Flow.Killing.PathTest
import KPZ.Proofs.Foundations.Flow.Killing.Cell
import KPZ.Proofs.Foundations.Flow.Killing.Transfer
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities

/-!
# Initial path tests and the attracted transfer

The heat factor at the start cancels the bridge denominator. Unfolding both
positions then recovers the ratio in Section 5.1.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ} {n : ℕ}

private theorem fold_cell (hl : 0 < l) {A B : (Fin n → Plane) → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B)
    (hper : ∀ X (β : Fin n → lattice l), B (X + fun i => (β i : Plane)) = B X) :
    (∫⁻ X, A X * B X) =
      ∫⁻ X in cellPi l n, (∑' β : Fin n → lattice l, A (X + fun i => (β i : Plane))) * B X := by
  have h : Measurable (fun X => A X * B X) := hA.mul hB
  rw [← lintegral_product_cell hl h]
  exact lintegral_congr fun X => by simp only [← ENNReal.tsum_mul_right, hper]

private theorem planar_heat_lifts (hl : 0 < l.toReal) {t : ℝ} (ht : 0 < t)
    (X : Fin n → Plane) :
    (∑' β : Fin n → lattice l, ∏ i,
      ENNReal.ofReal (heatKernel t (0-(X + fun j => (β j : Plane)) i))) =
      ENNReal.ofReal (torusHeat l t X) := by
  rw [torusHeat_sum_lifts hl ht]
  apply tsum_congr
  intro β
  exact Finset.prod_congr rfl fun i _ => by
    simp only [zero_sub, Pi.add_apply, heatKernel, norm_neg]

private theorem swap_weighted {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    {A B : E → ℝ≥0∞} {k : E → E → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B) (hk : Measurable (Function.uncurry k)) :
    (∫⁻ Z, A Z * ∫⁻ X, B X * k X Z ∂μ ∂μ) =
      ∫⁻ X, B X * ∫⁻ Z, k X Z * A Z ∂μ ∂μ := by
  let J (p : E × E) := A p.1 * (B p.2 * k p.2 p.1)
  have hJ : Measurable J :=
    (hA.comp measurable_fst).mul ((hB.comp measurable_snd).mul (hk.comp measurable_swap))
  have hJ' : AEMeasurable (Function.uncurry fun Z X => J (Z,X)) (μ.prod μ) := hJ.aemeasurable
  calc
    _ = ∫⁻ Z, ∫⁻ X, J (Z,X) ∂μ ∂μ := by
      apply lintegral_congr
      intro Z
      have hk' : Measurable (fun X => k X Z) := hk.comp (measurable_id.prodMk measurable_const)
      change _ = ∫⁻ X, A Z * (B X * k X Z) ∂μ
      have hB' : Measurable (fun X => B X * k X Z) := hB.mul hk'
      exact (lintegral_const_mul _ hB').symm
    _ = ∫⁻ X, ∫⁻ Z, J (Z,X) ∂μ ∂μ := lintegral_lintegral_swap hJ'
    _ = _ := by
      apply lintegral_congr
      intro X
      have hk' : Measurable (k X) := hk.comp (measurable_const.prodMk measurable_id)
      have hA' : Measurable (fun Z => k X Z * A Z) := hk'.mul hA
      rw [← lintegral_const_mul _ hA']
      exact lintegral_congr fun Z => by dsimp only [J]; ac_rfl

private theorem start_cell_integral (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) {s T : ℝ} (hs : 0 < s) (hT : 0 < T) {h : Height} (hh : IsPeriodic l h)
    {f : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hfp : ∀ X (β : Fin n → lattice l), f (X + fun i => (β i : Plane)) = f X) :
    let S := s+T
    let V := pairSumPotential η d v l
    let H := fun Z : Fin n → Plane => ∏ i, ENNReal.ofReal (Real.exp (h (Z i) - smoothedHeight S h 0))
    let P := fun t X => ENNReal.ofReal (torusHeat l t X)
    let K := attractedKernel η d v l (n := n) T
    (∫⁻ Z, H Z * ∫⁻ X, f X *
        (∏ i, ENNReal.ofReal (heatKernel s (0-X i))) * feynmanKacKernel V 0 T X Z) =
      ∫⁻ Z in cellPi l n, H Z * ∫⁻ X in cellPi l n, K Z X * (P s X * f X) := by
  let S := s+T
  let V := pairSumPotential η d v l (n := n)
  let E := Fin n → Plane
  let H (Z : E) := ∏ i, ENNReal.ofReal (Real.exp (h (Z i) - smoothedHeight S h 0))
  let p (t : ℝ) (Z : E) := ∏ i, ENNReal.ofReal (heatKernel t (0-Z i))
  let P (t : ℝ) (X : E) := ENNReal.ofReal (torusHeat l t X)
  let K := attractedKernel η d v l (n := n) T
  let k := feynmanKacKernel V 0 T
  let μ : Measure E := volume.restrict (cellPi l n)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  have hV : Measurable V := (moments_continuous_pairSumPotential (v := v) η hd hl n).measurable
  have hH : Measurable H := Finset.measurable_prod _ fun i _ =>
    (((h.continuous.measurable.comp (measurable_pi_apply i)).sub_const _).exp.ennreal_ofReal)
  have hp (t : ℝ) : Measurable (p t) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    let F (Z : E) := (t, 0-Z i)
    have hF : Measurable F :=
      measurable_const.prodMk ((measurable_pi_apply i).const_sub _)
    exact (resolvent_measurable_heatKernel.comp hF).ennreal_ofReal
  have hP (t : ℝ) : Measurable (P t) :=
    ((measurable_torusHeat l n).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hk : Measurable (Function.uncurry k) := by
    let K' (p : (ℝ × E) × (E × E)) := feynmanKacKernel V p.1.2 p.1.1 p.2.1 p.2.2
    have hK' : Measurable K' := feynmanKacMeasurability n V hV
    change Measurable (K' ∘ fun p => ((T, (0 : E)), p))
    exact hK'.comp (measurable_const.prodMk measurable_id)
  have hK : Measurable (Function.uncurry K) := by
    let K' (p : ℝ × (E × E)) := attractedKernel η d v l p.1 p.2.1 p.2.2
    have hK' : Measurable K' := measurable_attractedKernel (v := v) η hd hl n
    change Measurable (K' ∘ fun p => (T, p))
    exact hK'.comp (measurable_const.prodMk measurable_id)
  have hflip : (∫⁻ Z, H Z * ∫⁻ X, f X * p s X * k X Z) =
      ∫⁻ X, (f X * p s X) * ∫⁻ Z, k X Z * H Z :=
    swap_weighted volume hH (hf.mul (hp s)) hk
  have hfoldZ (X : E) :
      (∫⁻ Z, k X Z * H Z) = ∫⁻ Z, K X Z * H Z ∂μ := by
    apply fold_cell hl (hk.comp (measurable_const.prodMk measurable_id)) hH
    intro Z β
    exact Finset.prod_congr rfl fun i _ => by
      change ENNReal.ofReal (Real.exp (h (Z i + (β i : Plane)) - _)) = _
      rw [hh _ (β i).2 (Z i)]
  have hsym (X Z : E) : K X Z = K Z X := by
    let negLift : (Fin n → lattice l) ≃ (Fin n → lattice l) := {
      toFun β i := ⟨-(β i : Plane), WeightAux.neg_mem_lattice (β i).2⟩
      invFun β i := ⟨-(β i : Plane), WeightAux.neg_mem_lattice (β i).2⟩
      left_inv β := funext fun i => Subtype.ext (neg_neg (β i : Plane))
      right_inv β := funext fun i => Subtype.ext (neg_neg (β i : Plane)) }
    change (∑' β : Fin n → lattice l, k X (Z + fun i => (β i : Plane))) =
      ∑' β : Fin n → lattice l, k Z (X + fun i => (β i : Plane))
    rw [← negLift.tsum_eq (fun β => k Z (X + fun i => (β i : Plane)))]
    apply tsum_congr
    intro β
    let B : E := fun i => (β i : Plane)
    change k X (Z+B) = k Z (X + -B)
    calc
      k X (Z+B) = k (Z+B) X := kernel_symmetric hV hT X (Z+B)
      _ = k (Z+B) (X + -B + B) := by
        congr 1
        abel
      _ = k Z (X + -B) := kernel_shift η hd hl T Z (X + -B) B (fun i => (β i).2)
  have hfoldX : (∫⁻ X, p s X * (f X * ∫⁻ Z, K X Z * H Z ∂μ)) =
      ∫⁻ X in cellPi l n, P s X * (f X * ∫⁻ Z, K X Z * H Z ∂μ) := by
    let L (X : E) := ∫⁻ Z, K X Z * H Z ∂μ
    have hL' : Measurable L := (hK.mul (hH.comp measurable_snd)).lintegral_prod_right'
    have hB : Measurable (fun X => f X * L X) := hf.mul hL'
    have hper (X : E) (β : Fin n → lattice l) :
        f (X + fun i => (β i : Plane)) * L (X + fun i => (β i : Plane)) = f X * L X := by
      rw [hfp]
      congr 1
      unfold L
      exact lintegral_congr fun Z => congrArg (· * H Z)
        (attractedKernel_lattice_left η hd hl T X Z (fun i => (β i : Plane)) (fun i => (β i).2))
    have he := fold_cell hl (hp s) hB hper
    have hpx (X : E) : (∑' β : Fin n → lattice l, p s (X + fun i => (β i : Plane))) =
        P s X := planar_heat_lifts hL hs X
    simpa only [hpx] using he
  change (∫⁻ Z, H Z * ∫⁻ X, f X * p s X * k X Z) = _
  rw [hflip]
  simp_rw [hfoldZ]
  have horder (X : E) (a : ℝ≥0∞) : f X * p s X * a = p s X * (f X * a) := by ac_rfl
  simp_rw [horder]
  rw [hfoldX]
  change (∫⁻ X, P s X * (f X * ∫⁻ Z, K X Z * H Z ∂μ) ∂μ) = _
  let A (X : E) := P s X * f X
  let k' (Z X : E) := K X Z
  have hA : Measurable A := (hP s).mul hf
  have hk' : Measurable (Function.uncurry k') := by
    change Measurable (Function.uncurry K ∘ Prod.swap)
    exact hK.comp measurable_swap
  calc
    _ = ∫⁻ X, A X * ∫⁻ Z, H Z * k' Z X ∂μ ∂μ := by
      apply lintegral_congr
      intro X
      have he : (∫⁻ Z, H Z * k' Z X ∂μ) = ∫⁻ Z, K X Z * H Z ∂μ :=
        lintegral_congr fun _ => mul_comm _ _
      rw [he]
      exact (mul_assoc _ _ _).symm
    _ = ∫⁻ Z, H Z * ∫⁻ X, k' Z X * A X ∂μ ∂μ := swap_weighted μ hA hH hk'
    _ = _ := by
      apply lintegral_congr
      intro Z
      apply congrArg (H Z * ·)
      apply lintegral_congr
      intro X
      change K X Z * (P s X * f X) = K Z X * (P s X * f X)
      rw [hsym X Z]

private theorem start_lintegral (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) {s T : ℝ} (hs : 0 < s) (hT : 0 < T) {h : Height} (hh : IsPeriodic l h)
    {f : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hfp : ∀ X (β : Fin n → lattice l), f (X + fun i => (β i : Plane)) = f X) :
    let S := s+T
    let V := pairSumPotential η d v l
    let H := fun Z : Fin n → Plane => ∏ i, ENNReal.ofReal (Real.exp (h (Z i) - smoothedHeight S h 0))
    let P := fun t X => ENNReal.ofReal (torusHeat l t X)
    let K := attractedKernel η d v l (n := n) T
    (∫⁻ X, f (fun i => X i T) * ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..T,
        V (fun i => X i r))) ∂Measure.pi (fun _ : Fin n => initialBridge S h)) =
      ∫⁻ Z in cellPi l n, H Z * ∫⁻ X in cellPi l n, K Z X * (P s X * f X) := by
  let S := s+T
  let V := pairSumPotential η d v l (n := n)
  let E := Fin n → Plane
  let H (Z : E) := ∏ i, ENNReal.ofReal (Real.exp (h (Z i) - smoothedHeight S h 0))
  let p (t : ℝ) (Z : E) := ∏ i, ENNReal.ofReal (heatKernel t (0-Z i))
  let k := feynmanKacKernel V 0 T
  let F (X : Fin n → Path) := f (fun i => X i T) * ENNReal.ofReal
    (Real.exp (∫ r in (0 : ℝ)..T, V (fun i => X i r)))
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hS : 0 < S := add_pos hs hT
  have hTS : T < S := by dsimp only [S]; linarith
  have hdS : S-T = s := by dsimp only [S]; ring
  let := initialMaximiser_probability hS hl hlt hh
  let := initialBridge_probability hS hl hlt hh
  have hV : Measurable V := (moments_continuous_pairSumPotential (v := v) η hd hl n).measurable
  have hF : Measurable F := (hf.comp (Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval T).comp (measurable_pi_apply i))).mul
      ((FeynmanKac.measurable_pathIntegral hV T).exp.ennreal_ofReal)
  have hH : Measurable H := Finset.measurable_prod _ fun i _ =>
    (((h.continuous.measurable.comp (measurable_pi_apply i)).sub_const _).exp.ennreal_ofReal)
  have hp (t : ℝ) : Measurable (p t) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    let F (Z : E) := (t, 0-Z i)
    have hF : Measurable F :=
      measurable_const.prodMk ((measurable_pi_apply i).const_sub _)
    exact (resolvent_measurable_heatKernel.comp hF).ennreal_ofReal
  have hD (Z : E) : (∏ i, ENNReal.ofReal (heatKernel S (0-Z i) *
      Real.exp (h (Z i) - smoothedHeight S h 0))) = H Z * p S Z := by
    simp only [H, p, ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hS.le _), Finset.prod_mul_distrib]
    exact mul_comm _ _
  have hμ : Measure.pi (fun _ : Fin n => maximiser S h 0) =
      (volume : Measure E).withDensity (fun Z => H Z * p S Z) := by
    simp_rw [maximiser]
    rw [LocalTest.pi_withDensity _ _ (fun _ : Fin n => by
      exact ((resolvent_measurable_heatKernel.comp
        (measurable_const.prodMk (measurable_id.const_sub 0))).mul
        ((h.continuous.measurable.sub_const _).exp)).ennreal_ofReal), ← volume_pi]
    exact congrArg (Measure.withDensity volume) (funext hD)
  have hcut (Z : E) : p S Z * (∫⁻ X, F X ∂Measure.pi (fun i => bridge 0 S (Z i) 0)) =
      ∫⁻ X, f X * p s X * k X Z := by
    simpa only [F, p, k, hdS] using split_attracted_endpoint hV hT hTS Z hf
  change (∫⁻ X, F X ∂Measure.pi (fun _ : Fin n => initialBridge S h)) = _
  have hHp : ∀ᵐ Z ∂(volume : Measure E), H Z * p S Z < ⊤ := ae_of_all _ fun Z =>
    (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)).lt_top
  have hHp' : Measurable (fun Z => H Z * p S Z) := hH.mul (hp S)
  rw [lintegral_initialBridge_pi S h hF, hμ,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hHp' hHp]
  simp only [Pi.mul_apply, mul_assoc, hcut]
  simpa only [mul_assoc] using start_cell_integral (η := η) hd hdl hlt hs hT hh hf hfp

private theorem start_positive (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) {s T : ℝ} (hs : 0 < s) (hT : 0 < T) {h : Height} (hh : IsPeriodic l h)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hfp : IsPeriodicTest l f)
    (hf₀ : ∀ X, 0 ≤ f X) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    (∫ X, tailTest η d v l T f 0 X ∂Measure.pi (fun _ : Fin n => initialBridge (s+T) h)) =
      ∫ Z, attractedTransfer η d v l s (s+T) f Z
        ∂Measure.pi (fun _ : Fin n => maximiser (s+T) h 0) := by
  let S := s+T
  let Λ := Measure.pi fun _ : Fin n => initialBridge S h
  let m := Measure.pi fun _ : Fin n => maximiser S h 0
  let F := tailTest η d v l T f 0
  let G := attractedTransfer η d v l s S f
  let H (Z : Fin n → Plane) :=
    ∏ i, ENNReal.ofReal (Real.exp (h (Z i) - smoothedHeight S h 0))
  let p (Z : Fin n → Plane) := ∏ i, ENNReal.ofReal (heatKernel S (0-Z i))
  let K := attractedKernel η d v l (n := n) T
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  have hS : 0 < S := add_pos hs hT
  have hsS : s < S := lt_add_of_pos_right _ hT
  have he : S-s = T := by dsimp only [S]; ring
  let := initialMaximiser_probability hS hl hlt hh
  let := initialBridge_probability hS hl hlt hh
  have hF₀ (X : Fin n → Path) : 0 ≤ F X := mul_nonneg (hf₀ _) (Real.exp_nonneg _)
  have hG₀ (Z : Fin n → Plane) : 0 ≤ G Z := by
    change 0 ≤ attractedTransfer η d v l s S f Z
    rw [attractedTransfer, ite_eq_left hsS]
    exact integral_nonneg fun X => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg (torusHeat_pos hL hs X).le (torusHeat_pos hL hS Z).le)) (hf₀ X)
  obtain ⟨hF, _, ⟨C,hC⟩, _⟩ := tail_admissible η hd hv hl hdl hf hM (T := T)
  have hFi : Integrable F Λ := (integrable_const C).mono'
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using (hC 0 ⟨le_rfl,hT.le⟩ X).1)
  have hGm : Measurable G :=
    (measurable_attracted_apply η hd hl s hf).comp (measurable_const.prodMk measurable_id)
  have hGi : Integrable G m :=
    (integrable_const (Real.exp (n * (n - 1) / 2 * pairPotential η d v 0 * (S-s)) * M)).mono'
      hGm.aestronglyMeasurable
      (ae_of_all _ fun Z => by simpa only [Real.norm_eq_abs] using
        (attracted_integrable_bound η hd hv hl hlt hdl hs hsS hf hM Z).2)
  change (∫ X, F X ∂Λ) = ∫ Z, G Z ∂m
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hF₀) (integral_nonneg hG₀)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF₀),
    ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG₀)]
  have hFformula (X : Fin n → Path) : ENNReal.ofReal (F X) =
      ENNReal.ofReal (f (fun i => X i T)) * ENNReal.ofReal
        (Real.exp (∫ r in (0 : ℝ)..T, pairSumPotential η d v l (fun i => X i r))) :=
    ENNReal.ofReal_mul (hf₀ _)
  simp_rw [hFformula]
  rw [start_lintegral (η := η) hd hdl hlt hs hT hh hf.ennreal_ofReal
    (fun X β => congrArg ENNReal.ofReal (hfp (fun i => (β i : Plane)) (fun i => (β i).2) X))]
  have hH : Measurable H := Finset.measurable_prod _ fun i _ =>
    (((h.continuous.measurable.comp (measurable_pi_apply i)).sub_const _).exp.ennreal_ofReal)
  have hp : Measurable p := by
    refine Finset.measurable_prod _ fun i _ => ?_
    let F (Z : Fin n → Plane) := (S, 0-Z i)
    have hF : Measurable F :=
      measurable_const.prodMk ((measurable_pi_apply i).const_sub _)
    exact (resolvent_measurable_heatKernel.comp hF).ennreal_ofReal
  have hm : m = (volume : Measure (Fin n → Plane)).withDensity (fun Z => H Z * p Z) := by
    simp_rw [m, maximiser]
    rw [LocalTest.pi_withDensity _ _ (fun _ : Fin n => by
      exact ((resolvent_measurable_heatKernel.comp
        (measurable_const.prodMk (measurable_id.const_sub 0))).mul
        ((h.continuous.measurable.sub_const _).exp)).ennreal_ofReal), ← volume_pi]
    congr 1
    funext Z
    simp only [H, p, ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hS.le _), Finset.prod_mul_distrib]
    exact mul_comm _ _
  have hHp : Measurable (fun Z => H Z * p Z) := hH.mul hp
  rw [hm, lintegral_withDensity_eq_lintegral_mul volume hHp hGm.ennreal_ofReal]
  have hper (Z : Fin n → Plane) (β : Fin n → lattice l) :
      H (Z + fun i => (β i : Plane)) * ENNReal.ofReal (G (Z + fun i => (β i : Plane))) =
        H Z * ENNReal.ofReal (G Z) := by
    have hHZ : H (Z + fun i => (β i : Plane)) = H Z := by
      apply Finset.prod_congr rfl
      intro i _
      change ENNReal.ofReal (Real.exp (h (Z i + (β i : Plane)) - _)) = _
      rw [hh _ (β i).2 (Z i)]
    rw [hHZ]
    apply congrArg (fun x => H Z * ENNReal.ofReal x)
    change attractedTransfer η d v l s S f (Z+fun i => (β i : Plane)) =
      attractedTransfer η d v l s S f Z
    simp only [attractedTransfer, ite_eq_left hsS,
      torusHeat_lattice _ Z _ (fun i => (β i).2),
      attractedKernel_lattice_left η hd hl _ Z _ _ (fun i => (β i).2)]
  simp_rw [Pi.mul_apply, show ∀ Z, H Z * p Z * ENNReal.ofReal (G Z) =
    p Z * (H Z * ENNReal.ofReal (G Z)) from fun Z => by ac_rfl]
  have hB : Measurable (fun Z => H Z * ENNReal.ofReal (G Z)) := hH.mul hGm.ennreal_ofReal
  rw [fold_cell hl hp hB hper]
  have hpx (Z : Fin n → Plane) : (∑' β : Fin n → lattice l, p (Z + fun i => (β i : Plane))) =
      ENNReal.ofReal (torusHeat l S Z) := planar_heat_lifts hL hS Z
  simp_rw [hpx]
  apply lintegral_congr
  intro Z
  have hi := (attracted_integrable_bound η hd hv hl hlt hdl hs hsS hf hM Z).1
  have hq : 0 < torusHeat l S Z := torusHeat_pos hL hS Z
  have hGform : ENNReal.ofReal (G Z) =
      ∫⁻ X in cellPi l n, K Z X * ENNReal.ofReal (torusHeat l s X / torusHeat l S Z * f X) := by
    change ENNReal.ofReal (attractedTransfer η d v l s S f Z) = _
    rw [attractedTransfer, ite_eq_left hsS, ofReal_integral_eq_lintegral_ofReal hi]
    · apply lintegral_congr
      intro X
      have hk : K Z X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (attractedKernel_gaussian η hd hv hl hlt hdl hT Z X)
      rw [he, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hk]
    · exact ae_of_all _ fun X => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg (torusHeat_pos hL hs X).le hq.le)) (hf₀ X)
  rw [hGform, ← mul_left_comm]
  apply congrArg (H Z * ·)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro X
  have hcancel : torusHeat l S Z * (torusHeat l s X / torusHeat l S Z * f X) =
      torusHeat l s X * f X := by field_simp [hq.ne']
  rw [mul_left_comm _ (K Z X), ← ENNReal.ofReal_mul hq.le, hcancel,
    ENNReal.ofReal_mul (torusHeat_pos hL hs X).le]

public theorem start_readout (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) {s T : ℝ} (hs : 0 < s) (hT : 0 < T) {h : Height} (hh : IsPeriodic l h)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hfp : IsPeriodicTest l f)
    {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    (∫ X, tailTest η d v l T f 0 X ∂Measure.pi (fun _ : Fin n => initialBridge (s+T) h)) =
      ∫ Z, attractedTransfer η d v l s (s+T) f Z
        ∂Measure.pi (fun _ : Fin n => maximiser (s+T) h 0) := by
  let S := s+T
  let Λ := Measure.pi fun _ : Fin n => initialBridge S h
  let m := Measure.pi fun _ : Fin n => maximiser S h 0
  let F (f' : (Fin n → Plane) → ℝ) := tailTest η d v l T f' 0
  let G (f' : (Fin n → Plane) → ℝ) := attractedTransfer η d v l s S f'
  let f₁ (X : Fin n → Plane) := max (f X) 0
  let f₂ (X : Fin n → Plane) := max (-f X) 0
  have hf₁ : Measurable f₁ := hf.max measurable_const
  have hf₂ : Measurable f₂ := hf.neg.max measurable_const
  have hp₁ : IsPeriodicTest l f₁ := fun β hb X => by dsimp only [f₁]; rw [hfp β hb X]
  have hp₂ : IsPeriodicTest l f₂ := fun β hb X => by dsimp only [f₂]; rw [hfp β hb X]
  have hf₁₀ (X : Fin n → Plane) : 0 ≤ f₁ X := le_max_right _ _
  have hf₂₀ (X : Fin n → Plane) : 0 ≤ f₂ X := le_max_right _ _
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hM₁ (X : Fin n → Plane) : |f₁ X| ≤ M := by
    rw [abs_of_nonneg (hf₁₀ X)]
    exact max_le ((le_abs_self _).trans (hM X)) hM₀
  have hM₂ (X : Fin n → Plane) : |f₂ X| ≤ M := by
    rw [abs_of_nonneg (hf₂₀ X)]
    exact max_le ((neg_le_abs _).trans (hM X)) hM₀
  have hfsub : (fun X => f₁ X - f₂ X) = f := by
    funext X
    by_cases h : 0 ≤ f X
    · simp only [f₁, f₂, max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · simp only [f₁, f₂, max_eq_right (le_of_not_ge h),
        max_eq_left (neg_nonneg.mpr (le_of_not_ge h)), zero_sub, neg_neg]
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hS : 0 < S := add_pos hs hT
  have hsS : s < S := lt_add_of_pos_right _ hT
  let := initialMaximiser_probability hS hl hlt hh
  let := initialBridge_probability hS hl hlt hh
  have hFi {f' : (Fin n → Plane) → ℝ} (hf' : Measurable f') (hM' : ∀ X, |f' X| ≤ M) :
      Integrable (F f') Λ := by
    obtain ⟨hF, _, ⟨C,hC⟩, _⟩ := tail_admissible η hd hv hl hdl hf' hM' (T := T)
    exact (integrable_const C).mono'
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using (hC 0 ⟨le_rfl,hT.le⟩ X).1)
  have hGi {f' : (Fin n → Plane) → ℝ} (hf' : Measurable f') (hM' : ∀ X, |f' X| ≤ M) :
      Integrable (G f') m := by
    have hGm : Measurable (G f') :=
      (measurable_attracted_apply η hd hl s hf').comp (measurable_const.prodMk measurable_id)
    exact (integrable_const (Real.exp (n * (n - 1) / 2 * pairPotential η d v 0 * (S-s)) * M)).mono'
      hGm.aestronglyMeasurable (ae_of_all _ fun Z => by simpa only [Real.norm_eq_abs] using
        (attracted_integrable_bound η hd hv hl hlt hdl hs hsS hf' hM' Z).2)
  have hdF : F f = F f₁ - F f₂ := by
    funext X
    rw [← hfsub]
    simp only [F, tailTest, Pi.sub_apply, sub_mul]
  have hdG : G f = G f₁ - G f₂ := by
    funext Z
    rw [← hfsub]
    simp only [G, attractedTransfer, ite_eq_left hsS, Pi.sub_apply, mul_sub]
    exact integral_sub (attracted_integrable_bound η hd hv hl hlt hdl hs hsS hf₁ hM₁ Z).1
      (attracted_integrable_bound η hd hv hl hlt hdl hs hsS hf₂ hM₂ Z).1
  change (∫ X, F f X ∂Λ) = ∫ Z, G f Z ∂m
  rw [show (fun X => F f X) = F f₁ - F f₂ from hdF,
    show (fun Z => G f Z) = G f₁ - G f₂ from hdG]
  change (∫ X, F f₁ X - F f₂ X ∂Λ) = ∫ Z, G f₁ Z - G f₂ Z ∂m
  rw [integral_sub (hFi hf₁ hM₁) (hFi hf₂ hM₂), integral_sub (hGi hf₁ hM₁) (hGi hf₂ hM₂)]
  exact congrArg₂ (· - ·) (start_positive hd hv hdl hlt hs hT hh hf₁ hp₁ hf₁₀ hM₁)
    (start_positive hd hv hdl hlt hs hT hh hf₂ hp₂ hf₂₀ hM₂)

end KPZ.Foundations.Killing
