module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The strip comparison for `LocTileMoment` (L3231–L3234).
The Gaussian joining factors allow Cauchy–Schwarz on the product of the seam measures. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocTileProof

private theorem lintegral_pi_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (m : ℕ) (f : Fin m → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ)) = ∏ i, ∫⁻ x, f i x ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm e
    rw [← h.lintegral_comp_emb e.symm.measurableEmbedding]
    simp only [Fin.prod_univ_succAbove _ 0]
    change (∫⁻ p : X × (Fin m → X), f 0 (e.symm p 0) *
      (∏ i : Fin m, f (Fin.succAbove 0 i) (e.symm p (Fin.succAbove 0 i)))
      ∂μ.prod (Measure.pi fun _ => μ)) = _
    have he (p : X × (Fin m → X)) : e.symm p 0 = p.1 := by simp [e]
    have he' (p : X × (Fin m → X)) (i : Fin m) :
        e.symm p (Fin.succAbove 0 i) = p.2 i := by simp [e]
    simp only [he, he']
    let g (x : Fin m → X) := ∏ i, f (Fin.succAbove 0 i) (x i)
    have hg : Measurable g := Finset.measurable_prod _ fun i _ =>
      (hf _).comp (measurable_pi_apply i)
    change (∫⁻ p, f 0 p.1 * g p.2 ∂μ.prod (Measure.pi fun _ => μ)) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable]
    congr 1
    exact ih _ (fun i => hf _)

theorem lintegral_cauchy_schwarz_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤
      (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [ENNReal.rpow_two] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [mul_pow]
  congr 1 <;> rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul] <;> norm_num

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]

private noncomputable def stripFactor (s : X → ℝ≥0∞) (L R : X × Y → ℝ≥0∞)
    (x : X) (p : Y × Y) : ℝ≥0∞ :=
  s x * L (x, p.1) * R (x, p.2)

private theorem measurable_stripFactor {s : X → ℝ≥0∞} {L R : X × Y → ℝ≥0∞}
    (hs : Measurable s) (hL : Measurable L) (hR : Measurable R) :
    Measurable (Function.uncurry (stripFactor s L R)) := by
  unfold Function.uncurry stripFactor
  fun_prop

@[expose] noncomputable def joining (K : X × Y → ℝ≥0∞) (x x' : X) : ℝ≥0∞ :=
  ∫⁻ y, K (x, y) * K (x', y) ∂ν

private noncomputable def stripPairIntegral {a : ℕ} (e : Equiv.Perm (Fin a))
    (s : X → ℝ≥0∞) (L R : X × Y → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q : Fin a → X × X, ∏ i,
    s (q i).1 * s (q i).2 * joining ν L (q i).1 (q (e.symm i)).2 *
      joining ν R (q i).1 (q i).2 ∂Measure.pi (fun _ => μ.prod μ)

private theorem expanded_stripPairIntegral {a : ℕ} (e : Equiv.Perm (Fin a))
    {s : X → ℝ≥0∞} {L R : X × Y → ℝ≥0∞}
    (hs : Measurable s) (hL : Measurable L) (hR : Measurable R) :
    stripPairIntegral μ ν e s L R =
      ∫⁻ p : Fin a → Y × Y,
        (∏ i, ∫⁻ x, stripFactor s L R x (p i) ∂μ) *
        (∏ i, ∫⁻ x, stripFactor s L R x ((p (e i)).1, (p i).2) ∂μ)
        ∂Measure.pi (fun _ => ν.prod ν) := by
  let G (q : Fin a → X × X) (p : Fin a → Y × Y) := ∏ i,
    stripFactor s L R (q i).1 (p i) *
      stripFactor s L R (q i).2 ((p (e i)).1, (p i).2)
  have hS := measurable_stripFactor hs hL hR
  have hG : Measurable (Function.uncurry G) := by
    unfold Function.uncurry G stripFactor
    exact Finset.measurable_prod _ fun i _ => by fun_prop
  calc
    _ = ∫⁻ q, ∫⁻ p, G q p ∂Measure.pi (fun _ => ν.prod ν)
          ∂Measure.pi (fun _ => μ.prod μ) := by
      refine lintegral_congr fun q => ?_
      let l i (y : Y) := L ((q i).1, y) * L ((q (e.symm i)).2, y)
      let r i (y : Y) := R ((q i).1, y) * R ((q i).2, y)
      have hl i : Measurable (l i) := by unfold l; fun_prop
      have hr i : Measurable (r i) := by unfold r; fun_prop
      have hsplit (p : Fin a → Y × Y) : G q p =
          ∏ i, (s (q i).1 * s (q i).2) * (l i (p i).1 * r i (p i).2) := by
        unfold G stripFactor
        have hshift := Equiv.prod_comp e (fun i => L ((q (e.symm i)).2, (p i).1))
        have he' (i : Fin a) : e.symm (e i) = i := e.symm_apply_apply i
        simp only [he'] at hshift
        simp only [l, r, Finset.prod_mul_distrib, ← hshift]
        ac_rfl
      simp only [hsplit]
      let f i (p : Y × Y) := (s (q i).1 * s (q i).2) * (l i p.1 * r i p.2)
      have hf i : Measurable (f i) := by unfold f; fun_prop
      change _ = ∫⁻ p, ∏ i, f i (p i) ∂Measure.pi (fun _ => ν.prod ν)
      rw [lintegral_pi_mul _ _ f hf]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold f
      have hm : Measurable (fun p : Y × Y => l i p.1 * r i p.2) :=
        ((hl i).comp measurable_fst).mul ((hr i).comp measurable_snd)
      rw [lintegral_const_mul _ hm, lintegral_prod_mul (hl i).aemeasurable (hr i).aemeasurable]
      simp only [l, r, joining, mul_assoc]
    _ = ∫⁻ p, ∫⁻ q, G q p ∂Measure.pi (fun _ => μ.prod μ)
          ∂Measure.pi (fun _ => ν.prod ν) := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      refine lintegral_congr fun p => ?_
      let f i (q : X × X) := stripFactor s L R q.1 (p i) *
        stripFactor s L R q.2 ((p (e i)).1, (p i).2)
      have hf i : Measurable (f i) := by
        unfold f stripFactor
        fun_prop
      change (∫⁻ q, ∏ i, f i (q i) ∂Measure.pi (fun _ => μ.prod μ)) = _
      rw [lintegral_pi_mul _ _ f hf, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h₁ : Measurable (fun x => stripFactor s L R x (p i)) :=
        hS.comp (measurable_id.prodMk measurable_const)
      have h₂ : Measurable (fun x => stripFactor s L R x ((p (e i)).1, (p i).2)) :=
        hS.comp (measurable_id.prodMk measurable_const)
      exact lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable

private theorem preserve_pair_shift {a : ℕ} (e : Equiv.Perm (Fin a)) :
    MeasurePreserving (fun p : Fin a → Y × Y => fun i => ((p (e i)).1, (p i).2))
      (Measure.pi fun _ => ν.prod ν) (Measure.pi fun _ => ν.prod ν) := by
  let E := MeasurableEquiv.arrowProdEquivProdArrow Y Y (Fin a)
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin a => Y) e.symm
  have hE := measurePreserving_arrowProdEquivProdArrow Y Y (Fin a)
    (fun _ => ν) (fun _ => ν)
  have hF := measurePreserving_piCongrLeft (fun _ : Fin a => ν) e.symm
  have hh := (hE.symm E).comp ((hF.prod (MeasurePreserving.id _)).comp hE)
  convert hh using 1
  funext p i
  have hi (x : Fin a → Y) : F x i = x (e i) := by
    change Equiv.piCongrLeft (fun _ : Fin a => Y) e.symm x i = x (e i)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : Fin a => Y) e.symm x (e i)
  change ((p (e i)).1, (p i).2) = (F (E p).1 i, (E p).2 i)
  rw [hi]
  rfl

/-- Integrate alternating strips, retaining a copy of each seam in the two-strip integral. -/
theorem strip_pair_bound {a : ℕ} (e : Equiv.Perm (Fin a))
    {s : X → ℝ≥0∞} {L R : X × Y → ℝ≥0∞}
    (hs : Measurable s) (hL : Measurable L) (hR : Measurable R) :
    (∫⁻ q : Fin a → X × X, ∏ i,
      s (q i).1 * s (q i).2 * joining ν L (q i).1 (q (e.symm i)).2 *
        joining ν R (q i).1 (q i).2 ∂Measure.pi (fun _ => μ.prod μ)) ≤
    (∫⁻ q : X × X, s q.1 * s q.2 * joining ν L q.1 q.2 * joining ν R q.1 q.2
        ∂μ.prod μ) ^ a := by
  let S (p : Y × Y) := ∫⁻ x, stripFactor s L R x p ∂μ
  let P (p : Fin a → Y × Y) := ∏ i, S (p i)
  let D (p : Fin a → Y × Y) (i : Fin a) := ((p (e i)).1, (p i).2)
  let ρ := Measure.pi fun _ : Fin a => ν.prod ν
  have hS : Measurable S :=
    ((measurable_stripFactor hs hL hR).comp measurable_swap).lintegral_prod_right'
  have hP : Measurable P := Finset.measurable_prod _ fun i _ =>
    hS.comp (measurable_pi_apply i)
  have hD : MeasurePreserving D ρ ρ := preserve_pair_shift ν e
  have h₁ : (∫⁻ p, P p ^ 2 ∂ρ) = (∫⁻ p, S p ^ 2 ∂ν.prod ν) ^ a := by
    simp only [P, ← Finset.prod_pow]
    rw [lintegral_pi_mul _ _ (fun _ p => S p ^ 2) (fun _ => hS.pow_const 2)]
    simp
  have h₂ : (∫⁻ p, P (D p) ^ 2 ∂ρ) = (∫⁻ p, P p ^ 2 ∂ρ) :=
    hD.lintegral_comp (hP.pow_const 2)
  have hc := lintegral_cauchy_schwarz_sq ρ hP (hP.comp hD.measurable)
  simp only [Function.comp_apply] at hc
  rw [h₂, h₁, ← pow_two] at hc
  have hpow := ENNReal.rpow_le_rpow hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [← ENNReal.rpow_two, ← ENNReal.rpow_mul] at hpow
  norm_num at hpow
  have hbase := expanded_stripPairIntegral μ ν (Equiv.refl (Fin 1)) hs hL hR
  simp only [stripPairIntegral, Equiv.refl_apply, Fin.prod_univ_one] at hbase
  have hbase₁ := lintegral_pi_mul (μ.prod μ) 1
    (fun _ (q : X × X) => s q.1 * s q.2 * joining ν L q.1 q.2 * joining ν R q.1 q.2)
    (fun _ => by
      have hJ (K : X × Y → ℝ≥0∞) (hK : Measurable K) :
          Measurable (fun q : X × X => joining ν K q.1 q.2) := by
        unfold joining
        apply Measurable.lintegral_prod_right
        unfold Function.uncurry
        fun_prop
      exact ((hs.comp measurable_fst).mul (hs.comp measurable_snd)).mul
        (hJ L hL) |>.mul (hJ R hR))
  have hbase₂ := lintegral_pi_mul (ν.prod ν) 1 (fun _ p => S p ^ 2)
    (fun _ => hS.pow_const 2)
  simp only [Fin.prod_univ_one] at hbase₁ hbase₂
  change (∫⁻ q : Fin 1 → X × X,
      s (q 0).1 * s (q 0).2 * joining ν L (q 0).1 (q 0).2 * joining ν R (q 0).1 (q 0).2
      ∂Measure.pi fun _ => μ.prod μ) =
    (∫⁻ p : Fin 1 → Y × Y, S (p 0) * S (p 0) ∂Measure.pi fun _ => ν.prod ν) at hbase
  simp_rw [← pow_two] at hbase
  rw [hbase₁, hbase₂] at hbase
  change stripPairIntegral μ ν e s L R ≤ _
  rw [expanded_stripPairIntegral μ ν e hs hL hR, hbase]
  exact hpow

end

end SigmaModel.LocTileProof
