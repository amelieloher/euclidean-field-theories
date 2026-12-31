module

public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Cutting bonds in a large torus keeps the diagonal quadratic term of the
zero-boundary box. This is the comparison used at paper lines 2888 and 2898. -/

open Classical Finset MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

private def boxReduction (N : ℕ) (x : Site) : TorusSite N := fun k => (x k : ZMod N)

private theorem boxReduction_add_unit (N : ℕ) (x : Site) (k : Fin 4) :
    boxReduction N (x + unitVec k) = boxReduction N x + unitSite k := by
  ext i
  simp only [boxReduction, Pi.add_apply, Int.cast_add, unitVec, unitSite]
  congr 1
  by_cases hi : i = k
  · subst i
    simp
  · simp [Pi.single_eq_of_ne hi]

private theorem boxReduction_injective (N r : ℕ) (hN : 2 * r < N) :
    Function.Injective (fun x : box r => boxReduction N x) := by
  intro x y he
  apply Subtype.ext
  funext k
  have hx := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp x.property) k)
  have hy := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp y.property) k)
  have hxy : (x.val k : ZMod N) = (y.val k : ZMod N) := congrFun he k
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hxy
  have hrN : 2 * (r : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hlt : |y.val k - x.val k| < (N : ℤ) := by rw [abs_lt]; omega
  have hdvd' : (N : ℤ) ∣ |y.val k - x.val k| := by rw [Int.abs_eq_natAbs]; exact Int.dvd_natAbs.2 hdvd
  by_contra hne
  have hpos : 0 < |y.val k - x.val k| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  exact (not_le_of_gt hlt) (Int.le_of_dvd hpos hdvd')

private noncomputable def onSite (mass g u : ℝ) : ℝ := (4 + mass / 2) * u ^ 2 + g / 4 * u ^ 4

private theorem box_next_sq (U : Finset Site) (φ : Field) (hφ : ∀ x ∉ U, φ x = 0) (k : Fin 4) :
    (∑ x ∈ U, φ (x + unitVec k) ^ 2) =
      ∑ x ∈ U, if x - unitVec k ∈ U then φ x ^ 2 else 0 := by
  rw [← sum_filter]
  have he (x : Site) : φ (x + unitVec k) ^ 2 =
      if x + unitVec k ∈ U then φ (x + unitVec k) ^ 2 else 0 := by
    split_ifs with h
    · rfl
    · rw [hφ _ h, zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∑ x ∈ U.filter (fun x => x + unitVec k ∈ U), φ (x + unitVec k) ^ 2 := by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => he x
    _ = _ := ?_
  refine sum_bij' (fun x _ => x + unitVec k) (fun x _ => x - unitVec k) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.2, by simpa only [add_sub_cancel_right] using hx.1⟩
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.2, by simpa only [sub_add_cancel] using hx.1⟩
  · exact fun x _ => add_sub_cancel_right x _
  · exact fun x _ => sub_add_cancel x _
  · exact fun _ _ => rfl

private theorem localEnergy_zero_expansion (U : Finset Site) (φ : Field) (hφ : ∀ x ∉ U, φ x = 0)
    (mass g : ℝ) :
    localEnergy g mass 0 U φ =
      (∑ x ∈ U, onSite mass g (φ x)) - ∑ k, ∑ x ∈ U, φ x * φ (x + unitVec k) := by
  have hlocal (x : Site) (k : Fin 4) :
      latticeGrad k φ x ^ 2 / 2 +
          (if x - unitVec k ∈ U then 0 else latticeGrad k φ (x - unitVec k) ^ 2 / 2) =
        φ x ^ 2 - φ x * φ (x + unitVec k) +
          (φ (x + unitVec k) ^ 2 - (if x - unitVec k ∈ U then φ x ^ 2 else 0)) / 2 := by
    by_cases h : x - unitVec k ∈ U
    · simp only [h, ite_true, latticeGrad, add_zero]
      ring
    · simp only [h, ite_false, latticeGrad, sub_add_cancel, hφ _ h, sub_zero]
      ring
  have herr :
      ∑ x ∈ U, ∑ k, (φ (x + unitVec k) ^ 2 - (if x - unitVec k ∈ U then φ x ^ 2 else 0)) / 2 = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [← sum_div, sum_sub_distrib, box_next_sq U φ hφ, sub_self, zero_div]
  simp only [localEnergy, hlocal, zero_mul, sub_zero, sum_add_distrib, sum_sub_distrib,
    onSite, add_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sum_comm (s := U) (t := univ) (f := fun x k => φ x * φ (x + unitVec k)), herr]
  ring

private theorem torusEnergy_expansion (N : ℕ) [NeZero N] (g mass : ℝ)
    (bond : TorusSite N → Fin 4 → ℝ) (φ : TorusField N) :
    dataTorusEnergy N g ⟨fun _ => mass, 0, bond⟩ φ =
      (∑ x, onSite mass g (φ x)) - ∑ k, ∑ x, bond x k * φ x * φ (x + unitSite k) := by
  have hshift (k : Fin 4) :
      (∑ x, φ (x + unitSite k) ^ 2) = ∑ x, φ x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (unitSite k)) (fun x => φ x ^ 2)
  have hquad :
      (∑ x, ∑ k, (φ (x + unitSite k) ^ 2 + φ x ^ 2) / 2) = ∑ x, 4 * φ x ^ 2 := by
    rw [sum_comm]
    simp only [← sum_div, sum_add_distrib, hshift, add_self_div_two, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_sum]
  simp only [dataTorusEnergy, Pi.zero_apply, zero_mul, sub_zero, sum_add_distrib,
    sum_sub_distrib, onSite, add_mul]
  rw [hquad, sum_comm (f := fun x k => bond x k * φ x * φ (x + unitSite k))]
  ring

private def boxBond (N r : ℕ) (z : TorusSite N) (k : Fin 4) : ℝ :=
  if ∃ x ∈ box r, boxReduction N x = z ∧ x + unitVec k ∈ box r then 1 else 0

private theorem cutTorus_energy (N r : ℕ) [NeZero N] (hN : 2 * r < N) (mass g : ℝ)
    (φ : TorusField N) :
    dataTorusEnergy N g ⟨fun _ => mass, 0, boxBond N r⟩ φ =
      zeroBoxEnergy g mass 0 r (fun x => φ (boxReduction N x)) +
        ∑ z ∈ univ \ (box r).image (boxReduction N), onSite mass g (φ z) := by
  let U := box r
  let ψ := glue U (fun x => φ (boxReduction N x)) 0
  have hz (x : Site) (hx : x ∉ U) : ψ x = 0 := by simp only [ψ, glue, dite_eq_right hx, Pi.zero_apply]
  have hx' (x : Site) (hx : x ∈ U) : ψ x = φ (boxReduction N x) := by
    simp only [ψ, glue, dite_eq_left hx]
  have hinj : Set.InjOn (boxReduction N) U :=
    fun x hx y hy he => congrArg Subtype.val (boxReduction_injective N r hN (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)
  have hsite :
      (∑ z, onSite mass g (φ z)) =
        (∑ x ∈ U, onSite mass g (ψ x)) +
          ∑ z ∈ univ \ U.image (boxReduction N), onSite mass g (φ z) := by
    rw [← sum_sdiff (subset_univ (U.image (boxReduction N))), add_comm]
    congr 1
    rw [sum_image hinj]
    exact sum_congr rfl fun x hx => congrArg (onSite mass g) (hx' x hx).symm
  have hbond (k : Fin 4) :
      (∑ z, boxBond N r z k * φ z * φ (z + unitSite k)) =
        ∑ x ∈ U, ψ x * ψ (x + unitVec k) := by
    let V := U.filter fun x => x + unitVec k ∈ U
    have himage (z : TorusSite N) :
        (∃ x ∈ box r, boxReduction N x = z ∧ x + unitVec k ∈ box r) ↔ z ∈ V.image (boxReduction N) := by
      simp only [V, U, mem_image, mem_filter]
      constructor
      · rintro ⟨x, hx, he, hj⟩
        exact ⟨x, ⟨hx, hj⟩, he⟩
      · rintro ⟨x, ⟨hx, hj⟩, he⟩
        exact ⟨x, hx, he, hj⟩
    have hr (z : TorusSite N) : boxBond N r z k * φ z * φ (z + unitSite k) =
        if z ∈ V.image (boxReduction N) then φ z * φ (z + unitSite k) else 0 := by
      by_cases h : z ∈ V.image (boxReduction N)
      · simp only [boxBond, ite_eq_left ((himage z).2 h), ite_eq_left h, one_mul]
      · simp only [boxBond, ite_eq_right (mt (himage z).1 h), ite_eq_right h, zero_mul]
    have hl (x : Site) :
        ψ x * ψ (x + unitVec k) =
          if x + unitVec k ∈ U then ψ x * ψ (x + unitVec k) else 0 := by
      split_ifs with h
      · rfl
      · rw [hz _ h, mul_zero]
    let S := V.image (boxReduction N)
    have hright : (∑ x ∈ U, ψ x * ψ (x + unitVec k)) = ∑ x ∈ V, ψ x * ψ (x + unitVec k) := by
      dsimp only [V]
      rw [sum_filter]
      exact sum_congr rfl fun x _ => hl x
    have hleft : (∑ z, boxBond N r z k * φ z * φ (z + unitSite k)) =
        ∑ z ∈ S, φ z * φ (z + unitSite k) := by
      rw [← filter_univ_mem S, sum_filter]
      exact sum_congr rfl fun z _ => hr z
    rw [hleft, hright]
    change (∑ z ∈ V.image (boxReduction N), φ z * φ (z + unitSite k)) = ∑ x ∈ V, ψ x * ψ (x + unitVec k)
    rw [sum_image (hinj.mono (filter_subset _ _))]
    apply sum_congr rfl
    intro x hx
    rw [mem_filter] at hx
    rw [hx' x hx.1, hx' _ hx.2, boxReduction_add_unit]
  rw [torusEnergy_expansion, hsite]
  change _ = localEnergy g mass 0 U ψ + _
  rw [localEnergy_zero_expansion U ψ hz]
  simp only [hbond]
  ring

private theorem cutTorus_marginal (N r : ℕ) [NeZero N] (hN : 2 * r < N) (mass g : ℝ)
    (hd : DataGibbsIsProbability.Stmt) (hg : 0 < g) (hp : PressureLimit.Stmt)
    (F : (box r → ℝ) → ℝ) :
    (∫ φ, F (fun x => φ (boxReduction N x)) ∂dataTorusGibbs N g ⟨fun _ => mass, 0, boxBond N r⟩) =
      (∫ z, F z ∂(volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g mass 0 r z)) := by
  let inside (z : TorusSite N) := z ∈ (box r).image (boxReduction N)
  let : Fintype {z : TorusSite N // inside z} := Subtype.fintype inside
  let : Fintype {z : TorusSite N // ¬ inside z} := Subtype.fintype (fun z => ¬ inside z)
  let Y := {z : TorusSite N // ¬ inside z} → ℝ
  let eidx : (box r) ≃ {z : TorusSite N // inside z} := Equiv.ofBijective
    (fun x => ⟨boxReduction N x, mem_image_of_mem _ x.property⟩)
    ⟨fun _ _ h => boxReduction_injective N r hN (congrArg Subtype.val h),
     fun z => by
       obtain ⟨x, hx, he⟩ := mem_image.mp z.property
       exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
  let ein := MeasurableEquiv.piCongrLeft (fun _ : box r => ℝ) eidx.symm
  let es := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusSite N => ℝ) inside
  let e : TorusField N ≃ᵐ ((box r → ℝ) × Y) :=
    es.trans (ein.prodCongr (MeasurableEquiv.refl Y))
  have hpres : MeasurePreserving e volume
      ((volume : Measure (box r → ℝ)).prod (volume : Measure Y)) := by
    have hs : MeasurePreserving es volume
        ((volume : Measure ({z : TorusSite N // inside z} → ℝ)).prod (volume : Measure Y)) :=
      by simpa only [Y, volume_pi] using
        (measurePreserving_piEquivPiSubtypeProd (α := fun _ : TorusSite N => ℝ)
          (fun _ => (volume : Measure ℝ)) inside)
    have hi : MeasurePreserving ein volume volume := volume_measurePreserving_piCongrLeft _ _
    exact (hi.prod (MeasurePreserving.id (volume : Measure Y))).comp hs
  have he1 (φ : TorusField N) (x : box r) : (e φ).1 x = φ (boxReduction N x) := by
    change ein (es φ).1 x = _
    simp only [ein, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  have he2 (φ : TorusField N) (z : {z : TorusSite N // ¬ inside z}) : (e φ).2 z = φ z := rfl
  let W := dataTorusEnergy N g ⟨fun _ => mass, 0, boxBond N r⟩
  let V := zeroBoxEnergy g mass 0 r
  let U (η : Y) := ∑ z : {z : TorusSite N // ¬ inside z}, onSite mass g (η z)
  have he (φ : TorusField N) : W φ = V (e φ).1 + U (e φ).2 := by
    dsimp only [W]
    rw [cutTorus_energy N r hN, show (fun x : box r => φ (boxReduction N x)) = (e φ).1 from (funext (he1 φ)).symm]
    congr 1
    simp only [U, he2]
    apply Finset.sum_bij (fun z hz => (⟨z, (mem_sdiff.mp hz).2⟩ : {z : TorusSite N // ¬ inside z}))
    · exact fun _ _ => mem_univ _
    · exact fun _ _ _ _ h => congrArg Subtype.val h
    · exact fun y _ => ⟨y.val, mem_sdiff.mpr ⟨mem_univ _, y.property⟩, rfl⟩
    · exact fun _ _ => rfl
  have hsplit (f : (box r → ℝ) → ℝ) :
      ∫ φ, Real.exp (-W φ) * f (fun x => φ (boxReduction N x)) =
        (∫ z, Real.exp (-V z) * f z) * ∫ η, Real.exp (-U η) := by
    calc
      _ = ∫ φ, (Real.exp (-V (e φ).1) * f (e φ).1) * Real.exp (-U (e φ).2) := by
        apply integral_congr_ae
        exact ae_of_all _ fun φ => by
          dsimp only
          rw [he, neg_add, Real.exp_add, ← funext (he1 φ)]
          ring
      _ = _ := (hpres.integral_comp' (fun z => (Real.exp (-V z.1) * f z.1) * Real.exp (-U z.2))).trans
        (integral_prod_mul (fun z => Real.exp (-V z) * f z) (fun η => Real.exp (-U η)))
  have hZ : ∫ φ, Real.exp (-W φ) = (∫ z, Real.exp (-V z)) * ∫ η, Real.exp (-U η) := by
    simpa only [mul_one] using hsplit (fun _ => 1)
  have hprob := ((hd g hg).2.1 N ⟨fun _ => mass, 0, boxBond N r⟩).1
  have hW : ∫ φ, Real.exp (-W φ) ≠ 0 := by
    intro hz
    change IsProbabilityMeasure ((volume : Measure (TorusField N)).tilted (fun φ => -W φ)) at hprob
    have heq : (volume : Measure (TorusField N)).tilted (fun φ => -W φ) = 0 := by
      simp only [Measure.tilted, hz, div_zero, ENNReal.ofReal_zero]
      exact withDensity_zero
    rw [heq] at hprob
    exact zero_ne_one (hprob.measure_univ)
  have hU : ∫ η, Real.exp (-U η) ≠ 0 := (mul_ne_zero_iff.mp (hZ ▸ hW)).2
  have hV : 0 < ∫ z, Real.exp (-V z) := ((hp g hg mass 0).2.1 r).2
  change (∫ φ, F (fun x => φ (boxReduction N x)) ∂(volume : Measure (TorusField N)).tilted (fun φ => -W φ)) = _
  rw [integral_tilted, integral_tilted]
  change (∫ φ, Real.exp (-W φ) / (∫ x, Real.exp (-W x)) * F (fun x => φ (boxReduction N x))) =
    (∫ z, Real.exp (-V z) / (∫ x, Real.exp (-V x)) * F z)
  simp_rw [div_eq_mul_inv, mul_right_comm _ (_ : ℝ)⁻¹ (F _)]
  rw [integral_mul_const, integral_mul_const, hsplit F, hZ, mul_inv]
  field_simp [hU, hV.ne']

private theorem zeroBox_mean (g mass : ℝ) (r : ℕ) (hp : PressureLimit.Stmt) (hg : 0 < g)
    (x y : box r) :
    (∫ φ, φ x * φ y ∂boxGibbs g mass r) =
      ∫ z, z x * z y ∂(volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g mass 0 r z) := by
  let V := zeroBoxEnergy g mass 0 r
  let w (z : box r → ℝ) := ENNReal.ofReal (Real.exp (-V z))
  have hz := (hp g hg mass 0).2.1 r
  have hw : AEMeasurable w := ENNReal.measurable_ofReal.comp_aemeasurable hz.1.aemeasurable
  change (∫ φ, φ x * φ y ∂(∫⁻ z, w z)⁻¹ • (volume.withDensity w).map (fun z => glue (box r) z 0)) = _
  rw [integral_smul_measure, integral_map (measurable_glue (box r) 0).aemeasurable (by fun_prop)]
  simp only [glue, dite_eq_left x.property, dite_eq_left y.property]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_tilted]
  have hZ := ofReal_integral_eq_lintegral_ofReal hz.1 (ae_of_all _ fun z => (Real.exp_pos (-V z)).le)
  change ENNReal.ofReal (∫ z, Real.exp (-V z)) = ∫⁻ z, w z at hZ
  rw [← hZ, ENNReal.toReal_inv, ENNReal.toReal_ofReal hz.2.le]
  simp only [w, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, div_eq_mul_inv]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

/-- Zero-exterior box correlations are bounded by the correlations on every
torus large enough to contain that box at the same mass. -/
public theorem critical_box_le_torus {N r : ℕ} [NeZero N] (hN : 2 * r < N)
    (hd : DataGibbsIsProbability.Stmt) (hp : PressureLimit.Stmt) (hGKS : GriffithsGinibre.Stmt)
    {g : ℝ} (hg : 0 < g) (mass : ℝ) (x y : box r) :
    (∫ φ, φ x * φ y ∂boxGibbs g mass r) ≤
      ∫ φ, periodize N φ x * periodize N φ y ∂torusGibbs N mass g := by
  change _ ≤ ∫ φ, φ (boxReduction N x) * φ (boxReduction N y) ∂torusGibbs N mass g
  let D : SiteData (TorusSite N) := ⟨fun _ => mass, 0, boxBond N r⟩
  have hm := ((hGKS g hg).1 N D (SiteData.uniform mass 0) 2 ![boxReduction N x, boxReduction N y]
    (fun _ => le_rfl) (fun z k => by dsimp only [D, boxBond]; split_ifs <;> norm_num)).2.1
    (fun _ => rfl) (fun _ => le_rfl) (fun z k => by
      change boxBond N r z k ≤ 1
      unfold boxBond
      split_ifs <;> norm_num)
  have hb : dataTorusGibbs N g (SiteData.uniform mass 0) = torusGibbs N mass g := by
    rw [← torusGibbsField_zero]
    simp only [dataTorusGibbs, torusGibbsField, dataTorusEnergy_uniform]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hb] at hm
  rw [zeroBox_mean g mass r hp hg x y,
    ← cutTorus_marginal N r hN mass g hd hg hp (fun z => z x * z y)]
  exact hm

/-- Comparison of any partial box susceptibility with the full torus sum. -/
public theorem critical_box_sum_le_torus {N r : ℕ} [NeZero N] (hN : 2 * r < N)
    (hd : DataGibbsIsProbability.Stmt) (hp : PressureLimit.Stmt) (hGKS : GriffithsGinibre.Stmt)
    {g : ℝ} (hg : 0 < g) (mass : ℝ) (s : Finset Site) (hs : s ⊆ box r) :
    (∑ x ∈ s, ∫ φ, φ 0 * φ x ∂boxGibbs g mass r) ≤
      ∑ z, ∫ φ, φ 0 * φ z ∂torusGibbs N mass g := by
  have h0 : (0 : Site) ∈ box r := by
    rw [box, Fintype.mem_piFinset]
    intro i
    exact mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg r), Int.natCast_nonneg r⟩
  have hred0 : boxReduction N 0 = 0 := by ext i; simp [boxReduction]
  let G (z : TorusSite N) := ∫ φ, φ 0 * φ z ∂torusGibbs N mass g
  have hG (z : TorusSite N) : 0 ≤ G z := by
    have hh := ((hGKS g hg).1 N (SiteData.uniform mass 0) (SiteData.uniform mass 0)
      2 ![0, z] (fun _ => le_rfl) (fun _ _ => zero_le_one)).1
    have hbridge : dataTorusGibbs N g (SiteData.uniform mass 0) = torusGibbs N mass g := by
      rw [← torusGibbsField_zero]
      simp only [dataTorusGibbs, torusGibbsField, dataTorusEnergy_uniform]
    simpa only [G, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hbridge] using hh
  calc
    _ ≤ ∑ x ∈ s, G (boxReduction N x) := sum_le_sum fun x hx => by
      have hh := critical_box_le_torus hN hd hp hGKS hg mass ⟨0, h0⟩ ⟨x, hs hx⟩
      change _ ≤ ∫ φ, φ (boxReduction N 0) * φ (boxReduction N x) ∂torusGibbs N mass g at hh
      simpa only [hred0] using hh
    _ = ∑ z ∈ s.image (boxReduction N), G z := by
      rw [sum_image]
      intro x hx y hy he
      exact congrArg Subtype.val
        (boxReduction_injective N r hN (a₁ := ⟨x, hs hx⟩) (a₂ := ⟨y, hs hy⟩) he)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hG z

end Phi44.Proofs
