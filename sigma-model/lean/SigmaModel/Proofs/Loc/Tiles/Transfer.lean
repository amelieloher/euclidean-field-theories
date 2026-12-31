module

public import SigmaModel.Proofs.Loc.Tiles.StripCoordinates
public import SigmaModel.Proofs.Loc.Tiles.StripIntegral
public import SigmaModel.Proofs.Loc.Tiles.Torus
import SigmaModel.Proofs.Bg.Sphere.Group.GaussianKernel

/-! The two strip comparisons for `LocTileMoment` (L3231–L3234).
The joining sources follow sigma-model's
`SigmaModel/Proofs/Bg/Oper/Reflection/Torus.lean`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LocTileProof

variable {a b k w n : ℕ} [NeZero a] [NeZero b] [NeZero w]

private abbrev SeamSpace (w n : ℕ) [NeZero w] := EuclideanSpace ℝ (ZMod w × Fin n)

private noncomputable def seamSource (β : ℝ) (j : Fin (k + 1))
    (x : Strip k w n) : SeamSpace w n :=
  WithLp.toLp 2 fun z => Real.sqrt β * (x (j, z.1) : Amb n).ofLp z.2

private theorem continuous_seamSource (β : ℝ) (j : Fin (k + 1)) :
    Continuous (seamSource (n := n) (w := w) β j) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun z => ?_)
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ z.2).comp
    (continuous_subtype_val.comp (continuous_apply (j, z.1))))

private theorem seamSource_dist {β : ℝ} (hβ : 0 ≤ β) (j : Fin (k + 1))
    (x y : Strip k w n) :
    ‖seamSource β j x - seamSource β j y‖ ^ 2 / 2 = stripSeam β j x y := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [stripSeam, seamSource, Fintype.sum_prod_type, WithLp.ofLp_sub,
    Pi.sub_apply]
  have hh (v : ZMod w) :
      (∑ l, (Real.sqrt β * (x (j, v) : Amb n).ofLp l -
        Real.sqrt β * (y (j, v) : Amb n).ofLp l) ^ 2) =
        β * ‖(x (j, v) : Amb n) - y (j, v)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    calc
      _ = Real.sqrt β ^ 2 *
          ((x (j, v) : Amb n).ofLp l - (y (j, v) : Amb n).ofLp l) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hβ]
  simp_rw [hh, ← Finset.mul_sum]
  ring

private noncomputable def seamFactor (β : ℝ) (j : Fin (k + 1))
    (p : Strip k w n × SeamSpace w n) : ℝ≥0∞ :=
  let B := seamSource β j p.1
  ENNReal.ofReal (Real.exp (-‖B‖ ^ 2 / 2) * Bg.gaussianSeamFactor B p.2)

private theorem measurable_seamFactor (β : ℝ) (j : Fin (k + 1)) :
    Measurable (seamFactor (n := n) (w := w) β j) := by
  have hB := (continuous_seamSource (n := n) (w := w) β j).measurable
  unfold seamFactor Bg.gaussianSeamFactor
  fun_prop

private theorem joining_seamFactor (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin (k + 1)) (x y : Strip k w n) :
    joining (stdGaussian (SeamSpace w n)) (seamFactor β j) x y =
      ENNReal.ofReal (Real.exp (-stripSeam β j x y)) := by
  let _ := isProbabilityMeasure_sphUnif hn
  let μ : Measure (Strip k w n) := Measure.pi fun _ => sphUnif n
  obtain ⟨hi, he⟩ := (Bg.GaussianJoiningKernel.proof μ (seamSource β j)
    (continuous_seamSource β j).measurable).1 x y
  have hpos (B ξ : SeamSpace w n) :
      0 ≤ Real.exp (-‖B‖ ^ 2 / 2) * Bg.gaussianSeamFactor B ξ := by
    unfold Bg.gaussianSeamFactor
    positivity
  unfold joining seamFactor
  simp_rw [← ENNReal.ofReal_mul (hpos _ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z =>
    mul_nonneg (hpos _ z) (hpos _ z)), he]
  rw [neg_div, seamSource_dist hβ]

private noncomputable def stripWeight (β : ℝ) (g : Strip k w n → ℝ≥0∞)
    (x : Strip k w n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-stripInterior β x)) * g x

private theorem measurable_stripWeight (β : ℝ) {g : Strip k w n → ℝ≥0∞}
    (hg : Measurable g) : Measurable (stripWeight β g) := by
  unfold stripWeight stripInterior
  fun_prop

private theorem strip_weight_product (β : ℝ) (g : Strip k w n → ℝ≥0∞)
    (q : Config (Site (2 * a * (k + 1)) w) n) :
    let r := stripPair q
    let e := Equiv.addRight (1 : Fin a)
    ENNReal.ofReal (Real.exp (-torusEnergy β q)) * (∏ i, g (r i).1 * g (r i).2) =
      ∏ i, (stripWeight β g (r i).1 * stripWeight β g (r i).2 *
        ENNReal.ofReal (Real.exp (-stripSeam β 0 (r i).1 (r (e.symm i)).2)) *
        ENNReal.ofReal (Real.exp (-stripSeam β (Fin.last k) (r i).1 (r i).2))) := by
  let r := stripPair q
  let e := Equiv.addRight (1 : Fin a)
  change _ = ∏ i, (stripWeight β g (r i).1 * stripWeight β g (r i).2 *
    ENNReal.ofReal (Real.exp (-stripSeam β 0 (r i).1 (r (e.symm i)).2)) *
    ENNReal.ofReal (Real.exp (-stripSeam β (Fin.last k) (r i).1 (r i).2)))
  rw [energy_stripPair]
  rw [← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  simp only [neg_add, Real.exp_add, stripWeight]
  simp_rw [mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hshift := Equiv.prod_comp e (fun i =>
    ENNReal.ofReal (Real.exp (-stripSeam β 0 (r i).1 (r (e.symm i)).2)))
  simp only [e.symm_apply_apply] at hshift
  simp only [Finset.prod_mul_distrib]
  change (∏ i, ENNReal.ofReal (Real.exp (-stripSeam β 0 (r (i + 1)).1 (r i).2))) = _
    at hshift
  rw [hshift]
  dsimp only [r]
  generalize (∏ i, g (stripPair q i).1) = A
  generalize (∏ i, g (stripPair q i).2) = B
  generalize (∏ i, ENNReal.ofReal (Real.exp (-stripInterior β (stripPair q i).1))) = C
  generalize (∏ i, ENNReal.ofReal (Real.exp (-stripInterior β (stripPair q i).2))) = D
  generalize (∏ i, ENNReal.ofReal
    (Real.exp (-stripSeam β (Fin.last k) (stripPair q i).1 (stripPair q i).2))) = R
  generalize (∏ i, ENNReal.ofReal
    (Real.exp (-stripSeam β 0 (stripPair q i).1 (stripPair q (e.symm i)).2))) = L
  ac_rfl

private theorem strip_numerator_eq (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β)
    {g : Strip k w n → ℝ≥0∞} (hg : Measurable g) :
    let e := Equiv.addRight (1 : Fin a)
    let μ := productUnif (Fin (k + 1) × ZMod w) n
    let ν := stdGaussian (SeamSpace w n)
    let s := stripWeight β g
    let L := seamFactor β (0 : Fin (k + 1))
    let R := seamFactor β (Fin.last k)
    torusNumerator β (fun q => ∏ i : Fin a, g (stripPair q i).1 * g (stripPair q i).2) =
      ∫⁻ q : Fin a → Strip k w n × Strip k w n, ∏ i,
        s (q i).1 * s (q i).2 * joining ν L (q i).1 (q (e.symm i)).2 *
          joining ν R (q i).1 (q i).2 ∂Measure.pi (fun _ => μ.prod μ) := by
  let e := Equiv.addRight (1 : Fin a)
  let μ := productUnif (Fin (k + 1) × ZMod w) n
  let s := stripWeight β g
  let f (q : Fin a → Strip k w n × Strip k w n) := ∏ i,
    s (q i).1 * s (q i).2 * ENNReal.ofReal (Real.exp (-stripSeam β 0 (q i).1 (q (e.symm i)).2)) *
      ENNReal.ofReal (Real.exp (-stripSeam β (Fin.last k) (q i).1 (q i).2))
  have hs := measurable_stripWeight β hg
  have hf : Measurable f := by
    unfold f stripSeam
    exact Finset.measurable_prod _ fun i _ => by fun_prop
  dsimp only
  simp_rw [joining_seamFactor hn hβ]
  unfold torusNumerator
  change _ = ∫⁻ q, f q ∂Measure.pi fun _ => μ.prod μ
  rw [← (preserve_stripPair hn).lintegral_comp hf]
  exact lintegral_congr (strip_weight_product β g)

@[expose] noncomputable def mirrorNumerator (β : ℝ) (a b W : ℕ) [NeZero a] [NeZero b] [NeZero W]
    (F : LocTileTest W n) : ℝ≥0∞ :=
  torusNumerator β (fun q : Config (Site (2 * a * W) (2 * b * W)) n =>
    ∏ z : Site (2 * a) (2 * b), ENNReal.ofReal (F (locMirrorTile W 0 z q)))

private theorem first_strip_bound (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β)
    {F : LocTileTest (k + 1) n} (hF : Measurable F) :
    mirrorNumerator β a b (k + 1) F ≤ (mirrorNumerator β 1 b (k + 1) F) ^ a := by
  let w := 2 * b * (k + 1)
  let _ : NeZero w := by dsimp [w]; infer_instance
  let _ := isProbabilityMeasure_sphUnif hn
  let μ := productUnif (Fin (k + 1) × ZMod w) n
  let _ : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  let ν := stdGaussian (SeamSpace w n)
  let g := stripInsertion (b := b) F
  let s := stripWeight β g
  let L := seamFactor (n := n) (w := w) β (0 : Fin (k + 1))
  let R := seamFactor (n := n) (w := w) β (Fin.last k)
  have hg : Measurable g := measurable_stripInsertion hF
  have hm (a' : ℕ) [NeZero a'] :
      mirrorNumerator β a' b (k + 1) F =
        torusNumerator β (fun q : Config (Site (2 * a' * (k + 1)) w) n =>
          ∏ i : Fin a', g (stripPair q i).1 * g (stripPair q i).2) := by
    unfold mirrorNumerator
    congr 1
    funext q
    exact mirror_product_stripPair F q
  rw [hm a, hm 1, strip_numerator_eq hn hβ hg, strip_numerator_eq hn hβ hg]
  have h := strip_pair_bound μ ν (Equiv.addRight (1 : Fin a))
    (measurable_stripWeight β hg) (measurable_seamFactor β 0) (measurable_seamFactor β (Fin.last k))
  refine h.trans_eq ?_
  congr 1
  let f (q : Strip k w n × Strip k w n) :=
    s q.1 * s q.2 * joining ν L q.1 q.2 * joining ν R q.1 q.2
  have h₁ (i : Fin 1) : (Equiv.addRight (1 : Fin 1)).symm i = i := Subsingleton.elim _ _
  simp only [h₁, Fin.prod_univ_one]
  have hu := measurePreserving_piUnique (fun _ : Fin 1 => μ.prod μ)
  exact hu.lintegral_map_equiv f _


private def swapTest {W : ℕ} (F : LocTileTest W n) : LocTileTest W n :=
  fun q => F (fun i => q (i.2, i.1))

private theorem mirrorNumerator_swap (hn : 0 < n) (β : ℝ) (W : ℕ) [NeZero W]
    {F : LocTileTest W n} (hF : Measurable F) :
    mirrorNumerator β a b W F = mirrorNumerator β b a W (swapTest F) := by
  let t := 2 * a * W
  let w := 2 * b * W
  let _ : NeZero t := by dsimp [t]; infer_instance
  let _ : NeZero w := by dsimp [w]; infer_instance
  let _ := isProbabilityMeasure_sphUnif hn
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site w t => Sph n)
    (Equiv.prodComm (ZMod t) (ZMod w))
  have hE := measurePreserving_piCongrLeft (fun _ : Site w t => sphUnif n)
    (Equiv.prodComm (ZMod t) (ZMod w))
  have hEf (q : Config (Site t w) n) (x : Site w t) : E q x = q (x.2, x.1) :=
    Equiv.piCongrLeft_apply_apply (fun _ : Site w t => Sph n) _ q (x.2, x.1)
  have hen (q : Config (Site t w) n) : torusEnergy β (E q) = torusEnergy β q := by
    simp only [torusEnergy, energyOn, bondsMeeting_univ, Fin.sum_univ_two]
    rw [add_comm]
    congr 1
    · exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨x, y⟩ => by
        simp [bondEnergy, step, hEf]
    · exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨x, y⟩ => by
        simp [bondEnergy, step, hEf]
  let H (q : Config (Site w t) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q)) *
    ∏ z : Site (2 * b) (2 * a), ENNReal.ofReal (swapTest F (locMirrorTile W 0 z q))
  have hm : Measurable H := (measurable_weight β).mul
    (Finset.measurable_prod _ fun z _ => (hF.comp
      ((Measurable.of_eval fun i => measurable_pi_apply (i.2, i.1)).comp
        (measurable_mirrorTile 0 z))).ennreal_ofReal)
  unfold mirrorNumerator torusNumerator
  change _ = ∫⁻ q, H q ∂Measure.pi fun _ => sphUnif n
  rw [← hE.lintegral_comp hm]
  refine lintegral_congr fun q => ?_
  unfold H
  rw [hen]
  congr 1
  refine Fintype.prod_equiv (Equiv.prodComm (ZMod (2 * a)) (ZMod (2 * b))) _ _ fun z => ?_
  apply congrArg ENNReal.ofReal
  apply congrArg F
  funext j
  simp only [locMirrorTile, locTileView]
  change _ = E q _
  rw [hEf]
  simp

/-- The unnormalized disseminated integral is bounded by the four-tile integral to power `a*b`. -/
theorem mirror_numerator_bound (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) (W : ℕ) [NeZero W]
    {F : LocTileTest W n} (hF : Measurable F) :
    mirrorNumerator β a b W F ≤ (mirrorNumerator β 1 1 W F) ^ (a * b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne W)
  have hS : Measurable (swapTest F) :=
    hF.comp (Measurable.of_eval fun i => measurable_pi_apply (i.2, i.1))
  have hA := first_strip_bound (a := a) (b := b) hn hβ hF
  have hB := first_strip_bound (a := b) (b := 1) hn hβ hS
  rw [← mirrorNumerator_swap (a := 1) (b := b) hn β _ hF,
    ← mirrorNumerator_swap (a := 1) (b := 1) hn β _ hF] at hB
  exact hA.trans (by simpa only [← pow_mul, Nat.mul_comm b a] using pow_le_pow_left' hB a)

end SigmaModel.LocTileProof
