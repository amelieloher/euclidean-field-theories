module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar

/-!
# Angle integrals of labelled products

Gaussian integration by parts removes a labelled factor at L4040–4042.
The finite index set keeps repeated occurrences of one coordinate distinct.
-/

public section

open MeasureTheory Finset Matrix Set
open scoped Matrix

namespace SigmaModel.Bg.Homotopy

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq α]

@[expose] noncomputable def labelledProduct (a : α → ι ⊕ κ) (s : Finset α) (w : κ → ℝ)
    (x : ι → ℝ) : ℝ := ∏ l ∈ s, Sum.elim x w (a l)

@[expose] noncomputable def productMean (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (a : α → ι ⊕ κ) (s : Finset α) (h : ℝ → ℝ) (z : ι → ℝ) (w : κ → ℝ) : ℝ :=
  ∫ θ in Ioc 0 (Real.pi / 2), h θ *
    angleMean P (B *ᵥ w) z (labelledProduct a s w) θ

@[expose] noncomputable def productMoment (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (a : α → ι ⊕ κ) (s : Finset α) (h : ℝ → ℝ) (i : ι) (z : ι → ℝ) (w : κ → ℝ) : ℝ :=
  ∫ θ in Ioc 0 (Real.pi / 2), h θ *
    angleMoment P (B *ᵥ w) z (labelledProduct a s w) i θ

omit [DecidableEq ι] [Fintype κ] in
private theorem jets_labelledFactor (w : κ → ℝ) (b : ι ⊕ κ) :
    HasPolynomialJets (fun x => Sum.elim x w b) := by
  cases b with
  | inl i => exact jets_proj i
  | inr k => exact jets_const (w k)

omit [DecidableEq ι] [Fintype κ] in
theorem jets_labelledProduct (a : α → ι ⊕ κ) (s : Finset α) (w : κ → ℝ) :
    HasPolynomialJets (labelledProduct a s w) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : labelledProduct a ∅ w = fun _ => 1 := by ext x; simp [labelledProduct]
    rw [h]
    exact jets_const 1
  | insert b s hb ih =>
    have h : labelledProduct a (insert b s) w =
        (fun x => Sum.elim x w (a b)) * labelledProduct a s w := by
      funext x
      simp [labelledProduct, prod_insert hb]
    rw [h]
    exact jets_mul (jets_labelledFactor w (a b)) ih

omit [Fintype κ] in
private theorem coordDeriv_labelledFactor (w : κ → ℝ) (x : ι → ℝ) (b : ι ⊕ κ) (j : ι) :
    coordDeriv j (fun y => Sum.elim y w b) x =
      Sum.elim (fun i => if i = j then 1 else 0) (fun _ => 0) b := by
  classical
  cases b with
  | inl i =>
    change fderiv ℝ (fun y : ι → ℝ => y i) x (Pi.single j 1) = _
    rw [show fderiv ℝ (fun y : ι → ℝ => y i) x = ContinuousLinearMap.proj i from
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).fderiv]
    simp [Pi.single_apply, eq_comm]
  | inr k => simp [coordDeriv]

omit [Fintype κ] in
private theorem coordDeriv_labelledProduct (a : α → ι ⊕ κ) (s : Finset α) (w : κ → ℝ)
    (x : ι → ℝ) (j : ι) :
    coordDeriv j (labelledProduct a s w) x =
      ∑ l ∈ s, (Sum.elim (fun i => if i = j then (1 : ℝ) else 0) (fun _ => 0) (a l)) *
        labelledProduct a (s.erase l) w x := by
  classical
  have hd : ∀ l ∈ s, DifferentiableAt ℝ (fun y => Sum.elim y w (a l)) x :=
    fun l _ => (jets_labelledFactor w (a l)).1.differentiable (by simp) x
  change fderiv ℝ (fun y => ∏ l ∈ s, Sum.elim y w (a l)) x (Pi.single j 1) = _
  rw [fderiv_finsetProd hd]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  change coordDeriv j (fun y => Sum.elim y w (a l)) x * labelledProduct a (s.erase l) w x = _
  rw [coordDeriv_labelledFactor]

omit [DecidableEq α] in
theorem productMean_empty (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (a : α → ι ⊕ κ)
    (h : ℝ → ℝ) (z : ι → ℝ) (w : κ → ℝ) :
    productMean P B a ∅ h z w = ∫ θ in Ioc 0 (Real.pi / 2), h θ := by
  simp [productMean, angleMean, labelledProduct]

theorem productMoment_eq (P : Matrix ι ι ℝ) (hP : P.PosDef) (B : Matrix ι κ ℝ)
    (a : α → ι ⊕ κ) (s : Finset α) {h : ℝ → ℝ} (hh : Continuous h)
    (i : ι) (z : ι → ℝ) (w : κ → ℝ) :
    productMoment P B a s h i z w =
      ∑ l ∈ s, Sum.elim (P i) (fun _ => 0) (a l) *
        productMean P B a (s.erase l) (fun θ => h θ * Real.sin θ) z w := by
  classical
  have he (θ : ℝ) :
      angleMoment P (B *ᵥ w) z (labelledProduct a s w) i θ =
        Real.sin θ * ∑ l ∈ s, Sum.elim (P i) (fun _ => 0) (a l) *
          angleMean P (B *ᵥ w) z (labelledProduct a (s.erase l) w) θ := by
    unfold angleMoment
    rw [(GaussianAngleDerivative.proof P (B *ᵥ w) z _ hP
      (jets_labelledProduct a s w) i).2 θ |>.2.2]
    congr 1
    have hi (l : α) := jets_integrable
      (jets_angle_noise (jets_labelledProduct a (s.erase l) w) (B *ᵥ w) z θ) 0 P
    simp_rw [coordDeriv_labelledProduct a s w, integral_finsetSum _
      (fun l _ => (hi l).const_mul _), integral_const_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    cases a l with
    | inl j =>
      simp [mul_ite, ite_mul, eq_comm, angleMean]
    | inr k => simp
  have hi (l : α) :
      IntegrableOn (fun θ => Sum.elim (P i) (fun _ => 0) (a l) *
          ((h θ * Real.sin θ) * angleMean P (B *ᵥ w) z
            (labelledProduct a (s.erase l) w) θ)) (Ioc 0 (Real.pi / 2)) :=
    (((hh.mul Real.continuous_sin).mul
      (angleMean_continuous P (B *ᵥ w) z (jets_labelledProduct a (s.erase l) w))).const_mul
      _).integrableOn_Ioc
  unfold productMoment productMean
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun l _ => hi l)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only
  rw [he, ← mul_assoc, mul_sum]
  exact sum_congr rfl fun l _ => by ring

theorem productMean_erase_inr (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {a : α → ι ⊕ κ} {s : Finset α} {l : α} (hl : l ∈ s)
    {k : κ} (ha : a l = Sum.inr k) (h : ℝ → ℝ) (z : ι → ℝ) (w : κ → ℝ) :
    productMean P B a s h z w = w k * productMean P B a (s.erase l) h z w := by
  have he (x : ι → ℝ) : labelledProduct a s w x = w k * labelledProduct a (s.erase l) w x := by
    unfold labelledProduct
    rw [← mul_prod_erase _ _ hl, ha]
    rfl
  simp_rw [productMean, angleMean, he, integral_const_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun θ => by ring)

theorem productMean_erase_inl (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {a : α → ι ⊕ κ} {s : Finset α} {l : α} (hl : l ∈ s)
    {i : ι} (ha : a l = Sum.inl i) {h : ℝ → ℝ} (hh : Continuous h) (z : ι → ℝ) (w : κ → ℝ) :
    productMean P B a s h z w =
      z i * productMean P B a (s.erase l) (fun θ => h θ * Real.cos θ) z w +
      (B *ᵥ w) i * productMean P B a (s.erase l) (fun θ => h θ * (1 - Real.cos θ)) z w +
      productMoment P B a (s.erase l) (fun θ => h θ * Real.sin θ) i z w := by
  let m := B *ᵥ w
  let g := labelledProduct a (s.erase l) w
  have hg := jets_labelledProduct a (s.erase l) w
  have he (θ : ℝ) : angleMean P m z (labelledProduct a s w) θ =
      (Real.cos θ * z i + (1 - Real.cos θ) * m i) * angleMean P m z g θ +
        Real.sin θ * angleMoment P m z g i θ := by
    have hi := jets_integrable (jets_angle_noise hg m z θ) 0 P
    have hj : Integrable (fun ζ => ζ i * g (gaussianAngle m z ζ θ)) (gaussianCoords 0 P) :=
      jets_integrable (jets_mul (jets_proj i) (jets_angle_noise hg m z θ)) 0 P
    unfold angleMean angleMoment
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi.const_mul _) (hj.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    dsimp only [labelledProduct, g]
    rw [← mul_prod_erase s (fun l => Sum.elim (gaussianAngle m z ζ θ) w (a l)) hl, ha]
    simp only [Sum.elim_inl, gaussianAngle]
    ring
  have hc := angleMean_continuous P m z hg
  have hs := angleMoment_continuous P m z hg i
  let U := Ioc 0 (Real.pi / 2)
  have hz : IntegrableOn (fun θ => z i * ((h θ * Real.cos θ) * angleMean P m z g θ)) U :=
    (((hh.mul Real.continuous_cos).mul hc).const_mul _).integrableOn_Ioc
  have hm : IntegrableOn (fun θ => m i * ((h θ * (1 - Real.cos θ)) *
      angleMean P m z g θ)) U :=
    (((hh.mul (continuous_const.sub Real.continuous_cos)).mul hc).const_mul _).integrableOn_Ioc
  have he' : IntegrableOn (fun θ => (h θ * Real.sin θ) * angleMoment P m z g i θ) U :=
    ((hh.mul Real.continuous_sin).mul hs).integrableOn_Ioc
  have hzm : IntegrableOn (fun θ => z i * ((h θ * Real.cos θ) * angleMean P m z g θ) +
      m i * ((h θ * (1 - Real.cos θ)) * angleMean P m z g θ)) U := hz.add hm
  change (∫ θ in U, h θ * angleMean P m z (labelledProduct a s w) θ) =
    z i * (∫ θ in U, (h θ * Real.cos θ) * angleMean P m z g θ) +
      m i * (∫ θ in U, (h θ * (1 - Real.cos θ)) * angleMean P m z g θ) +
      ∫ θ in U, (h θ * Real.sin θ) * angleMoment P m z g i θ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hz hm, ← integral_add hzm he']
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only
  rw [he]
  ring

end SigmaModel.Bg.Homotopy
