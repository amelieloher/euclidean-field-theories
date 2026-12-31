module

public import SigmaModel.Proofs.FormCalc.Subdivision.CostSubWeighted
public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-! CostSub, L4753–L4756: subdivision specialized to rotations. -/

public section

open MeasureTheory

namespace SigmaModel.FormCalc.Subdivision

private theorem continuous_rot {n t w : ℕ} (f : Site t w → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (rotArr (𝕜 := ℝ) f (fun _ => A) : Config (Site t w) n → _) := by
  apply continuous_pi
  intro J
  change Continuous (fun q : Config (Site t w) n =>
    f (J 0).1 * Matrix.toEuclideanLin A (q (J 0).1 : Amb n) (J 0).2)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A
  have h : Continuous (fun q : Config (Site t w) n => (q (J 0).1 : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply _)
  exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (J 0).2).continuous.comp
    (L.continuous.comp h))

private theorem box_rotation_scale {n t w : ℕ} (hn : 0 < n) (β r : ℝ)
    (hβ : 0 < β) (hr : 0 < r) (E : Finset (Site t w)) (hE : E.Nonempty)
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (f : Site t w → ℝ) (a : ℝ) (hf : ∀ x ∈ E, f x = a) :
    minCost (fun _ : E => r / √β) (boxCls β E (rotArr f fun _ => A) η) =
      a ^ 2 * (E.card * rotCost (condLaw β E η) (β / r ^ 2) A) := by
  let U : Config (Site t w) n → Idx (Site t w) n 1 → ℝ := rotArr (fun _ => 1) fun _ => A
  let ν := condLaw β E η
  let V := boxCls β E U η
  have hV : IsClass V (boxArr E U η) := (BoxCost.proof n t w hn β r hβ hr E hE η A hA).1
  have hw : boxArr E (rotArr f fun _ => A) η = a • boxArr E U η := by
    funext q J
    simp [U, boxArr, rotArr, oneArr, hf _ (J 0).1.property]
  have hae : IsClass (a • V) (boxArr E (rotArr f fun _ => A) η) := by
    rw [hw]
    filter_upwards [Lp.coeFn_smul a V.val, hV] with q hq hq'
    change (a • V.val) q = _
    rw [hq]
    change a • V.val q = _
    rw [show V.val q = arr (boxArr E U η q) from hq']
    apply PiLp.ext
    intro J
    simp [arr, mul_left_comm]
  have hm := class_memLp hae
  have hcls : boxCls β E (rotArr f fun _ => A) η = a • V := by
    apply Subtype.ext
    apply Lp.ext
    have hfib : ∀ᵐ q ∂ν, arr (boxArr E (rotArr f fun _ => A) η q) ∈ fibre ℝ q 1 := by
      filter_upwards [hae, (a • V).property] with q hq hfib
      rwa [← hq]
    exact ((Bg.FieldClass.proof ℝ E n 1 ν).1 _ hm hfib).trans hae.symm
  have he := (BoxCost.proof n t w hn β r hβ hr E hE η A hA).2.1
  rw [hcls, he]
  change ‖minPair (extGraph ℝ ν (fun _ => r / √β) 1) (a • V)‖ ^ 2 =
    a ^ 2 * ‖minPair (extGraph ℝ ν (fun _ => r / √β) 1) V‖ ^ 2
  unfold minPair
  rw [show WithLp.toLp 2 (a • V, (0 : FormSp ℝ ν 2)) =
    a • WithLp.toLp 2 (V, (0 : FormSp ℝ ν 2)) by
      apply WithLp.ofLp_injective 2
      simp]
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem rotation_subdivision {n t w : ℕ} (hn : 0 < n) (β h : ℝ)
    (hβ : 0 < β) (hh : 0 < h) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    {I : Type} [Fintype I] (E : I → Finset (Site t w))
    (hdis : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hE : ∀ i, E i ⊆ Q ∧ (E i).Nonempty)
    (r a : I → ℝ) (hr : ∀ i, 0 < r i ∧ r i ≤ h)
    (f : Site t w → ℝ) (hf : ∀ i, ∀ x ∈ E i, f x = a i)
    (hz : ∀ x, (∀ i, x ∉ E i) → f x = 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    let cost := fun i (q : Config Q n) =>
      a i ^ 2 * ((E i).card * rotCost (condLaw β (E i) (glue Q q η)) (β / r i ^ 2) A)
    (∀ i, Integrable (cost i) (condLaw β Q η)) ∧
      ‖boxPair (𝕜 := ℝ) β h Q (rotArr f fun _ => A) η‖ ^ 2 ≤
        ∑ i, ∫ q, cost i q ∂condLaw β Q η := by
  let U : Config (Site t w) n → Idx (Site t w) n 1 → ℝ := rotArr f fun _ => A
  let := isProbabilityMeasure_condLaw hn β Q η
  have hm : MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η) := by
    have hc : Continuous (boxArr Q U η) := by
      apply continuous_pi
      intro J
      exact ((continuous_pi_iff.mp (continuous_rot f A)) _).comp (continuous_glue Q η)
    exact (Bg.FibreFields.continuous_arr.comp hc).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hzero : ∀ q J, (∀ i, (J 0).1 ∉ E i) → U q J = 0 := by
    intro q J hJ
    simp [U, rotArr, oneArr, hz _ hJ]
  have hsub := CostSubWeighted.proof ℝ n t w hn β Q η ∅ (fun _ => 0)
    contDiff_const (fun _ _ _ => rfl) I E hdis
    (fun i => ⟨(hE i).1, Finset.disjoint_empty_right _⟩)
    (fun _ => h / √β) (fun i => r i / h)
    (fun i => ⟨div_nonneg (hr i).1.le hh.le, (div_le_one hh).2 (hr i).2⟩)
    U (continuous_rot f A).measurable hzero
  have hdensity : (condLaw β Q η).withDensity
      (fun q => ENNReal.ofReal (Real.exp (-(0 : ℝ)))) = condLaw β Q η := by simp
  simp only [hdensity] at hsub
  obtain ⟨hi, hb⟩ := hsub hm
  have hce (i : I) (q : Config Q n) :
      minCost (fun _ : E i => (r i / h) * (h / √β))
        (boxCls β (E i) U (glue Q q η)) =
        a i ^ 2 * ((E i).card * rotCost (condLaw β (E i) (glue Q q η))
          (β / r i ^ 2) A) := by
    rw [show r i / h * (h / √β) = r i / √β by
      rw [← mul_div_assoc, div_mul_cancel₀ _ hh.ne']]
    exact box_rotation_scale hn β (r i) hβ (hr i).1 (E i) (hE i).2
      (glue Q q η) A hA f (a i) (hf i)
  simp_rw [hce] at hi hb
  rw [hdensity] at hb
  exact ⟨hi, hb⟩

end SigmaModel.FormCalc.Subdivision

namespace SigmaModel

open FormCalc FormCalc.Subdivision

theorem FormCalc.CostSub.proof : FormCalc.CostSub.Stmt := by
  classical
  intro n t w hn β h hβ hh Q η I _ E hdis hE r a hr f hf hz A hA
  let g : Site t w → ℝ := fun x => if ∃ i, x ∈ E i then 1 else 0
  obtain ⟨hi, -⟩ := rotation_subdivision hn β h hβ hh Q η E hdis hE r (fun _ => 1) hr
    g (fun i x hx => by simp [g, show ∃ j, x ∈ E j from ⟨i, hx⟩])
    (fun x hx => by simp [g, show ¬ ∃ i, x ∈ E i from fun ⟨i, hi⟩ => hx i hi])
    A hA
  obtain ⟨_, hb⟩ := rotation_subdivision hn β h hβ hh Q η E hdis hE r a hr f hf hz A hA
  refine ⟨fun i => ?_, ?_⟩
  · have hi' := hi i
    simp only [one_pow, one_mul] at hi'
    have hc : ((E i).card : ℝ) ≠ 0 := by exact_mod_cast (hE i).2.card_ne_zero
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp hi'
  · convert hb using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_const_mul]

end SigmaModel
