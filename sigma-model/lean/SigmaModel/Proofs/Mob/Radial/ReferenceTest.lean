module

public import SigmaModel.Proofs.Mob.Radial.SiteDerivative
public import SigmaModel.Proofs.Mob.Radial.Centered
public import SigmaModel.Proofs.Spin.Grouped.EnergySum
public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Proofs.Spin.Grouped.Weights

/-!
# Averaging the reference tests
L5173–L5177 and L5243–L5251. A convex combination of normalized
degree-one predictions has the same alignment and site derivative bounds.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinGrouped SpinContraction
open scoped ENNReal

/-- The normalized spin tests in the reference combination. -/
structure ReferenceTest {S : Finset Lattice} {n l : ℕ} (A : ℝ) (D : S → ℝ) where
  val : (S → Amb n) → Tensor n l
  smooth : SpinCOne val
  equiv : SpinEquivariant val
  aligned : ∀ e : Sph n, val (fun _ => e) = harmonic l e
  bound : ∀ q : Config S n, ‖val (ambientConfig q)‖ ≤ A
  deriv : ∀ q : Config S n, ∀ y, spinSiteDeriv val q y ≤ ENNReal.ofReal (D y)

/-- A convex combination of reference tests with the same bounds. -/
noncomputable def ReferenceTest.combine {S : Finset Lattice} {n l : ℕ} {I : Type*}
    {A : ℝ} {D : S → ℝ} (hD : ∀ y, 0 ≤ D y) (s : Finset I)
    (F : I → ReferenceTest (n := n) (l := l) A D)
    (c : I → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (hm : ∑ i ∈ s, c i = 1) :
    ReferenceTest (n := n) (l := l) A D := by
  classical
  let f := ∑ i ∈ s, c i • (F i).val
  have hnear : SpinCOne f := by
    choose U hU hdiff hq using fun i => (F i).smooth
    refine ⟨⋂ i : s, U i, isOpen_iInter_of_finite (fun i => hU i), ?_, ?_⟩
    · change ContDiffOn ℝ 1 (∑ i ∈ s, c i • (F i).val) _
      rw [show (∑ i ∈ s, c i • (F i).val) =
        (fun q => ∑ i ∈ s, c i • (F i).val q) from funext fun q => by simp]
      apply ContDiffOn.sum
      intro i hi
      exact ((hdiff i).mono (Set.iInter_subset (fun i : s => U i) ⟨i,hi⟩)).const_smul _
    · intro q
      exact Set.mem_iInter.mpr fun i => hq i q
  refine ⟨f, hnear, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro q
      simp only [f, Finset.sum_apply, Pi.smul_apply]
      exact (symTraceless n l).sum_mem fun i hi =>
        (symTraceless n l).smul_mem _ ((F i).equiv.1 q)
    · intro g q
      simp only [f, Finset.sum_apply, Pi.smul_apply, fun i => (F i).equiv.2 g q]
      change _ = tensorRotationIsometry g _
      rw [map_sum]
      simp only [map_smul]
      rfl
  · intro e
    simp only [f, Finset.sum_apply, Pi.smul_apply, fun i => (F i).aligned e]
    rw [← Finset.sum_smul, hm, one_smul]
  · intro q
    simp only [f, Finset.sum_apply, Pi.smul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, c i * A := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_of_nonneg (hc i hi)]
        exact mul_le_mul_of_nonneg_left ((F i).bound q) (hc i hi)
      _ = _ := by rw [← Finset.sum_mul, hm, one_mul]
  · intro q y
    unfold spinSiteDeriv
    refine iSup_le fun u => iSup_le fun hu => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
    have hder := (HasFDerivAt.sum (u := s) fun i hi =>
      ((cOne_diff (F i).smooth q).hasFDerivAt.const_smul (c i))).fderiv
    change ‖fderiv ℝ (∑ i ∈ s, c i • (F i).val) (ambientConfig q)
      (Pi.single y u)‖ ≤ D y
    rw [hder, sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, c i * D y := by
        apply Finset.sum_le_sum
        intro i hi
        rw [smul_apply, norm_smul, Real.norm_of_nonneg (hc i hi)]
        apply mul_le_mul_of_nonneg_left _ (hc i hi)
        exact (site_value_le (F i).val q y u hu ht).trans
          (by simpa [ENNReal.toReal_ofReal (hD y)] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top ((F i).deriv q y))
      _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

private theorem referenceTest_cast {n l : ℕ} {S S' : Finset Lattice}
    {A : ℝ} {o : Lattice} (h : S = S') (F : ReferenceTest (n := n) (l := l)
      (S := S) A (fun y => A * spinDecay (euclNorm (y.1 - o)))) :
    ∃ G : ReferenceTest (n := n) (l := l) (S := S') A
        (fun y => A * spinDecay (euclNorm (y.1 - o))),
      ∀ q : Lattice → Amb n, G.val (fun y => q y.1) = F.val (fun y => q y.1) := by
  subst S'
  exact ⟨F, fun _ => rfl⟩

/-- The microscopic predictions with one ancestor can be averaged in that ancestor's window. -/
theorem referenceTest_at {n L r : ℕ} {φ : ℝ → ℝ} {g : ℕ → StepGrid}
    {b B : ℕ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {K : ℕ}
    (hL : 0 < L) (hg : g = fun _ => ordinaryGrid φ L) (hA : 0 ≤ A)
    (T : SpinPredictionData n 1 g b 0) (hT : SpinPredictionTests C B r A K T)
    (o : Lattice) :
    ∃ V : ReferenceTest (n := n) (l := 1) (S := spinWindow o (spinRadius 1 (b r))) A
        (fun y => A * spinDecay (euclNorm (y.1 - o))),
      let S := spinDescendants (L^r) o none
      let a := ∑ x ∈ S, T.amplitude r x
      0 < a ∧ ∀ q : Lattice → Amb n,
        a • V.val (fun y => q y.1) =
          ∑ x ∈ S, T.amplitude r x • T.test r x (fun y => q y.1) := by
  classical
  let S := spinDescendants (L^r) o none
  let a := ∑ x ∈ S, T.amplitude r x
  have hpos (x : Lattice) : 0 < T.amplitude r x := by
    unfold SpinPredictionData.amplitude
    apply Finset.prod_pos
    intro m hm
    obtain ⟨_, _, _, _, hfac, _⟩ := hT m (by simp at hm; omega) x
    exact (hfac (by simpa using hm)).1
  have hapos : 0 < a :=
    Finset.sum_pos (fun x _ => hpos x) (SpinMeanProof.descendants_nonempty (pow_pos hL r) o none)
  have hlocal (x : S) :
      ∃ G : ReferenceTest (n := n) (l := 1) (S := spinWindow o (spinRadius 1 (b r))) A
          (fun y => A * spinDecay (euclNorm (y.1 - o))),
        ∀ q : Lattice → Amb n, G.val (fun y => q y.1) = T.test r x (fun y => q y.1) := by
    have hancestor : ancestor g 0 x.1 r = o := by
      rw [hg]
      exact SpinMeanProof.descendant_ancestor hL x.2
    have hwindow : spinPredWindow g b 0 r x.1 = spinWindow o (spinRadius 1 (b r)) := by
      simp [spinPredWindow, hancestor]
    obtain ⟨halign, heq, _, hC1, _, _, _, hbound⟩ := hT r (by simp) x
    let F : ReferenceTest (n := n) (l := 1) (S := spinPredWindow g b 0 r x.1) A
        (fun y => A * spinDecay (euclNorm (y.1 - o))) :=
      ⟨T.test r x, hC1, heq, halign, fun q => (hbound q).1,
        fun q y => by simpa [hancestor] using (hbound q).2 y |>.1⟩
    exact referenceTest_cast hwindow F
  choose F hF using hlocal
  have hsum : ∑ x : S, T.amplitude r x = a := by
    exact Finset.sum_coe_sort S (fun x => T.amplitude r x)
  let V := ReferenceTest.combine (fun y => mul_nonneg hA (by
    unfold spinDecay
    positivity)) Finset.univ F (fun x => a⁻¹ * T.amplitude r x)
      (fun x _ => mul_nonneg (inv_nonneg.mpr hapos.le) (hpos x).le) (by
        rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hapos.ne'])
  refine ⟨V, hapos, fun q => ?_⟩
  change a • (∑ x : S, (a⁻¹ * T.amplitude r x.1) • (F x).val) (fun y => q y.1) = _
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, ← mul_assoc,
    mul_inv_cancel₀ hapos.ne', one_mul, hF]
  exact Finset.sum_coe_sort S (fun x : Lattice =>
    T.amplitude r x • T.test r x (fun y => q y.1))

/-- The summable second spatial moment of the reference derivative profile. -/
theorem decay_quadratic_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Finset Lattice} (o : S),
      ∑ y : S, spinDecay (euclNorm (y.1-o.1)) * euclNorm (y.1-o.1)^2 ≤ C := by
  obtain ⟨C,hC,H⟩ := weight_sum
  refine ⟨C,by linarith,?_⟩
  intro S o
  obtain ⟨hs, hsum⟩ := H Periods.plane o.1
  calc
    _ ≤ ∑ y : S, weight (Periods.plane.dist o.1 y.1) := by
      apply Finset.sum_le_sum
      intro y hy
      have hd : 0 ≤ euclNorm (y.1-o.1) := ObsTorus.euclNorm_nonneg _
      rw [DriftHighPrediction.plane_dist]
      let t := euclNorm (y.1-o.1)
      have h₀ : 0 ≤ t := hd
      have hw : weight t = ((1+t)^5)⁻¹ := by
        apply (sq_eq_sq₀ (weight_nonneg h₀) (by positivity)).mp
        rw [pow_two (weight t), ← decay_eq h₀, spinDecay, inv_pow, ← pow_mul]
      change spinDecay t * t^2 ≤ weight t
      rw [hw, spinDecay, mul_comm, ← div_eq_mul_inv, ← one_div]
      have h1 : 0 < 1 + t := by positivity
      apply (div_le_div_iff₀ (pow_pos h1 _) (pow_pos h1 _)).2
      rw [one_mul, show (1+t)^10 = (1+t)^5 * (1+t)^5 by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        t^2 ≤ (1+t)^2 := by gcongr; linarith
        _ ≤ (1+t)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_coe_sort S (fun y => weight (Periods.plane.dist o.1 y))]
      exact (hs.sum_le_tsum S (fun y _ => weight_nonneg (Tools.dist_nonneg _ _ _))).trans hsum

/-- The derivative of any reference with the localized bound is of order one noise factor
in the fixed-centre velocities, uniformly in the window radius. -/
theorem reference_derivative :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Finset Lattice} {n l : ℕ} (o : S) {b A : ℝ},
      0 ≤ spinNoise b → 0 ≤ A →
      ∀ V : ReferenceTest (n := n) (l := l) A
        (fun y => A * spinDecay (euclNorm (y.1-o.1))),
      ∀ (q : Config S n) (u : S → Amb n), SpinVelocity o b q u →
        ‖fderiv ℝ V.val (ambientConfig q) u‖ ≤ C * A * spinNoise b := by
  obtain ⟨C,hC,h⟩ := decay_quadratic_sum
  refine ⟨C,hC,?_⟩
  intro S n l o b A hg hA V q u hu
  have H := velocity_derivative_le o V.val q u hu _ (V.deriv q) (fun _ => by
    unfold spinDecay
    positivity)
  refine H.trans ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h o) hA) hg).trans_eq (by ring)

end SigmaModel.MobRadialBounds
