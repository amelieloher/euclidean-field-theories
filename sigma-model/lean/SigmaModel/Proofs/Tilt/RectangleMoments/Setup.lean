module

public import SigmaModel.Proofs.Tilt.RectangleMoments.Bounds
public import SigmaModel.Proofs.Cal.SamplingIncrements.Closed
public import SigmaModel.Proofs.Tilt.RectangleProduct.Proof
import SigmaModel.Proofs.Spin.Prediction.NormalizeTelescope

/-! The energy and posterior bounds for TiltRectangleMoments, P2:L5310–5324,L5335. -/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace SigmaModel.TiltRectangleMoments

open Compact Stiff Cal Tilt Gap

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {k : Fin (s.J + 1)} [NeZero (s.sideAt true k / s.mesh)]
  {j : ℕ} {hj : j ≤ s.J} {A : Finset (Site 0 0)} {u : A × Fin s.n → ℝ}
  {h b : ℕ} {o : s.LevelSite true (Fin.last s.J)}

theorem mesh_three (hE : E.Valid r) (i : Fin (s.J + 1)) :
    3 ≤ s.sideAt true i / s.mesh := by
  obtain ⟨-, -, hmesh, -, -, hlegal, -⟩ := hE.1
  rw [hmesh]
  exact hlegal true i (by omega)

theorem spinNu_nonneg_of_valid (hs : s.Valid) : 0 ≤ spinNu s.n 1 :=
  SpinPredictionBounds.spinNu_nonneg hs.1

theorem strength_rpow_le (hE : E.Valid r) {i : Fin (s.J + 1)} {l : ℕ}
    (hl : Cal.depth i = l) {H : ℝ} (hH : s.H = H) :
    (D.b i.val) ^ spinNu s.n 1 ≤ (r.CL * (H + l)) ^ spinNu s.n 1 := by
  apply Real.rpow_le_rpow ((CalScalarLong.clock_bounds hE i).1.trans' (by
    have := hs.2.2.2.2.1
    linarith)) _ (spinNu_nonneg_of_valid hs)
  simpa only [hH, show s.J - i.val = l from hl] using (CalScalarLong.clock_bounds hE i).2.2

theorem energy_increments (hE : E.Valid r) {C c : ℝ}
    (hm : Measurable (energy (K := s.mesh) E.samplers (E.W r.t k) r.a₂ r.cut))
    (hi : ∀ (q : VArray s true k) (x y : Site (s.sideAt true k / s.mesh)
      (s.sideAt true k / s.mesh)) (u v : Vertex s.n), x ≠ y →
      |energy E.samplers (E.W r.t k) r.a₂ r.cut (Function.update q x u) -
        energy E.samplers (E.W r.t k) r.a₂ r.cut q| +
      Real.exp (c * siteDist x y) *
        |energy E.samplers (E.W r.t k) r.a₂ r.cut
          (Function.update (Function.update q x u) y v) -
          energy E.samplers (E.W r.t k) r.a₂ r.cut (Function.update q y v) -
          energy E.samplers (E.W r.t k) r.a₂ r.cut (Function.update q x u) +
          energy E.samplers (E.W r.t k) r.a₂ r.cut q| ≤ C) :
    (vertexData r E k hm).increments C c := by
  have hw : 1 < s.sideAt true k / s.mesh := (by decide : 1 < 3).trans_le (mesh_three hE k)
  let _ : Fact (1 < s.sideAt true k / s.mesh) := ⟨hw⟩
  constructor
  · intro q x u
    obtain ⟨y, hy⟩ := exists_ne x
    have ht := hi q x y u (q y) hy.symm
    exact le_trans (le_add_of_nonneg_right (by positivity)) ht
  · intro q x y u v hxy
    have ht := hi q x y u v hxy
    have ht' := le_trans (le_add_of_nonneg_left (abs_nonneg _)) ht
    change _ ≤ C * Real.exp (-c * siteDist x y)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    convert ht' using 1
    congr 2
    ring

omit [NeZero (s.sideAt true k / s.mesh)] in
theorem vertex_tests_bounded (hE : E.Valid r) (B : ℝ)
    (hy : ∀ x : s.LevelSite true (Cal.levelAt s j hj),
      Measurable (fun V => E.Y k (Cal.levelAt s j hj) V x) ∧
      (∀ V ∈ outputSupport s true k r.a₂ r.cut,
        ‖E.Y k (Cal.levelAt s j hj) V x‖ ≤ B))
    (hout : PointwiseOutputSupport E r) :
    ∀ x, Measurable (vertexTest E k j hj A u x) ∧
      ∀ q, |vertexTest E k j hj A u x q| ≤ (∑ a, |u a|) * B := by
  obtain ⟨cK, -, hS⟩ := hE.2.2.1
  have ho := CalRestrictedCoupling.measurable_samplerOutput (R := s.sideAt true k)
    hs.2.2.2.1 hS
  intro x
  refine ⟨?_, fun q => abs_test_le u _ _ _ (fun y => (hy y).2 _ (hout k q))⟩
  unfold vertexTest Tilt.test Tilt.profile
  refine Finset.measurable_sum _ fun a _ => ?_
  have hY := (hy (placed s.L j x a.1)).1.comp ho
  exact ((PiLp.continuous_apply 2 _ a.2).measurable.comp hY).const_mul _

omit [NeZero (s.sideAt true k / s.mesh)] in
theorem restart_scalar_bound (hE : E.Valid r) {H : ℝ} (hsH : s.H = H) (hH : 0 ≤ H)
    (hj : j ≤ s.J) {p : ℕ} (hp : 0 < p) (heven : Even p)
    (u : (n : ℕ) → A × Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C) (hCL : 0 < r.CL)
    (hfield : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      let i := Cal.levelAt s j hj
      fieldLpLe (E.givenV (Fin.last s.J) V) (p : ℝ≥0)
        (fun z y => z.X hs i y) (C * (D.b (min i.val s.J : ℕ)) ^ spinNu s.n 1))
    (S : Measure (Run s true)) [IsProbabilityMeasure S] (hS : S ≪ E.P)
    (x : s.LevelSite true (Fin.last s.J)) :
    ∫ z, runTest hs j hj A (u s.n) x z ^ p ∂E.T0 S ≤
      (max 1 ((∑ a, |u r.n a|) * (C * (r.CL * (H + j)) ^ spinNu r.n 1))) ^ p := by
  let i := Cal.levelAt s j hj
  let F := C * (r.CL * (H + j)) ^ spinNu r.n 1
  have hi : Cal.depth i = j := by
    change s.J - (s.J - j) = j
    omega
  have hn : s.n = r.n := hE.1.1
  have hb (V) (hV : V ∈ levelSupport D r.t true (Fin.last s.J)) :
      fieldLpLe (E.givenV (Fin.last s.J) V) (p : ℝ≥0) (fun z y => z.X hs i y) F := by
    intro y
    obtain ⟨h1, h2⟩ := hfield V hV y
    refine ⟨h1, h2.trans ?_⟩
    rw [min_eq_left (show i.val ≤ s.J by omega)]
    exact mul_le_mul_of_nonneg_left (by simpa only [hn] using strength_rpow_le hE hi hsH) hC
  refine (restart_moment_bound hj (u s.n) hE p hp heven F hb S hS x).trans ?_
  have hF : 0 ≤ F := by dsimp [F]; positivity
  exact pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hF)
    (by rw [hn]; exact le_max_right _ _) p

private theorem smul_measure_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {a b : ℝ≥0∞} (h : a ≤ b) : a • μ ≤ b • μ := by
  refine Measure.le_iff.mpr fun S _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr

theorem LocalData.dominations (L : LocalData E r k j hj A u o h b) {C c ca cb : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hinc : L.law.increments C c)
    (hdis : ∀ i i', i ≠ i' → Disjoint (L.region i) (L.region i'))
    (hca : ∀ i, interaction C c (L.region i) (Finset.univ \ L.region i) ≤ ca)
    (hcb : ∑ i, interaction C c (L.region i) ((Finset.univ.biUnion L.region) \ L.region i)
      ≤ cb)
    (fixed : VArray s true k) :
    (∀ i w, (L.fiber fixed i w).map (L.region i).restrict ≤
      ENNReal.ofReal (Real.exp ca) • L.law.law.map (L.region i).restrict) ∧
    (∀ w : VArray s true k,
      let read : VArray s true k → ∀ i, L.region i → Vertex s.n :=
        fun z i => (L.region i).restrict z
      (L.law.given L.exterior w).map read ≤ ENNReal.ofReal (Real.exp cb) •
        Measure.pi (fun i => (L.fiber fixed i w).map (L.region i).restrict)) := by
  classical
  let M := |L.law.energy fixed| + C * (Finset.univ : L.law.Sites).card
  have hM (q : L.law.Array) : |L.law.energy q| ≤ M := by
    have h := GapAnnulus.energy_oscillation L.law hinc.1 q fixed
    have h' := abs_sub_le (L.law.energy q) (L.law.energy fixed) 0
    rw [sub_zero, sub_zero] at h'
    exact h'.trans ((add_le_add_left h _).trans_eq (add_comm _ _))
  have : IsProbabilityMeasure L.law.base := L.law.base_prob
  have hp := fun w => TiltRectangleProduct.proof L.law.w (mesh_three L.valid k)
    (Vertex s.n) (Tile h b) L.law.base L.law.energy C c M hC hc L.energy_measurable hM hinc.2
    L.region hdis w fixed
  constructor
  · intro i w
    have hd := ((hp w).1 i).2.1
    have he := smul_measure_le (L.law.law.map (L.region i).restrict)
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hca i)))
    have hf := L.given_eq (Finset.univ \ L.region i) (probPatch L.exterior w fixed)
    unfold LocalData.fiber
    rw [← hf]
    exact hd.trans he
  · intro w
    have hd := (hp w).2.1
    have he := smul_measure_le (Measure.pi (fun i => (L.fiber fixed i w).map (L.region i).restrict))
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcb))
    have hf (i : Tile h b) :
        L.law.given (Finset.univ \ L.region i) (probPatch L.exterior w fixed) =
          L.fiber fixed i w := L.given_eq _ _
    change (L.law.given L.exterior w).map (fun z i => (L.region i).restrict z) ≤
      (ENNReal.ofReal (Real.exp _)) • Measure.pi (fun i =>
        (L.law.given (Finset.univ \ L.region i) (probPatch L.exterior w fixed)).map
          (L.region i).restrict) at hd
    simp_rw [hf] at hd
    exact hd.trans he

end SigmaModel.TiltRectangleMoments
