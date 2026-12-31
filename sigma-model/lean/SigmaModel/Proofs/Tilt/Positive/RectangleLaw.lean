module

public import SigmaModel.Proofs.Tilt.RectangleMoments.Laws
public import SigmaModel.Proofs.Tilt.RectangleMoments.Geometry
public import SigmaModel.Proofs.Tilt.RectangleProduct.Proof
public import SigmaModel.Proofs.Tilt.Positive.CalTests
public import SigmaModel.Proofs.Cal.SamplingIncrements.Closed

/-!
# The rectangle laws used by TiltPositive (P2:L5314–5324, P2:L5355–5361)
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltPositive

open Compact Stiff Cal Tilt Gap

variable {X : Type} [MeasurableSpace X] {I : Type} [Fintype I] [DecidableEq I]
  {v : VertexLaw X}

/-- The kernel in the exterior assignment when the values on the complementary rectangles
are fixed at one completion. -/
@[expose] noncomputable def completionKernel (hB : GapAnnulus.Bounded v)
    (W S : v.Sites) (fixed : v.Array) : Kernel v.Array v.Array :=
  ⟨fun w => v.given S (probPatch W w fixed),
    (hB.measurable_given S).comp (Prescribed.measurable_patch W
      |>.comp (measurable_id.prodMk measurable_const))⟩

instance completionKernel_markov (hB : GapAnnulus.Bounded v)
    (W S : v.Sites) (fixed : v.Array) : IsMarkovKernel (completionKernel hB W S fixed) :=
  ⟨fun w => hB.isProbability_given S (probPatch W w fixed)⟩

@[expose] noncomputable def exteriorKernel (hB : GapAnnulus.Bounded v) (W : v.Sites) :
    Kernel v.Array v.Array := ⟨v.given W, hB.measurable_given W⟩

instance exteriorKernel_markov (hB : GapAnnulus.Bounded v) (W : v.Sites) :
    IsMarkovKernel (exteriorKernel hB W) := ⟨hB.isProbability_given W⟩

theorem exteriorKernel_preserves (hB : GapAnnulus.Bounded v) (W : v.Sites) (fixed : v.Array) :
    exteriorKernel hB W ∘ₘ v.law = v.law := by
  have h := hB.given_bind (empty_subset W) fixed
  rw [GapAnnulus.given_empty] at h
  exact h

/-- A localized test can be read on the rectangle coordinates alone. -/
theorem integral_given_test_factors [MeasurableSingletonClass X]
    (hB : GapAnnulus.Bounded v) (S : v.Sites) (fixed : v.Array)
    {Y : v.Array → ℝ} (hY : Measurable Y) (M : ℝ) (hM : ∀ w, |Y w| ≤ M) :
    ∃ Y' : (S → X) → ℝ, Measurable Y' ∧ (∀ w, |Y' w| ≤ M) ∧
      ∀ w, (∫ y, Y y ∂v.given S w) = Y' (S.restrict w) := by
  obtain ⟨Y', hY', hY'e, hY'f⟩ := TiltRectangleMoments.integral_given_factors hB S fixed hY
  refine ⟨Y', hY', fun w => ?_, hY'e⟩
  rw [← hY'f]
  have := hB.isProbability_given S (TiltRectangleMoments.complete S fixed w)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun y => ?_)).trans_eq ?_
  · simpa only [Real.norm_eq_abs] using hM y
  · simp

theorem comparison_on_tiles (hR : 3 ≤ v.w) (hB : GapAnnulus.Bounded v)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hmix : ∀ q x y u w, x ≠ y →
      |v.energy (Function.update (Function.update q x u) y w) -
       v.energy (Function.update q x u) - v.energy (Function.update q y w) + v.energy q| ≤
        C * Real.exp (-c * siteDist x y))
    (R : I → v.Sites) (hdis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (fixed : v.Array) (a : ℝ)
    (ha : ∀ i, interaction C c (R i) ((univ.biUnion R) \ R i) ≤ a) :
    ∀ w : v.Array,
      let W := univ \ univ.biUnion R
      (Measure.pi fun i => (v.given (univ \ R i) (probPatch W w fixed)).map (R i).restrict) ≤
        ENNReal.ofReal (Real.exp (Fintype.card I * a)) •
          (v.given W w).map (fun y i => (R i).restrict y) := by
  let := v.w_pos
  have := v.base_prob
  intro w W
  obtain ⟨Cv, hCv⟩ := hB
  have hbound (q : v.Array) :
      |v.energy q| ≤ |v.energy fixed| + Cv * (univ : v.Sites).card := by
    have h := GapAnnulus.energy_oscillation v hCv q fixed
    have he : v.energy q = (v.energy q - v.energy fixed) + v.energy fixed := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  have ht := (TiltRectangleProduct.proof v.w hR X I v.base v.energy C c _ hC hc
    v.measurable_energy hbound hmix R hdis w fixed).2.2
  refine ht.trans (Measure.le_iff.mpr fun B _ => ?_)
  simp only [Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  unfold interaction at ha
  simpa using sum_le_sum (s := (univ : Finset I)) (fun i _ => ha i)


variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {i : Fin (s.J+1)} [NeZero (s.sideAt true i/s.mesh)]

/-- The single-site and mixed increments in the form supplied by CalSamplingIncrements. -/
@[expose] def VertexIncrements (v : VertexLaw X) (C c : ℝ) : Prop :=
  ∀ (ω : v.Array) (z w : Site v.w v.w) (u y : X), z ≠ w →
    let ωz := Function.update ω z u
    let ωw := Function.update ω w y
    let ωzw := Function.update ωz w y
    |v.energy ωz - v.energy ω| +
      Real.exp (c * siteDist z w) * |v.energy ωzw - v.energy ωw - v.energy ωz + v.energy ω| ≤ C

theorem vertexIncrements_bounded {C c : ℝ} (hR : 3 ≤ v.w)
    (hinc : VertexIncrements v C c) : GapAnnulus.Bounded v := by
  let := v.w_pos
  have : Fact (1 < v.w) := ⟨by omega⟩
  refine ⟨C, fun ω z u => ?_⟩
  obtain ⟨w, hw⟩ := exists_ne z
  have hi := hinc ω z w u (ω w) hw.symm
  dsimp only at hi
  exact (le_add_of_nonneg_right (by positivity)).trans hi

theorem vertexIncrements_mixed {C c : ℝ} (hinc : VertexIncrements v C c)
    (ω : v.Array) (z w : Site v.w v.w) (u y : X) (hzw : z ≠ w) :
    |v.energy (Function.update (Function.update ω z u) w y) -
       v.energy (Function.update ω z u) - v.energy (Function.update ω w y) + v.energy ω| ≤
      C * Real.exp (-c * siteDist z w) := by
  have h := hinc ω z w u y hzw
  dsimp only at h
  have h₁ := (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg (-c*siteDist z w))
  rw [mul_right_comm, ← Real.exp_add, show c*siteDist z w + -c*siteDist z w = 0 by ring,
    Real.exp_zero, one_mul] at h₂
  refine (le_of_eq (congrArg abs ?_)).trans h₂
  ring

theorem rectangle_product_comparison (hE : E.Valid r) (k : ℕ) (hi : depth i = k)
    {C c d : ℝ} (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) (hd₁ : d < 1) (hdc : 2*d ≤ c)
    (hm : Measurable (energy (K := s.mesh) E.samplers (E.W r.t i) r.a₂ r.cut))
    (hinc : VertexIncrements (TiltRectangleMoments.vertexData r E i hm) C c)
    {h b : ℕ} (hb : 0 < b) (hbh : b ≤ h) (hR : 2*h ≤ s.sideAt true s.J)
    (o : s.LevelSite true (Fin.last s.J)) (fixed : VArray s true i) :
    let R := fun a : Tile h b => vertexRectangle hs i o a
    let W := univ \ univ.biUnion R
    let Q := C * ((r.L^k : ℕ) : ℝ)^2 * (4/d)^2
    let a := Q * (b : ℝ)^2 * Real.exp (-(d/r.t.mesh)*Real.sqrt b)
    GapAnnulus.Bounded (TiltRectangleMoments.vertexData r E i hm) ∧
      ∀ z : VArray s true i,
        (Measure.pi fun l => (vertexGiven E r i (univ \ R l) (probPatch W z fixed)).map
          (R l).restrict) ≤ ENNReal.ofReal (Real.exp (Fintype.card (Tile h b)*a)) •
            (vertexGiven E r i W z).map (fun y l => (R l).restrict y) := by
  classical
  intro R W Q a
  have hmesh : s.mesh = r.t.mesh := hE.1.2.2.1
  have hL : s.L = r.L := hE.1.2.1
  have hK : 0 < s.mesh := hs.2.2.2.1
  have hV : 3 ≤ s.sideAt true i / s.mesh := by
    rw [hmesh]
    exact hE.1.2.2.2.2.2.1 true i (by omega)
  have hB := vertexIncrements_bounded hV hinc
  refine ⟨hB, ?_⟩
  have hsep (l l' : Tile h b) (hne : l ≠ l') : Disjoint (R l) (R l') :=
    TiltRectangleMoments.vertexRectangle_disjoint hs i o hb hR hne
  have hcost (l : Tile h b) : interaction C c (R l) ((univ.biUnion R) \ R l) ≤ a := by
    have hh := TiltRectangleMoments.rectangle_other_cost hs i o hK hbh hR l hC.le hd hd₁ hdc
    dsimp only at hh
    rw [hi, hL] at hh
    have hc' := TiltRectangleMoments.sqrt_le_collar b
    have hdc' : 0 ≤ d / (r.t.mesh : ℝ) := by positivity
    have he : -d*((collar b : ℝ)/s.mesh) ≤ -(d/r.t.mesh)*Real.sqrt b := by
      rw [hmesh, neg_mul, neg_mul]
      calc
        -(d * ((collar b : ℝ) / (r.t.mesh : ℝ))) = -(d / (r.t.mesh : ℝ) * collar b) := by ring
        _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_left hc' hdc')
    refine hh.trans ?_
    have hh' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (show 0 ≤ Q*(b : ℝ)^2 by dsimp [Q]; positivity)
    dsimp only [a]
    refine (le_of_eq ?_).trans hh'
    dsimp only [Q]
    ring
  have h := comparison_on_tiles hV hB hC hc (vertexIncrements_mixed hinc) R hsep fixed a hcost
  intro z
  simpa only [TiltRectangleMoments.vertexData_given r E i hm] using h z

end SigmaModel.TiltPositive

