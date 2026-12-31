module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Smooth
public import SigmaModel.Proofs.Bg.Forms.Links.SmoothTests
public import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
public import SigmaModel.Proofs.Bg.Forms.Penalty.MinPairResidual
public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis

/-! The linear rotation source and positivity of the trace, for CostSmooth (L5869). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.CostSmooth

open FormCalc FormLinks

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

private noncomputable def rotationForm (A : Matrix (Fin n) (Fin n) ℝ) : SmoothForm ι n where
  toFun u x := Matrix.toEuclideanLin A (u x)
  smooth := by
    apply contDiff_pi.2
    intro x
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A).contDiff.comp
      (contDiff_apply ℝ (Amb n) x)

omit [IsFiniteMeasure ν] in
private theorem rotation_val (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsOneForm ν (rotField A)) :
    (rotationForm (ι := ι) A).val = rotField A := by
  funext q x
  change tang (q x) (rotField A q x) = rotField A q x
  simp [tang, h.2 q x]

private theorem rotation_projection_zero (hcard : 0 < Fintype.card ι)
    (pen : ℝ) (hp : 0 < pen) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hz : rotCost ν pen A = 0) :
    oneCls ℝ ν (rotField A) = 0 := by
  let U := oneCls ℝ ν (rotField A)
  let w : ι → ℝ := fun _ => (Real.sqrt pen)⁻¹
  let G := extGraph ℝ ν w 1
  have hform := ((LinkCosts.proof ι n ν hcard).1 A hA).1
  let a := smoothOne (rotationForm (ι := ι) A)
  have hv : a.val = fun q => oneArr fun x i => rotField A q x i := by
    rw [show a = smoothOne (rotationForm A) from rfl, smoothOne_val, rotation_val A hform]
  have hm : WithLp.toLp 2 (U, cls ν (a.ext w)) ∈ G := by
    have h := ((SmoothFormClass.proof ℝ ι n 1 a w).2.2 ν).2.2
    rwa [hv] at h
  have he := cost_as_projection ν hcard pen hp A hA
  rw [hz] at he
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
  have hmin : minPair G U = 0 := by
    simpa [G, w, U] using ((eq_div_iff hd).1 he).symm
  have ho := G.starProjection_inner_eq_zero (WithLp.toLp 2 (U, 0))
    (WithLp.toLp 2 (U, cls ν (a.ext w))) hm
  change ⟪WithLp.toLp 2 (U, (0 : FormSp ℝ ν 2)) - minPair G U,
    WithLp.toLp 2 (U, cls ν (a.ext w))⟫_ℝ = 0 at ho
  rw [hmin, sub_zero, WithLp.prod_inner_apply] at ho
  simpa using ho

theorem trace_cost_positive (hn : 2 ≤ n) (hcard : 0 < Fintype.card ι)
    (hν : ν ≠ 0) (pen : ℝ) (hp : 0 < pen) :
    0 < traceCost ν pen := by
  classical
  have hnon (p : Fin n × Fin n) : 0 ≤ rotCost ν pen (planeGen p.1 p.2) := by
    rw [cost_as_projection ν hcard pen hp _ (plane_skew p.1 p.2)]
    positivity
  by_contra! h
  unfold traceCost at h
  have hz (p : Fin n × Fin n) (hm : p ∈ planes n) :
      rotCost ν pen (planeGen p.1 p.2) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun x _ => hnon x) hm).trans h) (hnon p)
  have hae (p : Fin n × Fin n) (hm : p ∈ planes n) :
      ∀ᵐ q ∂ν, ∀ x, rotField (planeGen p.1 p.2) q x = 0 := by
    let A := planeGen p.1 p.2
    have hU := rotation_projection_zero hcard pen hp A (plane_skew p.1 p.2) (hz p hm)
    have ha := one_isClass ((LinkCosts.proof ι n ν hcard).1 A (plane_skew p.1 p.2)).1
    rw [hU] at ha
    filter_upwards [ha, Lp.coeFn_zero (Arr ℝ ι n 1) 2 ν] with q hq hzero x
    change (0 : Lp (Arr ℝ ι n 1) 2 ν) q = _ at hq
    rw [hzero] at hq
    ext i
    have he := congrArg (fun a : Arr ℝ ι n 1 => a (fun _ => (x, i))) hq
    simpa [arr, oneArr, A] using he.symm
  have hall : ∀ᵐ q ∂ν, ∀ p ∈ planes n, ∀ x, rotField (planeGen p.1 p.2) q x = 0 := by
    rw [ae_all_iff]
    intro p
    by_cases hm : p ∈ planes n
    · filter_upwards [hae p hm] with q hq using fun _ => hq
    · exact Filter.Eventually.of_forall fun _ h => (hm h).elim
  have hne : Nonempty ι := Fintype.card_pos_iff.mp hcard
  let x := Classical.choice hne
  have hf : ∀ᵐ q ∂ν, False := by
    filter_upwards [hall] with q hq
    have hr := (LabelBasis.proof Unit n).2.2.1 (q x)
    have hsum : (∑ p ∈ planes n, ‖Matrix.toEuclideanLin (planeGen p.1 p.2)
        (q x : Amb n)‖ ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simpa [rotField] using hq p hp x
    rw [hsum] at hr
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact hν (by simpa using hf)

end SigmaModel.Bg.CostSmooth
