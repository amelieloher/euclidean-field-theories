module

public import SigmaModel.Proofs.FieldLocal.Local.Closed
public import SigmaModel.Proofs.FieldLocal.Local.CutoffMap
public import SigmaModel.Proofs.FieldLocal.Local.SchwartzMultiplication
public import SigmaModel.Proofs.FieldLocal.Local.ClosedConditions
public import SigmaModel.Statements.FieldLocal.Versions
public import SigmaModel.Proofs.Field.Unique.VersionUnique
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# `FieldLocalVersions` (L499–L504, L8297, L8309–L8313)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

namespace FieldLocalProof

private theorem limitKernel_zero (h : E2 → ℝ) (t : ℝ) : limitKernel h t (fun _ => 0) = 0 := by
  funext z
  simp [limitKernel, planeHeat]

private theorem noise_zero {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    (hdata : IsLimitData P E W) : ∀ᵐ o ∂P, W 0 o = 0 := by
  have hm : Measurable (W 0) := hdata.measurable_noise 0 MemLp.zero
  have : P.map (W 0) = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext ξ
    have h := hdata.charFun 1 (fun _ => 0) (fun _ => ξ) (fun _ => 1) (fun _ => MemLp.zero)
      measurable_const ⟨1, by simp⟩
    rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, integral_const, probReal_univ,
      one_smul, Pi.zero_apply, mul_zero] at h
    rw [charFun_dirac]
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [show (fun o => Complex.exp (↑(inner ℝ (W 0 o) ξ) * Complex.I)) =
      fun o => Complex.exp (Complex.I * ↑(inner ℝ ξ (W 0 o))) from ?_]
    · simpa using h
    · funext o; rw [real_inner_comm, mul_comm]
  have h0 : ∀ᵐ y ∂(P.map (W 0)), y = 0 := by rw [this, ae_dirac_eq]; simp
  exact ae_of_ae_map hm.aemeasurable h0

end FieldLocalProof

open FieldLocalProof

theorem FieldLocalVersions.proof : FieldLocalVersions.Stmt := by
  classical
  intro n hn h hh T ε hT hε χ hχ hker Ω _ P _ E W hdata Y hY
  let : SecondCountableTopology (PathSpace n ε T) := secondCountable_path n ε T
  have hcompat : ∀ᵐ o ∂P, ∀ i j : ℕ, i < j → ∀ (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)),
      (Y i o t).toDistr g = (Y j o t).toDistr (SchwartzMap.smulLeftCLM ℂ (χ i) g) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i < j
    · obtain ⟨M, hM⟩ := pathMap n ε T hε (χ i) (hχ.compactSupport i)
      have hV : IsLimitPath P E W h (fun x => (χ i x).re) (fun o => M (Y j o)) := by
        intro t g
        filter_upwards [(hY j).2 t (SchwartzMap.smulLeftCLM ℂ (χ i) g)] with o ho
        rw [hM, ho]
        have key (x : E2) (y : ℂ) (hy : y = χ i x * g x) :
            y.re * (χ j x).re = (g x).re * (χ i x).re ∧
              y.im * (χ j x).re = (g x).im * (χ i x).re := by
          subst hy
          by_cases hx : x ∈ tsupport (χ i)
          · rw [hχ.oneOnSupport i j hij hx, Complex.mul_re, Complex.mul_im, hχ.isReal i x]
            simp only [Complex.one_re]
            constructor <;> ring
          · rw [image_eq_zero_of_notMem_tsupport hx]; simp
        have h1 : (fun x => (SchwartzMap.smulLeftCLM ℂ (χ i) g x).re * (χ j x).re) =
            fun x => (g x).re * (χ i x).re := funext fun x => (key x _ (smul_apply _ _ x)).1
        have h2 : (fun x => (SchwartzMap.smulLeftCLM ℂ (χ i) g x).im * (χ j x).re) =
            fun x => (g x).im * (χ i x).re := funext fun x => (key x _ (smul_apply _ _ x)).2
        rw [h1, h2]
      have := FieldCutoffVersionUnique.proof n ε T hε hT h (fun x => (χ i x).re)
        ((hχ.compactSupport i).comp_left (g := Complex.re) (by simp)) Ω P E W _ _ (hY i).2 hV
      filter_upwards [this] with o ho _ t g
      rw [ho, hM]
    · exact Eventually.of_forall fun o hij' => absurd hij' hij
  have hreal : ∀ᵐ o ∂P, ∀ j (t : Set.Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)), (∀ x, (g x).im = 0) →
      ∀ c, ((Y j o t).toDistr g c).im = 0 := by
    rw [ae_all_iff]; intro j
    let I := Set.Icc (0 : ℝ) T × {g : 𝓢(E2, ℂ) // ∀ x, (g x).im = 0} × Fin n
    let C : I → Set (PathSpace n ε T) := fun i => {u | ((u i.1).toDistr i.2.1.val i.2.2).im = 0}
    have hC (i : I) : IsClosed (C i) :=
      isClosed_eq (Complex.continuous_im.comp ((PiLp.continuous_apply 2 _ i.2.2).comp
        ((continuous_pairing _).comp (continuous_eval_const i.1)))) continuous_const
    have := ae_mem_iInter C hC P (Y j) (by
      rintro ⟨t, ⟨g, hg⟩, c⟩
      filter_upwards [(hY j).2 t g, noise_zero hdata] with o ho h0
      change ((Y j o t).toDistr g c).im = 0
      rw [ho]
      have : (fun x => (g x).im * (χ j x).re) = fun _ => 0 := by funext x; rw [hg, zero_mul]
      rw [this]
      simp [limitField, limitKernel_zero, h0, toC])
    filter_upwards [this] with o ho t g hg c
    exact ho (t, ⟨g, hg⟩, c)
  obtain ⟨Z, hZ, hZY⟩ := lift_ae (χ := χ) P Y (fun j => (hY j).1) (by
    filter_upwards [hcompat, hreal] with o h1 h2
    exact ⟨⟨fun j => Y j o, h1, h2⟩, rfl⟩)
  have hsph : ∀ᵐ o ∂P, E o ∈ Metric.sphere (0 : Amb n) 1 := by
    apply ae_of_ae_map hdata.measurable_dir.aemeasurable
      (p := fun v => v ∈ Metric.sphere (0 : Amb n) 1)
    rw [hdata.uniform]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable
      (p := fun v => v ∈ Metric.sphere (0 : Amb n) 1)
      Metric.isClosed_sphere.measurableSet).mpr (Eventually.of_forall fun v => v.2)
  let e : Amb n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1
  have he : e ∈ Metric.sphere (0 : Amb n) 1 := by simp [e]
  have hset : MeasurableSet (E ⁻¹' Metric.sphere (0 : Amb n) 1) :=
    hdata.measurable_dir Metric.isClosed_sphere.measurableSet
  let V : Ω → Amb n := fun o => if E o ∈ Metric.sphere (0 : Amb n) 1 then E o else e
  have hV (o : Ω) : V o ∈ Metric.sphere (0 : Amb n) 1 := by
    by_cases ho : E o ∈ Metric.sphere (0 : Amb n) 1
    · simp only [V, ite_eq_left ho]; exact ho
    · simp only [V, ite_eq_right ho]; exact he
  let D : Ω → Sph n := fun o => ⟨V o, hV o⟩
  have hDv (o : Ω) : (D o : Amb n) = if E o ∈ Metric.sphere (0 : Amb n) 1 then E o else e := rfl
  have hD : Measurable D :=
    (Measurable.ite hset hdata.measurable_dir measurable_const).subtype_mk
  refine ⟨D, Z, hdata.measurable_dir.prodMk hZ, hD.prodMk hZ, ?_, ?_, ?_⟩
  · filter_upwards [hsph] with o ho
    rw [hDv, ite_eq_left ho]
  · intro j t g
    filter_upwards [hZY, (hY j).2 t g] with o h1 h2
    rw [h1]
    exact h2
  · intro j
    filter_upwards [hZY] with o ho using ho j

end SigmaModel
