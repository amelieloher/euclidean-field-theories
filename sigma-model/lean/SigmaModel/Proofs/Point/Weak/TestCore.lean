module

public import SigmaModel.Proofs.Field.Dual.Conditional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Countable local-test cores and continuity of their weak pairings, L7559–L7566. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointWeakAux

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Values and first derivatives of a local test in the uniform topology. -/
abbrev TestSpace (ι : Type) (n : ℕ) :=
  C(Config ι n, ℂ) × (ι → Fin n → C(Config ι n, ℂ))

/-- Embed smooth tests by their values and gradient components. -/
noncomputable def testGraph (G : LocalFun ι n) : TestSpace ι n :=
  (⟨G.val, PointDual.continuous_val G⟩,
    fun x k => ⟨fun q => G.grad q x k,
      (PiLp.continuous_apply 2 _ k).comp (PointDual.continuous_grad G x)⟩)

/-- A single countable smooth family is dense in the uniform first-derivative graph. -/
theorem exists_test_core (ι : Type) [Fintype ι] (n : ℕ) :
    ∃ A : Set (LocalFun ι n), A.Countable ∧
      Set.range testGraph ⊆ closure (testGraph '' A) := by
  classical
  let : SecondCountableTopology C(Config ι n, ℂ) := inferInstance
  let : SecondCountableTopology (Fin n → C(Config ι n, ℂ)) := inferInstance
  let : SecondCountableTopology (ι → Fin n → C(Config ι n, ℂ)) := inferInstance
  let : SecondCountableTopology (TestSpace ι n) := inferInstance
  obtain ⟨D, hDc, hDr, hD⟩ := TopologicalSpace.exists_countable_dense_subset
    (Set.range (testGraph : LocalFun ι n → TestSpace ι n))
  have hp (d : D) := hDr d.property
  let lift (d : D) := (hp d).choose
  let := hDc.to_subtype
  refine ⟨Set.range lift, Set.countable_range _, hD.trans (closure_mono ?_)⟩
  intro d hd
  exact ⟨lift ⟨d, hd⟩, Set.mem_range_self _, (hp ⟨d, hd⟩).choose_spec⟩

variable {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

/-- Pairing an L² coefficient against a continuous test varies continuously in the uniform norm. -/
theorem continuous_integral_mul {f : Config ι n → ℂ} (hf : MemLp f 2 ν) :
    Continuous (fun g : C(Config ι n, ℂ) => ∫ q, f q * g q ∂ν) := by
  let L := (hf.star).toLp (star f)
  have h : (fun g : C(Config ι n, ℂ) => ∫ q, f q * g q ∂ν) =
      fun g => ⟪L, ContinuousMap.toLp 2 ν ℂ g⟫_ℂ := by
    funext g
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf.star).coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν g]
      with q hq hg
    change f q * g q = (ContinuousMap.toLp 2 ν ℂ g) q * star (L q)
    rw [hg, show L q = star (f q) from hq, star_star, mul_comm]
  rw [h]
  exact continuous_const.inner (ContinuousMap.toLp 2 ν ℂ).continuous

/-- Multiplication by a continuous bounded factor preserves L² on a compact space. -/
theorem memLp_mul_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : Continuous g) :
    MemLp (fun q => f q * g q) 2 μ := by
  exact hf.mul (hg.memLp_of_hasCompactSupport (μ := μ) (p := ⊤)
    (HasCompactSupport.of_compactSpace _))

/-- Closure of the weak equation from a common countable local-test core. -/
theorem weak_eq_of_core (F : Config ι n → ℂ) (B : Config ι n → ι → Fin n → ℂ)
    (hF : MemLp F 2 ν) (hB : ∀ x k, MemLp (fun q => B q x k) 2 ν)
    {A : Set (LocalFun ι n)} (hA : Set.range testGraph ⊆ closure (testGraph '' A))
    (h : ∀ G ∈ A, (∫ q, F q * G.val q ∂ν) =
      ∫ q, ∑ x, ∑ k, B q x k * G.grad q x k ∂ν) :
    ∀ G : LocalFun ι n, (∫ q, F q * G.val q ∂ν) =
      ∫ q, ∑ x, ∑ k, B q x k * G.grad q x k ∂ν := by
  let L (g : TestSpace ι n) := ∫ q, F q * g.1 q ∂ν
  let M (g : TestSpace ι n) := ∑ x, ∑ k, ∫ q, B q x k * g.2 x k q ∂ν
  have hL : Continuous L := (continuous_integral_mul hF).comp continuous_fst
  have hM : Continuous M := continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun k _ =>
    (continuous_integral_mul (hB x k)).comp
      ((continuous_apply k).comp ((continuous_apply x).comp continuous_snd))
  have hEq (G : LocalFun ι n) : M (testGraph G) =
      ∫ q, ∑ x, ∑ k, B q x k * G.grad q x k ∂ν := by
    symm
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [integral_finsetSum]
      · rfl
      intro k _
      exact (memLp_mul_continuous (hB x k)
        ((PiLp.continuous_apply 2 _ k).comp (PointDual.continuous_grad G x))).integrable
        (by norm_num)
    · intro x _
      exact integrable_finsetSum _ fun k _ =>
        (memLp_mul_continuous (hB x k)
          ((PiLp.continuous_apply 2 _ k).comp (PointDual.continuous_grad G x))).integrable
          (by norm_num)
  intro G
  have hz := closure_minimal (s := testGraph '' A) (t := {g | L g = M g})
    (by
      rintro _ ⟨g, hg, rfl⟩
      change L (testGraph g) = M (testGraph g)
      rw [hEq]
      exact h g hg)
    (isClosed_eq hL hM) (hA (Set.mem_range_self G))
  change L (testGraph G) = M (testGraph G) at hz
  exact hz.trans (hEq G)

end SigmaModel.PointWeakAux
