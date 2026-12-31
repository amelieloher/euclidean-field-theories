module

public import SigmaModel.Proofs.Field.Reverse.WindowLaws
import all SigmaModel.Proofs.Bg.Lp.Step.LyonsZheng
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# The discrete mesh estimate for `FieldReverse`

The forward and reversed sums in L8087 are realized using finite conditional
means. Both sums use the even increments of the same stationary transition.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SigmaModel.FieldReverse

open Bg

noncomputable section

variable {R n : ℕ} [NeZero R] {β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q : ℝ≥0 → Ω → Config (Site R R) n}
variable {Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ)}
variable {K : ℝ≥0 → Kernel (Config (Site R R) n) (Config (Site R R) n)}
variable [IsFiniteMeasure (torusLaw β R R n)] [∀ t, IsMarkovKernel (K t)]

local notation "State" => Config (Site R R) n
local notation "π" => torusLaw β R R n

private theorem continuous_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → ℝ} (hf : Continuous f)
    (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem centered_orthogonal (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (s h : ℝ≥0) (j : ℕ) (G : C(State, ℝ)) (W : C(Fin (j + 1) → State, ℝ)) :
    ∫ o, W (fun i => q (s + (i.val : ℝ≥0) * h) o) *
      (G (q (s + (j + 1) * h) o) - Q h G (q (s + j * h) o)) ∂P = 0 := by
  let v := fun o => ((fun i : Fin (j + 1) => q (s + (i.val : ℝ≥0) * h) o),
    q (s + (j + 1) * h) o)
  have hv : Measurable v :=
    (measurable_pi_iff.mpr fun i => hq.measurable _).prodMk (hq.measurable _)
  let f := fun z : (Fin (j + 1) → State) × State =>
    W z.1 * (G z.2 - Q h G (z.1 (Fin.last j)))
  have hf : Continuous f := by dsimp [f]; fun_prop
  change (∫ o, f (v o) ∂P) = 0
  rw [← show (∫ z, f z ∂P.map v) = _ from
    integral_map hv.aemeasurable hf.measurable.aestronglyMeasurable]
  rw [show P.map v = _ from mesh_map hn hR hβ hq hF hQ hK s h j]
  let ν := P.map (fun o (i : Fin (j + 1)) => q (s + (i.val : ℝ≥0) * h) o)
  let κ := (K h).comap (fun x : Fin (j + 1) → State => x (Fin.last j))
    (measurable_pi_apply _)
  change (∫ z, f z ∂(ν ⊗ₘ κ)) = 0
  have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (P.map _))
  have : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hi : Integrable f (ν ⊗ₘ κ) :=
    Integrable.of_bound hf.measurable.aestronglyMeasurable M (.of_forall fun z => hM z trivial)
  rw [Measure.integral_compProd hi]
  have he (x : Fin (j + 1) → State) :
      ∫ y, W x * (G y - Q h G (x (Fin.last j))) ∂K h (x (Fin.last j)) = 0 := by
    rw [integral_const_mul, integral_sub (continuous_integrable G.continuous _)
      (integrable_const _), integral_const, hK h G (x (Fin.last j))]
    simp
  simp only [f, κ, Kernel.comap_apply, he, integral_zero]

private theorem centered_integral_le (m : ℕ) (hm : 1 ≤ m)
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x) (h : ℝ≥0) (G : C(State, ℝ)) :
    (∫ z : State × State, (G z.2 - Q h G z.1) ^ (2 * m) ∂(π ⊗ₘ K h)) ≤
      (4 : ℝ) ^ m * (∫ z : State × State, (G z.2 - G z.1) ^ (2 * m) ∂(π ⊗ₘ K h)) := by
  have hc₁ : Continuous (fun z : State × State => (G z.2 - Q h G z.1) ^ (2 * m)) := by
    fun_prop
  have hc₂ : Continuous (fun z : State × State => (G z.2 - G z.1) ^ (2 * m)) := by fun_prop
  have hi₁ := continuous_integrable hc₁ (π ⊗ₘ K h)
  have hi₂ := continuous_integrable hc₂ (π ⊗ₘ K h)
  rw [Measure.integral_compProd hi₁, Measure.integral_compProd hi₂, ← integral_const_mul]
  refine integral_mono ?_ ?_ (fun x => ?_)
  · refine ((Measure.integrable_compProd_iff hi₁.1).mp hi₁).2.congr ?_
    exact .of_forall fun x => integral_congr_ae (.of_forall fun y =>
      Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _))
  · refine (((Measure.integrable_compProd_iff hi₂.1).mp hi₂).2.congr ?_).const_mul _
    exact .of_forall fun x => integral_congr_ae (.of_forall fun y =>
      Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _))
  · let d := G (x) - Q h G x
    let a := fun y => G y - G x
    have ha : Continuous a := G.continuous.sub continuous_const
    have hJ := (even_two_mul m).convexOn_pow (𝕜 := ℝ) |>.map_integral_le
      (continuous_id.pow _).continuousOn isClosed_univ (.of_forall fun _ => trivial)
      (continuous_integrable ha (K h x)) (continuous_integrable (ha.pow _) (K h x))
    have hmean : ∫ y, a y ∂K h x = -d := by
      rw [integral_sub (continuous_integrable G.continuous _) (integrable_const _)]
      simp [hK h G x, d]
    rw [hmean, (even_two_mul m).neg_pow] at hJ
    have hpoint (y : State) : (G y - Q h G x) ^ (2 * m) ≤
        (4 : ℝ) ^ m / 2 * (a y ^ (2 * m) + d ^ (2 * m)) := by
      have h := LyonsZheng.even_sub_pow (a y) (-d) m hm
      rw [(even_two_mul m).neg_pow] at h
      convert h using 1
      congr 1
      simp only [a, d]
      ring
    calc
      _ ≤ ∫ y, (4 : ℝ) ^ m / 2 * (a y ^ (2 * m) + d ^ (2 * m)) ∂K h x :=
        integral_mono (continuous_integrable (by fun_prop) _)
          (((continuous_integrable (ha.pow _) _).add (integrable_const _)).const_mul _) hpoint
      _ = (4 : ℝ) ^ m / 2 * ((∫ y, a y ^ (2 * m) ∂K h x) + d ^ (2 * m)) := by
        have hi := integral_add (μ := K h x)
          (f := fun y => a y ^ (2 * m)) (g := fun _ => d ^ (2 * m))
          (continuous_integrable (ha.pow _) _) (integrable_const _)
        rw [integral_const_mul, hi]
        simp
      _ ≤ (4 : ℝ) ^ m * (∫ y, a y ^ (2 * m) ∂K h x) := by
        nlinarith [mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ (4 : ℝ) ^ m / 2)]


omit [IsFiniteMeasure (torusLaw β R R n)] in
private theorem reflected_mesh_integral (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (s h : ℝ≥0) (N j : ℕ) (hj : j < N)
    {f : (Fin (j + 1) → State) × State → ℝ} (hf : Continuous f) :
    ∫ o, f ((fun i => q (s + (i.val : ℝ≥0) * h) o), q (s + (j + 1) * h) o) ∂P =
      ∫ o, f ((fun i => q (s + ((N - i.val : ℕ) : ℝ≥0) * h) o),
        q (s + ((N - (j + 1) : ℕ) : ℝ≥0) * h) o) ∂P := by
  let T := s + s + (N : ℝ≥0) * h
  have he (i : ℕ) (hi : i ≤ N) : T = s + ((N - i : ℕ) : ℝ≥0) * h + (s + i * h) := by
    have hc : ((N - i : ℕ) : ℝ≥0) + i = N := by exact_mod_cast Nat.sub_add_cancel hi
    dsimp [T]
    rw [← hc, add_mul]
    ring
  have ht (i : ℕ) (hi : i ≤ N) : s + i * h ≤ T := by
    rw [he i hi]
    exact le_add_left le_rfl
  have hr := reflected_map hn hR hβ hq T
    (fun i : Fin (j + 1) => s + (i.val : ℝ≥0) * h) (s + ((j + 1 : ℕ) : ℝ≥0) * h)
    (fun i => ht i (by omega)) (ht (j + 1) (by omega))
  have hre (i : ℕ) (hi : i ≤ N) : T - (s + i * h) = s + ((N - i : ℕ) : ℝ≥0) * h :=
    tsub_eq_of_eq_add (he i hi)
  have hv (t : Fin (j + 1) → ℝ≥0) (u : ℝ≥0) :
      Measurable (fun o => ((fun i => q (t i) o), q u o)) :=
    (measurable_pi_iff.mpr fun i => hq.measurable (t i)).prodMk (hq.measurable u)
  have hrl := congrArg (fun ν => ∫ z, f z ∂ν) hr
  rw [integral_map (hv _ _).aemeasurable hf.measurable.aestronglyMeasurable,
    integral_map (hv _ _).aemeasurable hf.measurable.aestronglyMeasurable] at hrl
  have hi (i : Fin (j + 1)) := hre i.val (by omega)
  have hj' := hre (j + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hj' hrl
  rw [hj'] at hrl
  simpa only [hi] using hrl

/-- The mesh reversal bound, expressed solely in terms of a raw one-step moment bound. -/
theorem mesh_moment (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (hF : IsProcessFeller Q)
    (hQ : ∀ (t : ℝ≥0) f, heat π t (continuousToL2 π f) = continuousToL2 π (Q t f))
    (hK : ∀ t f x, Q t f x = ∫ y, f y ∂K t x)
    (G : C(State, ℝ)) (m : ℕ) (hm : 1 ≤ m) (s h : ℝ≥0) (N : ℕ) (y : ℝ)
    (hy : ∀ u : ℝ≥0, ∫ o, (G (q (u + h) o) - G (q u o)) ^ (2 * m) ∂P ≤ y) :
    ∫ o, ((G (q (s + N * h) o) + Q h G (q (s + N * h) o)) -
      (G (q s o) + Q h G (q s o))) ^ (2 * m) ∂P ≤
      4 ^ m * ((3 * 4 ^ m * N) ^ m * (4 ^ m * y)) := by
  let X := fun (j : ℕ) o => q (s + (j : ℝ≥0) * h) o
  let F := Q h G
  have hG : ∀ x, |G x| ≤ ‖G‖ := G.norm_coe_le_norm
  have hFbound : ∀ x, |F x| ≤ ‖G‖ := fun x =>
    (F.norm_coe_le_norm x).trans
      (((Q h).le_opNorm G).trans ((mul_le_mul_of_nonneg_right (hF.contractive h)
        (norm_nonneg _)).trans_eq (one_mul _)))
  have hf (j : ℕ) :
      ∫ o, (G (X (j + 1) o) - F (X j o)) ^ (2 * m) ∂P ≤ 4 ^ m * y := by
    let u := s + (j : ℝ≥0) * h
    have he : s + ((j + 1 : ℕ) : ℝ≥0) * h = u + h := by push_cast; dsimp [u]; ring
    have hv := (hq.measurable u).prodMk (hq.measurable (u + h))
    have hc₁ : Continuous (fun z : State × State => (G z.2 - F z.1) ^ (2 * m)) := by fun_prop
    have hc₂ : Continuous (fun z : State × State => (G z.2 - G z.1) ^ (2 * m)) := by fun_prop
    have hc := centered_integral_le (β := β) m hm hK h G
    rw [← pair_map hn hR hβ hq hF hQ hK u h,
      integral_map hv.aemeasurable hc₁.measurable.aestronglyMeasurable,
      integral_map hv.aemeasurable hc₂.measurable.aestronglyMeasurable] at hc
    simpa only [X, he] using hc.trans (mul_le_mul_of_nonneg_left (hy u) (by positivity))
  have hb (j : ℕ) (hj : j < N) :
      ∫ o, (G (X (N - (j + 1)) o) - F (X (N - j) o)) ^ (2 * m) ∂P ≤ 4 ^ m * y := by
    let f := fun z : (Fin (j + 1) → State) × State =>
      (G z.2 - F (z.1 (Fin.last j))) ^ (2 * m)
    have hc : Continuous f := by dsimp [f]; fun_prop
    have he := reflected_mesh_integral hn hR hβ hq s h N j hj hc
    have he' : (∫ o, (G (X (j + 1) o) - F (X j o)) ^ (2 * m) ∂P) =
        ∫ o, (G (X (N - (j + 1)) o) - F (X (N - j) o)) ^ (2 * m) ∂P := by
      simpa only [f, X, Fin.val_last, Nat.cast_add, Nat.cast_one] using he
    exact he'.symm.trans_le (hf j)
  have ho (j : ℕ) :
      let W : C(Fin (j + 1) → State, ℝ) := ⟨fun x =>
        (∑ i : Fin j, (G (x i.succ) - F (x i.castSucc))) ^ (2 * m - 1), by fun_prop⟩
      ∫ o, W (fun i => X i.val o) * (G (X (j + 1) o) - F (X j o)) ∂P = 0 := by
    intro W
    simpa only [X, F, Nat.cast_add, Nat.cast_one] using
      centered_orthogonal hn hR hβ hq hF hQ hK s h j G W
  have h0f (j : ℕ) :
      ∫ o, (∑ i ∈ Finset.range j, (G (X (i + 1) o) - F (X i o))) ^ (2 * m - 1) *
        (G (X (j + 1) o) - F (X j o)) ∂P = 0 := by
    have hsum (o : Ω) := Fin.sum_univ_eq_sum_range
      (fun i : ℕ => G (X (i + 1) o) - F (X i o)) j
    simpa only [ContinuousMap.coe_mk, Fin.val_succ, Fin.val_castSucc, hsum] using ho j
  have h0b (j : ℕ) (hj : j < N) :
      ∫ o, (∑ i ∈ Finset.range j, (G (X (N - (i + 1)) o) - F (X (N - i) o))) ^ (2 * m - 1) *
        (G (X (N - (j + 1)) o) - F (X (N - j) o)) ∂P = 0 := by
    let f := fun z : (Fin (j + 1) → State) × State =>
      (∑ i : Fin j, (G (z.1 i.succ) - F (z.1 i.castSucc))) ^ (2 * m - 1) *
        (G z.2 - F (z.1 (Fin.last j)))
    have hc : Continuous f := by dsimp [f]; fun_prop
    have he := reflected_mesh_integral hn hR hβ hq s h N j hj hc
    rw [← h0f j]
    have hfSum (o : Ω) := Fin.sum_univ_eq_sum_range
      (fun i : ℕ => G (q (s + ((i : ℝ≥0) + 1) * h) o) - F (q (s + (i : ℝ≥0) * h) o)) j
    have hbSum (o : Ω) := Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      G (q (s + ((N - (i + 1) : ℕ) : ℝ≥0) * h) o) -
        F (q (s + ((N - i : ℕ) : ℝ≥0) * h) o)) j
    simpa only [f, X, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      hfSum, hbSum, Nat.cast_add, Nat.cast_one] using he.symm
  have h := LyonsZheng.proof.2.2 Ω State P m X G F ‖G‖ (4 ^ m * y) N hm
    (fun _ => hq.measurable _) G.continuous.measurable F.continuous.measurable
    hG hFbound (fun j _ => hf j) hb (fun j _ => h0f j) h0b
  simpa only [X, F, Nat.cast_zero, zero_mul, add_zero] using h

end

end SigmaModel.FieldReverse
