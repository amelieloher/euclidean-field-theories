module

public import SigmaModel.Proofs.Step.Orbit.HessianCovariance
public import SigmaModel.Proofs.Step.Orbit.SegmentBudget
public import SigmaModel.Proofs.Step.Orbit.EvenOrbit
public import SigmaModel.Proofs.Step.Orbit.ChartEven
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Deterministic fourth-order bound in the common fixed-pole chart after square
averaging (L1859–L1864). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter Set DensityTransferBound
open scoped Topology

theorem anchored_chart_zero {G : Type} {n : ℕ} (I : Finset G) (e : Sph n)
    (w : G → ℝ) : anchoredChart I e w 0 = fun _ => e := by
  classical
  have hh : chartSpin e 0 = e := by
    apply Subtype.ext
    simp [chartSpin, tang]
  funext y
  simp [anchoredChart, tang, hh]

theorem anchored_chart_even {G : Type} [AddCommGroup G] {n r : ℕ} {𝕜 : Type}
    [RCLike 𝕜] (T : Periods G) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
    (f : Config G n → 𝕜) (u N : ℝ) (hf : T.IsTermAt r u x Q E f N)
    (I : Finset G) (e : Sph n) (w : G → ℝ) (z : I → Amb n) :
    f (anchoredChart I e w (-z)) = f (anchoredChart I e w z) := by
  classical
  let R := (ℝ ∙ (e : Amb n)).reflection
  have hR : R (e : Amb n) = e :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have heq : anchoredChart I e w (-z) = rotConfig R (anchoredChart I e w z) := by
    funext y
    unfold anchoredChart rotConfig
    dsimp only
    by_cases hy : y ∈ I
    · rw [dite_eq_left hy, dite_eq_left hy]
      apply Subtype.ext
      have h := (chart_tangent_reflection e (w y • tang (e : Amb n) (z ⟨y, hy⟩))).symm
      change (chartSpin e (w y • tangL (e : Amb n) (-z ⟨y, hy⟩)) : Amb n) =
        R (chartSpin e (w y • tangL (e : Amb n) (z ⟨y, hy⟩)) : Amb n)
      rw [map_neg, smul_neg]
      exact h
    · rw [dite_eq_right hy, dite_eq_right hy]
      exact Subtype.ext hR.symm
  rw [heq]
  exact hf.invariant _ _

open Classical in
theorem graph_start_mem {G : Type} [AddCommGroup G] (T : Periods G)
    (E : Finset (EdgeOf G)) (k : EdgeOf G) (hk : k ∈ E) : k.1 ∈ T.sites E :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hk)

open Classical in
theorem graph_tip_mem {G : Type} [AddCommGroup G] (T : Periods G)
    (E : Finset (EdgeOf G)) (k : EdgeOf G) (hk : k ∈ E) : T.tip k ∈ T.sites E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip hk)

private theorem det_coeff_bound (p A C N H t s : ℝ)
    (hp : 0 ≤ p) (_hA : 0 ≤ A) (hC : 0 ≤ C) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (_hs : 0 ≤ s) (hs8 : s ≤ 8) (hH' : H ≤ C * N) :
    s * (p * (C * N) * (3 * A) ^ 4 + 3 * 2 ^ 3 * H * A ^ 2) * t ^ 4 ≤
      8 * C * (1 + p * (3 * A) ^ 4 + 3 * 2 ^ 3 * A ^ 2) * N * t ^ 4 := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 8 * (p * (C * N) * (3 * A) ^ 4 + 3 * 2 ^ 3 * (C * N) * A ^ 2) := by gcongr
    _ ≤ 8 * (C * N + p * (C * N) * (3 * A) ^ 4 + 3 * 2 ^ 3 * (C * N) * A ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith only [mul_nonneg hC hN]
    _ = _ := by ring

private theorem second_jet_symmetric {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E)
    (hf : ContDiffAt ℝ 2 f x) (v : Fin 2 → E) (σ : Equiv.Perm (Fin 2)) :
    iteratedFDeriv ℝ 2 f x (v ∘ σ) = iteratedFDeriv ℝ 2 f x v := by
  have htwo (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  rcases htwo (σ 0) with h₀ | h₀ <;> rcases htwo (σ 1) with h₁ | h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · simp only [Function.comp_apply, h₀, h₁]
  · simpa only [Function.comp_apply, h₀, h₁] using
      (hf.isSymmSndFDerivAt (by simp)).eq (v 1) (v 0)
  · exact (hne (h₀.trans h₁.symm)).elim

open Classical in
theorem deterministic_chart_budget (n r : ℕ) (hr : 4 ≤ r) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [RCLike 𝕜]
        (x : Lattice) (Q : Finset Lattice) (E : Finset (EdgeOf Lattice))
        (f : Config Lattice n → 𝕜) (e : Sph n) (u N t : ℝ) (g : StepGrid)
        (P : Lattice → Lattice → ℝ) (S : Finset Lattice) (v : Lattice → D → Amb n)
        (sym : Finset (Bool × Bool × Bool)),
      0 < u → 0 ≤ t → t ≤ 1 → Periods.plane.IsTermAt r u x Q E f N →
      (sym = turnCodes ∨ sym = Finset.univ) →
      f (fun _ => e) = 0 →
      (∀ (v : Amb n) (h : IsFrame (e : Amb n) v) (μ : Fin 2),
        iteratedDeriv 2 (fun s : ℝ => f fun y => tilt h (s * (y μ - x μ : ℤ))) 0 = 0) →
      let I := Periods.plane.sites E
      let w (y : Lattice) := min 1 (u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8)
      let F := fun z => f (anchoredChart I e w z)
      let a := fun γ z (i : I) =>
        (w i)⁻¹ • ∑ Y ∈ S, predLinear g P x (turnAt γ x i - x) Y • v Y z
      let b := fun γ z (i : I) =>
        (w i)⁻¹ • ∑ Y ∈ S, predQuadratic g P x (turnAt γ x i - x) Y • v Y z
      ∀ c : (Bool × Bool × Bool) → D → I → Amb n,
      (∀ γ ∈ sym, LiftFlatScore.JetAt 3 (a γ) 0 (A * t)) →
      (∀ γ ∈ sym, LiftFlatScore.JetAt 3 (b γ) 0 (A * t ^ 2)) →
      (∀ γ ∈ sym, LiftFlatScore.JetAt 3 (c γ) 0 (A * t ^ 3)) →
      let q := fun γ => a γ 0 + b γ 0 + c γ 0
      (∀ γ, ∀ i : I, ‖w i • tang (e : Amb n) (q γ i)‖ ≤ 1 / 2) →
      (∀ γ k, ∀ hk : k ∈ E,
        let i : I := ⟨k.1, graph_start_mem Periods.plane E k hk⟩
        let i' : I := ⟨Periods.plane.tip k, graph_tip_mem Periods.plane E k hk⟩
        ‖w i' • tang (e : Amb n) (q γ i') - w i • tang (e : Amb n) (q γ i)‖ ≤ u / 2) →
      LiftFlatScore.JetAt 3 (fun z => ∑ γ ∈ sym, F (a γ z + b γ z + c γ z)) 0
        (C * N * t ^ 4) := by
  classical
  obtain ⟨C₀, hC₀, hseg⟩ := anchored_segment_budget n r
  let p := ∑ k ∈ Finset.range 4, (Fintype.card (OrderedFinpartition k) : ℝ)
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨8 * C₀ * (1 + p * (3 * A) ^ 4 + 3 * 2 ^ 3 * A ^ 2), by positivity, ?_⟩
  intro D 𝕜 _ _ _ x Q E f e u N t g P S v sym hu ht ht1 hf hsym hzero htest
    I w F a b c ha hb hc q hq hchord
  have hN : 0 ≤ N := (norm_nonneg _).trans
    (Tools.jetLe_value hf.bound.2 hu (fun _ => e) (by intro k _; simp [Periods.diff, hu]))
  let W : Set (I → Amb n) := {z | ∃ γ : Bool × Bool × Bool, z ∈ segment ℝ 0 (q γ)}
  have h0W : (0 : I → Amb n) ∈ W := ⟨(false, false, false), left_mem_segment ℝ _ _⟩
  have hW (z : I → Amb n) (hz : z ∈ W) : segment ℝ 0 z ⊆ W := by
    obtain ⟨γ, hγ⟩ := hz
    intro y hy
    exact ⟨γ, (convex_segment (𝕜 := ℝ) (0 : I → Amb n) (q γ)).segment_subset
      (left_mem_segment ℝ _ _) hγ hy⟩
  have hF (z : I → Amb n) (hz : z ∈ W) : LiftFlatScore.JetAt r F z (C₀ * N) := by
    obtain ⟨γ, hγ⟩ := hz
    exact hseg Periods.plane x Q E f e u N hu hf 0 (q γ)
      (by intro i; simp [tang]) (hq γ) (by intro k hk; simp [tang]; positivity)
      (hchord γ) z hγ
  have hF₂ : ContDiffAt ℝ 2 F 0 := (hF 0 h0W).smooth.of_le (by exact_mod_cast (show 2 ≤ r by omega))
  have hEven : (fun z => F (-z)) =ᶠ[𝓝 0] F :=
    Eventually.of_forall fun z => anchored_chart_even Periods.plane x Q E f u N hf I e w z
  let H := fderiv ℝ (fderiv ℝ F) 0
  let B : (I → Amb n) →ₗ[ℝ] (I → Amb n) →ₗ[ℝ] 𝕜 :=
    { toFun := fun z => (H z).toLinearMap
      map_add' := by intro z z'; ext z''; simp [map_add]
      map_smul' := by intro t z; ext z'; simp [map_smul] }
  have hHsym (z z' : I → Amb n) : H z z' = H z' z :=
    (hF₂.isSymmSndFDerivAt (by simp)).eq z z'
  have hcancel := chart_affine_hessian x Q E f e w u N r hf
    (fun y _ => ne_of_gt (lt_min zero_lt_one (by positivity))) htest hF₂ hEven
  have hzeros (z : D) :=
    array_hessian_cancellations I S g P x (fun i => w i) (fun Y => v Y z) B
      sym hsym hHsym hcancel.1 hcancel.2
  have h := even_orbit_budget 3 (by decide) F W sym a b c 0 H ht ht1 hA
    (by positivity : 0 ≤ C₀ * N) hW h0W
    (fun z hz => (hF z hz).smooth.of_le (by exact_mod_cast hr))
    (fun z hz => (hF z hz).norm_le 4 hr) (by dsimp [F]; rwa [anchored_chart_zero])
    hEven (second_jet_symmetric F 0 hF₂) (fun z => by rw [iteratedFDeriv_two_apply])
    ha hb hc (fun γ _ => ⟨γ, right_mem_segment ℝ _ _⟩)
    (fun z => (hzeros z).1) (fun z => (hzeros z).2.1) (fun z => (hzeros z).2.2)
  refine h.mono ?_
  have hHnorm : ‖H‖ ≤ C₀ * N := by
    dsimp [H]
    rw [even_hessian_norm]
    exact (hF 0 h0W).norm_le 2 (by omega)
  have hcard : (sym.card : ℝ) ≤ 8 := by
    exact_mod_cast (sym.card_le_univ.trans_eq (by decide))
  exact det_coeff_bound p A C₀ N ‖H‖ t sym.card hp hA hC₀.le hN
    (norm_nonneg H) (Nat.cast_nonneg _) hcard hHnorm

end SigmaModel.Orbit
