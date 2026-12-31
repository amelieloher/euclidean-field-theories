module

public import Phi44.Statements.S9.GibbsMoments
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exterior conditional limits under uniqueness. This uses the compactness
part of Lemma 9.1 for each tempered exterior field. -/

open Filter MeasureTheory Finset
open scoped Topology

namespace Phi44.Proofs

private theorem abs_le_of_mem_box {r : ℕ} {x : Site} (hx : x ∈ box r) (k : Fin 4) :
    |x k| ≤ (r : ℤ) := abs_le.mpr (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) k))

private theorem eventually_box_contains (x : Site) : ∀ᶠ n in atTop, x ∈ box n := by
  classical
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i => (x i).natAbs)] with n hn
  rw [box, Fintype.mem_piFinset]
  intro i
  have hi : (x i).natAbs ≤ n := (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans hn
  exact Finset.mem_Icc.mpr (abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast hi))

private theorem exterior_mem_box {r : ℕ} {z : Site} (hz : IsExteriorNeighbour (box r) z) :
    z ∈ box (r + 1) := by
  obtain ⟨_, k, hk⟩ := hz
  rw [box, Fintype.mem_piFinset]
  intro i
  have hunit : |unitVec k i| ≤ (1 : ℤ) := by
    by_cases h : i = k
    · subst i; simp [unitVec]
    · simp [unitVec, Pi.single_eq_of_ne h]
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  rcases hk with h | h
  · have hh := abs_le_of_mem_box h i
    change |z i + unitVec k i| ≤ (r : ℤ) at hh
    rw [Nat.cast_add, Nat.cast_one]
    rw [← add_sub_cancel_right (z i) (unitVec k i)]
    exact (abs_sub ..).trans (add_le_add hh hunit)
  · have hh := abs_le_of_mem_box h i
    change |z i - unitVec k i| ≤ (r : ℤ) at hh
    rw [Nat.cast_add, Nat.cast_one]
    rw [← sub_add_cancel (z i) (unitVec k i)]
    exact (abs_add_le ..).trans (add_le_add hh hunit)

private theorem box_mem_siteBall {r : ℕ} {x : Site} (hx : x ∈ box r) :
    x ∈ siteBall (2 * r) := by
  have hab (i : Fin 4) := abs_le_of_mem_box hx i
  rw [siteBall, mem_filter]
  constructor
  · rw [box, Fintype.mem_piFinset]
    intro i
    refine Finset.mem_Icc.mpr (abs_le.mp ((hab i).trans ?_))
    push_cast
    omega
  · dsimp only [siteNorm]
    have h (i : Fin 4) : (x i : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
      have hh : |(x i : ℝ)| ≤ r := by
        rw [← Int.cast_abs]
        exact (Int.cast_le (R := ℝ)).mpr (hab i)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) r)).2 hh
    have hs : (∑ i, (x i : ℝ) ^ 2) ≤ 4 * (r : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ _ : Fin 4, (r : ℝ) ^ 2 := sum_le_sum fun i _ => h i
        _ = _ := by simp
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_le_left (by positivity)]
    nlinarith only [hs]

private theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 4 := by
  have h : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp only [box, Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]

private theorem dist_box_lower (r : ℕ) : r + 1 ≤ distToExterior (box r) 0 := by
  unfold distToExterior
  apply le_csInf
  · let z : Site := fun _ => (r : ℤ) + 1
    refine ⟨l1Dist 0 z, z, ?_, rfl⟩
    intro hz
    have hh := abs_le_of_mem_box hz 0
    dsimp only [z] at hh
    rw [abs_of_nonneg (by positivity : 0 ≤ (r : ℤ) + 1)] at hh
    omega
  rintro n ⟨z, hz, rfl⟩
  have hz' : ∃ k, r < (z k).natAbs := by
    by_contra! h
    apply hz
    rw [box, Fintype.mem_piFinset]
    exact fun k => Finset.mem_Icc.mpr (abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast h k))
  obtain ⟨k, hk⟩ := hz'
  apply (Nat.succ_le_of_lt hk).trans
  unfold l1Dist
  simpa only [Pi.zero_apply, zero_sub, Int.natAbs_neg] using
    (Finset.single_le_sum (f := fun i => (0 - z i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k))

private noncomputable def exteriorBound (C : ℝ) (r : ℕ) : ℝ :=
  (1 + |C|) * (4 * (r : ℝ) + 5) ^ 4

private theorem exterior_bound_ok (η : Field) {C : ℝ}
    (hC : ∀ r : ℕ, ∑ z ∈ siteBall r, η z ^ 2 ≤ C * (siteBall r).card) (r : ℕ) :
    ExteriorBoundedBy (box r) η (exteriorBound C r) := by
  intro z hz
  let k := 2 * (r + 1)
  have hmem : z ∈ siteBall k := box_mem_siteBall (exterior_mem_box hz)
  have hs := (single_le_sum (f := fun x => η x ^ 2) (fun _ _ => sq_nonneg _) hmem).trans (hC k)
  have hcard : ((siteBall k).card : ℝ) ≤ (4 * (r : ℝ) + 5) ^ 4 := by
    have hh := card_le_card (filter_subset _ (box k) : siteBall k ⊆ box k)
    rw [box_card] at hh
    have hk : (2 * (k : ℝ) + 1) = 4 * (r : ℝ) + 5 := by dsimp [k]; push_cast; ring
    rw [← hk]
    exact_mod_cast hh
  have hs' : η z ^ 2 ≤ |C| * (4 * (r : ℝ) + 5) ^ 4 :=
    hs.trans (mul_le_mul (le_abs_self _) hcard (by positivity) (abs_nonneg _))
  have hpoly : 1 ≤ (4 * (r : ℝ) + 5) ^ 4 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  have hab : |η z| ≤ 1 + η z ^ 2 := by nlinarith only [sq_nonneg (|η z| - 1), sq_abs (η z), abs_nonneg (η z)]
  exact hab.trans (by unfold exteriorBound; nlinarith only [hs', hpoly])

private theorem exterior_bound_decay (C : ℝ) :
    Tendsto (fun r : ℕ => exteriorBound C r ^ 2 * (2⁻¹ : ℝ) ^ distToExterior (box r) 0)
      atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1 : ℝ) < 2)).const_mul
    ((1 + |C|) ^ 2 * 9 ^ 8)
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hdist := dist_box_lower r
  have hpow : (2⁻¹ : ℝ) ^ distToExterior (box r) 0 ≤ (2⁻¹ : ℝ) ^ r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Nat.le_succ r).trans hdist)
  have hρ : exteriorBound C r ^ 2 ≤ (1 + |C|) ^ 2 * (9 * (r : ℝ)) ^ 8 := by
    rw [exteriorBound, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 8) (by positivity)
  have hh := mul_le_mul hρ hpow (by positivity) (by positivity)
  convert hh using 1
  rw [mul_pow, inv_pow, div_eq_mul_inv]
  ring

/-- Almost every tempered exterior field has a sequence of boxes whose
conditional local means converge to the unique tempered Gibbs state. -/
public theorem critical_exterior_local_limit (hmom : GibbsMoments.Stmt)
    {g mass : ℝ} (hg : 0 < g) {μ : Measure Field} (hμ : IsTemperedGibbs g mass 0 μ)
    (hu : ∃! γ, IsTemperedGibbs g mass 0 γ)
    (s : Finset Site) (F : (s → ℝ) → ℝ) (hF : Continuous F) (hP : PolyBounded F) :
    ∀ᵐ η ∂μ, Tendsto (fun n => ∫ φ, F (restrictTo s φ) ∂specification g mass 0 (box n) η)
      atTop (𝓝 (∫ φ, F (restrictTo s φ) ∂μ)) := by
  filter_upwards [hμ.2] with η hη
  obtain ⟨C, hC⟩ := hη
  let u (n : ℕ) := ∫ φ, F (restrictTo s φ) ∂specification g mass 0 (box n) η
  let b := ∫ φ, F (restrictTo s φ) ∂μ
  change Tendsto u atTop (𝓝 b)
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  obtain ⟨σ, hσ, hfar⟩ := extraction_of_frequently_atTop (show ∃ᶠ n in atTop, ¬ dist (u n) b < ε from not_eventually.mp hn)
  obtain ⟨_, _, _, hbox, _⟩ := hmom g hg {(mass, (0 : ℝ))} isCompact_singleton
  obtain ⟨κ, γ, hκ, hγ, hconv⟩ := hbox mass 0 (fun _ => mass) (fun _ => 0)
    (exteriorBound C ∘ σ) (box ∘ σ) (fun _ => η)
    (fun x => hσ.tendsto_atTop.eventually (eventually_box_contains x))
    (fun n => exterior_bound_ok η hC (σ n))
    ((exterior_bound_decay C).comp hσ.tendsto_atTop) tendsto_const_nhds tendsto_const_nhds
  have heq : γ = μ := hu.unique hγ hμ
  subst γ
  have hlim : Tendsto (u ∘ σ ∘ κ) atTop (𝓝 b) := (hconv s F hF hP).2.2
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hlim) ε hε).exists
  exact hfar (κ n) hn

end Phi44.Proofs
