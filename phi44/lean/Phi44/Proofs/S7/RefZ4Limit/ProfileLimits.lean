module

public import Phi44.Proofs.S7.RefZ4Limit.Kernels
public import Phi44.Proofs.S7.RefZ4Limit.ProfileBounds
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Filter.Finite

/-!
# The quartic profiles on `ℤ⁴` as limits (paper lines 720–724, 790)

* `refZ4_profile_tendsto`: at `t ∈ (0, 1]` the profile `P_m` of the torus of side `N` at the residues tends to the profile on
  `ℤ⁴` as `N → ∞` (paper line 790; the kernels `J_{0,m}` of the torus are the periodisations of those of `ℤ⁴`).
* `refZ4_profile_tendsto_zero`: the profiles on `ℤ⁴` at `t → 0+` tend to the profile at `t = 0`, by dominated convergence
  with the bounds `e.profile` uniform in `t` (paper line 790: "the quartic profiles converge by (e.profile)").
* `refZ4_norm4_transfer`: a bound on the norm `e.norm4` on the tori passes to every finite partial sum of the norm on `ℤ⁴`.
-/

open Filter Topology

namespace Phi44.Proofs

/-- At `t ∈ (0, 1]` the profile of the torus of side `N = 2(n + 1)` at the residues tends to the profile on `ℤ⁴`. -/
public theorem refZ4_profile_tendsto (h1 : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b)
    {m : ℕ} {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hJ : ∀ y, Summable fun w => condMeanZ4 b 0 m ν t w y) (ys : Fin 4 → Site) :
    Tendsto (fun n => quarticProfile b m (2 * (n + 1)) ν t fun i => refZ4Reduce _ (ys i)) atTop
      (𝓝 (quarticProfileZ4 b m ν t ys)) := by
  have L := h1 b hb hodd m ν hν
  let g : Fin 4 → Site → ℝ := fun i w => condMeanZ4 b 0 m ν t w (ys i)
  let G : Site → ℝ := fun w => ∑ i, |g i w|
  have hG : Summable G := summable_sum fun i _ => (hJ (ys i)).abs
  have hg : ∀ i w, |g i w| ≤ G w := fun i w =>
    Finset.single_le_sum (f := fun i => |g i w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hS1 : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop :=
    (refZ4_tendsto_side 1).congr fun n => one_mul _
  have hlim := refZ4_tendsto_torusProduct g G hG hg (fun n => b ^ (m - 0) * (2 * (n + 1)))
    (refZ4_tendsto_side (b ^ (m - 0)))
  refine hlim.congr' ?_
  have hev : ∀ᶠ n in atTop, ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ k, 2 * |ys i k| < ((2 * (n + 1) : ℕ) : ℤ) :=
    (eventually_all_finset _).mpr fun i _ => refZ4_eventually_coord (ys i) hS1
  filter_upwards [hev] with n hn
  unfold quarticProfile
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
  rw [← ((L.2.1 _ (refZ4_side_even n) t ht).2.2.2.2 0 (Nat.zero_le m) x (refZ4Reduce _ (ys i))).tsum_eq,
    refZ4_torusLift_reduce (ys i) (hn i (Finset.mem_univ i))]

/-- As `t → 0+` the profiles on `ℤ⁴` tend to the profile at `t = 0`, given bounds `e.profile` uniform in `t ∈ [0, 1]`. -/
public theorem refZ4_profile_tendsto_zero {b : ℕ} [NeZero b] {m : ℕ} {ν A a : ℝ} {S : ℕ} (hA : 0 ≤ A) (ha : 0 < a)
    (hT : ∀ x y, Tendsto (fun t => condMeanZ4 b 0 m ν t x y) (𝓝[>] 0) (𝓝 (condMeanZ4 b 0 m ν 0 x y)))
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y, |condMeanZ4 b 0 m ν t x y| ≤ A * Real.exp (-a * siteNorm (x - (S : ℤ) • y)))
    (ys : Fin 4 → Site) :
    Tendsto (fun t => quarticProfileZ4 b m ν t ys) (𝓝[>] 0) (𝓝 (quarticProfileZ4 b m ν 0 ys)) := by
  unfold quarticProfileZ4
  refine tendsto_tsum_of_dominated_convergence (((refZ4_exp_summable ha ((S : ℤ) • ys 0)).mul_left (A ^ 4)))
    (fun x => tendsto_finsetProd _ fun i _ => hT x (ys i)) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht x
  rw [Real.norm_eq_abs]
  exact refZ4_profile_term_le hA ha.le (hJ t ⟨ht.1.le, ht.2⟩) x ys

/-- The weight of `e.norm4` on `ℤ⁴`. -/
@[expose] public noncomputable def refZ4Weight (ϱ' : ℝ) (x₁ : Site) (zs : Site × Site × Site) : ℝ :=
  Real.exp (ϱ' * (siteNorm (x₁ - zs.1) + siteNorm (x₁ - zs.2.1) + siteNorm (x₁ - zs.2.2)) / 4)

/-- A bound on the norm `e.norm4` on the tori of sides `2(n + 1)` passes to the finite partial sums of the norm on `ℤ⁴`, if
the tensors converge at the residues. -/
public theorem refZ4_norm4_transfer (ϱ' B : ℝ) (Φ : ∀ n : ℕ, (Fin 4 → TorusSite (2 * (n + 1))) → ℝ)
    (Ψ : (Fin 4 → Site) → ℝ)
    (hΦ : ∀ ys, Tendsto (fun n => Φ n fun i => refZ4Reduce _ (ys i)) atTop (𝓝 (Ψ ys)))
    (hB : ∀ n, norm4 ϱ' (Φ n) ≤ B) (x₁ : Site) (U : Finset (Site × Site × Site)) :
    ∑ zs ∈ U, refZ4Weight ϱ' x₁ zs * |Ψ ![x₁, zs.1, zs.2.1, zs.2.2]| ≤ B := by
  classical
  have hS1 : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop :=
    (refZ4_tendsto_side 1).congr fun n => one_mul _
  let red3 : ∀ n : ℕ, Site × Site × Site → TorusSite (2 * (n + 1)) × TorusSite (2 * (n + 1)) × TorusSite (2 * (n + 1)) :=
    fun n zs => (refZ4Reduce _ zs.1, refZ4Reduce _ zs.2.1, refZ4Reduce _ zs.2.2)
  let term : ∀ n : ℕ, TorusSite (2 * (n + 1)) × TorusSite (2 * (n + 1)) × TorusSite (2 * (n + 1)) → ℝ :=
    fun n p => Real.exp (ϱ' * (torusDist (refZ4Reduce _ x₁) p.1 + torusDist (refZ4Reduce _ x₁) p.2.1 +
      torusDist (refZ4Reduce _ x₁) p.2.2) / 4) * |Φ n ![refZ4Reduce _ x₁, p.1, p.2.1, p.2.2]|
  -- the sites involved are eventually small compared with the side
  let T : Finset Site := U.biUnion fun zs =>
    {zs.1, zs.2.1, zs.2.2, x₁ - zs.1, x₁ - zs.2.1, x₁ - zs.2.2}
  have hev : ∀ᶠ n in atTop, ∀ z ∈ T, ∀ k, 2 * |z k| < ((2 * (n + 1) : ℕ) : ℤ) :=
    (eventually_all_finset _).mpr fun z _ => refZ4_eventually_coord z hS1
  have hmemT : ∀ zs ∈ U, zs.1 ∈ T ∧ zs.2.1 ∈ T ∧ zs.2.2 ∈ T ∧ x₁ - zs.1 ∈ T ∧ x₁ - zs.2.1 ∈ T ∧
      x₁ - zs.2.2 ∈ T := fun zs hzs => by
    simp only [T, Finset.mem_biUnion]
    refine ⟨⟨zs, hzs, by simp⟩, ⟨zs, hzs, by simp⟩, ⟨zs, hzs, by simp⟩, ⟨zs, hzs, by simp⟩, ⟨zs, hzs, by simp⟩,
      ⟨zs, hzs, by simp⟩⟩
  -- the partial sums on the tori converge to the partial sum on `ℤ⁴`
  have hlim : Tendsto (fun n => ∑ zs ∈ U, term n (red3 n zs)) atTop
      (𝓝 (∑ zs ∈ U, refZ4Weight ϱ' x₁ zs * |Ψ ![x₁, zs.1, zs.2.1, zs.2.2]|)) := by
    refine tendsto_finsetSum _ fun zs hzs => ?_
    have hv : (fun i => refZ4Reduce (2 * (0 + 1)) (![x₁, zs.1, zs.2.1, zs.2.2] i)) =
        ![refZ4Reduce _ x₁, refZ4Reduce _ zs.1, refZ4Reduce _ zs.2.1, refZ4Reduce _ zs.2.2] := by
      funext i; fin_cases i <;> rfl
    have hconv := (hΦ ![x₁, zs.1, zs.2.1, zs.2.2]).abs
    refine (tendsto_const_nhds.mul hconv).congr' ?_
    filter_upwards [hev] with n hn
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmemT zs hzs
    have hv' : (fun i => refZ4Reduce (2 * (n + 1)) (![x₁, zs.1, zs.2.1, zs.2.2] i)) =
        ![refZ4Reduce _ x₁, refZ4Reduce _ zs.1, refZ4Reduce _ zs.2.1, refZ4Reduce _ zs.2.2] := by
      funext i; fin_cases i <;> rfl
    simp only [term, red3, refZ4Weight, hv']
    rw [refZ4_torusDist_reduce _ _ (fun k => by simpa using hn _ h4 k),
      refZ4_torusDist_reduce _ _ (fun k => by simpa using hn _ h5 k),
      refZ4_torusDist_reduce _ _ (fun k => by simpa using hn _ h6 k)]
  refine le_of_tendsto hlim ?_
  filter_upwards [hev] with n hn
  -- the residues of the sites of `U` are distinct
  have hinj : Set.InjOn (red3 n) U := by
    intro zs hzs zs' hzs' he
    obtain ⟨a1, a2, a3, -, -, -⟩ := hmemT zs hzs
    obtain ⟨b1, b2, b3, -, -, -⟩ := hmemT zs' hzs'
    simp only [red3, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    have l1 := refZ4_torusLift_reduce _ (hn _ a1)
    have l2 := refZ4_torusLift_reduce _ (hn _ a2)
    have l3 := refZ4_torusLift_reduce _ (hn _ a3)
    have l1' := refZ4_torusLift_reduce _ (hn _ b1)
    have l2' := refZ4_torusLift_reduce _ (hn _ b2)
    have l3' := refZ4_torusLift_reduce _ (hn _ b3)
    rw [e1] at l1; rw [e2] at l2; rw [e3] at l3
    exact Prod.ext (l1.symm.trans l1') (Prod.ext (l2.symm.trans l2') (l3.symm.trans l3'))
  have hterm0 : ∀ p, 0 ≤ term n p := fun p => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  calc ∑ zs ∈ U, term n (red3 n zs) = ∑ p ∈ U.image (red3 n), term n p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p, term n p := Finset.sum_le_univ_sum_of_nonneg hterm0
    _ = ∑ x₂, ∑ x₃, ∑ x₄, Real.exp (ϱ' * (torusDist (refZ4Reduce _ x₁) x₂ + torusDist (refZ4Reduce _ x₁) x₃ +
          torusDist (refZ4Reduce _ x₁) x₄) / 4) * |Φ n ![refZ4Reduce _ x₁, x₂, x₃, x₄]| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Fintype.sum_prod_type]
    _ ≤ norm4 ϱ' (Φ n) := by
        unfold norm4
        exact le_ciSup (f := fun y₁ : TorusSite (2 * (n + 1)) => ∑ x₂, ∑ x₃, ∑ x₄,
          Real.exp (ϱ' * (torusDist y₁ x₂ + torusDist y₁ x₃ + torusDist y₁ x₄) / 4) * |Φ n ![y₁, x₂, x₃, x₄]|)
          (Finite.bddAbove_range _) (refZ4Reduce (2 * (n + 1)) x₁)
    _ ≤ B := hB n

end Phi44.Proofs
