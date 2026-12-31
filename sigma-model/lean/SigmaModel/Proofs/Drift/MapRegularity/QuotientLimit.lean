module

public import SigmaModel.Proofs.Drift.MapRegularity.Localization
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Localized sums on growing quotients for `DriftMapRegularity`

For the entrywise limit in L2302 and L2343–2347, a fixed root selects
shortest lifts. Their product exponential bound is summable on the plane.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapRegularity

open ObsTorus

theorem eq_of_proj_eq_of_near (N : ℕ) (root x y : Lattice)
    (h : (Periods.square N N).proj x = (Periods.square N N).proj y)
    (hnear : euclNorm (y - root) ≤ euclNorm (x - root))
    (hN : 2 * euclNorm (x - root) < N) : x = y := by
  funext i
  by_contra! hxy
  have hcast : (x i : ZMod N) = (y i : ZMod N) := by
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hzero : ((↑(x i - y i) : ZMod N)) = 0 := by rw [Int.cast_sub, hcast, sub_self]
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) N).mp hzero
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy))
    (Int.natAbs_dvd_natAbs.mpr hdiv)
  have hle' : (N : ℝ) ≤ |((x i - y i : ℤ) : ℝ)| := by
    simp only [Int.natAbs_natCast] at hle
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (show (N : ℝ) ≤
      ((x i - y i).natAbs : ℝ) by exact_mod_cast hle)
  have hbound : |((x i - y i : ℤ) : ℝ)| ≤ 2 * euclNorm (x - root) := by
    have he : x - y = (x - root) + -(y - root) := by abel
    calc
      _ ≤ euclNorm (x - y) := coord_abs_le (x - y) i
      _ = euclNorm ((x - root) + -(y - root)) := congrArg euclNorm he
      _ ≤ euclNorm (x - root) + euclNorm (-(y - root)) := euclNorm_add_le _ _
      _ ≤ _ := by rw [euclNorm_neg]; linarith
  linarith

private theorem tsum_on_injective_image {I J : Type*} [Fintype I] [Nonempty I]
    (e : I → J) (he : Function.Injective e) (f : I → ℝ) :
    (∑' z : J, (Set.range e).indicator (fun z => f (Function.invFun e z)) z) = ∑ i, f i := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image e)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (show e i ∈ Set.range e from ⟨i, rfl⟩),
        Function.leftInverse_invFun he i]
    · exact fun _ _ _ _ h => he h
  · intro z hz
    apply Set.indicator_of_notMem
    rintro ⟨i, rfl⟩
    exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- Uniformly rooted exponential localization and convergence on every fixed set of lifts
suffice for convergence of the whole sum. -/
theorem tendsto_quotient_sum (N : ℕ → ℕ) [∀ s, NeZero (N s)]
    (hN : Tendsto N atTop atTop) (n : ℕ) (root : Lattice)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (f : ∀ s, (Fin n → Site (N s) (N s)) → ℝ) (g : (Fin n → Lattice) → ℝ)
    (hpoint : ∀ z : Fin n → Lattice, Tendsto (fun s =>
      f s (fun i => (Periods.square (N s) (N s)).proj (z i))) atTop (𝓝 (g z)))
    (hbound : ∀ s z,
      let P := Periods.square (N s) (N s)
      |f s z| ≤ C * ∏ i, Real.exp (-a * P.dist (P.proj root) (z i))) :
    Tendsto (fun s => ∑ x, f s x) atTop (𝓝 (∑' z, g z)) := by
  classical
  let P (s : ℕ) := Periods.square (N s) (N s)
  choose lift hlift hnorm using fun s y => exists_shortest (P s) ((P s).proj root) y
  let r (s : ℕ) (y : Site (N s) (N s)) := lift s y + root
  have hr (s : ℕ) (y : Site (N s) (N s)) : (P s).proj (r s y) = y := by
    rw [show r s y = lift s y + root from rfl, map_add, hlift, sub_add_cancel]
  have hd (s : ℕ) (y : Site (N s) (N s)) :
      euclNorm (r s y - root) = (P s).dist ((P s).proj root) y := by
    simpa only [r, add_sub_cancel_right] using hnorm s y
  let e (s : ℕ) (z : Fin n → Site (N s) (N s)) (i : Fin n) := r s (z i)
  have he (s : ℕ) : Function.Injective (e s) := by
    intro x y h
    funext i
    simpa only [e, hr] using congrArg (P s).proj (congrFun h i)
  let F (s : ℕ) (z : Fin n → Lattice) := (Set.range (e s)).indicator
    (fun z => f s (Function.invFun (e s) z)) z
  have hF (s : ℕ) : (∑' z, F s z) = ∑ x, f s x := tsum_on_injective_image (e s) (he s) _
  have hin (z : Fin n → Lattice) (i : Fin n) :
      ∀ᶠ s : ℕ in atTop, r s ((P s).proj (z i)) = z i := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * euclNorm (z i - root))
    filter_upwards [hN (eventually_ge_atTop M)] with s hs
    have hnear : euclNorm (r s ((P s).proj (z i)) - root) ≤ euclNorm (z i - root) := by
      rw [hd]
      exact ObsTorus.dist_le (P s) (map_sub (P s).proj _ _)
    exact (eq_of_proj_eq_of_near (N s) root (z i) _ (hr s _).symm hnear
      (hM.trans_le (by exact_mod_cast hs))).symm
  have hpt (z : Fin n → Lattice) : Tendsto (fun s => F s z) atTop (𝓝 (g z)) := by
    refine (hpoint z).congr' ?_
    filter_upwards [eventually_all.mpr (hin z)] with s hs
    have hex : e s (fun i => (P s).proj (z i)) = z := funext hs
    dsimp only [F]
    rw [Set.indicator_of_mem (show z ∈ Set.range (e s) from ⟨_, hex⟩)]
    exact congrArg (f s) ((Function.leftInverse_invFun (he s) _).symm.trans
      (congrArg (Function.invFun (e s)) hex))
  have hdom (s : ℕ) (z : Fin n → Lattice) :
      ‖F s z‖ ≤ C * ∏ i, Real.exp (-a * euclNorm (z i - root)) := by
    by_cases hz : z ∈ Set.range (e s)
    · obtain ⟨x, rfl⟩ := hz
      dsimp only [F]
      rw [Set.indicator_of_mem (show e s x ∈ Set.range (e s) from ⟨x, rfl⟩),
        Function.leftInverse_invFun (he s), Real.norm_eq_abs]
      simpa only [e, hd] using hbound s x
    · dsimp only [F]
      rw [Set.indicator_of_notMem hz, norm_zero]
      positivity
  have hsum : Summable (fun x : Lattice => Real.exp (-a * euclNorm (x - root))) :=
    (Equiv.subRight root).summable_iff.mpr (summable_exp_lattice ha)
  have hmaj := ((summable_slots hsum (fun _ => Real.exp_nonneg _) n).1.mul_left C)
  exact (tendsto_tsum_of_dominated_convergence hmaj hpt
    (Eventually.of_forall hdom)).congr hF

end SigmaModel.DriftMapRegularity

