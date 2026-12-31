module

public import Phi44.Defs.S8a.Symbols
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.BigOperators.Fin

/-!
# Periodisation on `ℤ⁴` (paper lines 790, 1669)

The torus of side `M` tiles `ℤ⁴`: every site is `x̃ + M v` for one site `x` of the torus (lifted by `torusLift`) and one
`v ∈ ℤ⁴`. Consequences used to pass from the torus to `ℤ⁴`, the limit `L → ∞` of paper line 790:

* `refZ4_summable_of_cosets`: a kernel summable on every coset of `M ℤ⁴` is summable;
* `refZ4_tsum_tile`: `∑_{x} ∑_v F(x̃ + M v) = ∑_w F(w)`;
* `refZ4_tendsto_periodize`: the periodisation `∑_v K(z + M v)` of a summable kernel tends to `K(z)` as `M → ∞`;
* `refZ4_tendsto_torusProduct`: the sum over the torus of a product of four periodisations tends to the sum over `ℤ⁴` of
  the product (the quartic profiles, paper line 720).
-/

open Filter Topology

namespace Phi44.Proofs

variable {M : ℕ} [NeZero M]

/-- The tiling map `(x, v) ↦ x̃ + M v`. -/
private def tileMap (M : ℕ) (p : TorusSite M × Site) : Site := torusLift p.1 + (M : ℤ) • p.2

private theorem tileMap_bijective : Function.Bijective (tileMap M) := by
  constructor
  · rintro ⟨a, v⟩ ⟨a', v'⟩ h
    have h1 : a = a' := by
      funext k
      have hk := congrArg (fun w : Site => ((w k : ℤ) : ZMod M)) h
      simp only [tileMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hk
      rwa [show ((torusLift a k : ℤ) : ZMod M) = a k from ZMod.coe_valMinAbs _,
        show ((torusLift a' k : ℤ) : ZMod M) = a' k from ZMod.coe_valMinAbs _] at hk
    subst h1
    have hM : (M : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have h2 : v = v' := by
      funext k
      have hk := congrFun h k
      simp only [tileMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at hk
      exact mul_left_cancel₀ hM hk
    rw [h2]
  · intro w
    let a : TorusSite M := fun k => ((w k : ℤ) : ZMod M)
    have hdvd : ∀ k, (M : ℤ) ∣ w k - torusLift a k := fun k => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      simp only [a, torusLift, ZMod.coe_valMinAbs, sub_self]
    refine ⟨(a, fun k => (w k - torusLift a k) / (M : ℤ)), ?_⟩
    funext k
    simp only [tileMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel' (hdvd k)]
    ring

/-- The tiling of `ℤ⁴` by the torus of side `M`. -/
private noncomputable def tileEquiv (M : ℕ) [NeZero M] : TorusSite M × Site ≃ Site :=
  Equiv.ofBijective (tileMap M) tileMap_bijective

private theorem tileEquiv_apply (p : TorusSite M × Site) :
    tileEquiv M p = torusLift p.1 + (M : ℤ) • p.2 := rfl

/-- `v ↦ z + M v` is injective. -/
public theorem refZ4_period_injective (M : ℕ) [NeZero M] (z : Site) :
    Function.Injective fun v : Site => z + (M : ℤ) • v := by
  intro v v' h
  have hM : (M : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  funext k
  have hk := congrFun h k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at hk
  exact mul_left_cancel₀ hM hk

/-- A kernel summable on every coset of `M ℤ⁴` is summable on `ℤ⁴`. -/
public theorem refZ4_summable_of_cosets (K : Site → ℝ)
    (h : ∀ a : TorusSite M, Summable fun v => K (torusLift a + (M : ℤ) • v)) : Summable K := by
  classical
  rw [← (tileEquiv M).summable_iff]
  have hsplit : K ∘ tileEquiv M =
      fun p : TorusSite M × Site => ∑ a : TorusSite M, if p.1 = a then K (tileEquiv M p) else 0 := by
    funext p
    simp
  rw [hsplit]
  refine summable_sum (f := fun a (p : TorusSite M × Site) => if p.1 = a then K (tileEquiv M p) else 0)
    fun a _ => ?_
  let f : TorusSite M × Site → ℝ := fun p => if p.1 = a then K (tileEquiv M p) else 0
  have hinj : Function.Injective (Prod.mk a : Site → TorusSite M × Site) := Prod.mk_right_injective a
  have hzero : ∀ p ∉ Set.range (Prod.mk a : Site → TorusSite M × Site), f p = 0 := by
    rintro ⟨a', v⟩ hp
    have hne : a' ≠ a := fun he => hp ⟨v, by rw [he]⟩
    simp only [f, hne, ite_false]
  have hcomp : f ∘ Prod.mk a = fun v => K (torusLift a + (M : ℤ) • v) := by
    funext v
    simp only [f, Function.comp_apply, ite_true, tileEquiv_apply]
  exact (hinj.summable_iff hzero).mp (hcomp ▸ h a)

/-- `∑_{x} ∑_v F(x̃ + M v) = ∑_w F(w)` for a summable `F` (the tiling of `ℤ⁴` by the torus of side `M`). -/
public theorem refZ4_tsum_tile (F : Site → ℝ) (hF : Summable F) :
    ∑ a : TorusSite M, ∑' v, F (torusLift a + (M : ℤ) • v) = ∑' w, F w := by
  have hF' : Summable (F ∘ tileEquiv M) := (tileEquiv M).summable_iff.mpr hF
  rw [← (tileEquiv M).tsum_eq]
  rw [show (∑' p, F (tileEquiv M p)) = ∑' p, (F ∘ tileEquiv M) p from rfl, Summable.tsum_prod hF', tsum_fintype]
  rfl

/-- The periodisation `∑_v K(z + M v)` of a summable kernel tends to `K(z)` as `M → ∞` (the limit `L → ∞` of paper
line 790, on one site). -/
public theorem refZ4_tendsto_periodize (K : Site → ℝ) (hK : Summable K) (z : Site) :
    Tendsto (fun M : ℕ => ∑' v, K (z + (M : ℤ) • v)) atTop (𝓝 (K z)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hA : Summable fun w => |K w| := hK.abs
  -- a finite set `F` carrying all but `ε/2` of `∑ |K|`
  obtain ⟨F, hF⟩ : ∃ F : Finset Site, ∑' w, |K w| - ∑ w ∈ F, |K w| < ε / 2 := by
    have ht : Tendsto (fun s : Finset Site => ∑ b ∈ s, |K b|) atTop (𝓝 (∑' b, |K b|)) := hA.hasSum
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨F, hF⟩ := ht (ε / 2) (half_pos hε)
    refine ⟨F, ?_⟩
    have := hF F le_rfl
    rw [Real.dist_eq] at this
    linarith [abs_sub_comm (∑ w ∈ F, |K w|) (∑' w, |K w|), le_abs_self (∑' w, |K w| - ∑ w ∈ F, |K w|)]
  -- a radius `R` around `z` containing `F`
  let R : ℕ := ∑ w ∈ F, ∑ k, (w k - z k).natAbs + 1
  have hR : ∀ w ∈ F, ∀ k, (w k - z k).natAbs < R := fun w hw k => by
    have h1 : (w k - z k).natAbs ≤ ∑ k, (w k - z k).natAbs :=
      Finset.single_le_sum (f := fun k => (w k - z k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 : ∑ k, (w k - z k).natAbs ≤ ∑ w ∈ F, ∑ k, (w k - z k).natAbs :=
      Finset.single_le_sum (f := fun w : Site => ∑ k, (w k - z k).natAbs) (fun _ _ => Nat.zero_le _) hw
    omega
  refine ⟨R, fun M hM => ?_⟩
  have hM0 : M ≠ 0 := by omega
  have : NeZero M := ⟨hM0⟩
  have hinj := refZ4_period_injective M z
  have hs : Summable fun v => K (z + (M : ℤ) • v) := hK.comp_injective hinj
  have hsA : Summable fun v => |K (z + (M : ℤ) • v)| := hs.abs
  -- outside `F`
  let g : Site → ℝ := fun w => if w ∈ F then 0 else |K w|
  have hg0 : ∀ w, 0 ≤ g w := fun w => by
    simp only [g]; split_ifs <;> simp
  have hgs : Summable g := hA.of_nonneg_of_le hg0 fun w => by
    simp only [g]; split_ifs <;> simp
  have hgsum : ∑' w, g w = ∑' w, |K w| - ∑ w ∈ F, |K w| := by
    have h1 : ∑' w, (if w ∈ F then |K w| else 0) = ∑ w ∈ F, |K w| := by
      rw [tsum_eq_sum (s := F) fun w hw => by simp [hw]]
      exact Finset.sum_congr rfl fun w hw => by simp [hw]
    have h2 : Summable fun w => if w ∈ F then |K w| else 0 :=
      summable_of_ne_finset_zero (s := F) fun w hw => by simp [hw]
    rw [← h1, ← hA.tsum_sub h2]
    congr 1; funext w
    simp only [g]; split_ifs <;> ring
  have hfar : ∀ v : Site, v ≠ 0 → z + (M : ℤ) • v ∉ F := by
    intro v hv hmem
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (funext hcon)
    have h1 := hR _ hmem k
    have h2 : ((z + (M : ℤ) • v) k - z k).natAbs = M * (v k).natAbs := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Int.natAbs_mul, Int.natAbs_natCast]
    have h3 : 1 ≤ (v k).natAbs := Int.natAbs_pos.mpr hk
    rw [h2] at h1
    nlinarith
  -- the estimate
  rw [Real.dist_eq, hs.tsum_eq_add_tsum_ite 0]
  simp only [smul_zero, add_zero, add_sub_cancel_left]
  have hite : Summable fun v : Site => if v = 0 then (0 : ℝ) else K (z + (M : ℤ) • v) :=
    hsA.of_norm_bounded fun v => by
      split_ifs <;> simp [Real.norm_eq_abs]
  calc |∑' v : Site, if v = 0 then (0 : ℝ) else K (z + (M : ℤ) • v)|
      ≤ ∑' v : Site, ‖if v = 0 then (0 : ℝ) else K (z + (M : ℤ) • v)‖ := norm_tsum_le_tsum_norm hite.norm
    _ ≤ ∑' v, g (z + (M : ℤ) • v) := by
        refine hite.norm.tsum_le_tsum (fun v => ?_) (hgs.comp_injective hinj)
        by_cases hv : v = 0
        · simp only [hv, ite_true, norm_zero]; exact hg0 _
        · simp only [hv, ite_false, Real.norm_eq_abs, g, hfar v hv]; exact le_rfl
    _ ≤ ∑' w, g w := tsum_comp_le_tsum_of_inj hgs hg0 hinj
    _ < ε := by rw [hgsum]; linarith

/-- The sum over the torus of side `M` of a product of four periodisations tends to the sum over `ℤ⁴` of the product, for
kernels with a common summable majorant (the quartic profile `P_m` of the torus and of `ℤ⁴`, paper lines 720, 790). -/
public theorem refZ4_tendsto_torusProduct (g : Fin 4 → Site → ℝ) (G : Site → ℝ) (hG : Summable G)
    (hg : ∀ i w, |g i w| ≤ G w) (Mseq : ℕ → ℕ) [hMz : ∀ n, NeZero (Mseq n)] (hM : Tendsto Mseq atTop atTop) :
    Tendsto (fun n => ∑ a : TorusSite (Mseq n), ∏ i, ∑' v, g i (torusLift a + (Mseq n : ℤ) • v)) atTop
      (𝓝 (∑' w, ∏ i, g i w)) := by
  let per : ℕ → Fin 4 → Site → ℝ := fun M i x => ∑' v, g i (x + (M : ℤ) • v)
  have hG0 : ∀ w, 0 ≤ G w := fun w => (abs_nonneg _).trans (hg 0 w)
  have hsum : ∀ (M : ℕ) [NeZero M] (i x), Summable fun v => g i (x + (M : ℤ) • v) := fun M _ i x =>
    (hG.comp_injective (refZ4_period_injective M x)).of_norm_bounded fun v => by
      rw [Real.norm_eq_abs]; exact hg i _
  let S := ∑' w, G w
  have hbound : ∀ (M : ℕ) [NeZero M] (i x), |per M i x| ≤ S := fun M _ i x => by
    have hs := hsum M i x
    calc |per M i x| ≤ ∑' v, ‖g i (x + (M : ℤ) • v)‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' v, G (x + (M : ℤ) • v) :=
          hs.norm.tsum_le_tsum (fun v => by rw [Real.norm_eq_abs]; exact hg i _)
            (hG.comp_injective (refZ4_period_injective M x))
      _ ≤ S := tsum_comp_le_tsum_of_inj hG hG0 (refZ4_period_injective M x)
  have hshift : ∀ (M : ℕ) (i x u), per M i (x + (M : ℤ) • u) = per M i x := fun M i x u => by
    have := (Equiv.addLeft u).tsum_eq (fun w => g i (x + (M : ℤ) • w))
    simp only [Equiv.coe_addLeft] at this
    simp only [per]
    rw [← this]
    congr 1; funext v
    rw [smul_add, add_assoc]
  have hg_s : ∀ i, Summable (g i) := fun i => hG.of_norm_bounded fun w => by
    rw [Real.norm_eq_abs]; exact hg i w
  have hS0 : 0 ≤ S := tsum_nonneg hG0
  -- the torus sum as a sum over `ℤ⁴`
  let H : ℕ → Site → ℝ := fun M w => g 0 w * ∏ i : Fin 3, per M i.succ w
  have hHb : ∀ (M : ℕ) [NeZero M] (w), ‖H M w‖ ≤ G w * S ^ 3 := fun M _ w => by
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    refine mul_le_mul (hg 0 w) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hG0 w)
    calc ∏ i : Fin 3, |per M i.succ w| ≤ ∏ _i : Fin 3, S := by
          gcongr with i; exact hbound M i.succ w
      _ = S ^ 3 := by simp
  have htile : ∀ n, ∑ a : TorusSite (Mseq n), ∏ i, ∑' v, g i (torusLift a + (Mseq n : ℤ) • v) =
      ∑' w, H (Mseq n) w := fun n => by
    have hHs : Summable (H (Mseq n)) := (hG.mul_right (S ^ 3)).of_norm_bounded (hHb (Mseq n))
    rw [← refZ4_tsum_tile (M := Mseq n) _ hHs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succ]
    change per (Mseq n) 0 (torusLift a) * ∏ i : Fin 3, per (Mseq n) i.succ (torusLift a) = _
    have hR : ∀ v, ∏ i : Fin 3, per (Mseq n) i.succ (torusLift a + (Mseq n : ℤ) • v) =
        ∏ i : Fin 3, per (Mseq n) i.succ (torusLift a) := fun v =>
      Finset.prod_congr rfl fun i _ => hshift _ _ _ _
    simp only [H, hR]
    rw [tsum_mul_right]
  simp only [htile]
  have hlim : ∑' w, ∏ i, g i w = ∑' w, g 0 w * ∏ i : Fin 3, g i.succ w := by
    exact tsum_congr fun w => Fin.prod_univ_succ _
  rw [hlim]
  refine tendsto_tsum_of_dominated_convergence (hG.mul_right (S ^ 3)) (fun w => ?_)
    (Eventually.of_forall fun n w => hHb (Mseq n) w)
  refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_)
  exact (refZ4_tendsto_periodize (g i.succ) (hg_s _) w).comp hM

end Phi44.Proofs
