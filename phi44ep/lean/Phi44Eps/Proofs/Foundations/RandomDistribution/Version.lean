module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.Foundations.RandomDistribution.Sample
import Phi44Eps.Proofs.Foundations.RandomDistribution.TestSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A distribution-valued version of a linear process

For Proposition 11.2 (`paper/phi44eps.tex`, lines 3839–3844), local Fourier
realizations are assembled using differences of smooth cutoffs. The resulting
sum is finite on every fixed compact support.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction Distributions SchwartzMap

namespace Phi44Eps.Proofs

open RandomDistribution

private abbrev Test := 𝓓((⊤ : Opens Space), ℝ)

private noncomputable def versionBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩

private noncomputable def versionCutoff : ℕ → Space → ℝ
  | 0 => 0
  | n + 1 => versionBump n

private theorem versionCutoff_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (versionCutoff n) := by
  cases n with
  | zero => exact contDiff_const
  | succ n => exact (versionBump n).contDiff (n := ⊤)

private theorem versionCutoff_one {n : ℕ} (hn : 0 < n) {x : Space} (hx : ‖x‖ ≤ n) :
    versionCutoff n x = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    apply (versionBump n).one_of_mem_closedBall
    simpa only [versionBump, mem_closedBall, dist_zero_right, Nat.cast_succ] using hx

private theorem versionCutoff_zero {n : ℕ} {x : Space} (hx : (n : ℝ) + 1 ≤ ‖x‖) :
    versionCutoff n x = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    apply (versionBump n).zero_of_le_dist
    simp only [versionBump, dist_zero_right, Nat.cast_succ] at hx ⊢
    linarith

private noncomputable def versionLayer (n : ℕ) (x : Space) : ℝ :=
  versionCutoff (n + 1) x - versionCutoff n x

private noncomputable def versionLayerMul (n : ℕ) : Test →L[ℝ] Test :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (g := versionLayer n)
    ((versionCutoff_smooth (n + 1)).sub (versionCutoff_smooth n))

private theorem versionLayerMul_apply (n : ℕ) (u : Test) (x : Space) :
    versionLayerMul n u x = u x * versionLayer n x := rfl

private noncomputable def versionLocalCutoff (n : ℕ) : supported ((n : ℝ) + 3) := by
  let b := versionBump (n + 1)
  let f : C(Space, ℝ) := ⟨b, b.continuous⟩
  have hb (x : Space) : ‖f x‖ ≤ 1 := by
    change |b x| ≤ 1
    rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  refine ⟨BoundedContinuousFunction.mkOfBound f 2 (fun x y =>
    (dist_le_norm_add_norm _ _).trans (by linarith only [hb x, hb y])), ?_⟩
  intro x hx
  change b x = 0
  apply b.zero_of_le_dist
  rw [dist_zero_right]
  change ((n + 1 : ℕ) : ℝ) + 2 ≤ ‖x‖
  push_cast
  linarith

private theorem versionLocalCutoff_layer (n : ℕ) (u : Test) :
    (fun x => (versionLocalCutoff n).val x * testToSchwartz (versionLayerMul n u) x) =
      fun x => versionLayer n x * u x := by
  funext x
  rw [testToSchwartz_apply, versionLayerMul_apply]
  by_cases hx : ‖x‖ ≤ (n : ℝ) + 2
  · have hb : (versionLocalCutoff n).val x = 1 := by
      change versionCutoff (n + 2) x = 1
      exact versionCutoff_one (by omega) (by exact_mod_cast hx)
    rw [hb, one_mul, mul_comm]
  · have h₁ : versionCutoff (n + 1) x = 0 := versionCutoff_zero (by push_cast; linarith)
    have h₀ : versionCutoff n x = 0 := versionCutoff_zero (by linarith)
    rw [versionLayer, h₁, h₀, sub_self, mul_zero, mul_zero, zero_mul]

private theorem version_large_support (K : Compacts Space) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ (K : Set Space), ‖x‖ ≤ (N : ℝ) := by
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨N, hN⟩ := exists_nat_gt (max r 0)
  refine ⟨N, ?_, ?_⟩
  · exact_mod_cast (le_max_right r 0).trans_lt hN
  · intro x hx
    have hxr : ‖x‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hr hx
    exact hxr.trans ((le_max_left _ _).trans hN.le)

private theorem versionLayerMul_tail (K : Compacts Space) (N : ℕ)
    (hN : 0 < N) (hK : ∀ x ∈ (K : Set Space), ‖x‖ ≤ (N : ℝ))
    {n : ℕ} (hn : N ≤ n) (u : 𝓓_{K}(Space, ℝ)) :
    versionLayerMul n (TestFunction.ofSupportedIn (K_sub_Ω := (show (K : Set Space) ⊆
      (⊤ : Opens Space) from subset_univ _)) u) = 0 := by
  ext x
  rw [versionLayerMul_apply]
  change u x * versionLayer n x = 0
  by_cases hx : x ∈ (K : Set Space)
  · have hxn : ‖x‖ ≤ (n : ℝ) := (hK x hx).trans (by exact_mod_cast hn)
    have hxn' : ‖x‖ ≤ ((n + 1 : ℕ) : ℝ) := hxn.trans (by exact_mod_cast Nat.le_succ n)
    rw [versionLayer, versionCutoff_one (by omega) hxn',
      versionCutoff_one (hN.trans_le hn) hxn, sub_self, mul_zero]
  · rw [u.zero_on_compl hx, Pi.zero_apply, zero_mul]

private noncomputable def versionAssemble (F : ℕ → Test →L[ℝ] ℝ)
    (N : Compacts Space → ℕ)
    (h : ∀ (K : Compacts Space) (hK : (K : Set Space) ⊆ (⊤ : Opens Space)) (u : 𝓓_{K}(Space, ℝ)),
      ∀ n, N K ≤ n → F n (TestFunction.ofSupportedIn hK u) = 0) : DistributionSample :=
  show 𝓓'((⊤ : Opens Space), ℝ) from
    UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ _
      (TestFunction.limitCLM ℝ (fun u => ∑' n, F n u)
        (fun K hK => ∑ n ∈ Finset.range (N K), (F n).comp (TestFunction.ofSupportedInCLM ℝ hK))
        (fun K hK u => by
          rw [tsum_eq_sum (s := Finset.range (N K)) (fun n hn =>
            h K hK u n (Nat.le_of_not_gt (fun hn' => hn (Finset.mem_range.mpr hn'))))]
          simp only [sum_apply, ContinuousLinearMap.comp_apply,
            TestFunction.coe_ofSupportedInCLM]))

private theorem versionAssemble_apply (F : ℕ → Test →L[ℝ] ℝ) (N h) (u : Test) :
    (versionAssemble F N h).eval u = ∑' n, F n u := rfl

private theorem version_telescope {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : (Space → ℝ) → Ω → ℝ)
    (hlin : ∀ f q, IsCc f → IsCc q → ∀ c d : ℝ,
      Φ (fun x => c * f x + d * q x) =ᵐ[P] fun ω => c * Φ f ω + d * Φ q ω)
    (u : Test) (N : ℕ) :
    (fun ω => ∑ n ∈ Finset.range N, Φ (fun x => versionLayer n x * u x) ω) =ᵐ[P]
      Φ (fun x => versionCutoff N x * u x) := by
  induction N with
  | zero =>
    have hz : IsCc (fun _ : Space => (0 : ℝ)) := ⟨continuous_const, HasCompactSupport.zero⟩
    simpa only [versionCutoff, Pi.zero_apply, zero_mul, zero_add, Finset.range_zero,
      Finset.sum_empty] using (hlin _ _ hz hz 0 0).symm
  | succ N ih =>
    let f : Space → ℝ := fun x => versionCutoff N x * u x
    let g : Space → ℝ := fun x => versionLayer N x * u x
    have hf : IsCc f :=
      ⟨(versionCutoff_smooth N).continuous.mul u.continuous, u.hasCompactSupport.mul_left⟩
    have hg : IsCc g := ⟨((versionCutoff_smooth (N + 1)).continuous.sub
      (versionCutoff_smooth N).continuous).mul u.continuous, u.hasCompactSupport.mul_left⟩
    have he : (fun x => 1 * f x + 1 * g x) = fun x => versionCutoff (N + 1) x * u x := by
      funext x
      simp only [f, g, versionLayer, one_mul, sub_mul, add_sub_cancel]
    have h := hlin _ _ hf hg 1 1
    rw [he] at h
    filter_upwards [ih, h] with ω hi hh
    rw [Finset.sum_range_succ, hi]
    simpa only [one_mul, f, g] using hh.symm

/-- The locally square-integrable linear process has a distribution-valued
version on its original probability space (Proposition 11.2, line 3844). -/
public theorem randomDistributionVersion : Phi44Eps.RandomDistributionVersion.Stmt := by
  classical
  intro Ω _ P _ Φ hm hl hs
  choose C hC using hs
  have hLocal (n : ℕ) :
      ∃ A : Ω → (Test →L[ℝ] ℝ), (∀ u, Measurable (fun ω => A ω u)) ∧
        ∀ u, (fun ω => A ω u) =ᵐ[P]
          Φ (fun x => (versionLocalCutoff n).val x * testToSchwartz u x) := by
    obtain ⟨L, hL⟩ := exists_process P Φ ((n : ℝ) + 3) _ hm hl (hC ((n : ℝ) + 3))
    obtain ⟨A, hAm, hA⟩ := local_version P Φ (versionLocalCutoff n) L hL
    exact ⟨fun ω => (A ω).comp testToSchwartz, fun u => hAm (testToSchwartz u),
      fun u => hA (testToSchwartz u)⟩
  choose A hAm hA using hLocal
  let F (n : ℕ) (ω : Ω) : Test →L[ℝ] ℝ := (A n ω).comp (versionLayerMul n)
  have hF (n : ℕ) (u : Test) : (fun ω => F n ω u) =ᵐ[P] Φ (fun x => versionLayer n x * u x) := by
    have h := hA n (versionLayerMul n u)
    rwa [versionLocalCutoff_layer] at h
  choose N hNp hNK using version_large_support
  have htail (ω : Ω) (K : Compacts Space) (hK : (K : Set Space) ⊆ (⊤ : Opens Space))
      (u : 𝓓_{K}(Space, ℝ)) (n : ℕ) (hn : N K ≤ n) :
      F n ω (TestFunction.ofSupportedIn hK u) = 0 := by
    change A n ω (versionLayerMul n (TestFunction.ofSupportedIn hK u)) = 0
    rw [versionLayerMul_tail K (N K) (hNp K) (hNK K) hn u, map_zero]
  let T (ω : Ω) := versionAssemble (fun n => F n ω) N (htail ω)
  refine ⟨T, ?_, ?_⟩
  · change Measurable[_, MeasurableSpace.comap (fun t : DistributionSample => fun u => t.eval u) _] T
    rw [measurable_comap_iff, measurable_pi_iff]
    intro u
    change Measurable (fun ω => (versionAssemble (fun n => F n ω) N (htail ω)).eval u)
    simp_rw [versionAssemble_apply]
    exact Measurable.tsum (fun n => hAm n (versionLayerMul n u))
  · intro u
    let K : Compacts Space := ⟨tsupport u, u.hasCompactSupport⟩
    let v : 𝓓_{K}(Space, ℝ) :=
      ContDiffMapSupportedIn.of_support_subset u.contDiff subset_closure
    have huv : TestFunction.ofSupportedIn (K_sub_Ω := (show (K : Set Space) ⊆
        (⊤ : Opens Space) from subset_univ _)) v = u :=
      TestFunction.ext fun _ => rfl
    have hfinite (ω : Ω) : (T ω).eval u = ∑ n ∈ Finset.range (N K), F n ω u := by
      change (versionAssemble (fun n => F n ω) N (htail ω)).eval u = _
      rw [versionAssemble_apply]
      apply tsum_eq_sum
      intro n hn
      rw [← huv]
      exact htail ω K (subset_univ _) v n
        (Nat.le_of_not_gt (fun hn' => hn (Finset.mem_range.mpr hn')))
    have hsum : ∀ᵐ ω ∂P, ∀ n, F n ω u = Φ (fun x => versionLayer n x * u x) ω :=
      ae_all_iff.mpr fun n => hF n u
    have hcut : (fun x => versionCutoff (N K) x * u x) = (u : Space → ℝ) := by
      funext x
      by_cases hx : x ∈ (K : Set Space)
      · rw [versionCutoff_one (hNp K) (hNK K x hx), one_mul]
      · have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hz, mul_zero]
    have ht := version_telescope P Φ hl u (N K)
    rw [hcut] at ht
    filter_upwards [hsum, ht] with ω hω htel
    rw [hfinite, ← htel]
    exact Finset.sum_congr rfl fun n _ => hω n

end Phi44Eps.Proofs
